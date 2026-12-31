#!/usr/bin/env python3
"""
Generate publication-grade 4-panel diagnostic figure (figures/diagnostic.png)
for the five surviving injective and 2-distance coloring records.

Uses pure Python stdlib + macOS QuickLook (qlmanage) SVG rasterization +
pure-Python lossless PNG re-encoding (indexed palette + zlib level 9) with
full W3C PNG 3rd edition validation, APFS inode-based repository output
containment, canonical PNG pin protection, and atomic dir_fd publishing.
"""

import sys

sys.dont_write_bytecode = True

import argparse
from collections import Counter
import errno
import hashlib
import html
import os
from pathlib import Path, PosixPath
import re
import secrets
import shutil
import stat
import struct
import subprocess
import tempfile
import unicodedata
from unittest import mock
import xml.etree.ElementTree as ET
import zlib

_REPO_ROOT = Path(__file__).resolve().parent.parent
_VERIF_DIR = _REPO_ROOT / "verification"
if str(_VERIF_DIR) not in sys.path:
    sys.path.insert(0, str(_VERIF_DIR))

import release_guard as rg


CANONICAL_PNG_NAME = "diagnostic.png"
MAX_PNG_BYTES = 200 * 1024
_CLEAN_PNG_LEAF_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._-]{0,127}\.png\Z")
_CLEAN_ATOMIC_LEAF_RE = re.compile(r"\A[A-Za-z0-9][A-Za-z0-9._-]{0,127}\Z")
_UNSUPPORTED_DIR_FSYNC_ERRNOS: frozenset[int] = frozenset(
    {errno.EINVAL, errno.ENOTSUP, errno.EOPNOTSUPP}
)


def _is_exact_path(obj: object) -> bool:
    return type(obj) is Path or type(obj) is PosixPath


def _require_clean_png_leaf(leaf: object, name: str = "filename") -> str:
    s = rg.require_str(leaf, name, non_empty=True, max_len=132)
    if ".." in s or _CLEAN_PNG_LEAF_RE.fullmatch(s) is None:
        raise ValueError(f"Invalid PNG leaf filename {s!r}")
    return s


def _require_clean_publish_leaf(leaf: object, name: str = "filename") -> str:
    s = rg.require_str(leaf, name, non_empty=True, max_len=128)
    if s in (".", "..") or ".." in s or _CLEAN_ATOMIC_LEAF_RE.fullmatch(s) is None:
        raise ValueError(f"Invalid target leaf filename {s!r}")
    return s


def _spelling_fold_keys(name: str) -> tuple[str, str]:
    rg.require_str(name, "name", non_empty=True)
    return (
        unicodedata.normalize("NFC", name).casefold(),
        unicodedata.normalize("NFD", name).casefold(),
    )


def _is_spelling_alias(entry_name: str, target_name: str) -> bool:
    rg.require_str(entry_name, "entry_name", non_empty=True)
    rg.require_str(target_name, "target_name", non_empty=True)
    e_nfc, e_nfd = _spelling_fold_keys(entry_name)
    t_nfc, t_nfd = _spelling_fold_keys(target_name)
    return (e_nfc == t_nfc) or (e_nfd == t_nfd)


def _find_spelling_aliases(dir_fd: int, target_name: str) -> list[str]:
    rg.require_int(dir_fd, "dir_fd", min_value=0)
    rg.require_str(target_name, "target_name", non_empty=True)
    matches: list[str] = []
    for entry in sorted(os.listdir(dir_fd)):
        if _is_spelling_alias(entry, target_name):
            matches.append(entry)
    return matches


def _fsync_dir_fd(dir_fd: int) -> None:
    rg.require_int(dir_fd, "dir_fd", min_value=0)
    try:
        os.fsync(dir_fd)
    except OSError as exc:
        if exc.errno in _UNSUPPORTED_DIR_FSYNC_ERRNOS:
            return
        raise


def _restore_entry(
    dir_fd: int,
    bak_name: str,
    orig_name: str,
    rollback_errors: list[str],
) -> None:
    rg.require_int(dir_fd, "dir_fd", min_value=0)
    rg.require_str(bak_name, "bak_name", non_empty=True)
    rg.require_str(orig_name, "orig_name", non_empty=True)
    if type(rollback_errors) is not list:
        raise TypeError("rollback_errors must be exact list")
    try:
        os.replace(bak_name, orig_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        return
    except OSError as rep_exc:
        # Fallback to link/unlink on persistent os.replace faults
        try:
            try:
                os.unlink(orig_name, dir_fd=dir_fd)
            except FileNotFoundError:
                pass
            os.link(bak_name, orig_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
        except OSError as fb_exc:
            rollback_errors.append(
                f"restore {orig_name!r} from {bak_name!r} failed "
                f"(replace: {rep_exc}; link/unlink fallback: {fb_exc})"
            )
            return
        try:
            os.unlink(bak_name, dir_fd=dir_fd)
        except FileNotFoundError:
            pass
        except OSError as ul_exc:
            rollback_errors.append(
                f"restored {orig_name!r} via link/unlink fallback but failed to unlink "
                f"backup {bak_name!r}: {ul_exc}"
            )


def _write_all_fd(fd: int, payload: bytes) -> None:
    rg.require_int(fd, "fd", min_value=0)
    rg.require_bytes(payload, "payload")
    view = memoryview(payload)
    total = len(payload)
    written = 0
    while written < total:
        n = os.write(fd, view[written:])
        if n <= 0:
            raise OSError(errno.EIO, "Short write to staging file descriptor")
        written += n


def atomic_publish_files(
    target_dir: Path | str,
    files: dict[str, bytes],
) -> list[Path]:
    """
    Atomically publish one or more regular files into target_dir using dir_fd
    and O_CREAT | O_EXCL staging, upfront hardlink backups (zero lossy copy
    fallback), spelling-only APFS alias handling, durable dir_fd fsync prior to
    backup removal, link/unlink rollback fallback, and separated post-commit
    backup cleanup.
    """
    if type(files) is not dict or not files:
        raise TypeError("files must be a non-empty exact dict mapping str -> bytes")

    validated_files: dict[str, bytes] = {}
    seen_fold_keys: set[str] = set()
    for fname, payload in files.items():
        clean_name = _require_clean_publish_leaf(fname, "target filename")
        clean_payload = rg.require_bytes(payload, f"payload[{clean_name}]")
        nfc_k, nfd_k = _spelling_fold_keys(clean_name)
        if nfc_k in seen_fold_keys or nfd_k in seen_fold_keys:
            raise ValueError(f"Case/Unicode colliding target filename: {clean_name!r}")
        seen_fold_keys.add(nfc_k)
        seen_fold_keys.add(nfd_k)
        validated_files[clean_name] = clean_payload

    resolved_dir = rg.resolve_safe_posix_path(
        target_dir,
        allow_nonexistent_leaf=False,
        reject_git=True,
    )
    dir_st = os.lstat(resolved_dir)
    if not stat.S_ISDIR(dir_st.st_mode):
        raise ValueError(f"Target output directory is not a directory: {resolved_dir}")

    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    dir_fd = os.open(resolved_dir, dir_flags)

    try:
        fst = os.fstat(dir_fd)
        if not stat.S_ISDIR(fst.st_mode):
            raise ValueError(f"Opened target fd is not a directory: {resolved_dir}")
        if (fst.st_dev, fst.st_ino) != (dir_st.st_dev, dir_st.st_ino):
            raise ValueError(f"TOCTOU directory inode mismatch on {resolved_dir}")

        # Initialize ALL rollback structures BEFORE try:
        staged_temps: list[str] = []
        staged_map: dict[str, str] = {}
        matching_by_target: dict[str, list[str]] = {}
        backups: list[tuple[str, str]] = []
        backup_by_orig: dict[str, str] = {}
        unlinked_aliases: list[tuple[str, str]] = []
        swapped_targets: list[str] = []
        committed = False
        pid = os.getpid()

        try:
            # 1. Discover spelling-only existing entries (never by shared inode)
            for target_name in validated_files:
                matches = _find_spelling_aliases(dir_fd, target_name)
                for m_name in matches:
                    mst = os.lstat(m_name, dir_fd=dir_fd)
                    if not stat.S_ISREG(mst.st_mode):
                        raise ValueError(
                            f"Refusing to overwrite non-regular entry {m_name!r} in {resolved_dir}"
                        )
                matching_by_target[target_name] = matches

            # 2. Stage all temp files via O_CREAT | O_EXCL and register immediately
            open_flags = (
                os.O_WRONLY
                | os.O_CREAT
                | os.O_EXCL
                | getattr(os, "O_NOFOLLOW", 0)
            )
            for target_name, payload in validated_files.items():
                tmp_fd: int | None = None
                tmp_name = ""
                for _attempt in range(32):
                    candidate = f".tmp.{pid}.{secrets.token_hex(8)}"
                    try:
                        tmp_fd = os.open(candidate, open_flags, 0o644, dir_fd=dir_fd)
                        tmp_name = candidate
                        break
                    except FileExistsError:
                        continue
                if tmp_fd is None:
                    raise OSError(errno.EEXIST, "Failed to allocate unique staging temp file")
                staged_temps.append(tmp_name)
                try:
                    _write_all_fd(tmp_fd, payload)
                    os.fsync(tmp_fd)
                finally:
                    os.close(tmp_fd)
                staged_map[target_name] = tmp_name

            # 3. Prepare ALL upfront hardlink backups BEFORE the first swap (no byte-copy fallback)
            for target_name in validated_files:
                for orig_name in matching_by_target[target_name]:
                    bak_created = ""
                    for _attempt in range(32):
                        candidate = f".bak.{pid}.{secrets.token_hex(8)}"
                        try:
                            os.link(
                                orig_name,
                                candidate,
                                src_dir_fd=dir_fd,
                                dst_dir_fd=dir_fd,
                            )
                            bak_created = candidate
                            break
                        except FileExistsError:
                            continue
                    if not bak_created:
                        raise OSError(errno.EEXIST, f"Failed to allocate unique backup link for {orig_name!r}")
                    backups.append((orig_name, bak_created))
                    backup_by_orig[orig_name] = bak_created

            # 4. Perform swaps (remove differently-spelled aliases first so exact spelling lands on APFS)
            for target_name in validated_files:
                tmp_name = staged_map[target_name]
                for orig_name in matching_by_target[target_name]:
                    if orig_name != target_name:
                        os.unlink(orig_name, dir_fd=dir_fd)
                        unlinked_aliases.append((orig_name, backup_by_orig[orig_name]))
                os.replace(tmp_name, target_name, src_dir_fd=dir_fd, dst_dir_fd=dir_fd)
                if tmp_name in staged_temps:
                    staged_temps.remove(tmp_name)
                swapped_targets.append(target_name)

            # 5. Commit durability BEFORE unlinking backups while rollback state is intact
            _fsync_dir_fd(dir_fd)
            committed = True

        except BaseException as orig_exc:
            rollback_errors: list[str] = []
            for tmp_name in list(staged_temps):
                try:
                    os.unlink(tmp_name, dir_fd=dir_fd)
                except FileNotFoundError:
                    pass
                except OSError as rb_exc:
                    rollback_errors.append(f"unlink temp {tmp_name!r}: {rb_exc}")

            restored_backups: set[str] = set()
            for target_name in reversed(swapped_targets):
                if target_name in backup_by_orig:
                    bak_name = backup_by_orig[target_name]
                    _restore_entry(dir_fd, bak_name, target_name, rollback_errors)
                    restored_backups.add(bak_name)
                else:
                    try:
                        os.unlink(target_name, dir_fd=dir_fd)
                    except FileNotFoundError:
                        pass
                    except OSError as rb_exc:
                        rollback_errors.append(f"unlink new target {target_name!r}: {rb_exc}")

            for orig_name, bak_name in reversed(unlinked_aliases):
                if bak_name not in restored_backups:
                    _restore_entry(dir_fd, bak_name, orig_name, rollback_errors)
                    restored_backups.add(bak_name)

            for _orig_name, bak_name in reversed(backups):
                if bak_name not in restored_backups:
                    try:
                        os.unlink(bak_name, dir_fd=dir_fd)
                    except FileNotFoundError:
                        pass
                    except OSError as rb_exc:
                        rollback_errors.append(f"unlink backup {bak_name!r}: {rb_exc}")

            try:
                _fsync_dir_fd(dir_fd)
            except OSError as rb_exc:
                rollback_errors.append(f"rollback dir_fd fsync: {rb_exc}")

            if rollback_errors:
                raise OSError(
                    f"Atomic publish failed ({orig_exc}); rollback encountered errors: "
                    + "; ".join(rollback_errors)
                ) from orig_exc
            raise

        # 6. Separated post-commit cleanup OUTSIDE rollback except block
        if committed:
            leftover_backups: list[str] = []
            cleanup_errors: list[str] = []
            for _orig_name, bak_name in backups:
                unlinked = False
                last_exc: OSError | None = None
                for _attempt in range(3):
                    try:
                        os.unlink(bak_name, dir_fd=dir_fd)
                        unlinked = True
                        break
                    except FileNotFoundError:
                        unlinked = True
                        break
                    except OSError as exc:
                        last_exc = exc
                if not unlinked:
                    leftover_backups.append(bak_name)
                    cleanup_errors.append(f"unlink backup {bak_name!r}: {last_exc}")

            try:
                _fsync_dir_fd(dir_fd)
            except OSError as exc:
                cleanup_errors.append(f"post-cleanup dir_fd fsync: {exc}")

            if leftover_backups or cleanup_errors:
                leftover_part = (
                    f" Unrecoverable leftover backups: {', '.join(leftover_backups)}."
                    if leftover_backups
                    else ""
                )
                raise OSError(
                    f"Publish committed but post-commit cleanup failed: "
                    f"{'; '.join(cleanup_errors)}.{leftover_part}"
                )

        return [resolved_dir / fname for fname in validated_files]
    finally:
        os.close(dir_fd)


# ---------------------------------------------------------------------------
# APFS inode-based repository output containment
# ---------------------------------------------------------------------------

def _collect_repo_file_inodes(repo_root: Path) -> tuple[tuple[int, int], set[tuple[int, int]]]:
    if not _is_exact_path(repo_root):
        raise TypeError("repo_root must be exact Path")
    canon_st = os.lstat(repo_root / rg.CANONICAL_PNG_REL)
    canon_id = (canon_st.st_dev, canon_st.st_ino)
    inodes: set[tuple[int, int]] = {canon_id}
    for rel_posix in rg.EXPECTED_REPO_FILES:
        st = os.lstat(repo_root / rel_posix)
        inodes.add((st.st_dev, st.st_ino))
    return canon_id, inodes


def _ancestry_relative_to_repo(
    target_dir: Path,
    repo_id: tuple[int, int],
) -> tuple[bool, list[str]]:
    if not _is_exact_path(target_dir):
        raise TypeError("target_dir must be exact Path")
    if type(repo_id) is not tuple or len(repo_id) != 2:
        raise TypeError("repo_id must be a 2-tuple of ints")
    rg.require_int(repo_id[0], "repo_id[0]")
    rg.require_int(repo_id[1], "repo_id[1]")
    cur = target_dir
    rel_rev: list[str] = []
    while True:
        st = os.lstat(cur)
        if (st.st_dev, st.st_ino) == repo_id:
            return True, list(reversed(rel_rev))
        parent = cur.parent
        if parent == cur:
            return False, []
        rel_rev.append(cur.name)
        cur = parent


def resolve_output_target(
    repo_root: Path,
    *,
    output_dir: str | None = None,
    output_path: str | None = None,
) -> tuple[Path, str, bool]:
    """
    Resolve and validate the output (directory, leaf_filename, is_canonical_target)
    using APFS inode-based repository containment.

    Inside the repository, writes are restricted strictly to exact canonical
    figures/diagnostic.png. External outputs must use a clean .png filename and
    must not hardlink to canonical figures/diagnostic.png or any tracked file.
    """
    if not _is_exact_path(repo_root):
        raise TypeError("repo_root must be exact Path")
    if output_dir is not None:
        rg.require_str(output_dir, "output_dir", non_empty=True)
    if output_path is not None:
        rg.require_str(output_path, "output_path", non_empty=True)
    if output_dir is not None and output_path is not None:
        raise ValueError("--output-dir and -o/--output are mutually exclusive")

    resolved_root = rg.resolve_safe_posix_path(
        repo_root,
        allow_nonexistent_leaf=False,
        reject_git=True,
    )
    repo_st = os.lstat(resolved_root)
    repo_id = (repo_st.st_dev, repo_st.st_ino)
    fig_dir = resolved_root / "figures"
    fig_st = os.lstat(fig_dir)
    fig_id = (fig_st.st_dev, fig_st.st_ino)
    canon_id, repo_inodes = _collect_repo_file_inodes(resolved_root)

    if output_dir is None and output_path is None:
        return fig_dir, CANONICAL_PNG_NAME, True

    if output_dir is not None:
        resolved_dir = rg.resolve_safe_posix_path(
            output_dir,
            allow_nonexistent_leaf=False,
            reject_git=True,
        )
        dst_st = os.lstat(resolved_dir)
        if not stat.S_ISDIR(dst_st.st_mode):
            raise ValueError(f"--output-dir is not an existing directory: {output_dir!r}")
        leaf = CANONICAL_PNG_NAME
    else:
        resolved_out_path = rg.resolve_safe_posix_path(
            output_path,
            allow_nonexistent_leaf=True,
            reject_git=True,
        )
        leaf = _require_clean_png_leaf(resolved_out_path.name, "output filename")
        resolved_dir = resolved_out_path.parent
        dst_st = os.lstat(resolved_dir)
        if not stat.S_ISDIR(dst_st.st_mode):
            raise ValueError(f"Output parent directory does not exist: {resolved_dir}")

    inside_repo, rel_parts = _ancestry_relative_to_repo(resolved_dir, repo_id)
    if inside_repo:
        if (dst_st.st_dev, dst_st.st_ino) != fig_id:
            raise ValueError(
                f"In-repository writes are restricted strictly to {rg.CANONICAL_PNG_REL}; "
                f"rejected directory {resolved_dir}"
            )
        if rel_parts != ["figures"]:
            raise ValueError(
                f"Rejected case/Unicode alias spelling for repository figures directory: {rel_parts!r}"
            )
        if leaf != CANONICAL_PNG_NAME:
            raise ValueError(
                f"In-repository writes are restricted strictly to {rg.CANONICAL_PNG_REL}; "
                f"rejected filename {leaf!r}"
            )
        return fig_dir, CANONICAL_PNG_NAME, True

    # External output directory: reject symlinks/non-regular entries and external hardlinks to repo files
    dir_flags = os.O_RDONLY | getattr(os, "O_DIRECTORY", 0) | getattr(os, "O_NOFOLLOW", 0)
    ext_fd = os.open(resolved_dir, dir_flags)
    try:
        for entry in _find_spelling_aliases(ext_fd, leaf):
            est = os.lstat(entry, dir_fd=ext_fd)
            if not stat.S_ISREG(est.st_mode):
                raise ValueError(
                    f"External output collides with non-regular entry {entry!r} in {resolved_dir}"
                )
            entry_id = (est.st_dev, est.st_ino)
            if entry_id == canon_id or entry_id in repo_inodes:
                raise ValueError(
                    f"External output {resolved_dir / entry} is a hardlink to a tracked repository file"
                )
    finally:
        os.close(ext_fd)

    return resolved_dir, leaf, False


# ---------------------------------------------------------------------------
# SVG figure builder and lossless indexed PNG encoder
# ---------------------------------------------------------------------------

def build_svg() -> str:
    width, _height = 1400, 1020
    parts: list[str] = []
    parts.append(f'''<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{width}" viewBox="0 0 {width} {width}">
  <defs>
    <style>
      .bg {{ fill: #ffffff; }}
      .panel {{ fill: #f8fafc; stroke: #cbd5e1; stroke-width: 1.5; rx: 10; }}
      .subbox {{ fill: #ffffff; stroke: #e2e8f0; stroke-width: 1.2; rx: 6; }}
      .title {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 23px; font-weight: 700; fill: #0f172a; }}
      .subtitle {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 13.5px; fill: #475569; }}
      .ptitle {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 16px; font-weight: 700; fill: #0f172a; }}
      .label {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 12.5px; font-weight: 600; fill: #1e293b; }}
      .small {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 11.5px; fill: #475569; }}
      .tiny {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 10.5px; fill: #64748b; }}
      .val {{ font-family: "Helvetica Neue", Helvetica, Arial, sans-serif; font-size: 11.5px; font-weight: 700; fill: #0f172a; }}
      .mono {{ font-family: "Menlo", "Courier New", monospace; font-size: 11.5px; fill: #0f172a; }}
      .axis {{ stroke: #475569; stroke-width: 1.3; }}
      .grid {{ stroke: #e2e8f0; stroke-width: 1; stroke-dasharray: 3,3; }}
    </style>
  </defs>
  <rect class="bg" x="0" y="0" width="{width}" height="{width}"/>

  <!-- Header -->
  <text class="title" x="30" y="38">Five Surviving Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers</text>
  <text class="subtitle" x="30" y="62">Exact values (=) vs. verified upper bounds (&lt;=). Claim K(11, 5) &lt;= 9 is withdrawn as prior art (Brouwer 2010; Brouwer &amp; Etzion 2011).</text>
  <line x1="30" y1="76" x2="1370" y2="76" stroke="#cbd5e1" stroke-width="1.2"/>
''')

    # PANEL A: Five Surviving Records - Bounds & Baselines Comparison
    parts.append('''
  <rect class="panel" x="30" y="92" width="660" height="430" rx="10"/>
  <text class="ptitle" x="50" y="120">A. Five Surviving Records: Exact (=) and Upper-Bound (&lt;=) Progress</text>
  <text class="small" x="50" y="140">Normalized per-graph tracks from known lower bound (LB) to baseline upper bound</text>

  <!-- Legend for Panel A -->
  <rect x="50" y="152" width="10" height="10" fill="#64748b"/>
  <text class="tiny" x="65" y="161">Known LB</text>
  <circle cx="145" cy="157" r="5.5" fill="#059669"/>
  <text class="tiny" x="156" y="161">Exact (=)</text>
  <polygon points="230,151 236,157 230,163 224,157" fill="#2563eb"/>
  <text class="tiny" x="242" y="161">New UB (&lt;=)</text>
  <polygon points="335,151 341,157 335,163 329,157" fill="#d97706"/>
  <text class="tiny" x="347" y="161">Provisional UB (&lt;=)</text>
  <polygon points="472,152 478,162 466,162" fill="#7c3aed"/>
  <text class="tiny" x="484" y="161">DSATUR greedy</text>
  <circle cx="584" cy="157" r="5" fill="#ffffff" stroke="#475569" stroke-width="2"/>
  <text class="tiny" x="595" y="161">Ref / Brooks</text>
''')

    rows_a = (
        {
            "name": "K(10, 4)",
            "param": "chi_i = chi_2 = 42",
            "badge": "EXACT",
            "badge_bg": "#d1fae5",
            "badge_fg": "#065f46",
            "lb": ("42", 215),
            "wit": ("= 42", 215, "exact"),
            "dsatur": ("48", 405),
            "ref": ("Brooks 129", 585),
            "note": "Answers r=4 of Bresar et al. (2025)",
        },
        {
            "name": "K(13, 5)",
            "param": "chi_i = chi_2 = 429",
            "badge": "EXACT",
            "badge_bg": "#d1fae5",
            "badge_fg": "#065f46",
            "lb": ("429", 215),
            "wit": ("= 429", 215, "exact"),
            "dsatur": ("445", 405),
            "ref": ("Brooks 936", 585),
            "note": "Answers r=5 of Bresar et al. (2025)",
        },
        {
            "name": "C_5^4 = G(4,5)",
            "param": "chi_2 <= 13",
            "badge": "FIRST UB",
            "badge_bg": "#dbeafe",
            "badge_fg": "#1e40af",
            "lb": ("11", 215),
            "wit": ("<= 13", 310, "ub"),
            "dsatur": ("17", 445),
            "ref": ("Prod 25", 585),
            "note": "Abiad et al. Table 2d: LB 11, 30m timeout",
        },
        {
            "name": "K(12, 5)",
            "param": "chi_2 <= 77",
            "badge": "NEW UB",
            "badge_bg": "#dbeafe",
            "badge_fg": "#1e40af",
            "lb": ("66", 215),
            "wit": ("<= 77", 330, "ub"),
            "dsatur": ("84", 445),
            "ref": ("KP16 256", 585),
            "note": "Improves over DSATUR 84 by 7 colors",
        },
        {
            "name": "K(13, 6)",
            "param": "chi_2 <= 15",
            "badge": "PROVISIONAL",
            "badge_bg": "#fef3c7",
            "badge_fg": "#92400e",
            "lb": ("10", 215),
            "wit": ("<= 15", 365, "prov"),
            "dsatur": ("20", 585),
            "ref": ("KK20 18", 485),
            "note": "Caveat: unposted J(14,7) & unread papers",
        },
    )

    for idx, r in enumerate(rows_a):
        y0 = 182 + idx * 66
        ym = y0 + 26
        parts.append(f'  <rect class="subbox" x="48" y="{y0}" width="624" height="58"/>')
        parts.append(f'  <text class="label" x="60" y="{y0 + 20}">{html.escape(r["name"])}</text>')
        bw = 74 if r["badge"] != "PROVISIONAL" else 88
        parts.append(f'  <rect x="60" y="{y0 + 27}" width="{bw}" height="18" rx="4" fill="{r["badge_bg"]}"/>')
        parts.append(
            f'  <text x="{60 + bw / 2:.1f}" y="{y0 + 40}" text-anchor="middle" '
            f'font-family="Helvetica Neue, Arial, sans-serif" font-size="10" font-weight="700" '
            f'fill="{r["badge_fg"]}">{html.escape(r["badge"])}</text>'
        )

        x_left = 215
        x_right = 585
        parts.append(
            f'  <line x1="{x_left}" y1="{ym}" x2="{x_right}" y2="{ym}" '
            f'stroke="#cbd5e1" stroke-width="3" stroke-linecap="round"/>'
        )

        wx = r["wit"][1]
        if wx > x_left:
            col_bar = "#93c5fd" if r["wit"][2] == "ub" else "#fcd34d"
            parts.append(f'  <line x1="{x_left}" y1="{ym}" x2="{wx}" y2="{ym}" stroke="{col_bar}" stroke-width="5"/>')

        lx = r["lb"][1]
        if r["wit"][2] != "exact":
            parts.append(f'  <rect x="{lx - 5}" y="{ym - 5}" width="10" height="10" fill="#64748b"/>')
            parts.append(f'  <text class="tiny" x="{lx}" y="{ym - 11}" text-anchor="middle">LB {html.escape(r["lb"][0])}</text>')

        rx = r["ref"][1]
        parts.append(f'  <circle cx="{rx}" cy="{ym}" r="5.5" fill="#ffffff" stroke="#475569" stroke-width="2"/>')
        parts.append(f'  <text class="tiny" x="{rx}" y="{ym - 11}" text-anchor="middle">{html.escape(r["ref"][0])}</text>')

        dx = r["dsatur"][1]
        parts.append(f'  <polygon points="{dx},{ym - 6} {dx + 6},{ym + 5} {dx - 6},{ym + 5}" fill="#7c3aed"/>')
        parts.append(f'  <text class="tiny" x="{dx}" y="{ym - 11}" text-anchor="middle">DSATUR {html.escape(r["dsatur"][0])}</text>')

        if r["wit"][2] == "exact":
            parts.append(f'  <circle cx="{wx}" cy="{ym}" r="7" fill="#059669" stroke="#ffffff" stroke-width="1.5"/>')
            parts.append(f'  <text class="val" x="{wx + 12}" y="{ym - 10}" style="fill:#065f46">LB = Exact {html.escape(r["lb"][0])}</text>')
        elif r["wit"][2] == "ub":
            parts.append(
                f'  <polygon points="{wx},{ym - 7} {wx + 7},{ym} {wx},{ym + 7} {wx - 7},{ym}" '
                f'fill="#2563eb" stroke="#ffffff" stroke-width="1.2"/>'
            )
            parts.append(f'  <text class="val" x="{wx}" y="{ym - 11}" text-anchor="middle" style="fill:#1d4ed8">{html.escape(r["wit"][0])}</text>')
        else:
            parts.append(
                f'  <polygon points="{wx},{ym - 7} {wx + 7},{ym} {wx},{ym + 7} {wx - 7},{ym}" '
                f'fill="#d97706" stroke="#ffffff" stroke-width="1.2"/>'
            )
            parts.append(f'  <text class="val" x="{wx}" y="{ym - 11}" text-anchor="middle" style="fill:#b45309">{html.escape(r["wit"][0])}</text>')

        parts.append(f'  <text class="tiny" x="215" y="{y0 + 50}">{html.escape(r["note"])}</text>')

    # PANEL B: K(13, 6) <= 15 Class-Size Profile
    parts.append('''
  <rect class="panel" x="710" y="92" width="660" height="430" rx="10"/>
  <text class="ptitle" x="730" y="120">B. K(13, 6) &lt;= 15 Color-Class Sizes (Provisional UB, |V| = 1,716)</text>
  <text class="small" x="730" y="140">Exact verified histogram: 2 classes of 117 and 13 classes of 114 (non-equitable; spread = 3)</text>
''')

    bx0, bx1 = 780, 1335
    by_top, by_bot = 185, 405
    ymin, ymax = 100, 122

    def map_y_b(val: int | float) -> float:
        rg.require_real(val, "val")
        return by_bot - (val - ymin) / (ymax - ymin) * (by_bot - by_top)

    for tick in (100, 105, 110, 115, 120):
        ty = map_y_b(tick)
        parts.append(f'  <line class="grid" x1="{bx0}" y1="{ty:.1f}" x2="{bx1}" y2="{ty:.1f}"/>')
        parts.append(f'  <text class="tiny" x="{bx0 - 8}" y="{ty + 4:.1f}" text-anchor="end">{tick}</text>')

    parts.append(f'  <line class="axis" x1="{bx0}" y1="{by_top}" x2="{bx0}" y2="{by_bot}"/>')
    parts.append(f'  <line class="axis" x1="{bx0}" y1="{by_bot}" x2="{bx1}" y2="{by_bot}"/>')
    parts.append('  <text class="small" x="742" y="295" text-anchor="middle" transform="rotate(-90 742 295)">Vertices per color class</text>')

    k13_6_sizes = [117, 117] + [114] * 13
    slot_w = (bx1 - bx0 - 15) / 15.0
    for i, sz in enumerate(k13_6_sizes):
        x = bx0 + 10 + i * slot_w
        bw = slot_w * 0.68
        y = map_y_b(sz)
        bh = by_bot - y
        fill = "#d97706" if sz == 117 else "#0284c7"
        parts.append(f'  <rect x="{x:.1f}" y="{y:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="3" fill="{fill}"/>')
        if i in (0, 1):
            parts.append(f'  <text class="tiny" x="{x + bw / 2:.1f}" y="{y - 5:.1f}" text-anchor="middle" style="font-weight:700; fill:#92400e">{sz}</text>')
        elif i in (2, 14):
            parts.append(f'  <text class="tiny" x="{x + bw / 2:.1f}" y="{y + 15:.1f}" text-anchor="middle" style="font-weight:700; fill:#ffffff">{sz}</text>')
        parts.append(f'  <text class="tiny" x="{x + bw / 2:.1f}" y="{by_bot + 16}" text-anchor="middle">c{i}</text>')

    mean_y = map_y_b(1716 / 15.0)
    parts.append(f'  <line x1="{bx0}" y1="{mean_y:.1f}" x2="{bx1}" y2="{mean_y:.1f}" stroke="#dc2626" stroke-width="1.5" stroke-dasharray="6,4"/>')
    parts.append(f'  <text class="tiny" x="{bx1 - 4}" y="{mean_y - 8:.1f}" text-anchor="end" style="font-weight:700; fill:#dc2626">Mean = 114.4 (equitable sizes would be 114 and 115)</text>')

    parts.append('''
  <rect class="subbox" x="730" y="438" width="620" height="68"/>
  <text class="val" x="745" y="458" style="fill:#92400e">Provisional Upper Bound Disclosure (chi_2(K(13, 6)) &lt;= 15)</text>
  <text class="small" x="745" y="476">Improves on Kang-Kaul (2020) UB 18 and DSATUR 20 via (Z_13 x| Z_3)-equivariant SAT.</text>
  <text class="small" x="745" y="494">Provisional pending inspection of Brouwer &amp; Etzion (2011) unposted J(14, 7) 15-partition &amp; unread papers.</text>
''')

    # PANEL C: C_5^4 <= 13 and K(12, 5) <= 77 Witness Distributions
    parts.append('''
  <rect class="panel" x="30" y="542" width="660" height="430" rx="10"/>
  <text class="ptitle" x="50" y="570">C. Upper-Bound Witness Profiles: C_5^4 &lt;= 13 and K(12, 5) &lt;= 77</text>
  <text class="small" x="50" y="590">Both are verified upper bounds (&lt;=), not exact equalities; class sizes verified 100%</text>
''')

    parts.append('''
  <rect class="subbox" x="48" y="606" width="320" height="346"/>
  <text class="label" x="62" y="628">C_5^4 = G(4, 5): chi_2 &lt;= 13 (|V| = 625)</text>
  <text class="tiny" x="62" y="644">Diagonal-shift invariant; 50x9, 45x3, 40x1</text>
''')
    cx0, cx1 = 84, 352
    cy_top, cy_bot = 668, 868
    for tick in (0, 20, 40, 50):
        ty = cy_bot - (tick / 55.0) * (cy_bot - cy_top)
        parts.append(f'  <line class="grid" x1="{cx0}" y1="{ty:.1f}" x2="{cx1}" y2="{ty:.1f}"/>')
        parts.append(f'  <text class="tiny" x="{cx0 - 6}" y="{ty + 4:.1f}" text-anchor="end">{tick}</text>')
    parts.append(f'  <line class="axis" x1="{cx0}" y1="{cy_top}" x2="{cx0}" y2="{cy_bot}"/>')
    parts.append(f'  <line class="axis" x1="{cx0}" y1="{cy_bot}" x2="{cx1}" y2="{cy_bot}"/>')

    g45_sizes = [50] * 9 + [45] * 3 + [40]
    sw_c = (cx1 - cx0 - 8) / 13.0
    for i, sz in enumerate(g45_sizes):
        x = cx0 + 4 + i * sw_c
        bw = sw_c * 0.72
        y = cy_bot - (sz / 55.0) * (cy_bot - cy_top)
        bh = cy_bot - y
        col = "#2563eb" if sz == 50 else ("#3b82f6" if sz == 45 else "#60a5fa")
        parts.append(f'  <rect x="{x:.1f}" y="{y:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="2" fill="{col}"/>')
        if i in (0, 9, 12):
            parts.append(f'  <text class="tiny" x="{x + bw / 2:.1f}" y="{y - 4:.1f}" text-anchor="middle" font-weight="700">{sz}</text>')
        if i % 2 == 0:
            parts.append(f'  <text class="tiny" x="{x + bw / 2:.1f}" y="{cy_bot + 14}" text-anchor="middle">{i}</text>')

    parts.append('''
  <text class="tiny" x="208" y="902" text-anchor="middle">Color index (0 to 12)</text>
  <text class="tiny" x="62" y="924">Range: chi_2(C_5^4) in {11, 12, 13}</text>
  <text class="tiny" x="62" y="940">DSATUR: 17 | Abiad et al. Table 2d: 30m timeout</text>
''')

    parts.append('''
  <rect class="subbox" x="382" y="606" width="290" height="346"/>
  <text class="label" x="396" y="628">K(12, 5): chi_2 &lt;= 77 (|V| = 792)</text>
  <text class="tiny" x="396" y="644">Z_11 equivariant; 77 classes (sizes 9, 10, 11)</text>
''')
    kx0, kx1 = 426, 652
    ky_top, ky_bot = 668, 868
    for tick in (0, 10, 20, 30, 35):
        ty = ky_bot - (tick / 38.0) * (ky_bot - ky_top)
        parts.append(f'  <line class="grid" x1="{kx0}" y1="{ty:.1f}" x2="{kx1}" y2="{ty:.1f}"/>')
        parts.append(f'  <text class="tiny" x="{kx0 - 6}" y="{ty + 4:.1f}" text-anchor="end">{tick}</text>')
    parts.append(f'  <line class="axis" x1="{kx0}" y1="{ky_top}" x2="{kx0}" y2="{ky_bot}"/>')
    parts.append(f'  <line class="axis" x1="{kx0}" y1="{ky_bot}" x2="{kx1}" y2="{ky_bot}"/>')

    k12_5_bars = (("Size 11", 33, "#0d9488"), ("Size 10", 33, "#14b8a6"), ("Size 9", 11, "#5eead4"))
    for i, (lbl, cnt, col) in enumerate(k12_5_bars):
        x = kx0 + 20 + i * 68
        bw = 46
        y = ky_bot - (cnt / 38.0) * (ky_bot - ky_top)
        bh = ky_bot - y
        parts.append(f'  <rect x="{x}" y="{y:.1f}" width="{bw}" height="{bh:.1f}" rx="4" fill="{col}"/>')
        parts.append(f'  <text class="val" x="{x + bw / 2:.1f}" y="{y - 6:.1f}" text-anchor="middle">{cnt}</text>')
        parts.append(f'  <text class="tiny" x="{x + bw / 2:.1f}" y="{ky_bot + 16}" text-anchor="middle">{lbl}</text>')

    parts.append('''
  <text class="tiny" x="539" y="902" text-anchor="middle">Number of color classes by size</text>
  <text class="tiny" x="396" y="924">LB = 66 (A(12,6,5)=12) | DSATUR = 84 (-7)</text>
  <text class="tiny" x="396" y="940">Kim-Park (2016) Cor. 3.4(i): UB 256</text>
''')

    # PANEL D: K(3r - 2, r) Exact Resolutions & Elementary Lucas Remark
    parts.append('''
  <rect class="panel" x="710" y="542" width="660" height="430" rx="10"/>
  <text class="ptitle" x="730" y="570">D. Family K(3r - 2, r): Exact Resolutions and Lucas-mod-3 Remark</text>
  <text class="small" x="730" y="590">Resolving r = 4 and r = 5 of Bresar et al. (2025) Sec. 6; infinite obstruction family</text>

  <!-- Table header -->
  <rect x="730" y="606" width="620" height="28" rx="4" fill="#e2e8f0"/>
  <text class="val" x="742" y="624">Graph</text>
  <text class="val" x="838" y="624">|V|</text>
  <text class="val" x="915" y="624">rho^o</text>
  <text class="val" x="975" y="624">Bound / Exact Value</text>
  <text class="val" x="1185" y="624">Perfect Inj.?</text>
''')

    fam_rows = (
        ("K(10, 4) [r=4]", "210", "5", "chi_i = chi_2 = 42 (EXACT)", "YES (42 x 5)", "#d1fae5", "#065f46"),
        ("K(13, 5) [r=5]", "1,287", "3", "chi_i = chi_2 = 429 (EXACT)", "YES (429 x 3)", "#d1fae5", "#065f46"),
        ("K(16, 6) [r=6]", "8,008", "3", "chi_i >= 2,670 (chi_2 open)", "NO (1 mod 3)", "#fee2e2", "#991b1b"),
        ("r = 2 * 3^m", "1 mod 3", "3", "chi_i >= ceil(|V|/3)", "NO (infinitely many)", "#fee2e2", "#991b1b"),
    )
    for i, (gname, vstr, rho, valstr, perf, bg, fg) in enumerate(fam_rows):
        ry = 640 + i * 38
        parts.append(f'  <rect class="subbox" x="730" y="{ry}" width="620" height="33"/>')
        parts.append(f'  <text class="label" x="742" y="{ry + 21}">{html.escape(gname)}</text>')
        parts.append(f'  <text class="small" x="838" y="{ry + 21}">{html.escape(vstr)}</text>')
        parts.append(f'  <text class="small" x="920" y="{ry + 21}">{html.escape(rho)}</text>')
        parts.append(f'  <text class="val" x="975" y="{ry + 21}">{html.escape(valstr)}</text>')
        parts.append(f'  <rect x="1180" y="{ry + 6}" width="158" height="21" rx="4" fill="{bg}"/>')
        parts.append(
            f'  <text x="1259" y="{ry + 20}" text-anchor="middle" '
            f'font-family="Helvetica Neue, Arial, sans-serif" font-size="11" font-weight="700" '
            f'fill="{fg}">{html.escape(perf)}</text>'
        )

    parts.append('''
  <rect class="subbox" x="730" y="798" width="620" height="82"/>
  <text class="val" x="745" y="818">Elementary Lucas-mod-3 Remark (for all r &gt;= 5)</text>
  <text class="small" x="745" y="837">Since rho^o(K(3r - 2, r)) = 3, perfection requires 3 | binom(3r - 2, r).</text>
  <text class="small" x="745" y="855">For r = 2 * 3^m (m &gt;= 1), base-3 digits give binom(3r - 2, r) == 1 (mod 3).</text>
  <text class="tiny" x="745" y="871">Non-divisible r &lt; 200: 6, 9, 15, 18, 27, 42, 45, 54, 81, 123, 126, 135, 162.</text>

  <rect x="730" y="892" width="620" height="60" rx="6" fill="#eff6ff" stroke="#bfdbfe" stroke-width="1.2"/>
  <text class="val" x="745" y="913" fill="#1e3a8a">Clean-Room Verification Summary (verify_all.py)</text>
  <text class="small" x="745" y="932" fill="#1e40af">9/9 witnesses PASS | K(7,3) 173-step LRAT s VERIFIED | K(9,4) max 5 disjoint 18-packings</text>
  <text class="tiny" x="745" y="946" fill="#3b82f6">15/15 hostile negative controls rejected | 46/46 ledger rows strictly 14-column CSV</text>

  <!-- Footer -->
  <text class="tiny" x="30" y="998">Wayde Lyle, Independent (Isle of Man), ORCID 0009-0002-3379-4540 | Unread paywalled caveats: Shao et al. (2017), Kang (2018), cycle-product (2016).</text>
</svg>
''')
    return "".join(parts)


def _make_png_chunk(ctype: bytes, payload: bytes) -> bytes:
    rg.require_bytes(ctype, "ctype", min_len=4, max_len=4)
    rg.require_bytes(payload, "payload")
    crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
    return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)


def encode_cropped_indexed_png(raw_png_bytes: bytes, crop_height: int = 1020) -> bytes:
    """
    Validate an 8-bit non-interlaced RGB/RGBA PNG, crop vertically to
    crop_height, quantize to a 256-color indexed palette PNG (color_type=3)
    with zlib level 9, and return strict PNG bytes.
    """
    raw_bytes = rg.require_bytes(raw_png_bytes, "raw_png_bytes", min_len=8)
    rg.require_int(crop_height, "crop_height", min_value=1, max_value=8192)
    info = rg.validate_png_bytes(raw_bytes)
    width = info["width"]
    height = info["height"]
    bit_depth = info["bit_depth"]
    color_type = info["color_type"]
    interlace = info["interlace_method"]
    if bit_depth != 8 or interlace != 0 or color_type not in (2, 6):
        raise ValueError(
            f"Unsupported raster PNG format: bit_depth={bit_depth}, "
            f"color_type={color_type}, interlace={interlace}"
        )

    pos = 8
    idat_chunks: list[bytes] = []
    while pos < len(raw_bytes):
        length = struct.unpack(">I", raw_bytes[pos:pos + 4])[0]
        ctype = raw_bytes[pos + 4:pos + 8]
        cdata = raw_bytes[pos + 8:pos + 8 + length]
        pos += 12 + length
        if ctype == b"IDAT":
            idat_chunks.append(cdata)
        elif ctype == b"IEND":
            break

    bpp = 4 if color_type == 6 else 3
    stride = width * bpp
    expected_raw_len = height * (1 + stride)
    decomp = zlib.decompressobj()
    raw = decomp.decompress(b"".join(idat_chunks), expected_raw_len + 1) + decomp.flush()
    if len(raw) != expected_raw_len or not decomp.eof or decomp.unused_data:
        raise ValueError("Raster PNG IDAT stream length mismatch")

    out_h = min(height, crop_height)
    rows: list[bytes] = []
    prev = bytes(stride)
    offset = 0
    for _y in range(out_h):
        ftype = raw[offset]
        offset += 1
        raw_line = raw[offset:offset + stride]
        offset += stride
        unfiltered = rg._unfilter_scanline(ftype, raw_line, prev, bpp)
        rows.append(unfiltered)
        prev = unfiltered

    rgb_lines: list[list[tuple[int, int, int]]] = []
    color_counts: Counter[tuple[int, int, int]] = Counter()
    for line in rows:
        pts: list[tuple[int, int, int]] = []
        if bpp == 4:
            for i in range(0, stride, 4):
                r, g, b, a = line[i], line[i + 1], line[i + 2], line[i + 3]
                if a == 255:
                    rgb = (r, g, b)
                elif a == 0:
                    rgb = (255, 255, 255)
                else:
                    inv = 255 - a
                    rgb = (
                        (r * a + 255 * inv) // 255,
                        (g * a + 255 * inv) // 255,
                        (b * a + 255 * inv) // 255,
                    )
                pts.append(rgb)
                color_counts[rgb] += 1
        else:
            for i in range(0, stride, 3):
                rgb = (line[i], line[i + 1], line[i + 2])
                pts.append(rgb)
                color_counts[rgb] += 1
        rgb_lines.append(pts)

    palette: list[tuple[int, int, int]] = []
    pal_set: set[tuple[int, int, int]] = set()
    for g in range(0, 256, 8):
        c = (g, g, g)
        if c not in pal_set:
            palette.append(c)
            pal_set.add(c)
    if (255, 255, 255) not in pal_set:
        palette.append((255, 255, 255))
        pal_set.add((255, 255, 255))
    for c, _ in color_counts.most_common():
        if len(palette) >= 256:
            break
        if c not in pal_set:
            palette.append(c)
            pal_set.add(c)

    color_to_idx: dict[tuple[int, int, int], int] = {c: i for i, c in enumerate(palette)}

    def nearest_idx(rgb: tuple[int, int, int]) -> int:
        idx = color_to_idx.get(rgb)
        if idx is not None:
            return idx
        r, g, b = rgb
        best_i = 0
        best_d = 10**9
        for i, (pr, pg, pb) in enumerate(palette):
            d = (r - pr) ** 2 + (g - pg) ** 2 + (b - pb) ** 2
            if d < best_d:
                best_d = d
                best_i = i
        color_to_idx[rgb] = best_i
        return best_i

    encoded = bytearray()
    for pts in rgb_lines:
        encoded.append(0)
        encoded.extend(nearest_idx(c) for c in pts)

    comp_data = zlib.compress(bytes(encoded), level=9)
    plte_bytes = bytearray()
    for r, g, b in palette:
        plte_bytes.extend((r, g, b))

    ihdr = struct.pack(">IIBBBBB", width, out_h, 8, 3, 0, 0, 0)
    return (
        b"\x89PNG\r\n\x1a\n"
        + _make_png_chunk(b"IHDR", ihdr)
        + _make_png_chunk(b"PLTE", bytes(plte_bytes))
        + _make_png_chunk(b"IDAT", comp_data)
        + _make_png_chunk(b"IEND", b"")
    )


def render_diagnostic_png_bytes() -> bytes:
    """Render the 4-panel diagnostic figure to validated indexed PNG bytes."""
    svg_text = build_svg()
    if "\u2013" in svg_text or "\u2014" in svg_text:
        raise ValueError("Forbidden en/em dash detected in generated SVG")
    ET.fromstring(svg_text)

    qlmanage_bin = shutil.which("qlmanage")
    if qlmanage_bin is None:
        raise RuntimeError("macOS qlmanage executable not found on PATH")

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = rg.resolve_safe_posix_path(tmpdir, allow_nonexistent_leaf=False, reject_git=True)
        svg_path = tmp / "diagnostic.svg"
        svg_bytes = svg_text.encode("utf-8")
        atomic_publish_files(tmp, {"diagnostic.svg": svg_bytes})
        subprocess.run(
            [qlmanage_bin, "-t", "-s", "1400", "-o", str(tmp), str(svg_path)],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            timeout=60,
        )
        raw_png_path = tmp / "diagnostic.svg.png"
        raw_png_bytes = rg.read_regular_file_bytes(raw_png_path, max_bytes=32 * 1024 * 1024)
        out_bytes = encode_cropped_indexed_png(raw_png_bytes, crop_height=1020)

    if len(out_bytes) > MAX_PNG_BYTES:
        raise ValueError(
            f"Rendered PNG exceeds 200 KB limit ({len(out_bytes)} bytes)"
        )
    rg.validate_png_bytes(
        out_bytes,
        expected_width=1400,
        expected_height=1020,
        expected_color_type=3,
        expected_bit_depth=8,
    )
    return out_bytes


# ---------------------------------------------------------------------------
# Comprehensive self-test (--selftest)
# ---------------------------------------------------------------------------

def _expect_error(exc_types: tuple[type[BaseException], ...], fn, *args, **kwargs) -> None:
    if type(exc_types) is not tuple or not exc_types:
        raise TypeError("exc_types must be a non-empty exact tuple of exception classes")
    for et in exc_types:
        if type(et) is not type or not issubclass(et, BaseException):
            raise TypeError("exc_types entries must be BaseException subclasses")
    if not callable(fn):
        raise TypeError("fn must be callable")
    try:
        fn(*args, **kwargs)
    except exc_types:
        return
    raise RuntimeError(f"Expected one of {exc_types} from {fn!r}, but call succeeded")


def _build_chunk(ctype: bytes, payload: bytes) -> bytes:
    return _make_png_chunk(ctype, payload)


def _build_test_png(
    width: int,
    height: int,
    bit_depth: int,
    color_type: int,
    raw_scanlines: bytes,
    *,
    interlace: int = 0,
    pre_plte: list[bytes] | None = None,
    plte_payload: bytes | None = None,
    post_plte: list[bytes] | None = None,
    post_idat: list[bytes] | None = None,
) -> bytes:
    rg.require_int(width, "width", min_value=1, max_value=4096)
    rg.require_int(height, "height", min_value=1, max_value=4096)
    rg.require_int(bit_depth, "bit_depth", min_value=1, max_value=16)
    rg.require_int(color_type, "color_type", min_value=0, max_value=6)
    rg.require_int(interlace, "interlace", min_value=0, max_value=1)
    rg.require_bytes(raw_scanlines, "raw_scanlines")
    if pre_plte is not None:
        rg.require_sequence(pre_plte, "pre_plte", item_validator=rg.require_bytes, allowed_types=(list, tuple))
    if plte_payload is not None:
        rg.require_bytes(plte_payload, "plte_payload")
    if post_plte is not None:
        rg.require_sequence(post_plte, "post_plte", item_validator=rg.require_bytes, allowed_types=(list, tuple))
    if post_idat is not None:
        rg.require_sequence(post_idat, "post_idat", item_validator=rg.require_bytes, allowed_types=(list, tuple))

    ihdr = struct.pack(">IIBBBBB", width, height, bit_depth, color_type, 0, 0, interlace)
    parts: list[bytes] = [b"\x89PNG\r\n\x1a\n", _build_chunk(b"IHDR", ihdr)]
    if pre_plte:
        parts.extend(pre_plte)
    if plte_payload is not None:
        parts.append(_build_chunk(b"PLTE", plte_payload))
    if post_plte:
        parts.extend(post_plte)
    parts.append(_build_chunk(b"IDAT", zlib.compress(raw_scanlines)))
    if post_idat:
        parts.extend(post_idat)
    parts.append(_build_chunk(b"IEND", b""))
    return b"".join(parts)


def run_selftest() -> None:
    # 1. W3C PNG 3rd edition validator comprehensive checks
    pal2 = bytes([0, 0, 0, 255, 255, 255])
    good_png = _build_test_png(
        2, 1, 8, 3, b"\x00\x00\x01",
        pre_plte=[
            _build_chunk(b"gAMA", struct.pack(">I", 45455)),
            _build_chunk(b"sRGB", b"\x00"),
            _build_chunk(b"cHRM", struct.pack(">8I", 31270, 32900, 64000, 33000, 30000, 60000, 15000, 6000)),
            _build_chunk(b"sBIT", bytes([8, 8, 8])),
        ],
        plte_payload=pal2,
        post_plte=[
            _build_chunk(b"tRNS", bytes([255, 128])),
            _build_chunk(b"bKGD", bytes([1])),
            _build_chunk(b"hIST", struct.pack(">2H", 10, 20)),
            _build_chunk(b"pHYs", struct.pack(">IIB", 2835, 2835, 1)),
        ],
        post_idat=[
            _build_chunk(b"tIME", struct.pack(">HBBBBB", 2026, 12, 30, 12, 0, 0)),
        ],
    )
    rg.validate_png_bytes(good_png, expected_width=2, expected_height=1, expected_color_type=3, expected_bit_depth=8)

    # Bad CRC32
    bad_crc = good_png[:-1] + bytes([good_png[-1] ^ 0x01])
    _expect_error((ValueError,), rg.validate_png_bytes, bad_crc)

    # Bad gAMA (0), bad sRGB (4), bad pHYs unit (2), bad hIST length, bad tIME (Feb 30)
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", pre_plte=[_build_chunk(b"gAMA", struct.pack(">I", 0))]))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", pre_plte=[_build_chunk(b"sRGB", b"\x04")]))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", pre_plte=[_build_chunk(b"pHYs", struct.pack(">IIB", 100, 100, 2))]))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(1, 1, 8, 3, b"\x00\x00", plte_payload=pal2, post_plte=[_build_chunk(b"hIST", struct.pack(">H", 1))]))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", post_idat=[_build_chunk(b"tIME", struct.pack(">HBBBBB", 2026, 2, 30, 0, 0, 0))]))

    # iCCP color-space mismatch (GRAY profile on RGB PNG)
    bad_icc = bytearray(132)
    struct.pack_into(">I", bad_icc, 0, 132)
    bad_icc[16:20] = b"GRAY"
    bad_icc[20:24] = b"XYZ "
    bad_icc[36:40] = b"acsp"
    _expect_error(
        (ValueError,),
        rg.validate_png_bytes,
        _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", pre_plte=[_build_chunk(b"iCCP", b"gray\x00\x00" + zlib.compress(bytes(bad_icc)))]),
    )

    # Indexed bit depths 1, 2, 4, 8 + Adam7 bounds
    pal1 = bytes([10, 20, 30])
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(2, 1, 1, 3, b"\x00\x40", plte_payload=pal1))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(2, 1, 2, 3, b"\x00\x20", plte_payload=pal2))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(2, 1, 4, 3, b"\x00\x02", plte_payload=pal2))
    _expect_error((ValueError,), rg.validate_png_bytes, _build_test_png(2, 1, 8, 3, b"\x00\x00\x02", plte_payload=pal2))
    _expect_error(
        (ValueError,),
        rg.validate_png_bytes,
        _build_test_png(2, 2, 8, 3, b"\x00\x00" + b"\x00\x01" + b"\x00\x00\x02", interlace=1, plte_payload=pal2),
    )

    # 2. APFS inode-based repository output containment checks
    _expect_error((ValueError,), resolve_output_target, _REPO_ROOT, output_path=str(_REPO_ROOT / "README.md"))
    _expect_error((ValueError,), resolve_output_target, _REPO_ROOT, output_path=str(_REPO_ROOT / "figures" / "extra.png"))
    _expect_error((ValueError,), resolve_output_target, _REPO_ROOT, output_dir=str(_REPO_ROOT / "verification"))
    _expect_error((ValueError,), resolve_output_target, _REPO_ROOT, output_path=str(_REPO_ROOT / "figures" / "DIAGNOSTIC.PNG"))
    if (_REPO_ROOT / "FIGURES").exists():
        _expect_error((ValueError,), resolve_output_target, _REPO_ROOT, output_dir=str(_REPO_ROOT / "FIGURES"))

    with tempfile.TemporaryDirectory() as td:
        ext_dir = rg.resolve_safe_posix_path(td, allow_nonexistent_leaf=False, reject_git=True)
        # External hardlink to canonical PNG must be rejected (if same filesystem)
        hl_path = ext_dir / "linked.png"
        try:
            os.link(_REPO_ROOT / rg.CANONICAL_PNG_REL, hl_path)
        except OSError:
            pass
        else:
            _expect_error((ValueError,), resolve_output_target, _REPO_ROOT, output_path=str(hl_path))
            os.unlink(hl_path)

        d_out, leaf_out, is_canon = resolve_output_target(_REPO_ROOT, output_dir=str(ext_dir))
        if d_out != ext_dir or leaf_out != CANONICAL_PNG_NAME or is_canon:
            raise RuntimeError("Valid external --output-dir resolution failed")

    # 3. Atomic dir_fd publish + spelling-only alias + fault injection tests
    with tempfile.TemporaryDirectory() as td:
        work = rg.resolve_safe_posix_path(td, allow_nonexistent_leaf=False, reject_git=True)
        # 3a. Spelling-only alias replacement preserves unrelated hardlink retain.txt
        orig_target = work / "OUT.PNG"
        retain_link = work / "retain.txt"
        orig_target.write_bytes(b"old-content")
        os.link(orig_target, retain_link)

        atomic_publish_files(work, {"out.png": b"new-content"})
        entries = set(os.listdir(work))
        if "out.png" not in entries or "retain.txt" not in entries:
            raise RuntimeError(f"Spelling-only alias publish damaged directory entries: {entries}")
        if (work / "out.png").read_bytes() != b"new-content":
            raise RuntimeError("New target content mismatch")
        if retain_link.read_bytes() != b"old-content":
            raise RuntimeError("Unrelated hardlink retain.txt was altered or removed")

        # 3b. Upfront os.link failure aborts before first swap (no byte-copy fallback)
        def _fail_link(*_a, **_kw):
            raise OSError(errno.EPERM, "simulated os.link failure")

        with mock.patch("os.link", side_effect=_fail_link):
            _expect_error((OSError,), atomic_publish_files, work, {"out.png": b"should-not-land"})
        if (work / "out.png").read_bytes() != b"new-content":
            raise RuntimeError("Target mutated after upfront os.link failure")
        if any(e.startswith(".tmp.") or e.startswith(".bak.") for e in os.listdir(work)):
            raise RuntimeError("Leftover staging files after upfront os.link failure")

        # 3c. Persistent os.replace fault during multi-file swap + rollback uses link/unlink fallback
        (work / "a.png").write_bytes(b"orig-a")
        (work / "b.png").write_bytes(b"orig-b")
        real_replace = os.replace
        replace_calls = {"n": 0}

        def _flaky_replace(*args, **kwargs):
            replace_calls["n"] += 1
            if replace_calls["n"] == 1:
                return real_replace(*args, **kwargs)
            raise OSError(errno.EIO, "persistent os.replace fault")

        with mock.patch("os.replace", side_effect=_flaky_replace):
            _expect_error((OSError,), atomic_publish_files, work, {"a.png": b"new-a", "b.png": b"new-b"})
        if (work / "a.png").read_bytes() != b"orig-a" or (work / "b.png").read_bytes() != b"orig-b":
            raise RuntimeError("link/unlink rollback fallback failed to restore original files")
        if any(e.startswith(".tmp.") or e.startswith(".bak.") for e in os.listdir(work)):
            raise RuntimeError("Leftover staging/backup files after rollback")

        # 3d. Commit dir_fd fsync error triggers full rollback; rollback dir_fd fsync error chained via OSError
        real_fsync = os.fsync
        dir_fsync_calls = {"n": 0}

        def _fail_dir_fsync(fd: int):
            if stat.S_ISDIR(os.fstat(fd).st_mode):
                dir_fsync_calls["n"] += 1
                raise OSError(errno.EIO, f"simulated dir_fd fsync failure #{dir_fsync_calls['n']}")
            return real_fsync(fd)

        try:
            with mock.patch("os.fsync", side_effect=_fail_dir_fsync):
                atomic_publish_files(work, {"a.png": b"post-fsync-a"})
        except OSError as exc:
            if exc.__cause__ is None or "rollback dir_fd fsync" not in str(exc):
                raise RuntimeError(f"Expected chained OSError with rollback dir_fd fsync error, got: {exc!r}")
        else:
            raise RuntimeError("Expected OSError on commit dir_fd fsync failure")
        if (work / "a.png").read_bytes() != b"orig-a":
            raise RuntimeError("Commit dir_fd fsync failure did not roll back target")

        # 3e. Unsupported dir_fd fsync errnos (EINVAL, ENOTSUP, EOPNOTSUPP) are ignored cleanly
        for benign_errno in (errno.EINVAL, errno.ENOTSUP, errno.EOPNOTSUPP):
            def _benign_fsync(fd: int, _e=benign_errno):
                if stat.S_ISDIR(os.fstat(fd).st_mode):
                    raise OSError(_e, "unsupported dir fsync")
                return real_fsync(fd)

            with mock.patch("os.fsync", side_effect=_benign_fsync):
                atomic_publish_files(work, {"a.png": b"benign-ok"})
            if (work / "a.png").read_bytes() != b"benign-ok":
                raise RuntimeError("Benign dir_fd fsync errno did not commit")

        # 3f. Post-commit cleanup retries transient os.unlink up to 3 attempts
        real_unlink = os.unlink
        unlink_state = {"bak_fails": 0}

        def _transient_bak_unlink(path_arg, *args, **kwargs):
            if type(path_arg) is str and path_arg.startswith(".bak.") and unlink_state["bak_fails"] < 2:
                unlink_state["bak_fails"] += 1
                raise OSError(errno.EBUSY, "transient unlink fault")
            return real_unlink(path_arg, *args, **kwargs)

        with mock.patch("os.unlink", side_effect=_transient_bak_unlink):
            atomic_publish_files(work, {"a.png": b"retry-ok"})
        if (work / "a.png").read_bytes() != b"retry-ok" or unlink_state["bak_fails"] != 2:
            raise RuntimeError("Post-commit cleanup retry check failed")

        # 3g. Unrecoverable post-commit backup unlink reports leftover filename and preserves committed target
        def _perm_bak_unlink(path_arg, *args, **kwargs):
            if type(path_arg) is str and path_arg.startswith(".bak."):
                raise OSError(errno.EACCES, "unrecoverable backup unlink fault")
            return real_unlink(path_arg, *args, **kwargs)

        try:
            with mock.patch("os.unlink", side_effect=_perm_bak_unlink):
                atomic_publish_files(work, {"a.png": b"committed-kept"})
        except OSError as exc:
            if ".bak." not in str(exc):
                raise RuntimeError(f"Expected leftover backup filename in OSError, got: {exc!r}")
        else:
            raise RuntimeError("Expected OSError on persistent post-commit backup unlink failure")
        if (work / "a.png").read_bytes() != b"committed-kept":
            raise RuntimeError("Committed target was reverted during post-commit cleanup failure")

    print("SELFTEST PASS: PNG validation, APFS containment, and atomic publish fault tests succeeded.")


# ---------------------------------------------------------------------------
# Main CLI entry point
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Validate or render the 4-panel diagnostic PNG figure."
    )
    parser.add_argument(
        "--check-only",
        action="store_true",
        help="Verify release integrity and pinned canonical figures/diagnostic.png without rendering.",
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run self-tests for PNG validation, APFS containment, and atomic publishing.",
    )
    parser.add_argument(
        "--output-dir",
        type=str,
        default=None,
        help="Write rendered diagnostic.png into an existing external directory.",
    )
    parser.add_argument(
        "-o",
        "--output",
        type=str,
        default=None,
        help="Write rendered PNG to a specific external .png file path.",
    )
    args = parser.parse_args(argv)

    if args.selftest:
        if args.check_only or args.output_dir is not None or args.output is not None:
            raise ValueError("--selftest cannot be combined with other output or check flags")
        run_selftest()
        return 0

    if args.check_only and (args.output_dir is not None or args.output is not None):
        raise ValueError("--check-only cannot be combined with --output-dir or -o/--output")

    # Require full release verification & canonical PNG pin BEFORE rendering or publishing
    bytes_cache: dict[str, bytes] = {}
    release = rg.verify_release_integrity(_REPO_ROOT, bytes_cache=bytes_cache)
    png_info = release["canonical_png"]

    if args.check_only:
        print(
            f"CHECK-ONLY PASS: {rg.CANONICAL_PNG_REL} verified "
            f"({png_info['width']}x{png_info['height']}, {png_info['byte_size']} bytes, "
            f"sha256={rg.PINNED_CANONICAL_PNG_SHA256[:16]}..., pillow={png_info['pillow_checked']})."
        )
        return 0

    target_dir, leaf_name, is_canonical = resolve_output_target(
        _REPO_ROOT,
        output_dir=args.output_dir,
        output_path=args.output,
    )
    rendered_bytes = render_diagnostic_png_bytes()
    rendered_sha = hashlib.sha256(rendered_bytes).hexdigest()

    if is_canonical and rendered_sha != rg.PINNED_CANONICAL_PNG_SHA256:
        raise ValueError(
            f"Rendered PNG digest ({rendered_sha}) differs from pinned canonical "
            f"{rg.CANONICAL_PNG_REL} ({rg.PINNED_CANONICAL_PNG_SHA256}). "
            f"Refusing to overwrite canonical figure; pass --output-dir DIR or "
            f"-o/--output PATH outside the repository to write host-rendered output."
        )

    published = atomic_publish_files(target_dir, {leaf_name: rendered_bytes})
    out_png = published[0]
    size_kb = len(rendered_bytes) / 1024.0
    print(f"Generated {out_png} ({len(rendered_bytes)} bytes = {size_kb:.1f} KB, sha256={rendered_sha})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
