#!/usr/bin/env python3
"""
Pure-stdlib runtime guards, non-blocking regular-file I/O, strict parsers,
W3C PNG 3rd edition validator, and release integrity verification for
kneser-injective-2distance-records (v1.0.1).
"""

import sys

sys.dont_write_bytecode = True

import calendar
import errno
import hashlib
import io
import json
import math
import os
from pathlib import Path, PosixPath
import re
import stat
import struct
import unicodedata
import zlib


# ---------------------------------------------------------------------------
# Release constants and pinned SHA-256 digests of immutable release inputs
# ---------------------------------------------------------------------------

RELEASE_VERSION = "v1.0.1"
EXPECTED_ORCID = "0009-0002-3379-4540"
EXPECTED_CREATOR_NAME = "Lyle, Wayde"
EXPECTED_AFFILIATION = "Independent (Isle of Man)"
CANONICAL_PNG_REL = "figures/diagnostic.png"
PINNED_CANONICAL_PNG_SHA256 = (
    "4962460b8bd79ed35bdfb758b6dd15e0104ef1350b09a38751644426ab875ea7"
)

PINNED_IMMUTABLE_SHA256: dict[str, str] = {
    ".gitignore": (
        "60c9bdd905fcf45ac485c680d32e9773962cf061b6f041dcddd033911558a672"
    ),
    "LICENSE": (
        "87139eeaa93ec7b45b301588027b7eac36bbdf2a43389ce15e93724649624c5b"
    ),
    "README.md": (
        "6b38598f1aa271f46066fb643ed68a0c29a958290a966854ed1bb48b93bab69e"
    ),
    "data/dead_end_ledger.csv": (
        "2f8a3c83c7a3eca9cf9d6c4ff0006dc2349d870d33ee07a90abeb23267d83cb2"
    ),
    "figures/diagnostic.png": PINNED_CANONICAL_PNG_SHA256,
    "paper/MANUSCRIPT.md": (
        "291a3a75a78cdd39a7276df9f583c3228c6fc7b50fa9427fd1e24556df53ff40"
    ),
    "proofs/K7_3_chi_i_K5_unsat.cnf": (
        "49ac99af8ee1d4f062d9d7db979b5a67d081ab31987f64fb58e59f6d0130542e"
    ),
    "proofs/K7_3_chi_i_K5_unsat.lrat": (
        "e16ff244dd21dab81e94d8fd04cf20fca0f6c72fe1935054557901eb8964c4df"
    ),
    "witnesses/baselines/G4_6_chi2_K9_EXACT_BASELINE.wit": (
        "b99d4d61c999e31aad3a7635bc20f8428efbfcab5c4f192c169ed7467ab9f998"
    ),
    "witnesses/baselines/K11_5_chi2_K9_PRIOR_ART_REPRO.wit": (
        "9ed2454d591d70a37287d921ca194001a7e9a9ac4951793896607232cd2329c1"
    ),
    "witnesses/baselines/K9_4_chi2_K11_EXACT_CONTROL.wit": (
        "1879f35b4b1419210d4073978ed7f55252f54617a0719bcf2ffbc233d7c3fea7"
    ),
    "witnesses/baselines/K9_4_chi_i_K8_EXACT_CONTROL.wit": (
        "725498196e46e96b19f41d8091629045667c8491ca12336dd20fa4083f97c13f"
    ),
    "witnesses/records/G4_5_chi2_K13_UB.wit": (
        "8c6b5ad564e2c24aa0361736eaf4610aceb1da13b4bf2f9060ec290c9b76200e"
    ),
    "witnesses/records/K10_4_chi_i_and_chi2_K42_EXACT.wit": (
        "88b78cf3fad442bad6c41c421b65fe42454ca89b184553f33c40ef23cee0d1b0"
    ),
    "witnesses/records/K12_5_chi2_K77_UB.wit": (
        "6d8e3aa47332c3ac68134eb9cd67eaee6f008856bf2d36492d51d61c2159456e"
    ),
    "witnesses/records/K13_5_chi_i_and_chi2_K429_EXACT.wit": (
        "3ee24eb2700abc2e17a64e6e17a7dc7045efe4a7c675be9b2f40b0c6c9f2f235"
    ),
    "witnesses/records/K13_6_chi2_K15_PROVISIONAL_UB.wit": (
        "442c508440cdeae7119a96f95367eca5749467f83fc06e23151c9e15dd41fb35"
    ),
}

EXPECTED_MANIFEST_FILES: frozenset[str] = frozenset(PINNED_IMMUTABLE_SHA256) | frozenset(
    {
        ".zenodo.json",
        "figures/generate_figure.py",
        "verification/release_guard.py",
        "verification/verify_all.py",
    }
)

EXPECTED_REPO_FILES: frozenset[str] = EXPECTED_MANIFEST_FILES | frozenset({"SHA256SUMS"})

EXPECTED_REPO_DIRS: frozenset[str] = frozenset(
    {
        "data",
        "figures",
        "paper",
        "proofs",
        "verification",
        "witnesses",
        "witnesses/baselines",
        "witnesses/records",
    }
)

_MAX_DIGIT_LIMIT = 10000
_SIGNED_INT_RE = re.compile(r"\A(?:0|-?[1-9][0-9]*)\Z")
_UNSIGNED_INT_RE = re.compile(r"\A(?:0|[1-9][0-9]*)\Z")
_SIGNED_DEC_RE = re.compile(r"\A-?(?:0|[1-9][0-9]*)(?:\.[0-9]+)?\Z")
_UNSIGNED_DEC_RE = re.compile(r"\A(?:0|[1-9][0-9]*)(?:\.[0-9]+)?\Z")
_SIGNED_FRAC_RE = re.compile(r"\A(-?(?:0|[1-9][0-9]*))(?:/([1-9][0-9]*))?\Z")
_UNSIGNED_FRAC_RE = re.compile(r"\A((?:0|[1-9][0-9]*))(?:/([1-9][0-9]*))?\Z")
_SHA256SUM_LINE_RE = re.compile(r"\A([0-9a-f]{64})  ([^\x00\r\n]+)\Z")
_GIT_HEAD_REF_RE = re.compile(r"\Aref: refs/[A-Za-z0-9._/-]+\Z")
_GIT_HEAD_SHA_RE = re.compile(r"\A[0-9a-f]{40}(?:[0-9a-f]{24})?\Z")
_PNG_SIG = b"\x89PNG\r\n\x1a\n"
_PNG_CRITICAL_KNOWN = frozenset({b"IHDR", b"PLTE", b"IDAT", b"IEND"})
_PNG_ALLOWED_BIT_DEPTHS: dict[int, tuple[int, ...]] = {
    0: (1, 2, 4, 8, 16),
    2: (8, 16),
    3: (1, 2, 4, 8),
    4: (8, 16),
    6: (8, 16),
}
_PNG_SAMPLES_PER_PIXEL: dict[int, int] = {0: 1, 2: 3, 3: 1, 4: 2, 6: 4}
_PNG_SBIT_LEN: dict[int, int] = {0: 1, 2: 3, 3: 3, 4: 2, 6: 4}
_ADAM7_PASSES: tuple[tuple[int, int, int, int], ...] = (
    (0, 0, 8, 8),
    (4, 0, 8, 8),
    (0, 4, 4, 8),
    (2, 0, 4, 4),
    (0, 2, 2, 4),
    (1, 0, 2, 2),
    (0, 1, 1, 2),
)
_PNG_MAX_UINT31 = 0x7FFFFFFF
_SRGB_GAMA = 45455
_SRGB_CHRM: tuple[int, ...] = (
    31270,
    32900,
    64000,
    33000,
    30000,
    60000,
    15000,
    6000,
)


# ---------------------------------------------------------------------------
# Subprocess flag propagation
# ---------------------------------------------------------------------------

def python_subprocess_flags() -> tuple[str, ...]:
    """Return Python interpreter flags propagating -B, -O/-OO, and -S."""
    flags: list[str] = ["-B"]
    opt = sys.flags.optimize
    if opt >= 2:
        flags.append("-OO")
    elif opt == 1:
        flags.append("-O")
    if sys.flags.no_site:
        flags.append("-S")
    return tuple(flags)


# ---------------------------------------------------------------------------
# Exact-type and numeric validators
# ---------------------------------------------------------------------------

def _require_name(name: str) -> str:
    if type(name) is not str or not name:
        raise TypeError("Validator parameter 'name' must be a non-empty exact str")
    return name


def require_bool(val: object, name: str = "value") -> bool:
    _require_name(name)
    if type(val) is not bool:
        raise TypeError(f"{name} must be exact bool, got {type(val).__name__}")
    return val


def require_int(
    val: object,
    name: str = "value",
    *,
    min_value: int | None = None,
    max_value: int | None = None,
    max_digits: int | None = None,
) -> int:
    _require_name(name)
    if min_value is not None and type(min_value) is not int:
        raise TypeError(f"{name} min_value must be exact int or None")
    if max_value is not None and type(max_value) is not int:
        raise TypeError(f"{name} max_value must be exact int or None")
    if min_value is not None and max_value is not None and min_value > max_value:
        raise ValueError(f"{name} min_value ({min_value}) > max_value ({max_value})")
    if max_digits is not None:
        if type(max_digits) is not int:
            raise TypeError(f"{name} max_digits must be exact int or None")
        if max_digits < 1 or max_digits > _MAX_DIGIT_LIMIT:
            raise ValueError(f"{name} max_digits must be in [1, {_MAX_DIGIT_LIMIT}]")
    if type(val) is not int:
        raise TypeError(f"{name} must be exact int, got {type(val).__name__}")
    if max_digits is not None and abs(val) >= 10**max_digits:
        raise ValueError(f"{name} exceeds max_digits={max_digits}")
    if min_value is not None and val < min_value:
        raise ValueError(f"{name} ({val}) < min_value ({min_value})")
    if max_value is not None and val > max_value:
        raise ValueError(f"{name} ({val}) > max_value ({max_value})")
    return val


def require_real(
    val: object,
    name: str = "value",
    *,
    min_value: int | float | None = None,
    max_value: int | float | None = None,
    max_digits: int | None = None,
) -> int | float:
    _require_name(name)
    if max_digits is not None:
        if type(max_digits) is not int:
            raise TypeError(f"{name} max_digits must be exact int or None")
        if max_digits < 1 or max_digits > _MAX_DIGIT_LIMIT:
            raise ValueError(f"{name} max_digits must be in [1, {_MAX_DIGIT_LIMIT}]")
    if min_value is not None:
        if type(min_value) not in (int, float):
            raise TypeError(f"{name} min_value must be exact int or float")
        if type(min_value) is float and not math.isfinite(min_value):
            raise ValueError(f"{name} min_value must be finite")
    if max_value is not None:
        if type(max_value) not in (int, float):
            raise TypeError(f"{name} max_value must be exact int or float")
        if type(max_value) is float and not math.isfinite(max_value):
            raise ValueError(f"{name} max_value must be finite")
    if min_value is not None and max_value is not None and min_value > max_value:
        raise ValueError(f"{name} min_value > max_value")

    if type(val) is int:
        if max_digits is not None and abs(val) >= 10**max_digits:
            raise ValueError(f"{name} exceeds max_digits={max_digits}")
    elif type(val) is float:
        if not math.isfinite(val):
            raise ValueError(f"{name} must be a finite real float")
        if max_digits is not None and max_digits <= 308:
            if abs(val) >= 10**max_digits:
                raise ValueError(f"{name} exceeds max_digits={max_digits}")
    else:
        raise TypeError(
            f"{name} must be exact int or float, got {type(val).__name__}"
        )

    if min_value is not None and val < min_value:
        raise ValueError(f"{name} ({val}) < min_value ({min_value})")
    if max_value is not None and val > max_value:
        raise ValueError(f"{name} ({val}) > max_value ({max_value})")
    return val


def require_str(
    val: object,
    name: str = "value",
    *,
    min_len: int | None = None,
    max_len: int | None = None,
    non_empty: bool = False,
) -> str:
    _require_name(name)
    require_bool(non_empty, f"{name}.non_empty")
    if min_len is not None:
        require_int(min_len, f"{name}.min_len", min_value=0)
    if max_len is not None:
        require_int(max_len, f"{name}.max_len", min_value=0)
    if min_len is not None and max_len is not None and min_len > max_len:
        raise ValueError(f"{name} min_len > max_len")
    if type(val) is not str:
        raise TypeError(f"{name} must be exact str, got {type(val).__name__}")
    if non_empty and not val:
        raise ValueError(f"{name} must not be empty")
    if min_len is not None and len(val) < min_len:
        raise ValueError(f"{name} length {len(val)} < min_len {min_len}")
    if max_len is not None and len(val) > max_len:
        raise ValueError(f"{name} length {len(val)} > max_len {max_len}")
    return val


def require_bytes(
    val: object,
    name: str = "value",
    *,
    min_len: int | None = None,
    max_len: int | None = None,
) -> bytes:
    _require_name(name)
    if min_len is not None:
        require_int(min_len, f"{name}.min_len", min_value=0)
    if max_len is not None:
        require_int(max_len, f"{name}.max_len", min_value=0)
    if min_len is not None and max_len is not None and min_len > max_len:
        raise ValueError(f"{name} min_len > max_len")
    if type(val) is not bytes:
        raise TypeError(f"{name} must be exact bytes, got {type(val).__name__}")
    if min_len is not None and len(val) < min_len:
        raise ValueError(f"{name} length {len(val)} < min_len {min_len}")
    if max_len is not None and len(val) > max_len:
        raise ValueError(f"{name} length {len(val)} > max_len {max_len}")
    return val


def require_sequence(
    val: object,
    name: str = "value",
    *,
    item_validator=None,
    allowed_types: tuple[type, ...] = (list, tuple),
    min_len: int | None = None,
    max_len: int | None = None,
):
    _require_name(name)
    if type(allowed_types) is not tuple or not allowed_types:
        raise TypeError(f"{name} allowed_types must be a non-empty exact tuple of types")
    for t in allowed_types:
        if type(t) is not type:
            raise TypeError(f"{name} allowed_types entries must be exact types")
    if item_validator is not None and not callable(item_validator):
        raise TypeError(f"{name} item_validator must be callable or None")
    if min_len is not None:
        require_int(min_len, f"{name}.min_len", min_value=0)
    if max_len is not None:
        require_int(max_len, f"{name}.max_len", min_value=0)
    if min_len is not None and max_len is not None and min_len > max_len:
        raise ValueError(f"{name} min_len > max_len")
    if type(val) not in allowed_types:
        raise TypeError(
            f"{name} must have exact type in {allowed_types}, got {type(val).__name__}"
        )
    if min_len is not None and len(val) < min_len:
        raise ValueError(f"{name} length {len(val)} < min_len {min_len}")
    if max_len is not None and len(val) > max_len:
        raise ValueError(f"{name} length {len(val)} > max_len {max_len}")
    if item_validator is not None:
        for idx, item in enumerate(val):
            item_validator(item, f"{name}[{idx}]")
    return val


def require_ndarray(
    arr: object,
    name: str = "array",
    *,
    expected_shape: tuple[int, ...] | None = None,
    expected_ndim: int | None = None,
    allowed_kinds: tuple[str, ...] = ("i", "u", "f"),
    require_finite: bool = True,
):
    _require_name(name)
    require_bool(require_finite, f"{name}.require_finite")
    if type(allowed_kinds) is not tuple or not allowed_kinds:
        raise TypeError(f"{name}.allowed_kinds must be a non-empty exact tuple")
    for k in allowed_kinds:
        if type(k) is not str or k not in ("i", "u", "f"):
            raise ValueError(
                f"{name}.allowed_kinds must contain only 'i', 'u', or 'f'"
            )
    if expected_ndim is not None:
        require_int(expected_ndim, f"{name}.expected_ndim", min_value=0)
    if expected_shape is not None:
        if type(expected_shape) is not tuple:
            raise TypeError(f"{name}.expected_shape must be exact tuple or None")
        for idx, dim in enumerate(expected_shape):
            require_int(dim, f"{name}.expected_shape[{idx}]", min_value=0)
        if expected_ndim is not None and len(expected_shape) != expected_ndim:
            raise ValueError(
                f"{name}.expected_shape length does not match expected_ndim"
            )

    np_mod = sys.modules.get("numpy")
    if np_mod is None:
        try:
            import numpy as np_mod  # type: ignore
        except ImportError as exc:
            raise TypeError(
                f"{name} must be exact numpy.ndarray (numpy not available)"
            ) from exc

    if type(arr) is not np_mod.ndarray:
        raise TypeError(
            f"{name} must be exact numpy.ndarray, got {type(arr).__name__}"
        )
    if arr.dtype.kind not in allowed_kinds:
        raise TypeError(
            f"{name} dtype kind {arr.dtype.kind!r} not in {allowed_kinds}"
        )
    if expected_ndim is not None and arr.ndim != expected_ndim:
        raise ValueError(
            f"{name} ndim {arr.ndim} != expected {expected_ndim}"
        )
    if expected_shape is not None and arr.shape != expected_shape:
        raise ValueError(
            f"{name} shape {arr.shape} != expected {expected_shape}"
        )
    if require_finite and arr.dtype.kind == "f":
        if not bool(np_mod.all(np_mod.isfinite(arr))):
            raise ValueError(f"{name} contains non-finite float values")
    return arr


def parse_strict_int_str(
    raw: object,
    name: str = "int_str",
    *,
    allow_negative: bool = True,
    min_value: int | None = None,
    max_value: int | None = None,
    max_digits: int = 18,
) -> int:
    _require_name(name)
    require_bool(allow_negative, f"{name}.allow_negative")
    require_int(max_digits, f"{name}.max_digits", min_value=1, max_value=_MAX_DIGIT_LIMIT)
    if min_value is not None:
        require_int(min_value, f"{name}.min_value")
    if max_value is not None:
        require_int(max_value, f"{name}.max_value")
    if min_value is not None and max_value is not None and min_value > max_value:
        raise ValueError(f"{name} min_value > max_value")
    text = require_str(raw, name, non_empty=True)
    pattern = _SIGNED_INT_RE if allow_negative else _UNSIGNED_INT_RE
    if pattern.fullmatch(text) is None:
        raise ValueError(f"{name} is not a valid integer literal: {text!r}")
    digits = text[1:] if text.startswith("-") else text
    if len(digits) > max_digits:
        raise ValueError(f"{name} exceeds max_digits={max_digits}")
    val = int(text)
    if min_value is not None and val < min_value:
        raise ValueError(f"{name} ({val}) < min_value ({min_value})")
    if max_value is not None and val > max_value:
        raise ValueError(f"{name} ({val}) > max_value ({max_value})")
    return val


def parse_strict_decimal_str(
    raw: object,
    name: str = "decimal_str",
    *,
    allow_negative: bool = True,
    max_digits: int = 18,
) -> str:
    _require_name(name)
    require_bool(allow_negative, f"{name}.allow_negative")
    require_int(max_digits, f"{name}.max_digits", min_value=1, max_value=_MAX_DIGIT_LIMIT)
    text = require_str(raw, name, non_empty=True)
    pattern = _SIGNED_DEC_RE if allow_negative else _UNSIGNED_DEC_RE
    if pattern.fullmatch(text) is None:
        raise ValueError(f"{name} is not a valid decimal literal: {text!r}")
    stripped = text[1:] if text.startswith("-") else text
    digit_count = len(stripped.replace(".", ""))
    if digit_count > max_digits:
        raise ValueError(f"{name} exceeds max_digits={max_digits}")
    return text


def parse_strict_fraction_str(
    raw: object,
    name: str = "fraction_str",
    *,
    allow_negative: bool = True,
    max_digits: int = 18,
) -> tuple[int, int]:
    _require_name(name)
    require_bool(allow_negative, f"{name}.allow_negative")
    require_int(max_digits, f"{name}.max_digits", min_value=1, max_value=_MAX_DIGIT_LIMIT)
    text = require_str(raw, name, non_empty=True)
    pattern = _SIGNED_FRAC_RE if allow_negative else _UNSIGNED_FRAC_RE
    m = pattern.fullmatch(text)
    if m is None:
        raise ValueError(f"{name} is not a valid fraction literal: {text!r}")
    num_s = m.group(1)
    den_s = m.group(2)
    num_digits = num_s[1:] if num_s.startswith("-") else num_s
    if len(num_digits) > max_digits:
        raise ValueError(f"{name} numerator exceeds max_digits={max_digits}")
    if den_s is not None and len(den_s) > max_digits:
        raise ValueError(f"{name} denominator exceeds max_digits={max_digits}")
    return int(num_s), (1 if den_s is None else int(den_s))


# ---------------------------------------------------------------------------
# Strict UTF-8 text, CSV, and JSON decoders
# ---------------------------------------------------------------------------

def _has_forbidden_line_sep(text: str) -> bool:
    require_str(text, "text")
    for ch in ("\x00", "\u0085", "\u2028", "\u2029"):
        if ch in text:
            return True
    return False


def decode_strict_utf8_lf(
    data: object,
    name: str = "text",
    *,
    allow_empty: bool = True,
    require_trailing_lf: bool = False,
    max_bytes: int = 32 * 1024 * 1024,
) -> str:
    _require_name(name)
    require_bool(allow_empty, f"{name}.allow_empty")
    require_bool(require_trailing_lf, f"{name}.require_trailing_lf")
    require_int(max_bytes, f"{name}.max_bytes", min_value=0)
    raw = require_bytes(data, name, max_len=max_bytes)
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"{name} contains forbidden UTF-8 BOM")
    if b"\x00" in raw:
        raise ValueError(f"{name} contains forbidden NUL byte")
    if b"\r" in raw:
        raise ValueError(f"{name} contains forbidden CR/CRLF byte")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{name} is not valid UTF-8: {exc}") from exc
    if _has_forbidden_line_sep(text) or "\r" in text:
        raise ValueError(f"{name} contains forbidden Unicode line separator or NUL")
    if not allow_empty and text == "":
        raise ValueError(f"{name} must not be empty")
    if require_trailing_lf and text != "" and not text.endswith("\n"):
        raise ValueError(f"{name} must end with LF")
    return text


def split_strict_lf_lines(
    text: object,
    name: str = "text",
    *,
    require_trailing_lf: bool = True,
) -> list[str]:
    _require_name(name)
    require_bool(require_trailing_lf, f"{name}.require_trailing_lf")
    s = require_str(text, name)
    if "\r" in s or _has_forbidden_line_sep(s):
        raise ValueError(f"{name} contains forbidden CR or Unicode line separator")
    if s == "":
        return []
    if s.endswith("\n"):
        return s[:-1].split("\n")
    if require_trailing_lf:
        raise ValueError(f"{name} is missing trailing LF")
    return s.split("\n")


def decode_strict_utf8_crlf_lines(
    data: object,
    name: str = "text",
    *,
    allow_empty: bool = False,
    require_trailing_crlf: bool = True,
    max_bytes: int = 32 * 1024 * 1024,
) -> list[str]:
    _require_name(name)
    require_bool(allow_empty, f"{name}.allow_empty")
    require_bool(require_trailing_crlf, f"{name}.require_trailing_crlf")
    require_int(max_bytes, f"{name}.max_bytes", min_value=0)
    raw = require_bytes(data, name, max_len=max_bytes)
    if raw.startswith(b"\xef\xbb\xbf"):
        raise ValueError(f"{name} contains forbidden UTF-8 BOM")
    if b"\x00" in raw:
        raise ValueError(f"{name} contains forbidden NUL byte")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        raise ValueError(f"{name} is not valid UTF-8: {exc}") from exc
    if _has_forbidden_line_sep(text):
        raise ValueError(f"{name} contains forbidden Unicode line separator")
    if text == "":
        if allow_empty:
            return []
        raise ValueError(f"{name} must not be empty")
    if require_trailing_crlf and not text.endswith("\r\n"):
        raise ValueError(f"{name} must end with CRLF")
    body = text[:-2] if text.endswith("\r\n") else text
    lines = body.split("\r\n")
    for idx, line in enumerate(lines, start=1):
        if "\r" in line or "\n" in line:
            raise ValueError(
                f"{name} line {idx} contains bare CR or LF (mixed line endings)"
            )
    return lines


def _is_forbidden_csv_char(ch: str) -> bool:
    require_str(ch, "ch", min_len=1, max_len=1)
    code = ord(ch)
    if code < 0x20 or code == 0x7F or (0x80 <= code <= 0x9F):
        return True
    if unicodedata.category(ch) in ("Cc", "Zl", "Zp"):
        return True
    return False


def _parse_single_rfc4180_line(line: str, line_no: int, name: str) -> list[str]:
    _require_name(name)
    require_str(line, f"{name}.line")
    require_int(line_no, f"{name}.line_no", min_value=1)
    if line == "":
        raise ValueError(f"{name} line {line_no} is empty")
    for ch in line:
        if _is_forbidden_csv_char(ch):
            raise ValueError(
                f"{name} line {line_no} contains forbidden control character {ch!r}"
            )

    fields: list[str] = []
    n = len(line)
    i = 0
    while True:
        if i == n:
            fields.append("")
            break
        if line[i] == '"':
            i += 1
            buf: list[str] = []
            closed = False
            while i < n:
                ch = line[i]
                if ch == '"':
                    if i + 1 < n and line[i + 1] == '"':
                        buf.append('"')
                        i += 2
                    else:
                        i += 1
                        closed = True
                        break
                else:
                    buf.append(ch)
                    i += 1
            if not closed:
                raise ValueError(
                    f"{name} line {line_no} has unclosed quoted field (multiline cells forbidden)"
                )
            fields.append("".join(buf))
            if i == n:
                break
            if line[i] != ",":
                raise ValueError(
                    f"{name} line {line_no} has unexpected character {line[i]!r} after closing quote"
                )
            i += 1
            if i == n:
                fields.append("")
                break
        else:
            start = i
            while i < n and line[i] != ",":
                if line[i] == '"':
                    raise ValueError(
                        f"{name} line {line_no} contains bare quote inside unquoted field"
                    )
                i += 1
            fields.append(line[start:i])
            if i == n:
                break
            i += 1
            if i == n:
                fields.append("")
                break
    return fields


def parse_strict_csv(
    data: object,
    name: str = "csv",
    *,
    expected_header: tuple[str, ...] | list[str] | None = None,
    reject_duplicate_rows: bool = True,
    line_ending: str = "lf",
    max_bytes: int = 16 * 1024 * 1024,
) -> tuple[list[str], list[list[str]]]:
    _require_name(name)
    require_bool(reject_duplicate_rows, f"{name}.reject_duplicate_rows")
    require_int(max_bytes, f"{name}.max_bytes", min_value=1)
    require_str(line_ending, f"{name}.line_ending")
    if line_ending not in ("lf", "crlf"):
        raise ValueError(f"{name}.line_ending must be 'lf' or 'crlf'")
    exp_hdr_list: list[str] | None = None
    if expected_header is not None:
        require_sequence(
            expected_header,
            f"{name}.expected_header",
            item_validator=require_str,
            allowed_types=(list, tuple),
            min_len=1,
        )
        exp_hdr_list = list(expected_header)

    raw = require_bytes(data, name, max_len=max_bytes)
    if line_ending == "lf":
        text = decode_strict_utf8_lf(
            raw,
            name=name,
            allow_empty=False,
            require_trailing_lf=True,
            max_bytes=max_bytes,
        )
        lines = split_strict_lf_lines(text, name=name, require_trailing_lf=True)
    else:
        lines = decode_strict_utf8_crlf_lines(
            raw,
            name=name,
            allow_empty=False,
            require_trailing_crlf=True,
            max_bytes=max_bytes,
        )

    if not lines:
        raise ValueError(f"{name} has no rows")

    header = _parse_single_rfc4180_line(lines[0], 1, name)
    if exp_hdr_list is not None and header != exp_hdr_list:
        raise ValueError(f"{name} header mismatch: got {header!r}, expected {exp_hdr_list!r}")
    ncols = len(header)

    rows: list[list[str]] = []
    seen_rows: set[tuple[str, ...]] = set()
    for line_no, raw_line in enumerate(lines[1:], start=2):
        row = _parse_single_rfc4180_line(raw_line, line_no, name)
        if len(row) != ncols:
            raise ValueError(
                f"{name} line {line_no} has {len(row)} columns, expected {ncols}"
            )
        row_key = tuple(row)
        if reject_duplicate_rows and row_key in seen_rows:
            raise ValueError(f"{name} line {line_no} is a duplicate row")
        seen_rows.add(row_key)
        rows.append(row)

    return header, rows


def _check_json_depth(obj: object, max_depth: int) -> None:
    require_int(max_depth, "max_depth", min_value=1, max_value=1024)
    stack: list[tuple[object, int]] = [(obj, 1)]
    while stack:
        cur, depth = stack.pop()
        if depth > max_depth:
            raise ValueError(f"JSON nesting depth exceeds max_depth={max_depth}")
        t = type(cur)
        if t is dict:
            for k, v in cur.items():
                if type(k) is not str:
                    raise TypeError(f"JSON object key must be exact str, got {type(k).__name__}")
                stack.append((v, depth + 1))
        elif t is list:
            for item in cur:
                stack.append((item, depth + 1))
        elif t is float:
            if not math.isfinite(cur):
                raise ValueError("JSON contains non-finite float")
        elif t in (str, int, bool, type(None)):
            continue
        else:
            raise TypeError(f"Unsupported JSON value type: {t.__name__}")


def _no_duplicate_object_pairs(pairs: list[tuple[str, object]]) -> dict[str, object]:
    require_sequence(pairs, "pairs", allowed_types=(list, tuple))
    out: dict[str, object] = {}
    for pair in pairs:
        if type(pair) is not tuple or len(pair) != 2:
            raise TypeError("JSON object pair must be a 2-tuple")
        k, v = pair
        require_str(k, "json_key")
        if k in out:
            raise ValueError(f"Duplicate JSON object key: {k!r}")
        out[k] = v
    return out


def _reject_json_constant(token: str) -> object:
    raise ValueError(f"Forbidden JSON constant: {token!r}")


def parse_strict_json(
    data: object,
    name: str = "json",
    *,
    max_bytes: int = 4 * 1024 * 1024,
    max_depth: int = 32,
) -> object:
    _require_name(name)
    require_int(max_bytes, f"{name}.max_bytes", min_value=1)
    require_int(max_depth, f"{name}.max_depth", min_value=1, max_value=1024)
    text = decode_strict_utf8_lf(
        data,
        name=name,
        allow_empty=False,
        require_trailing_lf=False,
        max_bytes=max_bytes,
    )
    trimmed = text.lstrip(" \t\n")
    if not trimmed:
        raise ValueError(f"{name} contains only whitespace")
    decoder = json.JSONDecoder(
        object_pairs_hook=_no_duplicate_object_pairs,
        parse_constant=_reject_json_constant,
    )
    try:
        obj, end_idx = decoder.raw_decode(trimmed)
    except json.JSONDecodeError as exc:
        raise ValueError(f"{name} JSON parse error: {exc}") from exc
    trailing = trimmed[end_idx:]
    if trailing.strip(" \t\n") != "":
        raise ValueError(f"{name} contains trailing garbage after JSON document")
    _check_json_depth(obj, max_depth)
    return obj


def dump_strict_json(
    obj: object,
    *,
    indent: int | None = 2,
    max_depth: int = 32,
) -> str:
    if indent is not None:
        require_int(indent, "indent", min_value=0, max_value=16)
    _check_json_depth(obj, max_depth)
    return json.dumps(obj, indent=indent, allow_nan=False, ensure_ascii=False)


# ---------------------------------------------------------------------------
# Raw-component POSIX path safety and non-blocking regular-file I/O
# ---------------------------------------------------------------------------

_MACOS_LEADING_SYMLINKS: dict[str, str] = {
    "tmp": "private/tmp",
    "var": "private/var",
    "etc": "private/etc",
}


def _is_exact_path(obj: object) -> bool:
    return type(obj) is Path or type(obj) is PosixPath


def _require_path_like_raw(raw_path: object, name: str = "path") -> str:
    _require_name(name)
    if type(raw_path) is str:
        return raw_path
    if _is_exact_path(raw_path):
        return str(raw_path)
    raise TypeError(f"{name} must be exact str or Path, got {type(raw_path).__name__}")


def _validate_raw_posix_text(raw: str, name: str) -> None:
    _require_name(name)
    require_str(raw, name)
    if raw == "":
        raise ValueError(f"{name} must not be empty")
    if "\x00" in raw or "\r" in raw or "\n" in raw:
        raise ValueError(f"{name} contains forbidden control character")
    for ch in raw:
        if _is_forbidden_csv_char(ch):
            raise ValueError(f"{name} contains forbidden control character {ch!r}")
    if "//" in raw:
        raise ValueError(f"{name} contains forbidden '//' separator: {raw!r}")
    if raw != "/" and raw.endswith("/"):
        raise ValueError(f"{name} contains forbidden trailing '/': {raw!r}")
    if raw == "." or raw == "/." or raw.endswith("/."):
        raise ValueError(f"{name} contains forbidden '.' or '/.' component: {raw!r}")


def _walk_components_strict(
    start_parts: list[str],
    rel_parts: list[str],
    *,
    allow_nonexistent_leaf: bool,
    reject_git: bool,
    allow_macos_leading: bool,
) -> Path:
    require_sequence(
        start_parts,
        "start_parts",
        item_validator=lambda item, nm: require_str(item, nm, non_empty=True),
        allowed_types=(list,),
    )
    require_sequence(
        rel_parts,
        "rel_parts",
        item_validator=require_str,
        allowed_types=(list,),
    )
    require_bool(allow_nonexistent_leaf, "allow_nonexistent_leaf")
    require_bool(reject_git, "reject_git")
    require_bool(allow_macos_leading, "allow_macos_leading")
    cur_parts = list(start_parts)
    total = len(rel_parts)

    for idx, seg in enumerate(rel_parts):
        is_last = idx == total - 1
        if seg == "":
            raise ValueError("Path contains empty segment")
        if seg == ".":
            raise ValueError("Path contains forbidden '.' component")
        if reject_git and seg.lower() == ".git":
            raise ValueError(f"Path contains forbidden git component: {seg!r}")

        if seg == "..":
            if not cur_parts:
                raise ValueError("Path attempts '..' above filesystem root")
            cur_path = "/" + "/".join(cur_parts)
            try:
                st = os.lstat(cur_path)
            except OSError as exc:
                raise ValueError(f"Cannot traverse '..' past nonexistent path {cur_path!r}") from exc
            if stat.S_ISLNK(st.st_mode):
                raise ValueError(f"Cannot traverse '..' past symlink {cur_path!r}")
            if not stat.S_ISDIR(st.st_mode):
                raise ValueError(f"Cannot traverse '..' past non-directory {cur_path!r}")
            cur_parts.pop()
            continue

        cur_parts.append(seg)
        cur_path = "/" + "/".join(cur_parts)
        try:
            st = os.lstat(cur_path)
        except FileNotFoundError as exc:
            if is_last and allow_nonexistent_leaf:
                return Path(cur_path)
            raise ValueError(f"Path component does not exist: {cur_path!r}") from exc
        except OSError as exc:
            raise ValueError(f"Cannot stat path component {cur_path!r}: {exc}") from exc

        if stat.S_ISLNK(st.st_mode):
            if (
                allow_macos_leading
                and sys.platform == "darwin"
                and len(cur_parts) == 1
                and seg in _MACOS_LEADING_SYMLINKS
            ):
                link_target = os.readlink(cur_path)
                expected_target = _MACOS_LEADING_SYMLINKS[seg]
                if link_target == expected_target:
                    cur_parts = expected_target.split("/")
                    continue
            raise ValueError(f"Symlink rejected in path: {cur_path!r}")

        if not is_last and not stat.S_ISDIR(st.st_mode):
            raise ValueError(f"Non-directory intermediate path component: {cur_path!r}")

    return Path("/" + "/".join(cur_parts)) if cur_parts else Path("/")


def resolve_safe_posix_path(
    raw_path: object,
    *,
    base_dir: Path | None = None,
    allow_nonexistent_leaf: bool = False,
    reject_git: bool = True,
) -> Path:
    require_bool(allow_nonexistent_leaf, "allow_nonexistent_leaf")
    require_bool(reject_git, "reject_git")
    if base_dir is not None:
        if not _is_exact_path(base_dir):
            raise TypeError(f"base_dir must be exact Path or None, got {type(base_dir).__name__}")
        base_dir_str = str(base_dir)
        _validate_raw_posix_text(base_dir_str, "base_dir")
        if not base_dir_str.startswith("/"):
            raise ValueError(f"base_dir must be absolute, got {base_dir_str!r}")
    raw = _require_path_like_raw(raw_path, "raw_path")
    _validate_raw_posix_text(raw, "raw_path")

    if raw == "/":
        return Path("/")

    if raw.startswith("/"):
        parts = raw[1:].split("/")
        return _walk_components_strict(
            [],
            parts,
            allow_nonexistent_leaf=allow_nonexistent_leaf,
            reject_git=reject_git,
            allow_macos_leading=True,
        )

    if base_dir is None:
        base_raw = os.getcwd()
        _validate_raw_posix_text(base_raw, "base_dir")
        if not base_raw.startswith("/"):
            raise ValueError(f"base_dir must be absolute, got {base_raw!r}")
    else:
        base_raw = str(base_dir)
    resolved_base = _walk_components_strict(
        [],
        base_raw[1:].split("/"),
        allow_nonexistent_leaf=False,
        reject_git=reject_git,
        allow_macos_leading=True,
    )
    base_parts = [p for p in str(resolved_base).split("/") if p]
    rel_parts = raw.split("/")
    return _walk_components_strict(
        base_parts,
        rel_parts,
        allow_nonexistent_leaf=allow_nonexistent_leaf,
        reject_git=reject_git,
        allow_macos_leading=False,
    )


def read_regular_file_bytes(
    path: object,
    *,
    max_bytes: int = 64 * 1024 * 1024,
    bytes_cache: dict[str, bytes] | None = None,
    base_dir: Path | None = None,
) -> bytes:
    require_int(max_bytes, "max_bytes", min_value=0)
    if bytes_cache is not None and type(bytes_cache) is not dict:
        raise TypeError("bytes_cache must be exact dict or None")
    resolved = resolve_safe_posix_path(
        path,
        base_dir=base_dir,
        allow_nonexistent_leaf=False,
        reject_git=True,
    )

    try:
        lst = os.lstat(resolved)
    except OSError as exc:
        raise ValueError(f"Cannot lstat {resolved}: {exc}") from exc
    if not stat.S_ISREG(lst.st_mode):
        raise ValueError(f"Refusing to read non-regular file: {resolved}")
    if lst.st_size > max_bytes:
        raise ValueError(f"File {resolved} size {lst.st_size} exceeds max_bytes={max_bytes}")

    cache_key = f"{resolved}\x00{lst.st_dev}\x00{lst.st_ino}"
    if bytes_cache is not None and cache_key in bytes_cache:
        cached = bytes_cache[cache_key]
        require_bytes(cached, "bytes_cache entry", max_len=max_bytes)
        return cached

    open_flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    try:
        fd = os.open(resolved, open_flags)
    except OSError as exc:
        raise ValueError(f"Failed to open regular file {resolved}: {exc}") from exc

    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            raise ValueError(f"Opened descriptor is not a regular file: {resolved}")
        if (fst.st_dev, fst.st_ino) != (lst.st_dev, lst.st_ino):
            raise ValueError(f"TOCTOU inode mismatch while opening {resolved}")
        if fst.st_size > max_bytes:
            raise ValueError(f"File {resolved} size {fst.st_size} exceeds max_bytes={max_bytes}")

        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 65536)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"File {resolved} grew beyond max_bytes={max_bytes}")
            chunks.append(chunk)
        data = b"".join(chunks)
    finally:
        os.close(fd)

    if bytes_cache is not None:
        bytes_cache[cache_key] = data
    return data


# ---------------------------------------------------------------------------
# Full W3C PNG 3rd edition validator (+ Pillow verify/load with -S fallback)
# ---------------------------------------------------------------------------

def _paeth_predictor(a: int, b: int, c: int) -> int:
    require_int(a, "a", min_value=0, max_value=255)
    require_int(b, "b", min_value=0, max_value=255)
    require_int(c, "c", min_value=0, max_value=255)
    p = a + b - c
    pa = abs(p - a)
    pb = abs(p - b)
    pc = abs(p - c)
    if pa <= pb and pa <= pc:
        return a
    if pb <= pc:
        return b
    return c


def _validate_png_keyword(kw: bytes, label: str) -> None:
    require_str(label, "label", non_empty=True)
    require_bytes(kw, f"{label}.keyword")
    if not (1 <= len(kw) <= 79):
        raise ValueError(f"{label} keyword length must be in 1..79, got {len(kw)}")
    if kw[0] == 0x20 or kw[-1] == 0x20:
        raise ValueError(f"{label} keyword must not have leading or trailing space")
    prev_space = False
    for b in kw:
        if not ((0x20 <= b <= 0x7E) or (0xA1 <= b <= 0xFF)):
            raise ValueError(f"{label} keyword contains invalid Latin-1 byte 0x{b:02x}")
        if b == 0x20:
            if prev_space:
                raise ValueError(f"{label} keyword contains consecutive spaces")
            prev_space = True
        else:
            prev_space = False


def _validate_iccp_payload(cdata: bytes, color_type: int, max_profile_bytes: int = 4 * 1024 * 1024) -> None:
    require_bytes(cdata, "iccp.cdata")
    require_int(color_type, "iccp.color_type", min_value=0, max_value=6)
    require_int(max_profile_bytes, "iccp.max_profile_bytes", min_value=132)
    nul_idx = cdata.find(b"\x00")
    if nul_idx < 1:
        raise ValueError("iCCP chunk missing NUL-separated profile name")
    name_bytes = cdata[:nul_idx]
    _validate_png_keyword(name_bytes, "iCCP")
    if nul_idx + 2 > len(cdata):
        raise ValueError("iCCP chunk truncated before compression method")
    comp_method = cdata[nul_idx + 1]
    if comp_method != 0:
        raise ValueError(f"iCCP compression method must be 0, got {comp_method}")
    comp_profile = cdata[nul_idx + 2:]
    if not comp_profile:
        raise ValueError("iCCP compressed profile payload is empty")

    decomp = zlib.decompressobj()
    try:
        icc = decomp.decompress(comp_profile, max_profile_bytes + 1)
        if len(icc) > max_profile_bytes:
            raise ValueError("iCCP decompressed profile exceeds size bound")
        tail = decomp.flush()
    except zlib.error as exc:
        raise ValueError(f"iCCP zlib decompression failed: {exc}") from exc
    if tail:
        icc = icc + tail
    if len(icc) > max_profile_bytes:
        raise ValueError("iCCP decompressed profile exceeds size bound")
    if not decomp.eof or decomp.unused_data or decomp.unconsumed_tail:
        raise ValueError("iCCP compressed stream is truncated or has trailing bytes")

    if len(icc) < 132:
        raise ValueError(f"ICC profile too short ({len(icc)} < 132 bytes)")
    if (len(icc) % 4) != 0:
        raise ValueError(f"ICC profile length {len(icc)} is not 4-byte aligned")
    profile_size = struct.unpack(">I", icc[0:4])[0]
    if profile_size != len(icc):
        raise ValueError(
            f"ICC header size {profile_size} != actual profile length {len(icc)}"
        )
    if icc[36:40] != b"acsp":
        raise ValueError(f"ICC profile signature mismatch: {icc[36:40]!r}")

    data_cs = icc[16:20]
    if color_type in (0, 4):
        if data_cs != b"GRAY":
            raise ValueError(
                f"Grayscale PNG requires GRAY ICC color space, got {data_cs!r}"
            )
    else:
        if data_cs != b"RGB ":
            raise ValueError(
                f"Color/indexed PNG requires 'RGB ' ICC color space, got {data_cs!r}"
            )

    pcs = icc[20:24]
    if pcs not in (b"XYZ ", b"Lab "):
        raise ValueError(f"ICC PCS must be 'XYZ ' or 'Lab ', got {pcs!r}")

    tag_count = struct.unpack(">I", icc[128:132])[0]
    if tag_count > 4096:
        raise ValueError(f"ICC tag_count {tag_count} exceeds bound 4096")
    table_end = 132 + 12 * tag_count
    if table_end > len(icc):
        raise ValueError("ICC tag table extends past end of profile")

    seen_tag_sigs: set[bytes] = set()
    covered = bytearray(len(icc))
    for t_idx in range(tag_count):
        off = 132 + 12 * t_idx
        tag_sig = icc[off:off + 4]
        tag_offset, tag_size = struct.unpack(">II", icc[off + 4:off + 12])
        if any(b < 0x20 or b > 0x7E for b in tag_sig):
            raise ValueError(f"ICC tag {t_idx} has non-ASCII signature {tag_sig!r}")
        if tag_sig in seen_tag_sigs:
            raise ValueError(f"ICC duplicate tag signature {tag_sig!r}")
        seen_tag_sigs.add(tag_sig)
        if tag_offset < table_end:
            raise ValueError(f"ICC tag {t_idx} offset {tag_offset} overlaps header/table")
        if (tag_offset % 4) != 0:
            raise ValueError(f"ICC tag {t_idx} offset {tag_offset} is not 4-byte aligned")
        if tag_size < 8 or tag_offset + tag_size > len(icc):
            raise ValueError(
                f"ICC tag {t_idx} span ({tag_offset}, {tag_size}) out of bounds ({len(icc)})"
            )
        pad_len = (-tag_size) % 4
        if pad_len:
            pad_slice = icc[tag_offset + tag_size:tag_offset + tag_size + pad_len]
            if any(b != 0 for b in pad_slice):
                raise ValueError(
                    f"ICC tag {t_idx} has non-zero 4-byte alignment padding at offset {tag_offset + tag_size}"
                )
        covered[tag_offset:tag_offset + tag_size] = b"\x01" * tag_size

    for pos_idx in range(table_end, len(icc)):
        if covered[pos_idx] == 0 and icc[pos_idx] != 0:
            raise ValueError(
                f"ICC profile contains non-zero unreferenced padding byte at offset {pos_idx}"
            )


def _unfilter_scanline(
    ftype: int,
    raw_line: bytes,
    prev_line: bytes,
    bpp: int,
) -> bytes:
    require_int(ftype, "ftype", min_value=0, max_value=4)
    require_bytes(raw_line, "raw_line")
    require_bytes(prev_line, "prev_line")
    require_int(bpp, "bpp", min_value=1, max_value=8)
    if len(raw_line) != len(prev_line):
        raise ValueError("Scanline length mismatch with previous scanline")
    if ftype == 0:
        return raw_line
    stride = len(raw_line)
    out = bytearray(raw_line)
    if ftype == 1:
        for i in range(bpp, stride):
            out[i] = (out[i] + out[i - bpp]) & 0xFF
    elif ftype == 2:
        for i in range(stride):
            out[i] = (out[i] + prev_line[i]) & 0xFF
    elif ftype == 3:
        for i in range(stride):
            a = out[i - bpp] if i >= bpp else 0
            out[i] = (out[i] + ((a + prev_line[i]) >> 1)) & 0xFF
    elif ftype == 4:
        for i in range(stride):
            a = out[i - bpp] if i >= bpp else 0
            b = prev_line[i]
            c = prev_line[i - bpp] if i >= bpp else 0
            out[i] = (out[i] + _paeth_predictor(a, b, c)) & 0xFF
    else:
        raise ValueError(f"Invalid PNG scanline filter type: {ftype}")
    return bytes(out)


def _check_indexed_scanline_bounds(
    scanline: bytes,
    pass_width: int,
    bit_depth: int,
    palette_entries: int,
    used_indices: set[int] | None = None,
) -> None:
    require_bytes(scanline, "scanline")
    require_int(pass_width, "pass_width", min_value=1)
    require_int(bit_depth, "bit_depth", min_value=1, max_value=8)
    require_int(palette_entries, "palette_entries", min_value=1, max_value=256)
    if used_indices is not None and type(used_indices) is not set:
        raise TypeError("used_indices must be exact set or None")
    if bit_depth == 8:
        if scanline and max(scanline) >= palette_entries:
            raise ValueError(
                f"Indexed PNG pixel index {max(scanline)} >= palette_entries {palette_entries}"
            )
        if used_indices is not None:
            used_indices.update(scanline[:pass_width])
        return
    if bit_depth == 4:
        px = 0
        for b in scanline:
            hi = (b >> 4) & 0x0F
            if hi >= palette_entries:
                raise ValueError(
                    f"Indexed PNG 4-bit pixel index {hi} >= {palette_entries}"
                )
            if used_indices is not None:
                used_indices.add(hi)
            px += 1
            if px >= pass_width:
                break
            lo = b & 0x0F
            if lo >= palette_entries:
                raise ValueError(
                    f"Indexed PNG 4-bit pixel index {lo} >= {palette_entries}"
                )
            if used_indices is not None:
                used_indices.add(lo)
            px += 1
            if px >= pass_width:
                break
        return
    if bit_depth == 2:
        px = 0
        for b in scanline:
            for shift in (6, 4, 2, 0):
                val = (b >> shift) & 0x03
                if val >= palette_entries:
                    raise ValueError(
                        f"Indexed PNG 2-bit pixel index {val} >= {palette_entries}"
                    )
                if used_indices is not None:
                    used_indices.add(val)
                px += 1
                if px >= pass_width:
                    return
        return
    if bit_depth == 1:
        px = 0
        for b in scanline:
            for shift in (7, 6, 5, 4, 3, 2, 1, 0):
                val = (b >> shift) & 0x01
                if val >= palette_entries:
                    raise ValueError(
                        f"Indexed PNG 1-bit pixel index {val} >= {palette_entries}"
                    )
                if used_indices is not None:
                    used_indices.add(val)
                px += 1
                if px >= pass_width:
                    return
        return
    raise ValueError(f"Unsupported indexed bit depth: {bit_depth}")


def validate_png_bytes(
    data: object,
    *,
    max_bytes: int = 32 * 1024 * 1024,
    max_pixels: int = 16_000_000,
    max_raw_bytes: int = 128 * 1024 * 1024,
    expected_width: int | None = None,
    expected_height: int | None = None,
    expected_color_type: int | None = None,
    expected_bit_depth: int | None = None,
    require_pillow: bool = False,
) -> dict[str, object]:
    require_int(max_bytes, "max_bytes", min_value=8)
    require_int(max_pixels, "max_pixels", min_value=1)
    require_int(max_raw_bytes, "max_raw_bytes", min_value=1)
    require_bool(require_pillow, "require_pillow")
    if expected_width is not None:
        require_int(expected_width, "expected_width", min_value=1, max_value=_PNG_MAX_UINT31)
    if expected_height is not None:
        require_int(expected_height, "expected_height", min_value=1, max_value=_PNG_MAX_UINT31)
    if expected_color_type is not None:
        require_int(expected_color_type, "expected_color_type", min_value=0, max_value=6)
    if expected_bit_depth is not None:
        require_int(expected_bit_depth, "expected_bit_depth", min_value=1, max_value=16)

    raw_png = require_bytes(data, "png_bytes", min_len=8, max_len=max_bytes)
    if raw_png[:8] != _PNG_SIG:
        raise ValueError("Invalid PNG signature")

    pos = 8
    total_len = len(raw_png)
    chunk_count = 0
    width = height = bit_depth = color_type = interlace_method = -1
    palette_entries = 0

    seen_ihdr = False
    seen_plte = False
    seen_idat = False
    idat_finished = False
    seen_iend = False
    seen_trns = False
    seen_gama = False
    seen_srgb = False
    seen_iccp = False
    seen_chrm = False
    seen_cicp = False
    seen_mdcv = False
    seen_clli = False
    seen_sbit = False
    seen_phys = False
    seen_bkgd = False
    seen_hist = False
    seen_time = False

    gama_val: int | None = None
    chrm_vals: tuple[int, ...] | None = None
    hist_counts: tuple[int, ...] | None = None

    idat_chunks: list[bytes] = []
    chunks_seen: list[str] = []

    while pos < total_len:
        if seen_iend:
            raise ValueError("Trailing bytes after PNG IEND chunk")
        if pos + 12 > total_len:
            raise ValueError("Truncated PNG chunk header")
        length = struct.unpack(">I", raw_png[pos:pos + 4])[0]
        if length > _PNG_MAX_UINT31:
            raise ValueError(f"PNG chunk length {length} exceeds 2^31 - 1")
        ctype = raw_png[pos + 4:pos + 8]
        if not all((65 <= b <= 90) or (97 <= b <= 122) for b in ctype):
            raise ValueError(f"Invalid PNG chunk type bytes: {ctype!r}")
        if (ctype[2] & 0x20) != 0:
            raise ValueError(
                f"Invalid PNG chunk type {ctype!r}: reserved bit (byte 2) must be uppercase"
            )
        end_pos = pos + 12 + length
        if end_pos > total_len:
            raise ValueError(f"Truncated PNG chunk {ctype!r}")
        cdata = raw_png[pos + 8:pos + 8 + length]
        crc_stored = struct.unpack(">I", raw_png[pos + 8 + length:end_pos])[0]
        crc_calc = zlib.crc32(ctype + cdata) & 0xFFFFFFFF
        if crc_stored != crc_calc:
            raise ValueError(
                f"CRC32 mismatch on PNG chunk {ctype!r}: stored=0x{crc_stored:08x}, calc=0x{crc_calc:08x}"
            )
        pos = end_pos
        chunk_count += 1
        chunks_seen.append(ctype.decode("ascii"))

        if chunk_count == 1:
            if ctype != b"IHDR":
                raise ValueError(f"First PNG chunk must be IHDR, got {ctype!r}")
        elif ctype == b"IHDR":
            raise ValueError("Duplicate IHDR chunk")

        is_critical = (ctype[0] & 0x20) == 0
        if is_critical and ctype not in _PNG_CRITICAL_KNOWN:
            raise ValueError(f"Unknown critical PNG chunk: {ctype!r}")

        if ctype != b"IDAT" and seen_idat:
            idat_finished = True

        if ctype == b"IHDR":
            if length != 13:
                raise ValueError(f"IHDR length must be 13, got {length}")
            (
                width,
                height,
                bit_depth,
                color_type,
                comp_method,
                filt_method,
                interlace_method,
            ) = struct.unpack(">IIBBBBB", cdata)
            if width < 1 or width > _PNG_MAX_UINT31 or height < 1 or height > _PNG_MAX_UINT31:
                raise ValueError(f"Invalid PNG dimensions: {width}x{height}")
            if width * height > max_pixels:
                raise ValueError(f"PNG pixel count {width * height} exceeds max_pixels={max_pixels}")
            if color_type not in _PNG_ALLOWED_BIT_DEPTHS:
                raise ValueError(f"Invalid PNG color_type: {color_type}")
            if bit_depth not in _PNG_ALLOWED_BIT_DEPTHS[color_type]:
                raise ValueError(
                    f"Invalid bit_depth={bit_depth} for color_type={color_type}"
                )
            if comp_method != 0:
                raise ValueError(f"Invalid PNG compression method: {comp_method}")
            if filt_method != 0:
                raise ValueError(f"Invalid PNG filter method: {filt_method}")
            if interlace_method not in (0, 1):
                raise ValueError(f"Invalid PNG interlace method: {interlace_method}")
            seen_ihdr = True

        elif ctype == b"PLTE":
            if seen_plte:
                raise ValueError("Duplicate PLTE chunk")
            if color_type in (0, 4):
                raise ValueError(f"PLTE chunk forbidden for color_type={color_type}")
            if seen_idat:
                raise ValueError("PLTE chunk must appear before IDAT")
            if seen_trns or seen_bkgd or seen_hist:
                raise ValueError("PLTE chunk must appear before tRNS, bKGD, and hIST")
            if length == 0 or (length % 3) != 0:
                raise ValueError(f"Invalid PLTE length: {length}")
            palette_entries = length // 3
            if palette_entries > 256:
                raise ValueError(f"PLTE has {palette_entries} entries (max 256)")
            if color_type == 3 and palette_entries > (1 << bit_depth):
                raise ValueError(
                    f"PLTE entries ({palette_entries}) exceed 2^bit_depth ({1 << bit_depth})"
                )
            seen_plte = True

        elif ctype == b"IDAT":
            if idat_finished:
                raise ValueError("Non-contiguous IDAT chunk")
            if color_type == 3 and not seen_plte:
                raise ValueError("Indexed PNG missing PLTE before IDAT")
            seen_idat = True
            idat_chunks.append(cdata)

        elif ctype == b"IEND":
            if length != 0:
                raise ValueError(f"IEND length must be 0, got {length}")
            seen_iend = True

        elif ctype == b"tRNS":
            if seen_trns:
                raise ValueError("Duplicate tRNS chunk")
            if seen_idat:
                raise ValueError("tRNS must appear before IDAT")
            if color_type in (4, 6):
                raise ValueError(f"tRNS forbidden for color_type={color_type}")
            if color_type == 0:
                if length != 2:
                    raise ValueError(f"tRNS for color_type=0 must be 2 bytes, got {length}")
                gray_val = struct.unpack(">H", cdata)[0]
                if gray_val >= (1 << bit_depth):
                    raise ValueError("tRNS gray sample exceeds bit_depth range")
            elif color_type == 2:
                if length != 6:
                    raise ValueError(f"tRNS for color_type=2 must be 6 bytes, got {length}")
                r_v, g_v, b_v = struct.unpack(">HHH", cdata)
                limit = 1 << bit_depth
                if r_v >= limit or g_v >= limit or b_v >= limit:
                    raise ValueError("tRNS RGB sample exceeds bit_depth range")
            elif color_type == 3:
                if not seen_plte:
                    raise ValueError("tRNS for color_type=3 must appear after PLTE")
                if length < 1 or length > palette_entries:
                    raise ValueError(
                        f"tRNS length {length} invalid for palette_entries={palette_entries}"
                    )
            seen_trns = True

        elif ctype == b"gAMA":
            if seen_gama:
                raise ValueError("Duplicate gAMA chunk")
            if seen_plte or seen_idat:
                raise ValueError("gAMA must appear before PLTE and IDAT")
            if length != 4:
                raise ValueError(f"gAMA length must be 4, got {length}")
            gamma_val = struct.unpack(">I", cdata)[0]
            if gamma_val < 1 or gamma_val > _PNG_MAX_UINT31:
                raise ValueError(f"gAMA value out of range 1..2^31-1: {gamma_val}")
            gama_val = gamma_val
            seen_gama = True

        elif ctype == b"sRGB":
            if seen_srgb:
                raise ValueError("Duplicate sRGB chunk")
            if seen_iccp:
                raise ValueError("sRGB and iCCP are mutually exclusive")
            if seen_plte or seen_idat:
                raise ValueError("sRGB must appear before PLTE and IDAT")
            if length != 1 or cdata[0] > 3:
                raise ValueError("Invalid sRGB chunk payload")
            seen_srgb = True

        elif ctype == b"cHRM":
            if seen_chrm:
                raise ValueError("Duplicate cHRM chunk")
            if seen_plte or seen_idat:
                raise ValueError("cHRM must appear before PLTE and IDAT")
            if length != 32:
                raise ValueError(f"cHRM length must be 32, got {length}")
            vals = struct.unpack(">8I", cdata)
            if any(v > _PNG_MAX_UINT31 for v in vals):
                raise ValueError("cHRM value exceeds 2^31 - 1")
            chrm_vals = vals
            seen_chrm = True

        elif ctype == b"cICP":
            if seen_cicp:
                raise ValueError("Duplicate cICP chunk")
            if seen_plte or seen_idat:
                raise ValueError("cICP must appear before PLTE and IDAT")
            if length != 4 or cdata[2] != 0 or cdata[3] not in (0, 1):
                raise ValueError("Invalid cICP chunk (matrix must be 0, range 0..1)")
            seen_cicp = True

        elif ctype == b"mDCV":
            if seen_mdcv:
                raise ValueError("Duplicate mDCV chunk")
            if seen_plte or seen_idat:
                raise ValueError("mDCV must appear before PLTE and IDAT")
            if length != 24:
                raise ValueError(f"mDCV length must be 24, got {length}")
            mdcv_vals = struct.unpack(">8HII", cdata)
            if any(c > 50000 for c in mdcv_vals[:8]):
                raise ValueError("mDCV chromaticity coordinate exceeds 50000")
            max_lum, min_lum = mdcv_vals[8], mdcv_vals[9]
            if min_lum > max_lum:
                raise ValueError(f"mDCV min luminance {min_lum} exceeds max luminance {max_lum}")
            seen_mdcv = True

        elif ctype == b"cLLI":
            if seen_clli:
                raise ValueError("Duplicate cLLI chunk")
            if seen_plte or seen_idat:
                raise ValueError("cLLI must appear before PLTE and IDAT")
            if length != 8:
                raise ValueError(f"cLLI length must be 8, got {length}")
            seen_clli = True

        elif ctype == b"iCCP":
            if seen_iccp:
                raise ValueError("Duplicate iCCP chunk")
            if seen_srgb:
                raise ValueError("iCCP and sRGB are mutually exclusive")
            if seen_plte or seen_idat:
                raise ValueError("iCCP must appear before PLTE and IDAT")
            _validate_iccp_payload(cdata, color_type)
            seen_iccp = True

        elif ctype == b"sBIT":
            if seen_sbit:
                raise ValueError("Duplicate sBIT chunk")
            if seen_plte or seen_idat:
                raise ValueError("sBIT must appear before PLTE and IDAT")
            exp_sbit_len = _PNG_SBIT_LEN[color_type]
            if length != exp_sbit_len:
                raise ValueError(
                    f"sBIT length {length} != expected {exp_sbit_len} for color_type={color_type}"
                )
            max_bits = 8 if color_type == 3 else bit_depth
            if any(b < 1 or b > max_bits for b in cdata):
                raise ValueError(f"sBIT sample out of range 1..{max_bits}")
            seen_sbit = True

        elif ctype == b"pHYs":
            if seen_phys:
                raise ValueError("Duplicate pHYs chunk")
            if seen_idat:
                raise ValueError("pHYs must appear before IDAT")
            if length != 9:
                raise ValueError(f"pHYs length must be 9, got {length}")
            ppu_x, ppu_y, unit = struct.unpack(">IIB", cdata)
            if ppu_x > _PNG_MAX_UINT31 or ppu_y > _PNG_MAX_UINT31:
                raise ValueError("pHYs dimension exceeds 2^31 - 1")
            if unit not in (0, 1):
                raise ValueError(f"pHYs unit must be 0 or 1, got {unit}")
            seen_phys = True

        elif ctype == b"bKGD":
            if seen_bkgd:
                raise ValueError("Duplicate bKGD chunk")
            if seen_idat:
                raise ValueError("bKGD must appear before IDAT")
            if color_type == 3:
                if not seen_plte:
                    raise ValueError("bKGD for color_type=3 must appear after PLTE")
                if length != 1 or cdata[0] >= palette_entries:
                    raise ValueError("bKGD palette index out of range")
            elif color_type in (0, 4):
                if length != 2:
                    raise ValueError(f"bKGD for color_type={color_type} must be 2 bytes")
                bg_gray = struct.unpack(">H", cdata)[0]
                if bg_gray >= (1 << bit_depth):
                    raise ValueError("bKGD gray sample exceeds bit_depth range")
            elif color_type in (2, 6):
                if length != 6:
                    raise ValueError(f"bKGD for color_type={color_type} must be 6 bytes")
                r_v, g_v, b_v = struct.unpack(">HHH", cdata)
                limit = 1 << bit_depth
                if r_v >= limit or g_v >= limit or b_v >= limit:
                    raise ValueError("bKGD RGB sample exceeds bit_depth range")
            seen_bkgd = True

        elif ctype == b"hIST":
            if seen_hist:
                raise ValueError("Duplicate hIST chunk")
            if not seen_plte:
                raise ValueError("hIST must appear after PLTE")
            if seen_idat:
                raise ValueError("hIST must appear before IDAT")
            if length != 2 * palette_entries:
                raise ValueError(
                    f"hIST length {length} != 2 * palette_entries ({2 * palette_entries})"
                )
            hist_counts = struct.unpack(f">{palette_entries}H", cdata)
            seen_hist = True

        elif ctype == b"tIME":
            if seen_time:
                raise ValueError("Duplicate tIME chunk")
            if length != 7:
                raise ValueError(f"tIME length must be 7, got {length}")
            yr, mo, dy, hr, mn, sc = struct.unpack(">HBBBBB", cdata)
            if not (1 <= yr <= 9999):
                raise ValueError(f"tIME year out of range: {yr}")
            if not (1 <= mo <= 12):
                raise ValueError(f"tIME month out of range: {mo}")
            max_day = calendar.monthrange(yr, mo)[1]
            if not (1 <= dy <= max_day):
                raise ValueError(f"tIME day out of range: {dy}")
            if not (0 <= hr <= 23 and 0 <= mn <= 59 and 0 <= sc <= 60):
                raise ValueError(f"tIME clock out of range: {hr}:{mn}:{sc}")
            seen_time = True

    if not seen_ihdr:
        raise ValueError("PNG missing IHDR chunk")
    if not seen_idat:
        raise ValueError("PNG missing IDAT chunk")
    if not seen_iend:
        raise ValueError("PNG missing IEND chunk")
    if color_type == 3 and not seen_plte:
        raise ValueError("Indexed PNG missing PLTE chunk")
    if seen_srgb:
        if gama_val is not None and gama_val != _SRGB_GAMA:
            raise ValueError(
                f"sRGB chunk conflicts with gAMA={gama_val} (expected {_SRGB_GAMA})"
            )
        if chrm_vals is not None and chrm_vals != _SRGB_CHRM:
            raise ValueError(
                f"sRGB chunk conflicts with cHRM={chrm_vals} (expected {_SRGB_CHRM})"
            )
    if seen_mdcv and not seen_cicp:
        raise ValueError("mDCV chunk requires cICP chunk to be present")

    if expected_width is not None and width != expected_width:
        raise ValueError(f"PNG width {width} != expected {expected_width}")
    if expected_height is not None and height != expected_height:
        raise ValueError(f"PNG height {height} != expected {expected_height}")
    if expected_color_type is not None and color_type != expected_color_type:
        raise ValueError(f"PNG color_type {color_type} != expected {expected_color_type}")
    if expected_bit_depth is not None and bit_depth != expected_bit_depth:
        raise ValueError(f"PNG bit_depth {bit_depth} != expected {expected_bit_depth}")

    bits_pp = _PNG_SAMPLES_PER_PIXEL[color_type] * bit_depth
    bpp = max(1, (bits_pp + 7) // 8)
    passes: list[tuple[int, int, int]] = []
    expected_raw_len = 0
    if interlace_method == 0:
        row_bytes = (width * bits_pp + 7) // 8
        passes.append((width, height, row_bytes))
        expected_raw_len = height * (1 + row_bytes)
    else:
        for x0, y0, dx, dy in _ADAM7_PASSES:
            pw = (width - x0 + dx - 1) // dx if width > x0 else 0
            ph = (height - y0 + dy - 1) // dy if height > y0 else 0
            if pw > 0 and ph > 0:
                row_bytes = (pw * bits_pp + 7) // 8
                passes.append((pw, ph, row_bytes))
                expected_raw_len += ph * (1 + row_bytes)

    if expected_raw_len > max_raw_bytes:
        raise ValueError(
            f"PNG uncompressed size {expected_raw_len} exceeds max_raw_bytes={max_raw_bytes}"
        )

    # Bounded streaming zlib decompression over all IDAT chunks
    decomp = zlib.decompressobj()
    out_parts: list[bytes] = []
    out_len = 0
    try:
        for chunk in idat_chunks:
            remaining = expected_raw_len - out_len
            piece = decomp.decompress(chunk, remaining + 1)
            out_len += len(piece)
            if out_len > expected_raw_len:
                raise ValueError("PNG IDAT stream decompresses beyond expected scanline bytes")
            if piece:
                out_parts.append(piece)
            if decomp.unconsumed_tail:
                raise ValueError("PNG IDAT stream decompresses beyond expected scanline bytes")
        tail = decomp.flush()
    except zlib.error as exc:
        raise ValueError(f"PNG IDAT zlib decompression error: {exc}") from exc

    if tail:
        out_len += len(tail)
        if out_len > expected_raw_len:
            raise ValueError("PNG IDAT stream decompresses beyond expected scanline bytes")
        out_parts.append(tail)

    if not decomp.eof or decomp.unused_data or decomp.unconsumed_tail:
        raise ValueError("PNG IDAT zlib stream incomplete or has trailing unused data")
    if out_len != expected_raw_len:
        raise ValueError(
            f"PNG IDAT uncompressed length {out_len} != expected {expected_raw_len}"
        )

    raw_scanlines = b"".join(out_parts)
    offset = 0
    used_palette_indices: set[int] = set()
    track_hist = color_type == 3 and hist_counts is not None
    for pw, ph, row_bytes in passes:
        prev_line = bytes(row_bytes)
        for _y in range(ph):
            ftype = raw_scanlines[offset]
            offset += 1
            raw_line = raw_scanlines[offset:offset + row_bytes]
            offset += row_bytes
            unfiltered = _unfilter_scanline(ftype, raw_line, prev_line, bpp)
            if type(unfiltered) is not bytes:
                raise TypeError("Unfiltered scanline must be exact bytes")
            if color_type == 3:
                _check_indexed_scanline_bounds(
                    unfiltered,
                    pw,
                    bit_depth,
                    palette_entries,
                    used_palette_indices if track_hist else None,
                )
            prev_line = unfiltered

    if offset != expected_raw_len:
        raise ValueError("PNG scanline offset mismatch after unfiltering")

    if track_hist and hist_counts is not None:
        for used_idx in sorted(used_palette_indices):
            if hist_counts[used_idx] == 0:
                raise ValueError(
                    f"PNG hIST entry for used palette index {used_idx} must be nonzero"
                )

    pillow_checked = False
    try:
        from PIL import Image  # type: ignore
    except ImportError as exc:
        if require_pillow:
            raise RuntimeError("Pillow is required but unavailable") from exc
    else:
        with Image.open(io.BytesIO(raw_png)) as img_v:
            img_v.verify()
        with Image.open(io.BytesIO(raw_png)) as img_l:
            if img_l.size != (width, height):
                raise ValueError(
                    f"Pillow reported size {img_l.size} != IHDR {(width, height)}"
                )
            img_l.load()
        pillow_checked = True

    return {
        "width": width,
        "height": height,
        "bit_depth": bit_depth,
        "color_type": color_type,
        "interlace_method": interlace_method,
        "palette_entries": palette_entries,
        "byte_size": total_len,
        "chunks": chunks_seen,
        "pillow_checked": pillow_checked,
    }


# ---------------------------------------------------------------------------
# Strict .git validation, zero-exclusion repo inventory, and release checks
# ---------------------------------------------------------------------------

def _validate_git_ref_name(ref_name: str) -> None:
    require_str(ref_name, "ref_name", non_empty=True, max_len=1024)
    if _GIT_HEAD_REF_RE.fullmatch(f"ref: {ref_name}") is None:
        raise ValueError(f"Invalid git ref name: {ref_name!r}")
    if ".." in ref_name or "@{" in ref_name or ref_name.endswith(".") or ref_name.endswith("/"):
        raise ValueError(f"Invalid git ref name syntax: {ref_name!r}")
    parts = ref_name.split("/")
    if len(parts) < 2 or parts[0] != "refs":
        raise ValueError(f"Invalid git ref path: {ref_name!r}")
    for comp in parts:
        if (
            not comp
            or comp == "@"
            or comp.startswith(".")
            or comp.endswith(".")
            or comp.endswith(".lock")
        ):
            raise ValueError(f"Invalid git ref component {comp!r} in {ref_name!r}")


def validate_git_dir(git_dir: Path) -> None:
    if not _is_exact_path(git_dir):
        raise TypeError("git_dir must be exact Path")
    lst = os.lstat(git_dir)
    if not stat.S_ISDIR(lst.st_mode):
        raise ValueError(f".git must be a real directory (not symlink/file): {git_dir}")

    for req_file in ("HEAD", "config"):
        p = git_dir / req_file
        try:
            st = os.lstat(p)
        except OSError as exc:
            raise ValueError(f".git missing required entry {req_file}: {exc}") from exc
        if not stat.S_ISREG(st.st_mode):
            raise ValueError(f".git/{req_file} must be a regular file")

    for req_dir in ("objects", "refs"):
        p = git_dir / req_dir
        try:
            st = os.lstat(p)
        except OSError as exc:
            raise ValueError(f".git missing required directory {req_dir}: {exc}") from exc
        if not stat.S_ISDIR(st.st_mode):
            raise ValueError(f".git/{req_dir} must be a real directory")

    head_path = git_dir / "HEAD"
    head_bytes = _read_regular_fd_direct(head_path, max_bytes=4096)
    head_text = decode_strict_utf8_lf(
        head_bytes,
        name=".git/HEAD",
        allow_empty=False,
        require_trailing_lf=True,
        max_bytes=4096,
    )
    head_line = head_text[:-1]
    if head_line.startswith("ref: "):
        _validate_git_ref_name(head_line[5:])
    elif _GIT_HEAD_SHA_RE.fullmatch(head_line) is None:
        raise ValueError(f"Invalid .git/HEAD content: {head_line!r}")


def _read_regular_fd_direct(path: Path, *, max_bytes: int) -> bytes:
    if not _is_exact_path(path):
        raise TypeError("path must be exact Path")
    require_int(max_bytes, "max_bytes", min_value=0)
    lst = os.lstat(path)
    if not stat.S_ISREG(lst.st_mode):
        raise ValueError(f"Expected regular file: {path}")
    if lst.st_size > max_bytes:
        raise ValueError(f"File exceeds max_bytes={max_bytes}: {path}")
    open_flags = os.O_RDONLY | getattr(os, "O_NOFOLLOW", 0) | getattr(os, "O_NONBLOCK", 0)
    fd = os.open(path, open_flags)
    try:
        fst = os.fstat(fd)
        if not stat.S_ISREG(fst.st_mode):
            raise ValueError(f"Opened fd is not a regular file: {path}")
        if (fst.st_dev, fst.st_ino) != (lst.st_dev, lst.st_ino):
            raise ValueError(f"TOCTOU inode mismatch on {path}")
        chunks: list[bytes] = []
        total = 0
        while True:
            chunk = os.read(fd, 4096)
            if not chunk:
                break
            total += len(chunk)
            if total > max_bytes:
                raise ValueError(f"File grew beyond max_bytes={max_bytes}: {path}")
            chunks.append(chunk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def verify_repo_inventory(repo_root: Path) -> tuple[set[str], set[str]]:
    resolved_root = resolve_safe_posix_path(
        repo_root,
        allow_nonexistent_leaf=False,
        reject_git=True,
    )
    root_st = os.lstat(resolved_root)
    if not stat.S_ISDIR(root_st.st_mode):
        raise ValueError(f"Repository root is not a directory: {resolved_root}")

    found_files: set[str] = set()
    found_dirs: set[str] = set()

    def walk_dir(abs_dir: Path, rel_prefix: str) -> None:
        with os.scandir(abs_dir) as it:
            entries = sorted(it, key=lambda e: e.name)
        for entry in entries:
            name = entry.name
            entry_path = abs_dir / name
            lst = os.lstat(entry_path)
            if rel_prefix == "" and name.lower() == ".git":
                if name != ".git":
                    raise ValueError(f"Unexpected case variant of .git at root: {name!r}")
                validate_git_dir(entry_path)
                continue
            if name.lower() == ".git":
                raise ValueError(f"Forbidden nested git entry: {entry_path}")
            if stat.S_ISLNK(lst.st_mode):
                raise ValueError(f"Forbidden symlink in repository: {entry_path}")
            rel_posix = name if rel_prefix == "" else f"{rel_prefix}/{name}"
            if stat.S_ISDIR(lst.st_mode):
                found_dirs.add(rel_posix)
                walk_dir(entry_path, rel_posix)
            elif stat.S_ISREG(lst.st_mode):
                found_files.add(rel_posix)
            else:
                raise ValueError(f"Forbidden non-regular file in repository: {entry_path}")

    walk_dir(resolved_root, "")

    extra_dirs = sorted(found_dirs - EXPECTED_REPO_DIRS)
    missing_dirs = sorted(EXPECTED_REPO_DIRS - found_dirs)
    if extra_dirs or missing_dirs:
        raise ValueError(
            f"Repository directory inventory mismatch: extra={extra_dirs}, missing={missing_dirs}"
        )

    extra_files = sorted(found_files - EXPECTED_REPO_FILES)
    missing_files = sorted(EXPECTED_REPO_FILES - found_files)
    if extra_files or missing_files:
        raise ValueError(
            f"Repository file inventory mismatch: extra={extra_files}, missing={missing_files}"
        )

    return found_files, found_dirs


def parse_sha256sums(data: bytes) -> dict[str, str]:
    text = decode_strict_utf8_lf(
        data,
        name="SHA256SUMS",
        allow_empty=False,
        require_trailing_lf=True,
        max_bytes=1024 * 1024,
    )
    lines = split_strict_lf_lines(text, name="SHA256SUMS", require_trailing_lf=True)
    if not lines:
        raise ValueError("SHA256SUMS is empty")

    entries: dict[str, str] = {}
    ordered_paths: list[str] = []
    for idx, line in enumerate(lines, start=1):
        m = _SHA256SUM_LINE_RE.fullmatch(line)
        if m is None:
            raise ValueError(f"Malformed SHA256SUMS line {idx}: {line!r}")
        digest, rel_path = m.group(1), m.group(2)
        if rel_path == "SHA256SUMS":
            raise ValueError("SHA256SUMS must not list itself")
        if (
            rel_path.startswith("/")
            or rel_path.endswith("/")
            or "//" in rel_path
            or rel_path.startswith("./")
            or "/./" in rel_path
            or "/../" in rel_path
            or rel_path.startswith("../")
            or rel_path.endswith("/..")
            or rel_path.endswith("/.")
        ):
            raise ValueError(f"Invalid relative path in SHA256SUMS line {idx}: {rel_path!r}")
        if rel_path in entries:
            raise ValueError(f"Duplicate path in SHA256SUMS line {idx}: {rel_path!r}")
        entries[rel_path] = digest
        ordered_paths.append(rel_path)

    if ordered_paths != sorted(ordered_paths):
        raise ValueError("SHA256SUMS entries are not strictly sorted by path")

    return entries


def validate_zenodo_metadata(data: bytes) -> dict[str, object]:
    obj = parse_strict_json(data, name=".zenodo.json", max_bytes=256 * 1024, max_depth=16)
    if type(obj) is not dict:
        raise ValueError(".zenodo.json root must be a JSON object")

    if obj.get("version") != RELEASE_VERSION:
        raise ValueError(
            f".zenodo.json version must be {RELEASE_VERSION!r}, got {obj.get('version')!r}"
        )
    if obj.get("upload_type") != "dataset":
        raise ValueError(f".zenodo.json upload_type mismatch: {obj.get('upload_type')!r}")
    if obj.get("license") != "MIT":
        raise ValueError(f".zenodo.json license mismatch: {obj.get('license')!r}")
    require_str(obj.get("title"), ".zenodo.json.title", non_empty=True)
    require_str(obj.get("description"), ".zenodo.json.description", non_empty=True)

    creators = obj.get("creators")
    require_sequence(creators, ".zenodo.json.creators", allowed_types=(list,), min_len=1)
    matched_creator = False
    for idx, c in enumerate(creators):
        if type(c) is not dict:
            raise ValueError(f".zenodo.json creators[{idx}] must be an object")
        c_name = require_str(c.get("name"), f".zenodo.json.creators[{idx}].name", non_empty=True)
        c_aff = require_str(
            c.get("affiliation"), f".zenodo.json.creators[{idx}].affiliation", non_empty=True
        )
        c_orcid = require_str(c.get("orcid"), f".zenodo.json.creators[{idx}].orcid", non_empty=True)
        if (
            c_name == EXPECTED_CREATOR_NAME
            and c_aff == EXPECTED_AFFILIATION
            and c_orcid == EXPECTED_ORCID
        ):
            matched_creator = True
    if not matched_creator:
        raise ValueError(".zenodo.json missing expected creator and ORCID")

    keywords = obj.get("keywords")
    require_sequence(
        keywords,
        ".zenodo.json.keywords",
        item_validator=lambda item, nm: require_str(item, nm, non_empty=True),
        allowed_types=(list,),
        min_len=1,
    )
    rel_ids = obj.get("related_identifiers")
    require_sequence(rel_ids, ".zenodo.json.related_identifiers", allowed_types=(list,), min_len=1)
    for idx, rid in enumerate(rel_ids):
        if type(rid) is not dict:
            raise ValueError(f".zenodo.json related_identifiers[{idx}] must be an object")
        for key in ("identifier", "relation", "scheme"):
            require_str(
                rid.get(key),
                f".zenodo.json.related_identifiers[{idx}].{key}",
                non_empty=True,
            )

    return obj


def verify_release_integrity(
    repo_root: Path,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> dict[str, object]:
    resolved_root = resolve_safe_posix_path(
        repo_root,
        allow_nonexistent_leaf=False,
        reject_git=True,
    )
    if bytes_cache is None:
        cache: dict[str, bytes] = {}
    else:
        if type(bytes_cache) is not dict:
            raise TypeError("bytes_cache must be exact dict or None")
        cache = bytes_cache

    verify_repo_inventory(resolved_root)

    manifest_raw = read_regular_file_bytes(
        resolved_root / "SHA256SUMS",
        max_bytes=1024 * 1024,
        bytes_cache=cache,
    )
    manifest = parse_sha256sums(manifest_raw)

    if set(manifest.keys()) != EXPECTED_MANIFEST_FILES:
        extra = sorted(set(manifest.keys()) - EXPECTED_MANIFEST_FILES)
        missing = sorted(EXPECTED_MANIFEST_FILES - set(manifest.keys()))
        raise ValueError(
            f"SHA256SUMS file set mismatch: extra={extra}, missing={missing}"
        )

    rel_bytes: dict[str, bytes] = {}
    for rel_posix in sorted(EXPECTED_MANIFEST_FILES):
        file_bytes = read_regular_file_bytes(
            resolved_root / rel_posix,
            bytes_cache=cache,
        )
        actual_sha = hashlib.sha256(file_bytes).hexdigest()
        expected_sha = manifest[rel_posix]
        if actual_sha != expected_sha:
            raise ValueError(
                f"SHA256SUMS mismatch for {rel_posix}: got {actual_sha}, expected {expected_sha}"
            )
        if rel_posix in PINNED_IMMUTABLE_SHA256:
            pinned_sha = PINNED_IMMUTABLE_SHA256[rel_posix]
            if actual_sha != pinned_sha:
                raise ValueError(
                    f"Pinned immutable SHA-256 mismatch for {rel_posix}: "
                    f"got {actual_sha}, expected {pinned_sha}"
                )
        rel_bytes[rel_posix] = file_bytes

    zenodo_meta = validate_zenodo_metadata(rel_bytes[".zenodo.json"])
    png_report = validate_png_bytes(
        rel_bytes[CANONICAL_PNG_REL],
        expected_width=1400,
        expected_height=1020,
        expected_color_type=3,
        expected_bit_depth=8,
    )

    return {
        "repo_root": resolved_root,
        "file_count": len(EXPECTED_MANIFEST_FILES),
        "rel_bytes": rel_bytes,
        "zenodo": zenodo_meta,
        "canonical_png": png_report,
    }


def _check_pinned_digests_valid() -> None:
    for rel_path, digest in PINNED_IMMUTABLE_SHA256.items():
        if re.compile(r"\A[0-9a-f]{64}\Z").fullmatch(digest) is None:
            raise ValueError(f"Invalid pinned digest for {rel_path}: {digest!r}")


_check_pinned_digests_valid()
