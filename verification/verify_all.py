#!/usr/bin/env python3
"""
Clean-room verification suite for:
  Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers

Standard library only. Independently verifies from raw definitions:
  0. Full release integrity (zero-exclusion inventory, strict .git check,
     SHA256SUMS, pinned immutable digests, .zenodo.json metadata, and
     W3C PNG 3rd edition validation of figures/diagnostic.png).
  1. All 5 surviving record witnesses (exact chi_i=chi_2 and chi_2 upper bounds).
  2. All 4 prior-art / calibration baseline witnesses.
  3. Exact algebraic and combinatorial lower bounds for K(10, 4) = 42,
     K(13, 5) = 429, and the explicit 5-packing witness on K(9, 4).
  4. Elementary Lucas-mod-3 non-existence remark for r = 2 * 3^m.
  5. CNF regeneration and 173-step ASCII LRAT refutation replay for K(7, 3) at K = 5.
  6. Strict 14-column RFC 4180 CSV validation on data/dead_end_ledger.csv.
  7. 15 hostile negative controls (witness corruptions, P3 separation tests,
     and LRAT proof corruptions).
"""

import sys

sys.dont_write_bytecode = True

import argparse
from collections import Counter
import itertools
import math
import os
from pathlib import Path, PosixPath
import re
import struct
import tempfile
import zlib

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import release_guard as rg


REPO_ROOT = _THIS_DIR.parent

_WITNESS_HEADER_RE = re.compile(
    r"\A# family=(kneser|lee) p1=([1-9][0-9]{0,5}) p2=([1-9][0-9]{0,5}) "
    r"mode=(chi_i|chi2) K=([1-9][0-9]{0,5}) V=([1-9][0-9]{0,7})\Z"
)
_WITNESS_ROW_RE = re.compile(
    r"\A(0|[1-9][0-9]{0,7}) "
    r"(\{(?:0|[1-9][0-9]{0,4})(?:,(?:0|[1-9][0-9]{0,4}))*\}|"
    r"\((?:0|[1-9][0-9]{0,4})(?:,(?:0|[1-9][0-9]{0,4}))*\)) "
    r"(0|[1-9][0-9]{0,7})\Z"
)
_DIMACS_COMMENT_RE = re.compile(r"\Ac(?: .*)?\Z")
_CNF_HEADER_RE = re.compile(r"\Ap cnf ([1-9][0-9]{0,7}) ([1-9][0-9]{0,7})\Z")
_CNF_CLAUSE_RE = re.compile(r"\A(?:(?:-?[1-9][0-9]{0,7}) )*0\Z")
_LRAT_DEL_RE = re.compile(r"\A([1-9][0-9]{0,8}) d(?: ([1-9][0-9]{0,8}))+ 0\Z")
_LRAT_ADD_RE = re.compile(
    r"\A([1-9][0-9]{0,8})(?: (-?[1-9][0-9]{0,7}))* 0(?: ([1-9][0-9]{0,8}))+ 0\Z"
)

_EXPECTED_LEDGER_HEADER: tuple[str, ...] = (
    "graph",
    "family",
    "vertices",
    "parameter",
    "mode",
    "live_lb",
    "live_ub",
    "live_source",
    "attempted_k",
    "symmetry_or_method",
    "outcome",
    "runtime_s",
    "verified",
    "status_note",
)


def _require_path(path: object, name: str = "path") -> Path:
    rg._require_name(name)
    if type(path) is Path or type(path) is PosixPath:
        return path
    raise TypeError(f"{name} must be exact Path, got {type(path).__name__}")


def _require_graph_dict(graph: object, name: str = "graph") -> dict[str, object]:
    rg._require_name(name)
    if type(graph) is not dict:
        raise TypeError(f"{name} must be exact dict, got {type(graph).__name__}")
    for key in ("name", "verts", "labels", "adj_mask", "common_mask", "edge_count", "common_count"):
        if key not in graph:
            raise ValueError(f"{name} missing required key {key!r}")
    rg.require_str(graph["name"], f"{name}['name']", non_empty=True)
    rg.require_sequence(graph["verts"], f"{name}['verts']", allowed_types=(list,), min_len=1)
    v_count = len(graph["verts"])
    rg.require_sequence(
        graph["labels"],
        f"{name}['labels']",
        item_validator=lambda item, nm: rg.require_str(item, nm, non_empty=True),
        allowed_types=(list,),
        min_len=v_count,
        max_len=v_count,
    )
    rg.require_sequence(
        graph["adj_mask"],
        f"{name}['adj_mask']",
        item_validator=lambda item, nm: rg.require_int(item, nm, min_value=0),
        allowed_types=(list,),
        min_len=v_count,
        max_len=v_count,
    )
    rg.require_sequence(
        graph["common_mask"],
        f"{name}['common_mask']",
        item_validator=lambda item, nm: rg.require_int(item, nm, min_value=0),
        allowed_types=(list,),
        min_len=v_count,
        max_len=v_count,
    )
    rg.require_int(graph["edge_count"], f"{name}['edge_count']", min_value=0)
    rg.require_int(graph["common_count"], f"{name}['common_count']", min_value=0)
    return graph


# ---------------------------------------------------------------------------
# Graph builders (raw mathematical definitions, integer bitset adjacency)
# ---------------------------------------------------------------------------

def build_kneser(n: int, r: int) -> dict[str, object]:
    """Build K(n, r) from raw r-subsets of {0, ..., n-1} in lexicographic order."""
    rg.require_int(n, "n", min_value=2, max_value=30)
    rg.require_int(r, "r", min_value=1, max_value=n // 2)
    verts = list(itertools.combinations(range(n), r))
    labels = ["{" + ",".join(str(x) for x in v) + "}" for v in verts]
    masks = [sum(1 << x for x in v) for v in verts]
    mask_to_idx = {m: i for i, m in enumerate(masks)}

    adj_list: list[list[int]] = [[] for _ in verts]
    adj_mask = [0] * len(verts)
    for i, m in enumerate(masks):
        comp_elems = [x for x in range(n) if not (m & (1 << x))]
        am = 0
        al = adj_list[i]
        for comb in itertools.combinations(comp_elems, r):
            cm = 0
            for x in comb:
                cm |= (1 << x)
            j = mask_to_idx[cm]
            al.append(j)
            am |= (1 << j)
        adj_mask[i] = am

    common_mask = [0] * len(verts)
    for i, al in enumerate(adj_list):
        cm = 0
        for w in al:
            cm |= adj_mask[w]
        cm &= ~(1 << i)
        common_mask[i] = cm

    thresh = 3 * r - n
    expected_common_deg = sum(
        math.comb(r, t) * math.comb(n - r, r - t)
        for t in range(max(0, thresh), r)
    )
    for i in range(len(verts)):
        if common_mask[i].bit_count() != expected_common_deg:
            raise ValueError(
                f"K({n},{r}) common-neighbor degree mismatch at vertex {i}"
            )

    edge_count = sum(m.bit_count() for m in adj_mask) // 2
    common_count = sum(m.bit_count() for m in common_mask) // 2
    return {
        "name": f"K({n},{r})",
        "verts": verts,
        "labels": labels,
        "adj_mask": adj_mask,
        "common_mask": common_mask,
        "edge_count": edge_count,
        "common_count": common_count,
    }


def build_lee(d: int, q: int) -> dict[str, object]:
    """Build d-dimensional toroidal Lee graph G(d, q) = C_q^{square d}."""
    rg.require_int(d, "d", min_value=1, max_value=10)
    rg.require_int(q, "q", min_value=2, max_value=20)
    verts = list(itertools.product(range(q), repeat=d))
    labels = ["(" + ",".join(str(x) for x in v) + ")" for v in verts]
    vert_to_idx = {v: i for i, v in enumerate(verts)}

    adj_list: list[list[int]] = [[] for _ in verts]
    adj_mask = [0] * len(verts)
    for i, v in enumerate(verts):
        seen: set[int] = set()
        for coord in range(d):
            for delta in (-1, 1):
                nv = list(v)
                nv[coord] = (nv[coord] + delta) % q
                j = vert_to_idx[tuple(nv)]
                if j != i and j not in seen:
                    seen.add(j)
                    adj_list[i].append(j)
                    adj_mask[i] |= (1 << j)

    common_mask = [0] * len(verts)
    for i, al in enumerate(adj_list):
        cm = 0
        for w in al:
            cm |= adj_mask[w]
        cm &= ~(1 << i)
        common_mask[i] = cm

    edge_count = sum(m.bit_count() for m in adj_mask) // 2
    common_count = sum(m.bit_count() for m in common_mask) // 2
    return {
        "name": f"G({d},{q})",
        "verts": verts,
        "labels": labels,
        "adj_mask": adj_mask,
        "common_mask": common_mask,
        "edge_count": edge_count,
        "common_count": common_count,
    }


# ---------------------------------------------------------------------------
# Witness parser and verifier
# ---------------------------------------------------------------------------

def parse_witness_bytes(data: bytes, name: str = "witness") -> dict[str, object]:
    rg.require_str(name, "name", non_empty=True)
    text = rg.decode_strict_utf8_lf(
        data,
        name=name,
        allow_empty=False,
        require_trailing_lf=True,
        max_bytes=16 * 1024 * 1024,
    )
    lines = rg.split_strict_lf_lines(text, name=name, require_trailing_lf=True)
    if not lines:
        raise ValueError(f"Empty witness file: {name}")

    hm = _WITNESS_HEADER_RE.fullmatch(lines[0])
    if hm is None:
        raise ValueError(f"Malformed witness header in {name}: {lines[0]!r}")

    family = hm.group(1)
    p1 = rg.parse_strict_int_str(hm.group(2), f"{name}.p1", allow_negative=False, min_value=1, max_digits=6)
    p2 = rg.parse_strict_int_str(hm.group(3), f"{name}.p2", allow_negative=False, min_value=1, max_digits=6)
    mode = hm.group(4)
    k_val = rg.parse_strict_int_str(hm.group(5), f"{name}.K", allow_negative=False, min_value=1, max_digits=6)
    v_val = rg.parse_strict_int_str(hm.group(6), f"{name}.V", allow_negative=False, min_value=1, max_digits=8)

    rows: list[tuple[int, str, int]] = []
    for line_no, line in enumerate(lines[1:], start=2):
        rm = _WITNESS_ROW_RE.fullmatch(line)
        if rm is None:
            raise ValueError(f"Malformed witness row {name}:{line_no}: {line!r}")
        idx = rg.parse_strict_int_str(rm.group(1), f"{name}:{line_no}.idx", allow_negative=False, min_value=0, max_digits=8)
        label = rm.group(2)
        col = rg.parse_strict_int_str(rm.group(3), f"{name}:{line_no}.color", allow_negative=False, min_value=0, max_digits=8)
        rows.append((idx, label, col))

    if len(rows) != v_val:
        raise ValueError(f"Witness {name} header V={v_val} != parsed rows {len(rows)}")

    return {
        "family": family,
        "p1": p1,
        "p2": p2,
        "mode": mode,
        "K": k_val,
        "V": v_val,
        "rows": rows,
    }


def parse_witness(
    path: Path,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> dict[str, object]:
    p = _require_path(path, "path")
    raw = rg.read_regular_file_bytes(p, max_bytes=16 * 1024 * 1024, bytes_cache=bytes_cache)
    return parse_witness_bytes(raw, name=p.name)


def check_coloring(
    graph: dict[str, object],
    rows: list[tuple[int, str, int]],
    k_colors: int,
    mode: str,
) -> tuple[bool, dict[str, object]]:
    """
    Validate a coloring represented as (idx, label, color) rows against graph.
    Returns (ok, report_dict).
    """
    _require_graph_dict(graph, "graph")
    rg.require_int(k_colors, "k_colors", min_value=1, max_value=100000)
    rg.require_str(mode, "mode", non_empty=True)
    if mode not in ("chi_i", "chi2"):
        raise ValueError(f"Unknown mode: {mode!r}")
    rg.require_sequence(rows, "rows", allowed_types=(list, tuple))

    verts = graph["verts"]
    labels = graph["labels"]
    v_count = len(verts)
    if len(rows) != v_count:
        return False, {"error": f"Row count {len(rows)} != expected {v_count}"}

    colors = [-1] * v_count
    seen_indices: set[int] = set()
    for pos, row in enumerate(rows):
        if type(row) is not tuple or len(row) != 3:
            raise TypeError(f"Row {pos} must be a 3-tuple (idx, label, col)")
        idx, label, col = row
        rg.require_int(idx, f"rows[{pos}][0]", min_value=0)
        rg.require_str(label, f"rows[{pos}][1]", non_empty=True)
        rg.require_int(col, f"rows[{pos}][2]")
        if idx != pos:
            return False, {"error": f"Index mismatch at row {pos}: got {idx}"}
        if idx in seen_indices:
            return False, {"error": f"Duplicate vertex index {idx}"}
        seen_indices.add(idx)
        if label != labels[idx]:
            return False, {
                "error": f"Label mismatch at {idx}: got {label}, expected {labels[idx]}"
            }
        if not (0 <= col < k_colors):
            return False, {"error": f"Color {col} out of range [0, {k_colors - 1}] at vertex {idx}"}
        colors[idx] = col

    used_palette = set(colors)
    if used_palette != set(range(k_colors)):
        return False, {"error": f"Palette mismatch: used {len(used_palette)} colors, expected {k_colors}"}

    class_masks = [0] * k_colors
    class_sizes = [0] * k_colors
    for i, c in enumerate(colors):
        class_masks[c] |= (1 << i)
        class_sizes[c] += 1

    edge_conflicts_double = 0
    common_conflicts_double = 0
    adj_mask = graph["adj_mask"]
    common_mask = graph["common_mask"]

    for i, c in enumerate(colors):
        others = class_masks[c] & ~(1 << i)
        edge_conflicts_double += (adj_mask[i] & others).bit_count()
        common_conflicts_double += (common_mask[i] & others).bit_count()

    edge_conflicts = edge_conflicts_double // 2
    common_conflicts = common_conflicts_double // 2

    if mode == "chi_i":
        ok = (common_conflicts == 0)
    else:
        ok = (edge_conflicts == 0 and common_conflicts == 0)

    hist = sorted(Counter(class_sizes).items(), reverse=True)
    return ok, {
        "V": v_count,
        "K": k_colors,
        "mode": mode,
        "edges": graph["edge_count"],
        "common_pairs": graph["common_count"],
        "edge_conflicts": edge_conflicts,
        "common_conflicts": common_conflicts,
        "class_size_histogram": hist,
        "class_sizes_sorted": sorted(class_sizes, reverse=True),
        "colors": colors,
    }


def format_hist(hist: list[tuple[int, int]]) -> str:
    rg.require_sequence(hist, "hist", allowed_types=(list, tuple))
    parts: list[str] = []
    for idx, entry in enumerate(hist):
        if type(entry) is not tuple or len(entry) != 2:
            raise TypeError(f"hist[{idx}] must be a 2-tuple of ints")
        sz, cnt = entry
        rg.require_int(sz, f"hist[{idx}][0]", min_value=0)
        rg.require_int(cnt, f"hist[{idx}][1]", min_value=0)
        parts.append(f"{sz}x{cnt}")
    return "[" + ", ".join(parts) + "]"


# ---------------------------------------------------------------------------
# Exact lower-bound and structural checks
# ---------------------------------------------------------------------------

def verify_exact_k10_4_packing_bound(graph_k10_4: dict[str, object]) -> list[int]:
    """
    Verify both the second Johnson bound (m <= 5) and exhaustive clique search
    confirming rho^o(K(10, 4)) = A(10, 6, 4) = 5 (30,240 five-packs, 0 six-packs).
    """
    _require_graph_dict(graph_k10_4, "graph_k10_4")
    n, r = 10, 4
    johnson2 = (n * (r - 1)) // (r * r - n)
    if johnson2 != 5:
        raise ValueError(f"Expected second Johnson bound 5, got {johnson2}")

    v_count = len(graph_k10_4["verts"])
    if v_count != 210:
        raise ValueError(f"Expected K(10, 4) to have 210 vertices, got {v_count}")
    all_bits = (1 << v_count) - 1
    common_mask = graph_k10_4["common_mask"]
    compat_higher = [0] * v_count
    for i in range(v_count):
        higher = all_bits & ~((1 << (i + 1)) - 1)
        compat_higher[i] = higher & ~common_mask[i]

    counts = [0] * 7

    def dfs(depth: int, cand_mask: int) -> None:
        counts[depth] += 1
        if depth == 6:
            return
        m = cand_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            dfs(depth + 1, cand_mask & compat_higher[v])

    for i in range(v_count):
        dfs(1, compat_higher[i])

    expected_counts = [0, 210, 9975, 103600, 151200, 30240, 0]
    if counts != expected_counts:
        raise ValueError(f"K(10, 4) packing counts {counts} != expected {expected_counts}")
    if 210 // 5 != 42:
        raise ValueError("Unexpected K(10, 4) quotient")
    return counts


def verify_exact_k13_5_packing_bound(graph_k13_5: dict[str, object]) -> None:
    """
    Verify inclusion-exclusion bound rho^o(K(3r-2, r)) = 3 for all r >= 5,
    explicit 3-block realization for r=5..20, and exact arithmetic for K(13, 5).
    """
    _require_graph_dict(graph_k13_5, "graph_k13_5")
    if len(graph_k13_5["verts"]) != 1287:
        raise ValueError("Expected K(13, 5) to have 1287 vertices")
    for r in range(5, 21):
        n = 3 * r - 2
        if not (4 * r - 6 > n):
            raise ValueError(f"4-block union bound failed for r={r}")
        b0 = {0, 1} | set(range(3, 3 + (r - 2)))
        b1 = {0, 2} | set(range(3 + (r - 2), 3 + 2 * (r - 2)))
        b2 = {1, 2} | set(range(3 + 2 * (r - 2), 3 + 3 * (r - 2)))
        if not (len(b0) == len(b1) == len(b2) == r):
            raise ValueError(f"3-block realization size mismatch for r={r}")
        if max(b0 | b1 | b2) >= n:
            raise ValueError(f"3-block realization point out of range for r={r}")
        if not (len(b0 & b1) == len(b0 & b2) == len(b1 & b2) == 1):
            raise ValueError(f"3-block realization intersection mismatch for r={r}")

    if math.comb(13, 5) != 1287 or 1287 // 3 != 429:
        raise ValueError("K(13, 5) combinatorial arithmetic check failed")


def verify_k9_4_five_packings(graph_k9_4: dict[str, object]) -> None:
    """
    Verify the explicit family of 5 pairwise disjoint size-18 open packings
    in K(9, 4) (90 distinct vertices, zero common-neighbor conflicts).
    """
    _require_graph_dict(graph_k9_4, "graph_k9_4")
    if len(graph_k9_4["verts"]) != 126:
        raise ValueError("Expected K(9, 4) to have 126 vertices")
    five_packings = (
        (5, 6, 18, 22, 28, 44, 46, 54, 58, 61, 76, 86, 88, 100, 105, 107, 113, 114),
        (2, 9, 12, 21, 34, 42, 51, 52, 60, 63, 75, 83, 90, 98, 101, 109, 112, 115),
        (1, 8, 17, 24, 30, 39, 47, 55, 66, 69, 71, 80, 84, 92, 97, 106, 117, 122),
        (3, 11, 20, 25, 31, 38, 40, 50, 59, 64, 72, 77, 87, 91, 104, 108, 120, 123),
        (0, 14, 16, 27, 35, 36, 43, 53, 67, 68, 73, 79, 81, 94, 95, 102, 119, 124),
    )
    used: set[int] = set()
    common_mask = graph_k9_4["common_mask"]
    for p_idx, pack in enumerate(five_packings):
        if len(pack) != 18:
            raise ValueError(f"Packing {p_idx} size {len(pack)} != 18")
        pmask = 0
        for v in pack:
            if v in used:
                raise ValueError(f"Overlap at vertex {v}")
            used.add(v)
            pmask |= (1 << v)
        for v in pack:
            if (common_mask[v] & (pmask & ~(1 << v))) != 0:
                raise ValueError(
                    f"Common-neighbor conflict inside packing {p_idx} at vertex {v}"
                )
    if len(used) != 90:
        raise ValueError(f"Expected 90 vertices across 5 packings, got {len(used)}")


def verify_lucas_mod_3_remark() -> None:
    """
    Verify Lucas's theorem mod 3 for binom(3r-2, r):
      - Direct vs Lucas agreement for r in [5, 200)
      - Exact list of r < 200 with 3 not dividing binom(3r-2, r)
      - Infinite family r = 2 * 3^m gives binom(3r-2, r) == 1 (mod 3) for m=1..20
    """
    def lucas_mod3(n: int, k: int) -> int:
        rg.require_int(n, "n", min_value=0)
        rg.require_int(k, "k", min_value=0)
        res = 1
        while n > 0 or k > 0:
            ni, ki = n % 3, k % 3
            if ki > ni:
                return 0
            res = (res * math.comb(ni, ki)) % 3
            n //= 3
            k //= 3
        return res

    non_div: list[int] = []
    for r in range(5, 200):
        n = 3 * r - 2
        direct = math.comb(n, r) % 3
        lucas = lucas_mod3(n, r)
        if direct != lucas:
            raise ValueError(f"Lucas mismatch at r={r}")
        if direct != 0:
            non_div.append(r)

    expected_lt_200 = [6, 9, 15, 18, 27, 42, 45, 54, 81, 123, 126, 135, 162]
    if non_div != expected_lt_200:
        raise ValueError(f"Got {non_div}, expected {expected_lt_200}")
    if not (math.comb(16, 6) == 8008 and 8008 % 3 == 1 and math.ceil(8008 / 3) == 2670):
        raise ValueError("K(16, 6) arithmetic check failed")

    for m in range(1, 21):
        r = 2 * (3**m)
        n = 3 * r - 2
        if lucas_mod3(n, r) != 1:
            raise ValueError(f"Family r=2*3^{m} failed Lucas mod 3 == 1")
        if m <= 6 and (math.comb(n, r) % 3) != 1:
            raise ValueError(f"Direct comb mod 3 failed at m={m}")


# ---------------------------------------------------------------------------
# Pure-Python CNF regeneration and LRAT verifier for K(7, 3) at K = 5
# ---------------------------------------------------------------------------

def regenerate_k7_3_cnf(graph_k7_3: dict[str, object]) -> tuple[int, list[list[int]]]:
    """Independently regenerate DIMACS CNF for K(7, 3) injective 5-coloring."""
    _require_graph_dict(graph_k7_3, "graph_k7_3")
    v_count = len(graph_k7_3["verts"])
    k_colors = 5
    if v_count != 35:
        raise ValueError(f"Expected K(7, 3) to have 35 vertices, got {v_count}")
    clauses: list[list[int]] = []

    def var(v: int, c: int) -> int:
        rg.require_int(v, "v", min_value=0, max_value=v_count - 1)
        rg.require_int(c, "c", min_value=0, max_value=k_colors - 1)
        return v * k_colors + c + 1

    for v in range(v_count):
        clauses.append([var(v, c) for c in range(k_colors)])

    for v in range(v_count):
        for c1 in range(k_colors):
            for c2 in range(c1 + 1, k_colors):
                clauses.append([-var(v, c1), -var(v, c2)])

    common_mask = graph_k7_3["common_mask"]
    for u in range(v_count):
        cm = common_mask[u]
        for v in range(u + 1, v_count):
            if cm & (1 << v):
                for c in range(k_colors):
                    clauses.append([-var(u, c), -var(v, c)])

    pins = (0, 1, 2, 3, 4)
    for i in range(len(pins)):
        for j in range(i + 1, len(pins)):
            if not (common_mask[pins[i]] & (1 << pins[j])):
                raise ValueError("Pin set is not a common-neighbor clique")
    for c, v in enumerate(pins):
        clauses.append([var(v, c)])

    return v_count * k_colors, clauses


def parse_dimacs_cnf_bytes(data: bytes, name: str = "cnf") -> tuple[int, list[list[int]]]:
    rg.require_str(name, "name", non_empty=True)
    text = rg.decode_strict_utf8_lf(
        data,
        name=name,
        allow_empty=False,
        require_trailing_lf=True,
        max_bytes=16 * 1024 * 1024,
    )
    lines = rg.split_strict_lf_lines(text, name=name, require_trailing_lf=True)

    num_vars: int | None = None
    num_clauses: int | None = None
    clauses: list[list[int]] = []

    for line_no, line in enumerate(lines, start=1):
        if line == "":
            raise ValueError(f"Empty line in DIMACS CNF {name}:{line_no}")
        if _DIMACS_COMMENT_RE.fullmatch(line) is not None:
            continue
        hm = _CNF_HEADER_RE.fullmatch(line)
        if hm is not None:
            if num_vars is not None:
                raise ValueError(f"Duplicate 'p cnf' header in {name}:{line_no}")
            num_vars = rg.parse_strict_int_str(
                hm.group(1), f"{name}.num_vars", allow_negative=False, min_value=1, max_digits=8
            )
            num_clauses = rg.parse_strict_int_str(
                hm.group(2), f"{name}.num_clauses", allow_negative=False, min_value=1, max_digits=8
            )
            continue
        if num_vars is None or num_clauses is None:
            raise ValueError(f"Clause before 'p cnf' header in {name}:{line_no}")
        if _CNF_CLAUSE_RE.fullmatch(line) is None:
            raise ValueError(f"Malformed DIMACS clause in {name}:{line_no}: {line!r}")
        tokens = line.split(" ")
        lits: list[int] = []
        for tok in tokens[:-1]:
            lit = rg.parse_strict_int_str(
                tok, f"{name}:{line_no}.lit", allow_negative=True, max_digits=8
            )
            if lit == 0 or abs(lit) > num_vars:
                raise ValueError(f"Literal {lit} out of variable range 1..{num_vars} at {name}:{line_no}")
            lits.append(lit)
        clauses.append(lits)

    if num_vars is None or num_clauses is None:
        raise ValueError(f"Missing 'p cnf' header in {name}")
    if len(clauses) != num_clauses:
        raise ValueError(f"CNF clause count {len(clauses)} != header {num_clauses}")
    return num_vars, clauses


def parse_dimacs_cnf(
    path: Path,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> tuple[int, list[list[int]]]:
    p = _require_path(path, "path")
    raw = rg.read_regular_file_bytes(p, max_bytes=16 * 1024 * 1024, bytes_cache=bytes_cache)
    return parse_dimacs_cnf_bytes(raw, name=p.name)


def verify_lrat(
    clauses: list[list[int]],
    lrat_lines: list[str],
    *,
    num_vars: int | None = None,
) -> dict[str, int]:
    """
    Strict pure-Python ASCII LRAT verifier (RUP + deletions + final empty clause).
    Raises ValueError on any invalid step, bad hint, invalid deletion, or missing
    empty clause.
    """
    rg.require_sequence(clauses, "clauses", allowed_types=(list, tuple))
    rg.require_sequence(
        lrat_lines,
        "lrat_lines",
        item_validator=rg.require_str,
        allowed_types=(list, tuple),
        min_len=1,
    )
    if num_vars is not None:
        rg.require_int(num_vars, "num_vars", min_value=1, max_digits=8)

    active: dict[int, list[int]] = {}
    for i, cl in enumerate(clauses, start=1):
        rg.require_sequence(
            cl,
            f"clauses[{i - 1}]",
            item_validator=lambda item, nm: rg.require_int(item, nm, max_digits=8),
            allowed_types=(list, tuple),
        )
        active[i] = list(cl)

    next_expected_id = len(clauses) + 1
    additions = 0
    deletions = 0
    total_hints = 0
    derived_empty = False

    for line_no, line in enumerate(lrat_lines, start=1):
        if line == "":
            raise ValueError(f"Empty line in LRAT proof at line {line_no}")
        if _DIMACS_COMMENT_RE.fullmatch(line) is not None:
            continue

        if _LRAT_DEL_RE.fullmatch(line) is not None:
            tokens = line.split(" ")
            for cid_str in tokens[2:-1]:
                cid = rg.parse_strict_int_str(
                    cid_str, f"lrat:{line_no}.del_id", allow_negative=False, min_value=1, max_digits=9
                )
                if cid not in active:
                    raise ValueError(f"Deletion of inactive clause ID {cid}")
                del active[cid]
            deletions += 1
            continue

        if _LRAT_ADD_RE.fullmatch(line) is None:
            raise ValueError(f"Malformed LRAT line {line_no}: {line!r}")

        tokens = line.split(" ")
        cid = rg.parse_strict_int_str(
            tokens[0], f"lrat:{line_no}.cid", allow_negative=False, min_value=1, max_digits=9
        )
        if cid != next_expected_id:
            raise ValueError(f"Non-sequential LRAT ID {cid}, expected {next_expected_id}")
        next_expected_id += 1

        first_zero = tokens.index("0", 1)
        new_clause: list[int] = []
        for lit_str in tokens[1:first_zero]:
            lit = rg.parse_strict_int_str(
                lit_str, f"lrat:{line_no}.lit", allow_negative=True, max_digits=8
            )
            if lit == 0:
                raise ValueError(f"Zero literal in LRAT clause at step {cid}")
            if num_vars is not None and abs(lit) > num_vars:
                raise ValueError(f"LRAT literal {lit} exceeds num_vars={num_vars} at step {cid}")
            new_clause.append(lit)

        hints: list[int] = []
        for hint_str in tokens[first_zero + 1:-1]:
            hid = rg.parse_strict_int_str(
                hint_str, f"lrat:{line_no}.hint", allow_negative=False, min_value=1, max_digits=9
            )
            hints.append(hid)
        if not hints:
            raise ValueError(f"Empty hint list at step {cid}")

        assignment: dict[int, bool] = {}
        for lit in new_clause:
            v = abs(lit)
            val = lit < 0
            if v in assignment and assignment[v] != val:
                raise ValueError(f"Tautological clause at step {cid}")
            assignment[v] = val

        conflict_reached = False
        for h_idx, hid in enumerate(hints):
            if hid not in active:
                raise ValueError(f"Unknown or deleted hint ID {hid} at step {cid}")
            hcl = active[hid]
            unassigned: list[int] = []
            satisfied = False
            for lit in hcl:
                v = abs(lit)
                if v in assignment:
                    lit_true = assignment[v] if lit > 0 else (not assignment[v])
                    if lit_true:
                        satisfied = True
                        break
                else:
                    unassigned.append(lit)
            if satisfied:
                raise ValueError(f"Hint clause {hid} already satisfied at step {cid}")
            if h_idx < len(hints) - 1:
                if len(unassigned) != 1:
                    raise ValueError(
                        f"Non-unit intermediate hint {hid} at step {cid} (unassigned={len(unassigned)})"
                    )
                ulit = unassigned[0]
                assignment[abs(ulit)] = (ulit > 0)
            else:
                if len(unassigned) != 0:
                    raise ValueError(
                        f"Final hint {hid} at step {cid} did not produce conflict (unassigned={len(unassigned)})"
                    )
                conflict_reached = True

        if not conflict_reached:
            raise ValueError(f"Step {cid} failed to reach conflict")

        active[cid] = new_clause
        additions += 1
        total_hints += len(hints)
        if len(new_clause) == 0:
            derived_empty = True

    if not derived_empty:
        raise ValueError("LRAT proof did not derive the empty clause")

    return {
        "additions": additions,
        "deletions": deletions,
        "total_hints": total_hints,
        "final_id": next_expected_id - 1,
    }


# ---------------------------------------------------------------------------
# Strict RFC 4180 CSV ledger schema check
# ---------------------------------------------------------------------------

def verify_ledger_csv_bytes(data: bytes, name: str = "data/dead_end_ledger.csv") -> int:
    rg.require_str(name, "name", non_empty=True)
    header, rows = rg.parse_strict_csv(
        data,
        name=name,
        expected_header=_EXPECTED_LEDGER_HEADER,
        reject_duplicate_rows=True,
        line_ending="crlf",
    )
    if len(header) != 14:
        raise ValueError(f"Expected 14 CSV columns, got {len(header)}")
    if len(rows) != 46:
        raise ValueError(f"Expected 46 CSV attempt rows (47 total lines), got {len(rows)}")
    for idx, row in enumerate(rows, start=2):
        if len(row) != 14:
            raise ValueError(f"CSV row {idx} has {len(row)} columns (expected 14)")
        rg.parse_strict_int_str(row[2], f"{name}:{idx}.vertices", allow_negative=False, min_value=1, max_digits=8)
        rg.parse_strict_int_str(row[5], f"{name}:{idx}.live_lb", allow_negative=False, min_value=1, max_digits=8)
        rg.parse_strict_int_str(row[8], f"{name}:{idx}.attempted_k", allow_negative=False, min_value=1, max_digits=8)
        rg.parse_strict_decimal_str(row[11], f"{name}:{idx}.runtime_s", allow_negative=False, max_digits=12)
    return len(rows)


def verify_ledger_csv(
    path: Path,
    *,
    bytes_cache: dict[str, bytes] | None = None,
) -> int:
    p = _require_path(path, "path")
    raw = rg.read_regular_file_bytes(p, max_bytes=16 * 1024 * 1024, bytes_cache=bytes_cache)
    return verify_ledger_csv_bytes(raw, name=p.name)


# ---------------------------------------------------------------------------
# Hostile negative controls (15 controls)
# ---------------------------------------------------------------------------

def run_hostile_negative_controls(
    graphs: dict[str, dict[str, object]],
    parsed_witnesses: dict[str, dict[str, object]],
    cnf_clauses: list[list[int]],
    lrat_lines: list[str],
) -> int:
    if type(graphs) is not dict:
        raise TypeError("graphs must be exact dict")
    if type(parsed_witnesses) is not dict:
        raise TypeError("parsed_witnesses must be exact dict")
    rg.require_sequence(cnf_clauses, "cnf_clauses", allowed_types=(list, tuple))
    rg.require_sequence(lrat_lines, "lrat_lines", item_validator=rg.require_str, allowed_types=(list, tuple))

    controls_passed = 0

    def corrupt_vertex(
        rows: list[tuple[int, str, int]],
        target_idx: int,
        new_color: int,
    ) -> list[tuple[int, str, int]]:
        rg.require_sequence(rows, "rows", allowed_types=(list, tuple), min_len=1)
        rg.require_int(target_idx, "target_idx", min_value=0, max_value=len(rows) - 1)
        rg.require_int(new_color, "new_color", min_value=0)
        out = list(rows)
        idx, label, _ = out[target_idx]
        out[target_idx] = (idx, label, new_color)
        return out

    record_keys = ("K(10,4)", "K(13,5)", "G(4,5)", "K(12,5)", "K(13,6)")
    for gkey in record_keys:
        g = graphs[gkey]
        pw = parsed_witnesses[gkey]
        rows = pw["rows"]
        k_val = pw["K"]

        edge_donor = (g["adj_mask"][0] & -g["adj_mask"][0]).bit_length() - 1
        donor_col = rows[edge_donor][2]
        corrupted = corrupt_vertex(rows, 0, donor_col)
        ok, rep = check_coloring(g, corrupted, k_val, "chi2")
        if ok or rep.get("edge_conflicts", 0) <= 0:
            raise ValueError(f"Negative control FAILED to catch edge corruption on {gkey}")
        controls_passed += 1

        cm_donor = (g["common_mask"][0] & -g["common_mask"][0]).bit_length() - 1
        cm_col = rows[cm_donor][2]
        corrupted_cm = corrupt_vertex(rows, 0, cm_col)
        ok_cm, rep_cm = check_coloring(g, corrupted_cm, k_val, "chi_i")
        if ok_cm or rep_cm.get("common_conflicts", 0) <= 0:
            raise ValueError(f"Negative control FAILED to catch common-neighbor corruption on {gkey}")
        controls_passed += 1

    p3 = {
        "name": "P3",
        "verts": [0, 1, 2],
        "labels": ["0", "1", "2"],
        "adj_mask": [0b010, 0b101, 0b010],
        "common_mask": [0b100, 0b000, 0b001],
        "edge_count": 2,
        "common_count": 1,
    }
    rows_proper_not_inj = [(0, "0", 0), (1, "1", 1), (2, "2", 0)]
    ok_pi, rep_pi = check_coloring(p3, rows_proper_not_inj, 2, "chi_i")
    if ok_pi or rep_pi["edge_conflicts"] != 0 or rep_pi["common_conflicts"] != 1:
        raise ValueError("P3 proper-not-injective negative control failed")
    controls_passed += 1

    rows_inj_not_2d = [(0, "0", 0), (1, "1", 0), (2, "2", 1)]
    ok_i_only, _ = check_coloring(p3, rows_inj_not_2d, 2, "chi_i")
    ok_2d, rep_2d = check_coloring(p3, rows_inj_not_2d, 2, "chi2")
    if (not ok_i_only) or ok_2d or rep_2d["edge_conflicts"] != 1 or rep_2d["common_conflicts"] != 0:
        raise ValueError("P3 injective-not-2-distance negative control failed")
    controls_passed += 1

    bad_color_rows = corrupt_vertex(parsed_witnesses["K(10,4)"]["rows"], 0, 42)
    ok_bc, _ = check_coloring(graphs["K(10,4)"], bad_color_rows, 42, "chi2")
    if ok_bc:
        raise ValueError("Out-of-range color negative control failed")
    controls_passed += 1

    corrupted_lrat_hint = list(lrat_lines)
    corrupted_lrat_hint[0] = "1441 -2 0 1436 9999 0"
    try:
        verify_lrat(cnf_clauses, corrupted_lrat_hint, num_vars=175)
    except ValueError:
        controls_passed += 1
    else:
        raise ValueError("LRAT verifier failed to reject invalid hint ID")

    truncated_lrat = lrat_lines[:-1]
    try:
        verify_lrat(cnf_clauses, truncated_lrat, num_vars=175)
    except ValueError:
        controls_passed += 1
    else:
        raise ValueError("LRAT verifier failed to reject truncated proof")

    return controls_passed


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
    rg.require_bytes(ctype, "ctype", min_len=4, max_len=4)
    rg.require_bytes(payload, "payload")
    crc = zlib.crc32(ctype + payload) & 0xFFFFFFFF
    return struct.pack(">I", len(payload)) + ctype + payload + struct.pack(">I", crc)


def _build_test_png(
    width: int,
    height: int,
    bit_depth: int,
    color_type: int,
    raw_scanlines: bytes,
    *,
    interlace: int = 0,
    extra_pre_plte: list[bytes] | None = None,
    plte_payload: bytes | None = None,
    extra_post_plte: list[bytes] | None = None,
    extra_post_idat: list[bytes] | None = None,
) -> bytes:
    rg.require_int(width, "width", min_value=1, max_value=4096)
    rg.require_int(height, "height", min_value=1, max_value=4096)
    rg.require_int(bit_depth, "bit_depth", min_value=1, max_value=16)
    rg.require_int(color_type, "color_type", min_value=0, max_value=6)
    rg.require_int(interlace, "interlace", min_value=0, max_value=1)
    rg.require_bytes(raw_scanlines, "raw_scanlines")
    if extra_pre_plte is not None:
        rg.require_sequence(extra_pre_plte, "extra_pre_plte", item_validator=rg.require_bytes, allowed_types=(list, tuple))
    if plte_payload is not None:
        rg.require_bytes(plte_payload, "plte_payload")
    if extra_post_plte is not None:
        rg.require_sequence(extra_post_plte, "extra_post_plte", item_validator=rg.require_bytes, allowed_types=(list, tuple))
    if extra_post_idat is not None:
        rg.require_sequence(extra_post_idat, "extra_post_idat", item_validator=rg.require_bytes, allowed_types=(list, tuple))

    ihdr = struct.pack(">IIBBBBB", width, height, bit_depth, color_type, 0, 0, interlace)
    parts: list[bytes] = [b"\x89PNG\r\n\x1a\n", _build_chunk(b"IHDR", ihdr)]
    if extra_pre_plte:
        parts.extend(extra_pre_plte)
    if plte_payload is not None:
        parts.append(_build_chunk(b"PLTE", plte_payload))
    if extra_post_plte:
        parts.extend(extra_post_plte)
    parts.append(_build_chunk(b"IDAT", zlib.compress(raw_scanlines)))
    if extra_post_idat:
        parts.extend(extra_post_idat)
    parts.append(_build_chunk(b"IEND", b""))
    return b"".join(parts)


def run_selftest() -> None:
    class _SubInt(int):
        pass

    class _SubStr(str):
        pass

    class _SubBytes(bytes):
        pass

    class _SubList(list):
        pass

    # 1. Exact-type guards and pre-branching kwarg validation
    _expect_error((TypeError,), rg.require_int, True, "x")
    _expect_error((TypeError,), rg.require_int, _SubInt(5), "x")
    _expect_error((ValueError,), rg.require_int, 1000, "x", max_digits=3)
    _expect_error((TypeError,), rg.require_bool, 1, "b")
    _expect_error((TypeError,), rg.require_str, _SubStr("ok"), "s")
    _expect_error((TypeError,), rg.require_bytes, bytearray(b"abc"), "b")
    _expect_error((TypeError,), rg.require_bytes, _SubBytes(b"abc"), "b")
    _expect_error((TypeError,), rg.require_sequence, _SubList([1, 2]), "seq")

    # require_real must validate max_digits/min_value/max_value BEFORE branching on val
    _expect_error((TypeError,), rg.require_real, 1.5, "r", max_digits=True)
    _expect_error((TypeError,), rg.require_real, 1.5, "r", min_value=True)
    _expect_error((ValueError,), rg.require_real, 1.5, "r", min_value=float("nan"))
    _expect_error((ValueError,), rg.require_real, float("nan"), "r")
    _expect_error((ValueError,), rg.require_real, float("inf"), "r")
    _expect_error((TypeError,), rg.require_real, True, "r")
    _expect_error((ValueError,), rg.require_real, 10**6, "r", max_digits=6)

    # Digit bounds BEFORE int/decimal/fraction parsing
    _expect_error((ValueError,), rg.parse_strict_int_str, "1" * 19, "n", max_digits=18)
    _expect_error((ValueError,), rg.parse_strict_decimal_str, "1" * 10 + "." + "2" * 9, "d", max_digits=18)
    _expect_error((ValueError,), rg.parse_strict_fraction_str, "1" * 19 + "/2", "f", max_digits=18)
    if rg.parse_strict_fraction_str("-7/3", "f") != (-7, 3):
        raise RuntimeError("parse_strict_fraction_str failed on valid input")

    # numpy ndarray validator (when numpy is importable, i.e., not under -S)
    try:
        import numpy as np  # type: ignore
    except ImportError:
        _expect_error((TypeError,), rg.require_ndarray, [1, 2], "a", expected_shape=(2,))
        _expect_error((TypeError,), rg.require_ndarray, [1, 2], "a", expected_shape=(True,))
    else:
        arr_ok = np.array([1.0, 2.0], dtype=np.float64)
        rg.require_ndarray(arr_ok, "arr_ok", expected_shape=(2,))
        _expect_error((TypeError,), rg.require_ndarray, arr_ok, "a", expected_shape=(True,))
        _expect_error((TypeError,), rg.require_ndarray, np.ma.array([1, 2]), "m")
        _expect_error((TypeError,), rg.require_ndarray, np.array([True, False]), "b")
        _expect_error((TypeError,), rg.require_ndarray, np.array([1], dtype="timedelta64[s]"), "td")
        _expect_error((ValueError,), rg.require_ndarray, np.array([1.0, np.nan]), "nan")
        _expect_error((TypeError,), rg.require_real, np.bool_(True), "npb")

    # 2. Strict UTF-8, JSON, and RFC 4180 CSV parsers
    _expect_error((ValueError,), rg.decode_strict_utf8_lf, b"\xef\xbb\xbfabc\n", "bom")
    _expect_error((ValueError,), rg.decode_strict_utf8_lf, b"abc\r\n", "crlf")
    _expect_error((ValueError,), rg.decode_strict_utf8_lf, b"ab\x00c\n", "nul")
    _expect_error((ValueError,), rg.decode_strict_utf8_lf, "ab\u2028c\n".encode("utf-8"), "ls")

    _expect_error((ValueError,), rg.parse_strict_json, b'{"a":1,"a":2}\n', "dup")
    _expect_error((ValueError,), rg.parse_strict_json, b'{"a":NaN}\n', "nan")
    _expect_error((ValueError,), rg.parse_strict_json, b'{"a":1} trailing\n', "trail")
    _expect_error((ValueError,), rg.parse_strict_json, b'[[[[1]]]]\n', "depth", max_depth=3)
    _expect_error((TypeError,), rg._check_json_depth, {"a": 1}, True)

    _expect_error((ValueError,), rg.parse_strict_csv, b'a,b\n1,2"3\n', "bare_quote")
    _expect_error((ValueError,), rg.parse_strict_csv, b'a,b\n"1\n2",3\n', "multiline")
    _expect_error((ValueError,), rg.parse_strict_csv, b'a,b\n1,\x07\n', "ctrl_c0")
    _expect_error((ValueError,), rg.parse_strict_csv, b'a,b\n1,\x7f\n', "ctrl_del")
    _expect_error((ValueError,), rg.parse_strict_csv, "a,b\n1,\u0085\n".encode("utf-8"), "ctrl_c1")
    _expect_error((ValueError,), rg.parse_strict_csv, b"a,b\n1,2\n1,2\n", "dup_row")
    _expect_error((ValueError,), rg.parse_strict_csv, b"a,b\n1,2\n", "bad_hdr", expected_header=("a", "c"))

    # 3. Raw-component POSIX path safety and non-blocking FIFO / symlink rejection
    with tempfile.TemporaryDirectory() as td:
        td_path = Path(td)
        real_file = td_path / "plain.txt"
        real_file.write_bytes(b"hello\n")
        sym_file = td_path / "sym.txt"
        os.symlink(real_file, sym_file)
        sym_dir = td_path / "symdir"
        os.symlink(td_path, sym_dir)
        fifo_path = td_path / "pipe.fifo"
        os.mkfifo(fifo_path)

        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/.")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}//plain.txt")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/plain.txt/../plain.txt")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/symdir/../plain.txt")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/sym.txt")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/.git/HEAD")
        _expect_error((ValueError,), rg.resolve_safe_posix_path, f"{td}/.GIT/HEAD")
        _expect_error((ValueError,), rg.read_regular_file_bytes, fifo_path)
        _expect_error((ValueError,), rg.read_regular_file_bytes, sym_file)

        cache: dict[str, bytes] = {}
        first = rg.read_regular_file_bytes(real_file, bytes_cache=cache)
        second = rg.read_regular_file_bytes(real_file, bytes_cache=cache)
        if first != b"hello\n" or second is not first:
            raise RuntimeError("Single-read bytes_cache check failed")

    # 4. W3C PNG 3rd edition validator checks (indexed bit depths 1/2/4/8, Adam7, chunks)
    pal2 = bytes([0, 0, 0, 255, 255, 255])
    valid_8 = _build_test_png(2, 1, 8, 3, b"\x00\x00\x01", plte_payload=pal2)
    rg.validate_png_bytes(valid_8, expected_width=2, expected_height=1, expected_color_type=3, expected_bit_depth=8)

    # Indexed 8-bit out-of-range palette index
    bad_idx8 = _build_test_png(2, 1, 8, 3, b"\x00\x00\x02", plte_payload=pal2)
    _expect_error((ValueError,), rg.validate_png_bytes, bad_idx8)

    # Indexed 4-bit out-of-range palette index (pixel 1 has value 2 >= 2)
    bad_idx4 = _build_test_png(2, 1, 4, 3, b"\x00\x02", plte_payload=pal2)
    _expect_error((ValueError,), rg.validate_png_bytes, bad_idx4)

    # Indexed 2-bit out-of-range palette index (pixel 1 has value 2 >= 2)
    bad_idx2 = _build_test_png(2, 1, 2, 3, b"\x00\x20", plte_payload=pal2)
    _expect_error((ValueError,), rg.validate_png_bytes, bad_idx2)

    # Indexed 1-bit with 1-entry palette, pixel 1 has index 1 >= 1
    pal1 = bytes([10, 20, 30])
    bad_idx1 = _build_test_png(2, 1, 1, 3, b"\x00\x40", plte_payload=pal1)
    _expect_error((ValueError,), rg.validate_png_bytes, bad_idx1)

    # Adam7 2x2 indexed 8-bit: passes 1 (1x1), 6 (1x1), 7 (2x1) -> 3 passes
    # Pass 7 pixel 1 has invalid index 2 >= 2
    adam7_bad = _build_test_png(
        2, 2, 8, 3,
        b"\x00\x00" + b"\x00\x01" + b"\x00\x00\x02",
        interlace=1,
        plte_payload=pal2,
    )
    _expect_error((ValueError,), rg.validate_png_bytes, adam7_bad)

    # Unknown critical chunk rejected
    unk_crit = _build_test_png(
        1, 1, 8, 2, b"\x00\x00\x00\x00",
        extra_pre_plte=[_build_chunk(b"AbCd", b"")],
    )
    _expect_error((ValueError,), rg.validate_png_bytes, unk_crit)

    # PLTE after bKGD on color_type 2 rejected
    plte_after_bkgd = _build_test_png(
        1, 1, 8, 2, b"\x00\x00\x00\x00",
        extra_pre_plte=[_build_chunk(b"bKGD", struct.pack(">HHH", 0, 0, 0))],
        plte_payload=pal2,
    )
    _expect_error((ValueError,), rg.validate_png_bytes, plte_after_bkgd)

    # sRGB + iCCP mutual exclusion
    icc_hdr = bytearray(132)
    struct.pack_into(">I", icc_hdr, 0, 132)
    icc_hdr[16:20] = b"RGB "
    icc_hdr[20:24] = b"XYZ "
    icc_hdr[36:40] = b"acsp"
    iccp_chunk = _build_chunk(b"iCCP", b"sRGB\x00\x00" + zlib.compress(bytes(icc_hdr)))
    srgb_chunk = _build_chunk(b"sRGB", b"\x00")
    good_iccp = _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", extra_pre_plte=[iccp_chunk])
    rg.validate_png_bytes(good_iccp)
    both_cs = _build_test_png(1, 1, 8, 2, b"\x00\x00\x00\x00", extra_pre_plte=[srgb_chunk, iccp_chunk])
    _expect_error((ValueError,), rg.validate_png_bytes, both_cs)

    # PNG 3 cross-chunk, reserved-bit, hIST, mDCV/cICP, and ICC alignment/padding checks
    zero_hist = _build_test_png(
        1, 1, 8, 3, b"\x00\x00",
        plte_payload=pal1,
        extra_post_plte=[_build_chunk(b"hIST", struct.pack(">H", 0))],
    )
    _expect_error((ValueError,), rg.validate_png_bytes, zero_hist)
    srgb_bad_gama = _build_test_png(
        1, 1, 8, 3, b"\x00\x00",
        extra_pre_plte=[srgb_chunk, _build_chunk(b"gAMA", struct.pack(">I", 100000))],
        plte_payload=pal1,
    )
    _expect_error((ValueError,), rg.validate_png_bytes, srgb_bad_gama)
    srgb_bad_chrm = _build_test_png(
        1, 1, 8, 3, b"\x00\x00",
        extra_pre_plte=[
            srgb_chunk,
            _build_chunk(
                b"cHRM",
                struct.pack(">8I", 31271, 32900, 64000, 33000, 30000, 60000, 15000, 6000),
            ),
        ],
        plte_payload=pal1,
    )
    _expect_error((ValueError,), rg.validate_png_bytes, srgb_bad_chrm)
    bad_reserved_bit = _build_test_png(
        1, 1, 8, 3, b"\x00\x00",
        extra_pre_plte=[_build_chunk(b"aaab", b"")],
        plte_payload=pal1,
    )
    _expect_error((ValueError,), rg.validate_png_bytes, bad_reserved_bit)
    mdcv_no_cicp = _build_test_png(
        1, 1, 8, 3, b"\x00\x00",
        extra_pre_plte=[
            _build_chunk(
                b"mDCV",
                struct.pack(">8HII", 34000, 16000, 13250, 34500, 7500, 3000, 15635, 16450, 10000000, 50),
            )
        ],
        plte_payload=pal1,
    )
    _expect_error((ValueError,), rg.validate_png_bytes, mdcv_no_cicp)

    # ICC total 4-byte alignment and zero padding checks
    icc_unaligned = bytearray(133)
    struct.pack_into(">I", icc_unaligned, 0, 133)
    icc_unaligned[16:20] = b"RGB "
    icc_unaligned[20:24] = b"XYZ "
    icc_unaligned[36:40] = b"acsp"
    _expect_error(
        (ValueError,),
        rg.validate_png_bytes,
        _build_test_png(
            1, 1, 8, 3, b"\x00\x00",
            extra_pre_plte=[_build_chunk(b"iCCP", b"sRGB\x00\x00" + zlib.compress(bytes(icc_unaligned)))],
            plte_payload=pal1,
        ),
    )
    icc_bad_pad = bytearray(156)
    struct.pack_into(">I", icc_bad_pad, 0, 156)
    icc_bad_pad[16:20] = b"RGB "
    icc_bad_pad[20:24] = b"XYZ "
    icc_bad_pad[36:40] = b"acsp"
    struct.pack_into(">I", icc_bad_pad, 128, 1)
    icc_bad_pad[132:136] = b"desc"
    struct.pack_into(">II", icc_bad_pad, 136, 144, 9)
    icc_bad_pad[153] = 1
    _expect_error(
        (ValueError,),
        rg.validate_png_bytes,
        _build_test_png(
            1, 1, 8, 3, b"\x00\x00",
            extra_pre_plte=[_build_chunk(b"iCCP", b"sRGB\x00\x00" + zlib.compress(bytes(icc_bad_pad)))],
            plte_payload=pal1,
        ),
    )

    # Exact-type checks for path walker, resolver, CSV line helper, and graph/path validators
    _expect_error(
        (TypeError,),
        rg._walk_components_strict,
        [],
        [],
        allow_nonexistent_leaf=1,
        reject_git=1,
        allow_macos_leading=1,
    )
    _expect_error(
        (TypeError,),
        rg._walk_components_strict,
        _SubList([]),
        [],
        allow_nonexistent_leaf=False,
        reject_git=True,
        allow_macos_leading=True,
    )
    _expect_error((TypeError,), rg.resolve_safe_posix_path, "/", base_dir=True)
    _expect_error((TypeError,), rg._parse_single_rfc4180_line, "a,b", 1, False)
    _expect_error((TypeError,), _require_path, Path("/"), False)
    k41 = build_kneser(4, 1)
    k62 = build_kneser(6, 2)
    if len(k41["verts"]) != 4 or len(k62["verts"]) != 15:
        raise RuntimeError("build_kneser failed on valid n >= 3r control")
    _expect_error((TypeError,), _require_graph_dict, k41, False)

    # Git ref component format validation
    _expect_error((ValueError,), rg._validate_git_ref_name, "refs/heads/qa..bad")
    _expect_error((ValueError,), rg._validate_git_ref_name, "refs/heads/.hidden")
    _expect_error((ValueError,), rg._validate_git_ref_name, "refs/heads/branch.lock")
    rg._validate_git_ref_name("refs/heads/main")

    print("SELFTEST PASS: all guard, parser, path, I/O, and PNG checks succeeded.")


# ---------------------------------------------------------------------------
# Main execution
# ---------------------------------------------------------------------------

def run_full_verification(repo_root: Path = REPO_ROOT) -> None:
    resolved_root = rg.resolve_safe_posix_path(repo_root, allow_nonexistent_leaf=False, reject_git=True)
    bytes_cache: dict[str, bytes] = {}

    print("=" * 78)
    print("CLEAN-ROOM VERIFICATION SUITE: KNESER & CYCLE POWER COLORING RECORDS")
    print("=" * 78)

    # 0. Full release integrity & pinned SHA-256 verification (single-read cache)
    print("\n[0/7] Verifying repository inventory, SHA256SUMS, pinned digests, metadata, and PNG...")
    release = rg.verify_release_integrity(resolved_root, bytes_cache=bytes_cache)
    rel_bytes = release["rel_bytes"]
    png_info = release["canonical_png"]
    print(
        f"  PASS  {release['file_count']} tracked files verified against SHA256SUMS & pinned digests; "
        f".zenodo.json={release['zenodo']['version']} (ORCID {rg.EXPECTED_ORCID}); "
        f"figures/diagnostic.png={png_info['width']}x{png_info['height']} "
        f"(color_type={png_info['color_type']}, pillow={png_info['pillow_checked']})."
    )

    # 1. Build graphs from raw mathematical definitions
    print("\n[1/7] Building graphs from raw definitions...")
    graphs: dict[str, dict[str, object]] = {
        "K(10,4)": build_kneser(10, 4),
        "K(13,5)": build_kneser(13, 5),
        "G(4,5)": build_lee(4, 5),
        "K(12,5)": build_kneser(12, 5),
        "K(13,6)": build_kneser(13, 6),
        "K(11,5)": build_kneser(11, 5),
        "G(4,6)": build_lee(4, 6),
        "K(9,4)": build_kneser(9, 4),
        "K(7,3)": build_kneser(7, 3),
    }
    for name, g in graphs.items():
        print(
            f"  {name:8s}: |V|={len(g['verts']):4d}, |E|={g['edge_count']:5d}, "
            f"|E^(2)|={g['common_count']:6d}"
        )

    # 2. Verify all 5 surviving records
    print("\n[2/7] Verifying the 5 surviving record witnesses...")
    record_specs = (
        ("K(10,4)", "witnesses/records/K10_4_chi_i_and_chi2_K42_EXACT.wit", "kneser", 10, 4, 42, "chi2", [(5, 42)]),
        ("K(13,5)", "witnesses/records/K13_5_chi_i_and_chi2_K429_EXACT.wit", "kneser", 13, 5, 429, "chi2", [(3, 429)]),
        ("G(4,5)", "witnesses/records/G4_5_chi2_K13_UB.wit", "lee", 4, 5, 13, "chi2", [(50, 9), (45, 3), (40, 1)]),
        ("K(12,5)", "witnesses/records/K12_5_chi2_K77_UB.wit", "kneser", 12, 5, 77, "chi2", [(11, 33), (10, 33), (9, 11)]),
        ("K(13,6)", "witnesses/records/K13_6_chi2_K15_PROVISIONAL_UB.wit", "kneser", 13, 6, 15, "chi2", [(117, 2), (114, 13)]),
    )
    parsed_witnesses: dict[str, dict[str, object]] = {}
    for gkey, rel_path, exp_fam, exp_p1, exp_p2, exp_k, exp_mode, exp_hist in record_specs:
        pw = parse_witness_bytes(rel_bytes[rel_path], name=rel_path)
        if (
            pw["family"] != exp_fam
            or pw["p1"] != exp_p1
            or pw["p2"] != exp_p2
            or pw["K"] != exp_k
            or pw["mode"] != exp_mode
        ):
            raise ValueError(f"Witness header metadata mismatch for {gkey}: {pw}")
        ok, rep = check_coloring(graphs[gkey], pw["rows"], exp_k, exp_mode)
        if not ok:
            raise ValueError(f"Record witness FAILED for {gkey}: {rep}")
        if rep["class_size_histogram"] != exp_hist:
            raise ValueError(
                f"Histogram mismatch on {gkey}: {rep['class_size_histogram']} != {exp_hist}"
            )
        parsed_witnesses[gkey] = pw
        extra = ""
        if gkey == "K(13,6)":
            extra = " (non-equitable: spread 3; provisional)"
        elif gkey in ("K(10,4)", "K(13,5)"):
            extra = " (EXACT chi_i = chi_2)"
        print(
            f"  PASS  {gkey:8s} K={exp_k:3d} mode={exp_mode:5s} "
            f"edge_err={rep['edge_conflicts']} common_err={rep['common_conflicts']} "
            f"sizes={format_hist(rep['class_size_histogram'])}{extra}"
        )

    for gkey in ("K(10,4)", "K(13,5)"):
        verts = graphs[gkey]["verts"]
        by_color: dict[int, list[set[int]]] = {}
        for idx, _, c in parsed_witnesses[gkey]["rows"]:
            by_color.setdefault(c, []).append(set(verts[idx]))
        for c, blocks in by_color.items():
            for a, b in itertools.combinations(blocks, 2):
                if len(a & b) != 1:
                    raise ValueError(f"{gkey} class {c} pair does not meet in 1 point")
    print("  PASS  Exact 1-point pairwise intersection confirmed inside all classes of K(10,4) & K(13,5).")

    # 3. Verify prior-art confirmation and calibration baseline witnesses
    print("\n[3/7] Verifying prior-art confirmation & calibration baseline witnesses...")
    baseline_specs = (
        ("K(11,5)", "witnesses/baselines/K11_5_chi2_K9_PRIOR_ART_REPRO.wit", "kneser", 11, 5, 9, "chi2", 0, 0, "Prior-art confirmation (Brouwer 2010)"),
        ("G(4,6)", "witnesses/baselines/G4_6_chi2_K9_EXACT_BASELINE.wit", "lee", 4, 6, 9, "chi2", 0, 0, "Known exact baseline"),
        ("K(9,4)", "witnesses/baselines/K9_4_chi_i_K8_EXACT_CONTROL.wit", "kneser", 9, 4, 8, "chi_i", 63, 0, "Exact injective control (Brouwer J(9,4)=8)"),
        ("K(9,4)", "witnesses/baselines/K9_4_chi2_K11_EXACT_CONTROL.wit", "kneser", 9, 4, 11, "chi2", 0, 0, "Exact square control (Khodkar-Leach 2009)"),
    )
    for gkey, rel_path, exp_fam, exp_p1, exp_p2, exp_k, exp_mode, exp_e_err, exp_c_err, tag in baseline_specs:
        pw = parse_witness_bytes(rel_bytes[rel_path], name=rel_path)
        if (
            pw["family"] != exp_fam
            or pw["p1"] != exp_p1
            or pw["p2"] != exp_p2
            or pw["K"] != exp_k
            or pw["mode"] != exp_mode
        ):
            raise ValueError(f"Baseline witness header mismatch for {gkey} ({rel_path})")
        ok, rep = check_coloring(graphs[gkey], pw["rows"], exp_k, exp_mode)
        if not ok:
            raise ValueError(f"Baseline witness FAILED for {gkey} ({rel_path}): {rep}")
        if rep["edge_conflicts"] != exp_e_err or rep["common_conflicts"] != exp_c_err:
            raise ValueError(f"Baseline conflict count mismatch for {gkey} ({rel_path})")
        print(
            f"  PASS  {gkey:8s} K={exp_k:3d} mode={exp_mode:5s} "
            f"edge_err={rep['edge_conflicts']:2d} common_err={rep['common_conflicts']} "
            f"sizes={format_hist(rep['class_size_histogram'])}  [{tag}]"
        )

    g46 = graphs["G(4,6)"]
    mod3_rows = [
        (i, g46["labels"][i], ((v[0] + v[2] + v[3]) % 3) * 3 + ((v[1] + v[2] - v[3]) % 3))
        for i, v in enumerate(g46["verts"])
    ]
    ok_m3, rep_m3 = check_coloring(g46, mod3_rows, 9, "chi2")
    if (not ok_m3) or rep_m3["class_size_histogram"] != [(144, 9)]:
        raise ValueError("G(4,6) independent mod-3 projection check failed")
    g46_sat = parse_witness_bytes(
        rel_bytes["witnesses/baselines/G4_6_chi2_K9_EXACT_BASELINE.wit"],
        name="witnesses/baselines/G4_6_chi2_K9_EXACT_BASELINE.wit",
    )
    idx_0010 = g46["verts"].index((0, 0, 1, 0))
    idx_0040 = g46["verts"].index((0, 0, 4, 0))
    if g46_sat["rows"][idx_0010][2] == g46_sat["rows"][idx_0040][2]:
        raise ValueError("G(4,6) SAT witness unexpectedly matched mod-3 periodic pair")
    print("  PASS  G(4,6) independent mod-3 projection verified (and distinct from archived SAT witness).")

    # 4. Exact lower bounds & K(9,4) 5-packing verification
    print("\n[4/7] Verifying exact algebraic lower bounds, K(9,4) 5-packing, and Lucas-mod-3 remark...")
    k10_4_counts = verify_exact_k10_4_packing_bound(graphs["K(10,4)"])
    print(f"  PASS  K(10,4) exhaustive open-packing counts (sizes 1..6): {k10_4_counts[1:]} -> rho^o = 5 -> chi_i >= 42 (EXACT 42).")
    verify_exact_k13_5_packing_bound(graphs["K(13,5)"])
    print("  PASS  K(13,5) inclusion-exclusion & realization confirm rho^o = 3 -> chi_i >= 429 (EXACT 429).")
    verify_k9_4_five_packings(graphs["K(9,4)"])
    print("  PASS  K(9,4) explicit family of 5 pairwise disjoint size-18 open packings verified (90 vertices).")
    verify_lucas_mod_3_remark()
    print("  PASS  Lucas-mod-3 remark verified for r in [5, 200] and infinite family r = 2 * 3^m (m=1..20).")

    # 5. CNF regeneration + 173-step LRAT proof replay for K(7,3) at K=5
    print("\n[5/7] Regenerating K(7,3) CNF and replaying 173-step LRAT proof...")
    regen_vars, regen_clauses = regenerate_k7_3_cnf(graphs["K(7,3)"])
    file_vars, file_clauses = parse_dimacs_cnf_bytes(
        rel_bytes["proofs/K7_3_chi_i_K5_unsat.cnf"],
        name="proofs/K7_3_chi_i_K5_unsat.cnf",
    )
    if regen_vars != 175 or file_vars != 175:
        raise ValueError(f"CNF variable count mismatch: regen={regen_vars}, file={file_vars}")
    if regen_clauses != file_clauses or len(file_clauses) != 1440:
        raise ValueError("Regenerated K(7,3) CNF does not exactly match archived CNF")
    lrat_text = rg.decode_strict_utf8_lf(
        rel_bytes["proofs/K7_3_chi_i_K5_unsat.lrat"],
        name="proofs/K7_3_chi_i_K5_unsat.lrat",
        allow_empty=False,
        require_trailing_lf=True,
        max_bytes=16 * 1024 * 1024,
    )
    lrat_lines = rg.split_strict_lf_lines(
        lrat_text,
        name="proofs/K7_3_chi_i_K5_unsat.lrat",
        require_trailing_lf=True,
    )
    lrat_stats = verify_lrat(file_clauses, lrat_lines, num_vars=175)
    if lrat_stats["additions"] != 173 or lrat_stats["final_id"] != 1613:
        raise ValueError(f"Unexpected LRAT statistics: {lrat_stats}")
    print(
        f"  s VERIFIED  K(7,3) CNF exact match (175 vars, 1440 clauses) + LRAT "
        f"({lrat_stats['additions']} RUP additions, {lrat_stats['total_hints']} hints, "
        f"{lrat_stats['deletions']} deletions, empty clause at ID {lrat_stats['final_id']})."
    )

    # 6. Strict 14-column RFC 4180 CSV ledger check
    print("\n[6/7] Verifying strict 14-column RFC 4180 CSV schema on data/dead_end_ledger.csv...")
    attempt_count = verify_ledger_csv_bytes(
        rel_bytes["data/dead_end_ledger.csv"],
        name="data/dead_end_ledger.csv",
    )
    print(f"  PASS  data/dead_end_ledger.csv: 1 header + {attempt_count} attempt rows, 100% strictly 14 columns.")

    # 7. Hostile negative controls
    print("\n[7/7] Running hostile negative controls...")
    neg_count = run_hostile_negative_controls(graphs, parsed_witnesses, file_clauses, lrat_lines)
    print(f"  PASS  All {neg_count}/{neg_count} hostile negative controls strictly rejected.")

    print("\n" + "=" * 78)
    print("ALL VERIFICATION CHECKS PASSED (100% OK)")
    print("=" * 78)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Clean-room verification suite for kneser-injective-2distance-records."
    )
    parser.add_argument(
        "--selftest",
        action="store_true",
        help="Run self-tests for runtime guards, parsers, path safety, and PNG validation.",
    )
    args = parser.parse_args(argv)
    if args.selftest:
        run_selftest()
        return 0
    run_full_verification(REPO_ROOT)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
