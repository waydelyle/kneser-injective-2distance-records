#!/usr/bin/env python3
"""
Generate publication-grade 4-panel diagnostic figure (figures/diagnostic.png)
for the five surviving injective and 2-distance coloring records.

Uses pure Python stdlib + macOS QuickLook (qlmanage) SVG rasterization +
pure-Python lossless PNG re-encoding (RGB/palette + zlib level 9) to produce
a crisp high-resolution PNG under 200 KB.
Strictly zero Unicode em/en dashes.
"""

import html
from pathlib import Path
import struct
import subprocess
import tempfile
import xml.etree.ElementTree as ET
import zlib


def build_svg() -> str:
    W, H = 1400, 1020
    # Use square 1400x1400 SVG canvas so macOS qlmanage renders full width
    # without aspect-ratio clipping; post-processor crops cleanly to 1400x1020.
    parts = []
    parts.append(f'''<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{W}" viewBox="0 0 {W} {W}">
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
  <rect class="bg" x="0" y="0" width="{W}" height="{W}"/>

  <!-- Header -->
  <text class="title" x="30" y="38">Five Surviving Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers</text>
  <text class="subtitle" x="30" y="62">Exact values (=) vs. verified upper bounds (&lt;=). Claim K(11, 5) &lt;= 9 is withdrawn as prior art (Brouwer 2010; Brouwer &amp; Etzion 2011).</text>
  <line x1="30" y1="76" x2="1370" y2="76" stroke="#cbd5e1" stroke-width="1.2"/>
''')

    # ------------------------------------------------------------------
    # PANEL A: Five Surviving Records - Bounds & Baselines Comparison
    # ------------------------------------------------------------------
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

    # 5 rows in Panel A: each row shows a horizontal track from x=210 to x=595
    # Positions computed smoothly on log-shifted or piecewise-linear scale so markers never collide
    rows_a = [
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
    ]

    for idx, r in enumerate(rows_a):
        y0 = 182 + idx * 66
        ym = y0 + 26
        parts.append(f'  <rect class="subbox" x="48" y="{y0}" width="624" height="58"/>')
        parts.append(f'  <text class="label" x="60" y="{y0 + 20}">{html.escape(r["name"])}</text>')
        # Badge
        bw = 74 if r["badge"] != "PROVISIONAL" else 88
        parts.append(f'  <rect x="60" y="{y0 + 27}" width="{bw}" height="18" rx="4" fill="{r["badge_bg"]}"/>')
        parts.append(f'  <text x="{60 + bw/2:.1f}" y="{y0 + 40}" text-anchor="middle" font-family="Helvetica Neue, Arial, sans-serif" font-size="10" font-weight="700" fill="{r["badge_fg"]}">{html.escape(r["badge"])}</text>')

        # Track line
        x_left = 215
        x_right = 585
        parts.append(f'  <line x1="{x_left}" y1="{ym}" x2="{x_right}" y2="{ym}" stroke="#cbd5e1" stroke-width="3" stroke-linecap="round"/>')

        # Highlight gap between LB and witness
        wx = r["wit"][1]
        if wx > x_left:
            col_bar = "#93c5fd" if r["wit"][2] == "ub" else "#fcd34d"
            parts.append(f'  <line x1="{x_left}" y1="{ym}" x2="{wx}" y2="{ym}" stroke="{col_bar}" stroke-width="5"/>')

        # LB marker
        lx = r["lb"][1]
        if r["wit"][2] != "exact":
            parts.append(f'  <rect x="{lx - 5}" y="{ym - 5}" width="10" height="10" fill="#64748b"/>')
            parts.append(f'  <text class="tiny" x="{lx}" y="{ym - 11}" text-anchor="middle">LB {html.escape(r["lb"][0])}</text>')

        # Ref marker
        rx = r["ref"][1]
        parts.append(f'  <circle cx="{rx}" cy="{ym}" r="5.5" fill="#ffffff" stroke="#475569" stroke-width="2"/>')
        parts.append(f'  <text class="tiny" x="{rx}" y="{ym - 11}" text-anchor="middle">{html.escape(r["ref"][0])}</text>')

        # DSATUR marker
        dx = r["dsatur"][1]
        parts.append(f'  <polygon points="{dx},{ym - 6} {dx + 6},{ym + 5} {dx - 6},{ym + 5}" fill="#7c3aed"/>')
        parts.append(f'  <text class="tiny" x="{dx}" y="{ym - 11}" text-anchor="middle">DSATUR {html.escape(r["dsatur"][0])}</text>')

        # Witness marker
        if r["wit"][2] == "exact":
            parts.append(f'  <circle cx="{wx}" cy="{ym}" r="7" fill="#059669" stroke="#ffffff" stroke-width="1.5"/>')
            parts.append(f'  <text class="val" x="{wx + 12}" y="{ym - 10}" style="fill:#065f46">LB = Exact {html.escape(r["lb"][0])}</text>')
        elif r["wit"][2] == "ub":
            parts.append(f'  <polygon points="{wx},{ym - 7} {wx + 7},{ym} {wx},{ym + 7} {wx - 7},{ym}" fill="#2563eb" stroke="#ffffff" stroke-width="1.2"/>')
            parts.append(f'  <text class="val" x="{wx}" y="{ym - 11}" text-anchor="middle" style="fill:#1d4ed8">{html.escape(r["wit"][0])}</text>')
        else:
            parts.append(f'  <polygon points="{wx},{ym - 7} {wx + 7},{ym} {wx},{ym + 7} {wx - 7},{ym}" fill="#d97706" stroke="#ffffff" stroke-width="1.2"/>')
            parts.append(f'  <text class="val" x="{wx}" y="{ym - 11}" text-anchor="middle" style="fill:#b45309">{html.escape(r["wit"][0])}</text>')

        # Bottom note under track
        parts.append(f'  <text class="tiny" x="215" y="{y0 + 50}">{html.escape(r["note"])}</text>')

    # ------------------------------------------------------------------
    # PANEL B: K(13, 6) <= 15 Class-Size Profile (Non-Equitable!)
    # ------------------------------------------------------------------
    parts.append('''
  <rect class="panel" x="710" y="92" width="660" height="430" rx="10"/>
  <text class="ptitle" x="730" y="120">B. K(13, 6) &lt;= 15 Color-Class Sizes (Provisional UB, |V| = 1,716)</text>
  <text class="small" x="730" y="140">Exact verified histogram: 2 classes of 117 and 13 classes of 114 (non-equitable; spread = 3)</text>
''')

    # Bar chart area: x=775..1335, y=180..410 (y-axis from 100 to 122)
    bx0, bx1 = 780, 1335
    by_top, by_bot = 185, 405
    ymin, ymax = 100, 122

    def map_y_b(val):
        return by_bot - (val - ymin) / (ymax - ymin) * (by_bot - by_top)

    for tick in (100, 105, 110, 115, 120):
        ty = map_y_b(tick)
        parts.append(f'  <line class="grid" x1="{bx0}" y1="{ty:.1f}" x2="{bx1}" y2="{ty:.1f}"/>')
        parts.append(f'  <text class="tiny" x="{bx0 - 8}" y="{ty + 4:.1f}" text-anchor="end">{tick}</text>')

    parts.append(f'  <line class="axis" x1="{bx0}" y1="{by_top}" x2="{bx0}" y2="{by_bot}"/>')
    parts.append(f'  <line class="axis" x1="{bx0}" y1="{by_bot}" x2="{bx1}" y2="{by_bot}"/>')
    parts.append(f'  <text class="small" x="742" y="295" text-anchor="middle" transform="rotate(-90 742 295)">Vertices per color class</text>')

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
            parts.append(f'  <text class="tiny" x="{x + bw/2:.1f}" y="{y - 5:.1f}" text-anchor="middle" style="font-weight:700; fill:#92400e">{sz}</text>')
        elif i in (2, 14):
            parts.append(f'  <text class="tiny" x="{x + bw/2:.1f}" y="{y + 15:.1f}" text-anchor="middle" style="font-weight:700; fill:#ffffff">{sz}</text>')
        parts.append(f'  <text class="tiny" x="{x + bw/2:.1f}" y="{by_bot + 16}" text-anchor="middle">c{i}</text>')

    # Mean line at 114.4
    mean_y = map_y_b(1716 / 15.0)
    parts.append(f'  <line x1="{bx0}" y1="{mean_y:.1f}" x2="{bx1}" y2="{mean_y:.1f}" stroke="#dc2626" stroke-width="1.5" stroke-dasharray="6,4"/>')
    parts.append(f'  <text class="tiny" x="{bx1 - 4}" y="{mean_y - 8:.1f}" text-anchor="end" style="font-weight:700; fill:#dc2626">Mean = 114.4 (equitable sizes would be 114 and 115)</text>')

    # Callout box under Panel B chart
    parts.append('''
  <rect class="subbox" x="730" y="438" width="620" height="68"/>
  <text class="val" x="745" y="458" style="fill:#92400e">Provisional Upper Bound Disclosure (chi_2(K(13, 6)) &lt;= 15)</text>
  <text class="small" x="745" y="476">Improves on Kang-Kaul (2020) UB 18 and DSATUR 20 via (Z_13 x| Z_3)-equivariant SAT.</text>
  <text class="small" x="745" y="494">Provisional pending inspection of Brouwer &amp; Etzion (2011) unposted J(14, 7) 15-partition &amp; unread papers.</text>
''')

    # ------------------------------------------------------------------
    # PANEL C: C_5^4 <= 13 and K(12, 5) <= 77 Witness Distributions
    # ------------------------------------------------------------------
    parts.append('''
  <rect class="panel" x="30" y="542" width="660" height="430" rx="10"/>
  <text class="ptitle" x="50" y="570">C. Upper-Bound Witness Profiles: C_5^4 &lt;= 13 and K(12, 5) &lt;= 77</text>
  <text class="small" x="50" y="590">Both are verified upper bounds (&lt;=), not exact equalities; class sizes verified 100%</text>
''')

    # Left sub-chart: C_5^4 <= 13 (13 bars: 50x9, 45x3, 40x1)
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
            parts.append(f'  <text class="tiny" x="{x + bw/2:.1f}" y="{y - 4:.1f}" text-anchor="middle" font-weight="700">{sz}</text>')
        if i % 2 == 0:
            parts.append(f'  <text class="tiny" x="{x + bw/2:.1f}" y="{cy_bot + 14}" text-anchor="middle">{i}</text>')

    parts.append('''
  <text class="tiny" x="208" y="902" text-anchor="middle">Color index (0 to 12)</text>
  <text class="tiny" x="62" y="924">Range: chi_2(C_5^4) in {11, 12, 13}</text>
  <text class="tiny" x="62" y="940">DSATUR: 17 | Abiad et al. Table 2d: 30m timeout</text>
''')

    # Right sub-chart: K(12, 5) <= 77 histogram (sizes 11: 33, 10: 33, 9: 11)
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

    k12_5_bars = [("Size 11", 33, "#0d9488"), ("Size 10", 33, "#14b8a6"), ("Size 9", 11, "#5eead4")]
    for i, (lbl, cnt, col) in enumerate(k12_5_bars):
        x = kx0 + 20 + i * 68
        bw = 46
        y = ky_bot - (cnt / 38.0) * (ky_bot - ky_top)
        bh = ky_bot - y
        parts.append(f'  <rect x="{x}" y="{y:.1f}" width="{bw}" height="{bh:.1f}" rx="4" fill="{col}"/>')
        parts.append(f'  <text class="val" x="{x + bw/2:.1f}" y="{y - 6:.1f}" text-anchor="middle">{cnt}</text>')
        parts.append(f'  <text class="tiny" x="{x + bw/2:.1f}" y="{ky_bot + 16}" text-anchor="middle">{lbl}</text>')

    parts.append('''
  <text class="tiny" x="539" y="902" text-anchor="middle">Number of color classes by size</text>
  <text class="tiny" x="396" y="924">LB = 66 (A(12,6,5)=12) | DSATUR = 84 (-7)</text>
  <text class="tiny" x="396" y="940">Kim-Park (2016) Cor. 3.4(i): UB 256</text>
''')

    # ------------------------------------------------------------------
    # PANEL D: K(3r - 2, r) Exact Resolutions & Elementary Lucas Remark
    # ------------------------------------------------------------------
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

    fam_rows = [
        ("K(10, 4) [r=4]", "210", "5", "chi_i = chi_2 = 42 (EXACT)", "YES (42 x 5)", "#d1fae5", "#065f46"),
        ("K(13, 5) [r=5]", "1,287", "3", "chi_i = chi_2 = 429 (EXACT)", "YES (429 x 3)", "#d1fae5", "#065f46"),
        ("K(16, 6) [r=6]", "8,008", "3", "chi_i >= 2,670 (chi_2 open)", "NO (1 mod 3)", "#fee2e2", "#991b1b"),
        ("r = 2 * 3^m", "1 mod 3", "3", "chi_i >= ceil(|V|/3)", "NO (infinitely many)", "#fee2e2", "#991b1b"),
    ]
    for i, (gname, vstr, rho, valstr, perf, bg, fg) in enumerate(fam_rows):
        ry = 640 + i * 38
        parts.append(f'  <rect class="subbox" x="730" y="{ry}" width="620" height="33"/>')
        parts.append(f'  <text class="label" x="742" y="{ry + 21}">{html.escape(gname)}</text>')
        parts.append(f'  <text class="small" x="838" y="{ry + 21}">{html.escape(vstr)}</text>')
        parts.append(f'  <text class="small" x="920" y="{ry + 21}">{html.escape(rho)}</text>')
        parts.append(f'  <text class="val" x="975" y="{ry + 21}">{html.escape(valstr)}</text>')
        parts.append(f'  <rect x="1180" y="{ry + 6}" width="158" height="21" rx="4" fill="{bg}"/>')
        parts.append(f'  <text x="1259" y="{ry + 20}" text-anchor="middle" font-family="Helvetica Neue, Arial, sans-serif" font-size="11" font-weight="700" fill="{fg}">{html.escape(perf)}</text>')

    # Elementary remark box + verification receipt box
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


def compress_png_lossless(src_png: Path, dst_png: Path, crop_height: int = 1020) -> None:
    """
    Read an 8-bit RGBA/RGB PNG from qlmanage, crop vertically to crop_height,
    quantize smoothly to a 256-color indexed palette PNG (color_type=3) with
    zlib level 9 for crisp vector graphics well under 200 KB.
    """
    from collections import Counter

    data = src_png.read_bytes()
    assert data[:8] == b"\x89PNG\r\n\x1a\n"
    pos = 8
    width = height = bit_depth = color_type = None
    idat_chunks = []
    while pos < len(data):
        length = struct.unpack(">I", data[pos:pos + 4])[0]
        ctype = data[pos + 4:pos + 8]
        cdata = data[pos + 8:pos + 8 + length]
        pos += 12 + length
        if ctype == b"IHDR":
            width, height, bit_depth, color_type, comp, filt, interlace = struct.unpack(">IIBBBBB", cdata)
            assert bit_depth == 8 and interlace == 0
        elif ctype == b"IDAT":
            idat_chunks.append(cdata)
        elif ctype == b"IEND":
            break

    raw = zlib.decompress(b"".join(idat_chunks))
    bpp = 4 if color_type == 6 else (3 if color_type == 2 else None)
    assert bpp in (3, 4), f"Unsupported PNG color type {color_type}"
    stride = width * bpp

    def paeth(a, b, c):
        p = a + b - c
        pa, pb, pc = abs(p - a), abs(p - b), abs(p - c)
        if pa <= pb and pa <= pc:
            return a
        return b if pb <= pc else c

    out_h = min(height, crop_height)
    rows = []
    prev = bytearray(stride)
    offset = 0
    for y in range(out_h):
        ftype = raw[offset]
        offset += 1
        line = bytearray(raw[offset:offset + stride])
        offset += stride
        if ftype == 1:
            for i in range(bpp, stride):
                line[i] = (line[i] + line[i - bpp]) & 0xFF
        elif ftype == 2:
            for i in range(stride):
                line[i] = (line[i] + prev[i]) & 0xFF
        elif ftype == 3:
            for i in range(stride):
                a = line[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + ((a + prev[i]) >> 1)) & 0xFF
        elif ftype == 4:
            for i in range(stride):
                a = line[i - bpp] if i >= bpp else 0
                b = prev[i]
                c = prev[i - bpp] if i >= bpp else 0
                line[i] = (line[i] + paeth(a, b, c)) & 0xFF
        elif ftype != 0:
            raise ValueError(f"Unknown PNG filter {ftype}")
        rows.append(line)
        prev = line

    # Convert scanlines to flat RGB tuples (composited on white) and count quantized colors
    rgb_lines = []
    color_counts = Counter()
    for line in rows:
        pts = []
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

    # Build crisp 256-color palette: keep top 220 exact colors + 36 grayscale ramp levels
    palette = []
    pal_set = set()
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

    color_to_idx = {c: i for i, c in enumerate(palette)}

    def nearest_idx(rgb):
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

    # Encode indexed scanlines with filter type 0 (None) + zlib level 9
    encoded = bytearray()
    for pts in rgb_lines:
        encoded.append(0)
        encoded.extend(nearest_idx(c) for c in pts)

    comp_data = zlib.compress(bytes(encoded), level=9)
    plte_bytes = bytearray()
    for r, g, b in palette:
        plte_bytes.extend((r, g, b))

    def make_chunk(ctype: bytes, payload: bytes) -> bytes:
        return (
            struct.pack(">I", len(payload))
            + ctype
            + payload
            + struct.pack(">I", zlib.crc32(ctype + payload) & 0xFFFFFFFF)
        )

    ihdr = struct.pack(">IIBBBBB", width, out_h, 8, 3, 0, 0, 0)
    png_bytes = (
        b"\x89PNG\r\n\x1a\n"
        + make_chunk(b"IHDR", ihdr)
        + make_chunk(b"PLTE", bytes(plte_bytes))
        + make_chunk(b"IDAT", comp_data)
        + make_chunk(b"IEND", b"")
    )
    dst_png.write_bytes(png_bytes)


def main():
    out_dir = Path(__file__).resolve().parent
    out_png = out_dir / "diagnostic.png"
    svg_text = build_svg()
    assert "\u2013" not in svg_text and "\u2014" not in svg_text, "Em/en dash detected in SVG"
    ET.fromstring(svg_text)  # Strict XML well-formedness check

    with tempfile.TemporaryDirectory() as tmpdir:
        tmp = Path(tmpdir)
        svg_path = tmp / "diagnostic.svg"
        svg_path.write_text(svg_text, encoding="utf-8")
        subprocess.run(
            ["qlmanage", "-t", "-s", "1400", "-o", str(tmp), str(svg_path)],
            check=True,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
        )
        raw_png = tmp / "diagnostic.svg.png"
        assert raw_png.exists(), "qlmanage failed to render diagnostic.svg.png"
        compress_png_lossless(raw_png, out_png)

    size_kb = out_png.stat().st_size / 1024.0
    print(f"Generated {out_png} ({out_png.stat().st_size} bytes = {size_kb:.1f} KB)")
    assert out_png.stat().st_size <= 200 * 1024, f"PNG exceeds 200 KB: {size_kb:.1f} KB"


if __name__ == "__main__":
    main()
