# Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers

**Author:** Wayde Lyle, Independent (Isle of Man) | ORCID: [0009-0002-3379-4540](https://orcid.org/0009-0002-3379-4540) | GitHub: [@waydelyle](https://github.com/waydelyle)

This repository provides explicit, independently verifiable coloring witnesses, exact packing lower-bound checks, an LRAT unsatisfiability certificate, and a zero-dependency Python verification suite for **five surviving injective and 2-distance coloring records** on Kneser graphs $K(n, r)$ and 4-dimensional toroidal cycle powers $G(d, q) = C_q^{\square d}$, together with a clearly separated prior-art confirmation for $K(11, 5)$ and exact calibration baselines.

![Summary diagnostic figure of the five surviving records](figures/diagnostic.png)

---

## Five Surviving Records

All five witnesses below are verified from raw subset/tuple definitions with zero edge conflicts and zero common-neighbor conflicts. Notice the strict distinction between **exact equalities (`=`)** and **upper bounds (`<=`)**.

| # | Graph | Family | $\|V\|$ | Parameter | Baseline / Context | Verified Result | Class-Size Distribution | Status | Witness File |
| :-: | :--- | :--- | --: | :---: | :--- | :---: | :--- | :--- | :--- |
| 1 | $K(10, 4)$ | Kneser | 210 | $\chi_i, \chi_2$ | Brooks $\le 129$ (DSATUR 48); answers $r=4$ of Bresar et al. (2025) Sec. 6 | **$= 42$ (EXACT)** | $5 \times 42$ | **Exact record** (perfect injectively colorable) | [`K10_4_chi_i_and_chi2_K42_EXACT.wit`](witnesses/records/K10_4_chi_i_and_chi2_K42_EXACT.wit) |
| 2 | $K(13, 5)$ | Kneser | 1,287 | $\chi_i, \chi_2$ | Brooks $\le 936$ (DSATUR 445); answers $r=5$ of Bresar et al. (2025) Sec. 6 | **$= 429$ (EXACT)** | $3 \times 429$ | **Exact record** (perfect injectively colorable) | [`K13_5_chi_i_and_chi2_K429_EXACT.wit`](witnesses/records/K13_5_chi_i_and_chi2_K429_EXACT.wit) |
| 3 | $C_5^{\square 4} = G(4, 5)$ | 4D Lee | 625 | $\chi_2$ | LB $11$, 30-min timeout in Abiad et al. (2025) Table 2d; DSATUR 17 | **$\le 13$** | $50 \times 9, 45 \times 3, 40 \times 1$ | **First explicit UB located** (in $\{11, 12, 13\}$) | [`G4_5_chi2_K13_UB.wit`](witnesses/records/G4_5_chi2_K13_UB.wit) |
| 4 | $K(12, 5)$ | Kneser | 792 | $\chi_2$ | LB $66$; Kim-Park (2016) Cor. 3.4(i) $\le 256$; DSATUR 84 | **$\le 77$** | $11 \times 33, 10 \times 33, 9 \times 11$ | **New UB** (improves over DSATUR 84 by 7; unread caveat) | [`K12_5_chi2_K77_UB.wit`](witnesses/records/K12_5_chi2_K77_UB.wit) |
| 5 | $K(13, 6)$ | Odd $O_7$ | 1,716 | $\chi_2$ | LB $10$; Kang-Kaul (2020) $\le 18$; DSATUR 20 | **$\le 15$** | $117 \times 2, 114 \times 13$ | **Provisional UB** (see Brouwer-Etzion & unread caveats) | [`K13_6_chi2_K15_PROVISIONAL_UB.wit`](witnesses/records/K13_6_chi2_K15_PROVISIONAL_UB.wit) |

- **Elementary Lucas-mod-3 Remark:** Combining $\rho^o(K(3r - 2, r)) = 3$ for all $r \ge 5$ (Bresar et al., 2025) with Lucas's theorem modulo $3$ shows that $K(3r - 2, r)$ is not perfect injectively colorable whenever $3 \nmid \binom{3r-2}{r}$. In particular, this holds for the infinite family $r = 2 \cdot 3^m$ ($m \ge 1$), beginning at $r = 6$ ($K(16, 6)$, $\binom{16}{6} = 8008 \equiv 1 \pmod 3$, giving $\chi_i(K(16, 6)) \ge 2670$).

---

## Prior-Art Verification and Known Baselines (Not Claimed as New Records)

The following witnesses and proofs are archived strictly as prior-art confirmations and calibration controls.

| Graph | Family | $\|V\|$ | Parameter | Value | Role / Attribution | File |
| :--- | :--- | --: | :---: | :---: | :--- | :--- |
| $K(11, 5)$ | Odd $O_6$ | 462 | $\chi_2$ | $\le 9$ | **WITHDRAWN AS A NEW RECORD (Prior-Art Confirmation):** A valid 9-coloring of $K^2(11, 5)$ has been public since 2010-03-22 in Brouwer's `part11.5/e.pk` and Brouwer & Etzion (2011, DOI `10.3934/amc.2011.5.417`), via the folded Johnson graph equivalence with $J(12, 6)$. Hanyu Yang (2026-12-26, DOI `10.5281/zenodo.25651404`, unrefereed, unverified here) claims $\chi(J(11, 5)) = 9$. | [`K11_5_chi2_K9_PRIOR_ART_REPRO.wit`](witnesses/baselines/K11_5_chi2_K9_PRIOR_ART_REPRO.wit) |
| $C_6^{\square 4} = G(4, 6)$ | 4D Lee | 1,296 | $\chi_2$ | $= 9$ | **Known Exact Baseline:** Also follows from coordinate-wise reduction modulo 3 to $G(4, 3) = H(4, 3)$; the archived SAT witness is independently valid and not itself mod-3 periodic. | [`G4_6_chi2_K9_EXACT_BASELINE.wit`](witnesses/baselines/G4_6_chi2_K9_EXACT_BASELINE.wit) |
| $K(9, 4)$ | Odd $O_5$ | 126 | $\chi_i$ | $= 8$ | **Exact Confirmation:** Matches Brouwer's Johnson table $\chi(J(9, 4)) = 8$. Exhaustive clique enumeration over all 2,520 maximum size-18 open packings shows the maximum number of pairwise disjoint size-18 open packings is **5** (18,144 families; 0 of size 6 or 7), confirming $K(9, 4)$ is not perfect injectively colorable. | [`K9_4_chi_i_K8_EXACT_CONTROL.wit`](witnesses/baselines/K9_4_chi_i_K8_EXACT_CONTROL.wit) |
| $K(9, 4)$ | Odd $O_5$ | 126 | $\chi_2$ | $= 11$ | **Exact Calibration Control:** Reproduces Kim & Nakprasit (2004) and Khodkar & Leach (2009). | [`K9_4_chi2_K11_EXACT_CONTROL.wit`](witnesses/baselines/K9_4_chi2_K11_EXACT_CONTROL.wit) |
| $K(7, 3)$ | Odd $O_4$ | 35 | $\chi_i$ | $> 5$ | **Certified UNSAT Proof:** DIMACS CNF (175 vars, 1,440 clauses) + 173-step ASCII LRAT refutation proving $\chi_i(K(7, 3)) \ge 6$ (exact value 6). | [`K7_3_chi_i_K5_unsat.lrat`](proofs/K7_3_chi_i_K5_unsat.lrat) |

---

## Mandatory Disclosures and Literature-Scope Caveats

1. **Unread Paywalled Papers:** The following cited papers could not be read in full due to publisher access restrictions, and their exact constants or small-$n$ tables should be checked directly before treating the upper bounds as globally uncontested:
   - **Shao, Averbakh, and Solis-Oba (2017)**, *Discrete Applied Mathematics* 220, DOI `10.1016/j.dam.2017.01.003` (bounds the square of general Kneser graphs; highest-priority unread reference for $K(12, 5)$ and $K(13, 6)$).
   - **Kang (2018)**, *Discrete Mathematics* 341, DOI `10.1016/j.disc.2017.08.008` (reports $5k/2 + c$ upper bounds on $K^2(2k+1, k)$).
   - **Cycle-product paper (2016)**, *Bulletin of the Malaysian Mathematical Sciences Society*, DOI `10.1007/s40840-016-0397-0` (relevant to $C_5^{\square 4}$).
   - Formulas from **Kang and Kaul (2020)** (`10.1016/j.disc.2019.111630`) and **Kim and Kim (2011)** were verified from published abstracts and secondary citations.
2. **Provisional Status of $K(13, 6) \le 15$:** By the folded Johnson graph equivalence, any complement-closed 15-coloring of $J(14, 7)$ gives a 15-coloring of $K^2(13, 6)$. Brouwer and Etzion (2011) list an unposted 15-class partition of $J(14, 7)$ with all-even class sizes $(292, 292, 280, 280, 272, 272, 242^{\times 7}, 48, 2)$. None of the four publicly posted `part14.7` files on Brouwer's website is complement-closed, and the unposted 15-class partition has not been inspected here. Accordingly, $K(13, 6) \le 15$ is designated **provisional**.
3. **Kim-Park Conjecture Scope:** Kim and Park (2014, `arXiv:1305.2567`) conjecture $\chi(K^2(2k+1, k)) \le 2k + 2$ only for sufficiently large $k \ge k_0$ with $k_0$ unspecified; it makes no assertion at $k = 5$ or $k = 6$.
4. **Search Scope:** Literature checks covered arXiv, Crossref, zbMATH, OEIS, Zenodo, and Brouwer's public tables. Absence of an earlier bound in these sources is not a proof of global priority.

---

## Quick Verification

Requires only Python 3 (standard library only, no third-party packages):

```bash
# Run full clean-room verification (all 9 witnesses, exact lower bounds,
# Lucas-mod-3 check, K(9,4) 5-packing verification, 173-step LRAT checker,
# 14-column CSV ledger check, and 14 hostile negative controls)
python3 verification/verify_all.py

# Verify SHA-256 checksums of all repository files
shasum -a 256 -c SHA256SUMS
```

---

## Repository Structure

```text
.
├── README.md
├── LICENSE
├── SHA256SUMS
├── .zenodo.json
├── paper/
│   └── MANUSCRIPT.md
├── data/
│   └── dead_end_ledger.csv
├── figures/
│   ├── diagnostic.png
│   └── generate_figure.py
├── proofs/
│   ├── K7_3_chi_i_K5_unsat.cnf
│   └── K7_3_chi_i_K5_unsat.lrat
├── verification/
│   └── verify_all.py
└── witnesses/
    ├── records/
    │   ├── K10_4_chi_i_and_chi2_K42_EXACT.wit
    │   ├── K13_5_chi_i_and_chi2_K429_EXACT.wit
    │   ├── G4_5_chi2_K13_UB.wit
    │   ├── K12_5_chi2_K77_UB.wit
    │   └── K13_6_chi2_K15_PROVISIONAL_UB.wit
    └── baselines/
        ├── K11_5_chi2_K9_PRIOR_ART_REPRO.wit
        ├── G4_6_chi2_K9_EXACT_BASELINE.wit
        ├── K9_4_chi_i_K8_EXACT_CONTROL.wit
        └── K9_4_chi2_K11_EXACT_CONTROL.wit
```

---

## Citation

```bibtex
@misc{lyle2026kneser,
  author       = {Lyle, Wayde},
  title        = {Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers: Exact Values for K(10, 4) and K(13, 5) and New Upper Bounds for K(12, 5), K(13, 6), and C\_5\^{}4},
  year         = {2026},
  howpublished = {GitHub repository},
  url          = {https://github.com/waydelyle/kneser-injective-2distance-records}
}
```
