# Injective and 2-Distance Coloring Records on Kneser Graphs and Cycle Powers: Exact Values for $K(10, 4)$ and $K(13, 5)$ and New Upper Bounds for $K(12, 5)$, $K(13, 6)$, and $C_5^{\square 4}$

**Wayde Lyle**
Independent (Isle of Man)
ORCID: `0009-0002-3379-4540`
Repository: `https://github.com/waydelyle/kneser-injective-2distance-records`

---

## Abstract

We construct and independently verify five surviving injective and 2-distance coloring records across Kneser graphs $K(n, r)$ and 4-dimensional toroidal cycle powers $G(d, q) = C_q^{\square d}$:

1. **Exact value $\chi_i(K(10, 4)) = \chi_2(K(10, 4)) = 42$**, answering the $r = 4$ case of the open question on perfect injective colorability of $K(3r - 2, r)$ posed by Bresar, Klavzar, Samadi, and Yero (*Graphs and Combinatorics*, 2025; arXiv:2409.08856, Section 6).
2. **Exact value $\chi_i(K(13, 5)) = \chi_2(K(13, 5)) = 429$**, answering the $r = 5$ case of the same question.
3. **Upper bound $\chi_2(C_5^{\square 4}) \le 13$**, the first explicit upper bound located in searched literature for $G(4, 5)$, where Table 2d of Abiad, Neri, and Reijnders (2025; arXiv:2404.14839) records a 30-minute solver timeout alongside lower bound $11$.
4. **Upper bound $\chi_2(K(12, 5)) \le 77$**, improving on both Kim and Park (2016, Corollary 3.4(i), bound 256) and a simple greedy/DSATUR heuristic baseline of $84$ by $7$ colors, against the constant-weight lower bound $66$.
5. **Provisional upper bound $\chi_2(K(13, 6)) \le 15$**, with class-size distribution $[117^{\times 2}, 114^{\times 13}]$ (improving on Kang and Kaul 2020's bound $18$ and DSATUR $20$), explicitly marked provisional pending inspection of an unposted 15-class partition of $J(14, 7)$ listed by Brouwer and Etzion (2011) and unreadable paywalled references.

As an elementary remark, combining $\rho^o(K(3r - 2, r)) = 3$ for $r \ge 5$ with Lucas's theorem modulo $3$ proves that $K(3r - 2, r)$ is not perfect injectively colorable for infinitely many $r \ge 5$, explicitly including the infinite family $r = 2 \cdot 3^m$ ($m \ge 1$).

Finally, we explicitly **withdraw** $\chi_2(K(11, 5)) \le 9$ as a new record: although independently rediscovered via two disjoint Mathieu Witt Steiner systems $S(4, 5, 11)$ plus SAT, a valid 9-coloring of $K^2(11, 5)$ has been publicly available since 2010 in Brouwer's `part11.5/e.pk` and Brouwer and Etzion (2011). We archive it strictly in a Prior-Art Verification section alongside exact controls for $K(9, 4)$, $K(7, 3)$ (with a verified 173-step LRAT refutation at $K = 5$), and $G(4, 6) = C_6^{\square 4}$.

---

## 1. Definitions and Notation

Let $G = (V, E)$ be a finite simple graph.

- An **injective $k$-coloring** of $G$ is a mapping $c : V \to \{0, \dots, k - 1\}$ such that any two distinct vertices sharing a common neighbor receive distinct colors; equivalently, $c$ is a proper vertex coloring of the **common-neighbor graph** $G^{(2)}$ whose edges connect pairs at walk-distance $2$. The minimum such $k$ is the **injective chromatic number** $\chi_i(G)$.
- A **2-distance $k$-coloring** (or **square coloring**) of $G$ is a proper vertex coloring of the **graph square** $G^2$, meaning any two distinct vertices at shortest-path distance $1$ or $2$ receive distinct colors. The minimum such $k$ is $\chi_2(G) = \chi(G^2)$.
- Clearly $\chi_i(G) \le \chi_2(G)$ for every graph $G$. All Kneser graphs $K(n, r)$ with $n < 3r$ and all toroidal cycle powers $C_q^{\square d}$ with $q \ge 4$ studied here are triangle-free, so the edge set $E(G)$ and the common-neighbor edge set $E(G^{(2)})$ are disjoint, and $E(G^2) = E(G) \cup E(G^{(2)})$.
- An **open packing** of $G$ is an independent set in $G^{(2)}$; its maximum size is the **open packing number** $\rho^o(G)$. A graph $G$ is **perfect injectively colorable** (Bresar et al., 2025) if $\chi_i(G) = |V(G)| / \rho^o(G)$, i.e., $V(G)$ admits a partition into maximum open packings.

For the **Kneser graph** $K(n, r)$ ($n > 2r$), vertices are the $\binom{n}{r}$ subsets of $\{0, \dots, n - 1\}$ of size $r$, and two vertices $A, B$ are adjacent iff $A \cap B = \emptyset$. Two distinct vertices $A, B$ share a common neighbor $C$ iff there exists an $r$-subset $C$ disjoint from $A \cup B$, which holds iff
$$|A \cup B| \le n - r \iff |A \cap B| \ge 3r - n.$$
In particular:
- For **odd graphs** $O_{k+1} = K(2k + 1, k)$, two vertices share a common neighbor iff $|A \cap B| = k - 1$, so $K(2k + 1, k)^{(2)} \cong J(2k + 1, k)$ (the Johnson graph). Moreover, $K^2(2k + 1, k)$ is isomorphic to the **folded Johnson graph** obtained from $J(2k + 2, k + 1)$ by identifying complementary $(k+1)$-subsets via $A \mapsto \{A \cup \{\infty\}, (\{0, \dots, 2k\} \cup \{\infty\}) \setminus (A \cup \{\infty\})\}$.
- For the family **$K(3r - 2, r)$** ($r \ge 3$), two distinct vertices share a common neighbor iff $|A \cap B| \ge 2$. Therefore, an open packing in $K(3r - 2, r)$ is precisely a constant-weight binary code of length $3r - 2$, weight $r$, and minimum Hamming distance $2r - 2$, so $\rho^o(K(3r - 2, r)) = A(3r - 2, 2r - 2, r)$.

For the **$d$-dimensional Lee graph** (toroidal cycle power) $G(d, q) = C_q^{\square d}$, vertices are tuples $x \in \mathbb{Z}_q^d$, edges connect tuples at cyclic Lee distance $d_L(x, y) = \sum_{j=1}^d \min(|x_j - y_j|, q - |x_j - y_j|) = 1$, and $G(d, q)^2$ connects distinct tuples with $d_L(x, y) \in \{1, 2\}$.

---

## 2. Exact Values for $K(10, 4)$ and $K(13, 5)$

Section 6 of Bresar, Klavzar, Samadi, and Yero (*Graphs and Combinatorics*, 2025; arXiv:2409.08856; DOI `10.1007/s00373-025-02952-3`) asks for which $r > 3$ the Kneser graphs $K(3r - 2, r)$ are perfect injectively colorable. Note that Bresar et al. pose this existence question without stating any upper-bound intervals for $K(10, 4)$ or $K(13, 5)$. On the degree side, $K^2(10, 4)$ is $129$-regular and $K^2(13, 5)$ is $936$-regular, so Brooks's theorem yields elementary upper bounds of $129$ and $936$ (while standard DSATUR heuristics reach $48$ and $445$, respectively).

### 2.1 Exact Packing Lower Bounds

Put $n = 3r - 2$. Let $\mathcal{F}$ be an open packing of size $m$ in $K(n, r)$, so every pair of distinct blocks in $\mathcal{F}$ intersects in at most $1$ point. Let $a_x$ be the number of blocks containing point $x$. Then $\sum_x a_x = mr$ and $\sum_x \binom{a_x}{2} \le \binom{m}{2}$. By Cauchy-Schwarz, $(mr)^2 / n \le mr + m(m - 1)$, yielding the second Johnson bound
$$m \le \left\lfloor \frac{n(r - 1)}{r^2 - n} \right\rfloor \quad \text{whenever } r^2 > n.$$

- **Case $r = 4$, $K(10, 4)$:** The second Johnson bound gives $m \le \lfloor 10 \cdot 3 / (16 - 10) \rfloor = 5$. Equality is attained by taking the $10$ edges of $K_5$ as ground points and the $5$ stars incident to each node of $K_5$ as $4$-blocks (dual of $K_5$, where every point has multiplicity $2$ and every pair of blocks meets in exactly $1$ point). Exhaustive clique enumeration (verified in `verification/verify_all.py`) confirms there are exactly $30,240$ open packings of size $5$ and $0$ of size $6$, so $\rho^o(K(10, 4)) = A(10, 6, 4) = 5$ and
  $$\chi_2(K(10, 4)) \ge \chi_i(K(10, 4)) \ge \frac{\binom{10}{4}}{5} = \frac{210}{5} = 42.$$

- **Case $r \ge 5$, $K(3r - 2, r)$ (and specifically $r = 5$, $K(13, 5)$):** For any $4$ blocks with pairwise intersections at most $1$, inclusion-exclusion gives
  $$\left|\bigcup_{i=1}^4 B_i\right| \ge 4r - \binom{4}{2} = 4r - 6 > 3r - 2 \quad \text{for all } r \ge 5.$$
  Three blocks are easily realized on $3r - 3 < 3r - 2$ points by assigning $1$ shared point to each of the $3$ unordered pairs and $r - 2$ private points to each block. Hence $\rho^o(K(3r - 2, r)) = 3$ for all $r \ge 5$ (agreeing with Bresar et al., 2025). For $r = 5$, exhaustive verification confirms $5,780,775$ triples and $0$ four-tuples, so $\rho^o(K(13, 5)) = A(13, 8, 5) = 3$ and
  $$\chi_2(K(13, 5)) \ge \chi_i(K(13, 5)) \ge \frac{\binom{13}{5}}{3} = \frac{1287}{3} = 429.$$

### 2.2 Explicit Equivariant Constructions (Surviving Records 1 and 2)

1. **$K(10, 4)$ (`witnesses/records/K10_4_chi_i_and_chi2_K42_EXACT.wit`):** A $\mathbb{Z}_7$-equivariant SAT construction (acting on points $\{0, \dots, 6\}$ while fixing $\{7, 8, 9\}$, yielding $30$ orbits) partitions all $210$ vertices into $42$ color classes of size $5$. Every pair of vertices in the same color class meets in exactly $1$ point, so the partition is simultaneously an injective coloring and a proper 2-distance coloring. Therefore:
   $$\chi_i(K(10, 4)) = \chi_2(K(10, 4)) = 42,$$
   proving that $K(10, 4)$ is **perfect injectively colorable**.

2. **$K(13, 5)$ (`witnesses/records/K13_5_chi_i_and_chi2_K429_EXACT.wit`):** A $(\mathbb{Z}_{13} \rtimes \mathbb{Z}_3)$-equivariant SAT construction (generated by $x \mapsto x + 1 \pmod{13}$ and $x \mapsto 3x \pmod{13}$, order $39$, $33$ orbits) partitions all $1,287$ vertices into $429$ color classes of size $3$. Every pair in the same class meets in exactly $1$ point, so the partition is simultaneously an injective coloring and a 2-distance coloring. Therefore:
   $$\chi_i(K(13, 5)) = \chi_2(K(13, 5)) = 429,$$
   proving that $K(13, 5)$ is **perfect injectively colorable**.

In coding-theoretic terms, these two colorings are tilings of the constant-weight binary spaces of parameters $(10, 6, 4)$ and $(13, 8, 5)$ by optimal constant-weight codes. Related work on tilings of constant-weight binary codes by Tan and Zhou (2025, `arXiv:2512.22754`) settles weight $3$ and distances $2$ and $2w$, and does not cover $(10, 6, 4)$ or $(13, 8, 5)$.

### 2.3 Elementary Remark: Lucas-mod-3 Non-Existence Family

**Remark 1.** For every $r \ge 5$, if $K(3r - 2, r)$ is perfect injectively colorable, then $3$ must divide $\binom{3r - 2}{r}$. By Lucas's theorem modulo $3$, $\binom{3r - 2}{r} \not\equiv 0 \pmod 3$ holds for infinitely many $r \ge 5$; in particular, for every member of the explicit infinite family
$$r = 2 \cdot 3^m \qquad (m \ge 1),$$
the graph $K(3r - 2, r)$ is **not** perfect injectively colorable.

*Proof.* Since $\rho^o(K(3r - 2, r)) = 3$ for $r \ge 5$, a partition into maximum open packings requires $3 \mid \binom{3r - 2}{r}$. For $r = 2 \cdot 3^m$ ($m \ge 1$), the base-3 expansion of $r$ has a single nonzero digit $r_m = 2$ at position $m$. Meanwhile,
$$3r - 2 = 6 \cdot 3^m - 2 = 1 \cdot 3^{m+1} + \sum_{j=1}^{m} 2 \cdot 3^j + 1 \cdot 3^0,$$
whose digit at position $m$ is $n_m = 2$. By Lucas's theorem,
$$\binom{3r - 2}{r} \equiv \binom{n_m}{r_m} \prod_{j \ne m} \binom{n_j}{0} = \binom{2}{2} = 1 \pmod 3.$$
Thus $3 \nmid \binom{3r - 2}{r}$. The first obstruction occurs at $r = 6$ ($m = 1$, $K(16, 6)$), where $\binom{16}{6} = 8,008 \equiv 1 \pmod 3$, forcing $\chi_i(K(16, 6)) \ge \lceil 8008 / 3 \rceil = 2,670$ (without asserting $\chi_i = \chi_2$ at $r = 6$). All values of $r \in [5, 200)$ with $3 \nmid \binom{3r - 2}{r}$ are $6, 9, 15, 18, 27, 42, 45, 54, 81, 123, 126, 135, 162$. Note that $3 \mid \binom{3r - 2}{r}$ is necessary but not sufficient for perfect injective colorability. $\square$

---

## 3. New Upper Bounds on $C_5^{\square 4}$, $K(12, 5)$, and Provisional $K(13, 6)$

### 3.1 Surviving Record 3: 4D Lee Graph $G(4, 5) = C_5^{\square 4}$ ($\chi_2 \le 13$)

In Table 2d of Abiad, Neri, and Reijnders (*Journal of Algebra and Its Applications*, 2025; `arXiv:2404.14839`), the row for $G(4, 5) = C_5^{\square 4}$ ($|V| = 625$, square degree $40$) reports a ratio lower bound of $10$, best lower bound $11$ (from Polak), and `"time"` for the exact solver (indicating a 30-minute solver timeout, not a formally posed open problem). A product construction $(x + 2y, z + 2w) \bmod 5$ yields $25$, and DSATUR reaches $17$.

Imposing invariance under the diagonal translation $(x_1, x_2, x_3, x_4) \mapsto (x_1 + 1, x_2 + 1, x_3 + 1, x_4 + 1) \pmod 5$ collapses the $625$ vertices into $125$ orbits of size $5$. SAT search produces a verified 13-coloring (`witnesses/records/G4_5_chi2_K13_UB.wit`) with class sizes
$$[50^{\times 9},\ 45^{\times 3},\ 40^{\times 1}],$$
establishing $\chi_2(C_5^{\square 4}) \le 13$ (narrowing $\chi_2(C_5^{\square 4}) \in \{11, 12, 13\}$). To our knowledge, this is the first explicit upper bound located in searched literature (see Section 5 for the unread cycle-product reference DOI `10.1007/s40840-016-0397-0`).

### 3.2 Surviving Record 4: Kneser Graph $K(12, 5)$ ($\chi_2 \le 77$)

For $K(12, 5)$ ($|V| = 792$, square degree $266$), two vertices are non-adjacent in $K^2(12, 5)$ iff they intersect in $1$ or $2$ points, corresponding to constant-weight binary codes of length $12$, weight $5$, and minimum distance $6$. Brouwer's constant-weight code table records $A(12, 6, 5) = 12$, yielding the lower bound $\chi_2(K(12, 5)) \ge 792 / 12 = 66$.

The published formula bound in Kim and Park (*Graphs and Combinatorics* 32, 2016; `arXiv:1404.2381`, Corollary 3.4(i), with $12 = 16 - 4$) gives $\chi_2(K(12, 5)) \le 256$. However, because a simple greedy heuristic (DSATUR with random restarts) already reaches $84$, the practical baseline is $84$ rather than $256$.

Using a $\mathbb{Z}_{11}$-equivariant SAT encoding (acting on points $\{0, \dots, 10\}$ while fixing point $11$, yielding $72$ orbits), we obtain a verified 77-coloring (`witnesses/records/K12_5_chi2_K77_UB.wit`) with class sizes
$$[11^{\times 33},\ 10^{\times 33},\ 9^{\times 11}],$$
improving over simple greedy/DSATUR ($84$) by $7$ colors and narrowing $\chi_2(K(12, 5)) \in [66, 77]$ (subject to the unread-paper caveat on Shao, Averbakh, and Solis-Oba 2017 in Section 5).

### 3.3 Surviving Record 5 (Provisional): Odd Graph $O_7 = K(13, 6)$ ($\chi_2 \le 15$)

For the Odd graph $O_7 = K(13, 6)$ ($|V| = 1,716$, square degree $49$), Brouwer's Johnson graph table gives $\chi_i(K(13, 6)) = \chi(J(13, 6)) \in [10, 13]$, providing the lower bound $\chi_2(K(13, 6)) \ge 10$. Kang and Kaul (*Discrete Mathematics* 343(1), 2020, 111630; DOI `10.1016/j.disc.2019.111630`) state the upper bound $2(k + 1) + 2\lfloor \log_2 k \rfloor$, which evaluates to $18$ at $k = 6$ (and DSATUR reaches $20$). Note that Kim and Park (2014, `arXiv:1305.2567`) conjecture $\chi(K^2(2k+1, k)) \le 2k + 2$ only for sufficiently large $k \ge k_0$ with $k_0$ unspecified, asserting nothing at $k = 6$.

Using a $(\mathbb{Z}_{13} \rtimes \mathbb{Z}_3)$-equivariant SAT encoding ($48$ orbits), we obtain a verified 15-coloring (`witnesses/records/K13_6_chi2_K15_PROVISIONAL_UB.wit`) with exact class-size distribution
$$[117^{\times 2},\ 114^{\times 13}].$$
Notice this coloring is **not** equitable (the maximum and minimum class sizes differ by $3$, whereas an equitable 15-coloring of $1,716$ vertices would have class sizes $114$ and $115$).

**Provisional Status Caveat:** By the folded Johnson graph equivalence, any complement-closed 15-coloring of $J(14, 7)$ yields a 15-coloring of $K^2(13, 6)$. Brouwer and Etzion (2011, DOI `10.3934/amc.2011.5.417`) list a 15-class partition of $J(14, 7)$ with all-even class sizes $(292, 292, 280, 280, 272, 272, 242^{\times 7}, 48, 2)$, consistent with complement closure. None of the four publicly posted `part14.7` files on Brouwer's website is complement-closed, and the unposted 15-class partition has not been inspected here. Until that partition and the unread papers of Shao et al. (2017) and Kang (2018) are verified, $\chi_2(K(13, 6)) \le 15$ is explicitly reported as **provisional**.

---

## 4. Prior-Art Verification and Calibration Baselines

### 4.1 Withdrawn Claim: $K(11, 5) \le 9$ (Prior-Art Confirmation)

We explicitly **withdraw** $\chi_2(K(11, 5)) \le 9$ as a new record.

Although we independently constructed a valid 9-coloring of $K^2(11, 5)$ (`witnesses/baselines/K11_5_chi2_K9_PRIOR_ART_REPRO.wit`, class sizes $66, 66, 59, 54, 53, 52, 47, 37, 28$) by seeding two disjoint Mathieu Witt Steiner systems $S(4, 5, 11)$ (each of maximum size $66$, noting by Kramer and Mesner, *J. Combin. Theory Ser. A* 16 (1974), 273-285, DOI `10.1016/0097-3165(74)90054-5`, that at most two disjoint $S(4, 5, 11)$ systems exist, forcing $\chi_i(K(11, 5)) \ge 8$) and coloring the remaining $330$ vertices in $7$ colors, the coloring bound $\chi_2(K(11, 5)) \le 9$ was already anticipated in 2010:

- **Brouwer (2010-03-22) and Brouwer & Etzion (2011):** Brouwer's public partition file `part11.5/e.pk` (`https://aeb.win.tue.nl/codes/partitions/part11.5/e.pk`, class sizes $66, 66, 60, 55, 55, 55, 54, 39, 12$) and Section 4 of Brouwer and Etzion (*Advances in Mathematics of Communications* 5(3), 2011, 417-424; DOI `10.3934/amc.2011.5.417`) already partition the $5$-subsets of an $11$-set into $9$ classes with zero pairs meeting in $4$ points and zero disjoint pairs, directly giving a proper 9-coloring of $K^2(11, 5)$. Equivalently, Brouwer's `part12.6/j.pk` (double the class sizes) is closed under complementation on $J(12, 6)$, yielding the same 9-coloring via the folded Johnson graph isomorphism $K^2(11, 5) \cong J(12, 6) / \{\text{comp}\}$.
- **Recent Unrefereed Claim on the Lower Bound:** Hanyu Yang, *"Eight Colours Are Not Enough"* (2026-12-26; DOI `10.5281/zenodo.25651404`, unrefereed and not verified here) claims $\chi(J(10, 4)) = \chi(J(11, 5)) = \chi(J(12, 6)) = 9$. Because $J(11, 5)$ is a spanning subgraph of $K^2(11, 5)$, if Yang's result holds, then $\chi_2(K(11, 5)) = 9$ is exact.
- **Kim-Park Conjecture:** As noted in Section 3.3, Kim and Park (2014) state their $2k + 2$ conjecture only for sufficiently large $k \ge k_0$, so $9 < 12$ does not refute or beat that conjecture.

### 4.2 Exact Correction and Verification for $K(9, 4)$

For the odd graph $O_5 = K(9, 4)$ ($|V| = 126$), an open packing contains no repeated triple, and each pair belongs to at most $3$ blocks (since the remaining two points of those blocks must be pairwise disjoint within $7$ points), so $6m \le \binom{9}{2} \cdot 3$ and $\rho^o(K(9, 4)) \le 18$. Exact enumeration finds precisely $2,520$ open packings of size $18$.

Exhaustive clique enumeration over the disjointness graph of all $2,520$ size-18 open packings gives the exact count of unordered pairwise disjoint families:

| Family Size | 1 | 2 | 3 | 4 | 5 | $\ge 6$ |
| :--- | --: | --: | --: | --: | --: | --: |
| Unordered Disjoint Families | 2,520 | 410,760 | 4,211,760 | 1,481,760 | 18,144 | 0 |

Thus the maximum number of pairwise disjoint size-18 open packings in $K(9, 4)$ is **5** (attained by $18,144$ families; an explicit 5-packing witness is verified in `verification/verify_all.py`). Since $7$ disjoint size-18 open packings cannot exist, $K(9, 4)$ is not perfect injectively colorable, and $\chi_i(K(9, 4)) = 8$, matching Brouwer's Johnson table $\chi(J(9, 4)) = 8$ (`witnesses/baselines/K9_4_chi_i_K8_EXACT_CONTROL.wit`, which has $63$ adjacent monochromatic pairs and $0$ common-neighbor conflicts). We also archive the exact 2-distance control $\chi_2(K(9, 4)) = 11$ (`witnesses/baselines/K9_4_chi2_K11_EXACT_CONTROL.wit`, matching Kim and Nakprasit 2004 and Khodkar and Leach 2009).

### 4.3 Certified LRAT Proof for $K(7, 3)$ and Exact Baseline for $G(4, 6)$

- **$K(7, 3)$ (`proofs/K7_3_chi_i_K5_unsat.cnf` and `.lrat`):** A standard SAT encoding of injective 5-colorability of $K(7, 3)$ ($35$ vertices, $175$ variables, $1,440$ clauses including $5$ valid clique symmetry pins on $\{0, 1, t\}$ for $t \in \{2, 3, 4, 5, 6\}$) is refuted by a 173-step ASCII LRAT proof (`1441` through `1613`, $1,207$ hints, $4$ deletion lines, deriving the empty clause at step `1613`), independently replayed in `verification/verify_all.py`. Together with a 6-coloring, this certifies $\chi_i(K(7, 3)) = \chi_2(K(7, 3)) = 6$.
- **$G(4, 6) = C_6^{\square 4}$ (`witnesses/baselines/G4_6_chi2_K9_EXACT_BASELINE.wit`):** Although Table 2d of Abiad et al. (2025) lists `"time"` with lower bound $9$, coordinate-wise reduction modulo $3$ maps $G(4, 6)$ to $G(4, 3) = H(4, 3)$, where the linear map $(x + z + w, y + z - w) \bmod 3$ yields an elementary exact 9-coloring. Our archived $\mathbb{Z}_6$-equivariant SAT witness is independently valid (all 9 classes of size $144$) and distinct from the mod-3 projection (for example, $(0, 0, 1, 0)$ and $(0, 0, 4, 0)$ receive distinct colors $1$ and $0$). We classify $G(4, 6) = 9$ strictly as a known baseline rather than a new record.

---

## 5. Literature-Scope and Unread-Paper Disclosures

To maintain full transparency on priority, we explicitly record the scope of our literature search and the papers that could not be inspected in full:

1. **Shao, Averbakh, and Solis-Oba (2017)**, DOI `10.1016/j.dam.2017.01.003`: Bounds the chromatic number of the square of general Kneser graphs. Full text was inaccessible due to publisher access restrictions. This is the highest-priority unread reference that could affect the upper bounds for $K(12, 5)$ or $K(13, 6)$.
2. **Kang (2018)**, DOI `10.1016/j.disc.2017.08.008`: Reports upper bounds of the form $5k/2 + c$ for $K^2(2k + 1, k)$ with small constant $c$. Full text was inaccessible.
3. **Cycle-product paper (2016)**, *"The $k$-distance independence number and 2-distance chromatic number of Cartesian products of cycles"*, *Bulletin of the Malaysian Mathematical Sciences Society*, DOI `10.1007/s40840-016-0397-0`: Full text was inaccessible; relevant to $C_5^{\square 4}$.
4. **Kang and Kaul (2020)** (`10.1016/j.disc.2019.111630`), **Kim and Kim (2011)** (*Discrete Applied Mathematics* 159(18), 2222-2228), and **Etzion and Bitan (1996)**: Full texts were behind paywalls; cited formulas were verified from public abstracts and secondary references.
5. **Brouwer and Etzion (2011) unposted $J(14, 7)$ partition:** As detailed in Section 3.3, the unposted 15-class partition of $J(14, 7)$ keeps $K(13, 6) \le 15$ strictly provisional.
6. **General search limits:** Searches covered arXiv, Crossref, zbMATH, OEIS, Zenodo, and Brouwer's tables. The absence of an earlier bound in these sources is not a proof of global priority.

---

## 6. Clean-Room Verification Summary

The standalone verification script `verification/verify_all.py` (Python 3 standard library only) executes the following checks from scratch:

1. **Full witness verification** for all $9$ archived `.wit` files (5 surviving records + 4 prior-art/calibration baselines), verifying exact lexicographic vertex bijection, full palette coverage $\{0, \dots, K - 1\}$, exact class-size distributions, zero common-neighbor conflicts, and zero edge conflicts (and confirming the expected $63$ edge conflicts on the injective-only $K(9, 4)$ witness).
2. **Exact algebraic lower bounds and packing checks** for $K(10, 4)$ ($\rho^o = 5$, $\chi_i \ge 42$), $K(13, 5)$ ($\rho^o = 3$, $\chi_i \ge 429$), and the explicit 5-packing witness on $K(9, 4)$.
3. **Lucas-mod-3 remark verification** across $r \in [5, 200]$ and $r = 2 \cdot 3^m$ for $m = 1, \dots, 20$.
4. **Pure-Python CNF regeneration and 173-step LRAT proof replay** for $K(7, 3)$ at $K = 5$.
5. **Strict 14-column CSV schema validation** on all $47$ rows ($1$ header + $46$ attempt rows) of `data/dead_end_ledger.csv`.
6. **Fourteen hostile negative controls**, including single-vertex edge corruptions, common-neighbor corruptions, missing/duplicate/invalid-color witness corruptions, separation tests on $P_3$ (proper-but-not-injective vs. injective-but-not-2-distance), and LRAT proof corruptions (wrong hint ID, truncated proof, invalid conclusion).

---

## References

1. A. Abiad, A. Neri, and L. Reijnders, *Eigenvalue bounds for the distance-$t$ chromatic number of a graph and their application to Lee codes*, Journal of Algebra and Its Applications (2025), `arXiv:2404.14839`.
2. B. Bresar, S. Klavzar, B. Samadi, and I. G. Yero, *Injective colorings of Sierpinski-like graphs and Kneser graphs*, Graphs and Combinatorics (2025), DOI `10.1007/s00373-025-02952-3`, `arXiv:2409.08856`.
3. A. E. Brouwer, *Johnson graphs* (`https://aeb.win.tue.nl/graphs/Johnson.html`), *Constant-weight codes* (`https://aeb.win.tue.nl/codes/Andw.html`), and *Partitions into constant-weight codes* (`part11.5/e.pk`, `part12.6/j.pk`, 2010).
4. A. E. Brouwer and T. Etzion, *Some new distance-4 constant weight codes*, Advances in Mathematics of Communications 5(3) (2011), 417-424, DOI `10.3934/amc.2011.5.417`.
5. J.-H. Kang, *Coloring the square of the Kneser graph $K(2k+1, k)$*, Discrete Mathematics 341 (2018), DOI `10.1016/j.disc.2017.08.008` (unread full text).
6. J.-H. Kang and H. Kaul, *A note on the chromatic number of the square of Kneser graph $K(2k+1, k)$*, Discrete Mathematics 343(1) (2020), 111630, DOI `10.1016/j.disc.2019.111630` (unread full text).
7. A. Khodkar and C. D. Leach, *The chromatic number of $K^2(9, 4)$ is 11*, JCMCC (2009).
8. J.-L. Kim and S.-J. Kim, *The 2-distance coloring of the Cartesian product of cycles using optimal Lee codes*, Discrete Applied Mathematics 159(18) (2011), 2222-2228 (unread full text).
9. S.-J. Kim and K. Nakprasit, *On the chromatic number of the square of Kneser graphs*, 2004.
10. S.-J. Kim and B. Park, *Improved bounds on the chromatic numbers of the square of Kneser graphs*, Discrete Mathematics 315-316 (2014), 69-74, `arXiv:1305.2567`.
11. S.-J. Kim and B. Park, *Coloring of the square of Kneser graph $K(2k+r, k)$*, Graphs and Combinatorics 32 (2016), `arXiv:1404.2381`.
12. E. S. Kramer and D. M. Mesner, *Intersections among Steiner systems*, Journal of Combinatorial Theory, Series A 16 (1974), 273-285, DOI `10.1016/0097-3165(74)90054-5`.
13. Z. Shao, I. Averbakh, and R. Solis-Oba, *Bounds on the chromatic number of the square of Kneser graphs*, Discrete Applied Mathematics 220 (2017), DOI `10.1016/j.dam.2017.01.003` (unread full text).
14. Y. Tan and Y. Zhou, *Tilings of constant-weight binary codes*, `arXiv:2512.22754` (2025).
15. H. Yang, *Eight Colours Are Not Enough*, Zenodo (2026-12-26), DOI `10.5281/zenodo.25651404` (unrefereed preprint; unverified).
16. *The $k$-distance independence number and 2-distance chromatic number of Cartesian products of cycles*, Bulletin of the Malaysian Mathematical Sciences Society (2016), DOI `10.1007/s40840-016-0397-0` (unread full text).
