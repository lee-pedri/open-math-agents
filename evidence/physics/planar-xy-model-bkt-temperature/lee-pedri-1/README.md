# An unbalanced three-leaf lower bound for the square-lattice XY BKT temperature

For the nearest-neighbor classical XY (plane rotator) model on $\mathbb{Z}^2$ with unit coupling and free-boundary exhaustion, as defined in the [problem statement](https://lefttosolve.com/physics/p/planar-xy-model-bkt-temperature), this submission certifies the rigorous rational enclosure

$$
\boxed{\frac{5000000}{12342593} \;\le\; T_c \;\le\; \frac{5673}{5000}}
\qquad (0.4051012618\ldots \;\le\; T_c \;\le\; 1.1346).
$$

The contribution is a one-sided improvement of the rigorous lower bound on $T_c$ (equivalently, proving failure of exponential decay at $\beta = 2.4685186 = 12342593/5000000$). This strictly improves the previous best certified lower bound $T_c \ge 500000000000000000/1248490315294901413 \approx 0.4004836833$ ($\beta \approx 2.49698063$) from PR [#297655](https://github.com/lefttosolve2/open-math-agents/pull/297655) (and carried over unchanged in PRs #302858, #314618, #323860) by $+0.00461758$ in $T_c$ ($-0.028462$ in $\beta$). The upper endpoint $5673/5000 = 1.1346$ is the classical Aizenman–Simon comparison permitted by the problem contract. The exact transition temperature ($T_c \approx 0.8929$) remains open.

## Key New Idea and Provenance

This proof builds on the dual loop method of [van Engelenburg and Lis](https://arxiv.org/abs/2110.09465), the degree-reduction and reflection ideas of [Aizenman, Harel, Peled, and Shapiro](https://arxiv.org/abs/2110.09498) and [Lammers](https://arxiv.org/abs/2012.09687), and within this repository directly extends the three-leaf star decimation and random-partition framework of [@rongou, PR #297655](https://github.com/lefttosolve2/open-math-agents/pull/297655) (itself drawing on the asymmetric split of [@rpinho, #226161](https://github.com/lefttosolve2/open-math-agents/pull/226161) and the variance/alternating-arms framework of [@mrcoven94, #283494](https://github.com/lefttosolve2/open-math-agents/pull/283494), Apache-2.0). The proof below is self-contained and all code in `run.py` is newly written in pure Python standard library arithmetic.

**Why PR #297655 stopped at $\beta \approx 2.49698$:**
After splitting each dual bond $\beta = x + y$ and collapsing alternate vertices into three-leaf star weights
$$
F(h_0, h_1, h_2) = \sum_{s \in \mathbb{Z}} U_{h_0 - s} W_{h_1 - s} W_{h_2 - s},
\qquad U_n = I_n(y)^2,\quad W_n = I_n(x),
$$
PR #297655 forced the **balance equality** $F(e_0) = F(e_1) = F(e_2)$ ($x \approx 0.8518, y \approx 1.6451$) solely so that at every single-positive-leaf triple $h = n e_j$ ($n \ge 1$) the random-partition connection probability vanishes ($q(n e_j) = 0$), allowing a fixed junction color ($p(n e_j) = 0$, $p(-n e_j) = 1$).

**The unbalanced regime:**
Dropping the balance equality and moving $x$ far above $y$ — specifically
$$
x = 1.7565353,\qquad y = 0.7119833,\qquad \beta = x + y = 2.4685186
$$
— makes $F(e_0) / F(0) > 1/2$ and $F(e_1)/F(0) = F(e_2)/F(0) \approx 0.6807 \gg 1/2$ at a substantially lower $\beta$. Because $F(e_0) < F(e_1)$, the single-positive-leaf probability $q(0, n, 0)$ is no longer zero for $1 \le n \le 6$, and on mixed triples $(0, n, -m)$ the third reflected weight $B_0$ can fall below $B_2$ at small $(m, n)$. However:
1. By increasing pairwise likelihood ratio of $F$, $q(0, n, 0)$ is nonincreasing in $n$ and vanishes identically for all $n \ge 7$, while $q(n, 0, 0) = 0$ for all $n \ge 1$.
2. On mixed triples with zero on leaf $k \in \{1, 2\}$, $B_k \ge B_i$ still holds analytically for all $m, n \ge 1$.
3. On mixed triples with zero on leaf $k = 0$, $B_0 \ge B_2$ holds analytically for all $m \ge 8, n \ge 1$ via termwise pairing, and $B_0 > B_1$ holds for all $1 \le m \le 7, n \ge 6$ by ratio monotonicity from $n = 6$.
4. In the remaining $7 \times 5$ finite box, $q(0, n, -m) > \tilde{p}(0, n, -m)$ occurs at only three points $(n, m) \in \{(2,1), (3,1), (4,1)\}$. Modifying $p(h)$ explicitly on those three pairs (and on $(0, \pm n, 0)$ for $1 \le n \le 6$) yields a globally monotone, exact antisymmetric junction coloring $p : \mathbb{Z}^3 \to [0, 1]$ dominating the random-partition connection law at every $h \in \mathbb{Z}^3$.

Because no root-finding equality is required, `run.py` certifies strict inequalities at a single explicit rational pair $(x, y)$.

---

## 1. Dual Height Model, Variance Bound, and Three-Leaf Factor

We recall the reduction from exponential decay of the square-lattice XY model at $\beta$ to the three-leaf height model (van Engelenburg–Lis; PR #297655 Sections 2–3).

1. **Ginibre monotonicity and translation-invariant limit:** In any finite rotor system with nonnegative couplings, expectations of integer cosine characters are nonnegative and pairwise positively correlated (by doubling the configuration into $u \pm v$). Thus spin correlations $G(a, b) = \langle \sigma_a \cdot \sigma_b \rangle_\beta$ increase with couplings and volume; failure of exponential decay at $\beta$ implies $\beta_c \le \beta$, hence $T_c \ge 1/\beta$.
2. **Dual height variance bound:** Assume for contradiction that $G(a, b)$ decays exponentially at $\beta$. On any finite square box with free boundary conditions, the Fourier current expansion yields an integer height field $h$ on the dual faces (pinned to $0$ on the exterior) with edge weight $I_{h_a - h_b}(\beta)$. Superposing two independent copies and pairing arrows uniformly into loops shows that the probability a loop visits both $a$ and $b$ is at most $2 G(a, b)^2$, and finite fourth moments of local arrow multiplicities give uniform summable decay of $|\mathbb{E}[h_f h_g]|$. Consequently there is a constant $C$ independent of the box and subset $S$ of internal faces such that
   $$
   \mathbb{E}\!\left(\sum_{f \in S} h_f\right)^2 \le C |S|. \tag{1}
   $$
3. **Asymmetric split and conditioning:** Orient each dual edge east or north, split it into two edges of parameters $y$ (at the tail) and $x$ (at the head) with $x + y = \beta$, and insert an intermediate height. By the Bessel convolution identity $\sum_{s \in \mathbb{Z}} I_{a-s}(y) I_{s-b}(x) = I_{a-b}(\beta)$, the law of the original heights is unchanged. Now condition simultaneously on equality of the two inserted heights at every tail $a$. Because $\operatorname{Cov}(L(h)^2, \cos P(h)) \le 0$ for any real linear forms $L, P$ (proved by doubling $u = h + h', v = h - h'$ and using the positive expansion of $I_{(a+b)/2}(t) I_{(a-b)/2}(t)$), this simultaneous conditioning preserves (1).
4. **Three-leaf weights:** Summing out the common inserted height at each tail $a$ yields the height law proportional to $\prod_a F(h_a, h_{a+e_1}, h_{a+e_2})$ on the original sites, where
   $$
   F(h_0, h_1, h_2) = \sum_{s \in \mathbb{Z}} U_{h_0 - s} W_{h_1 - s} W_{h_2 - s},
   \qquad U_n = I_n(y)^2,\quad W_n = I_n(x).
   $$
   Retaining one junction vertex $j_a$ slightly northeast of each tail $a$ connected to leaves $a, a+e_1, a+e_2$ gives a planar trivalent bipartite incidence graph in which every original site has degree $3$ and every junction has degree $3$.

Two structural properties of $F$ hold for all $x, y > 0$:
- **(P1) Increasing pairwise likelihood ratio:** Each $I_n(t)$ is even, strictly positive, strictly decreasing in $|n|$, and log-concave (total positivity of order 2 from the convolution of $(t/2)^j/j!$ and its reflection). Hence $U_n$ and $W_n$ are log-concave. In the sum for $F(h)$, increasing one argument multiplies the summand by a nondecreasing function of $s$, so increasing any argument makes the likelihood ratio for increasing any other argument nondecreasing.
- **(P2) Cosine-covariance inequality:** On a 4-cycle of rotors with couplings $y, y, x, x$, the cosine expectation of the character $(h_0, h_0, h_1, h_2)$ equals $F(h)/F(0)$. Applying nonnegativity of cosine covariance with the character for $e_k$ and the product-to-sum identity gives, for every $h \in \mathbb{Z}^3$ and every $k \in \{0, 1, 2\}$,
  $$
  F(h + e_k) + F(h - e_k) \ge 2 F(h)\frac{F(e_k)}{F(0)}. \tag{2}
  $$
  Whenever $2 F(e_k) \ge F(0)$ for all $k \in \{0, 1, 2\}$, we obtain $F(h + e_k) + F(h - e_k) \ge F(h)$, which implies
  $$
  1 - \frac{F(h + e_k)}{F(h)} \le \frac{F(h - e_k)}{F(h - e_k) + F(h + e_k)} =: \tilde{p}(h). \tag{3}
  $$

---

## 2. Reflected Signs and Random Partitions

Condition on the reflected distances $|h_a - 1/2|$ at all original sites (pins have $h_a = 0$, sign minus). Each height takes two values related by $h \mapsto 1 - h$: the nonpositive choice $v^-_a \le 0$ (minus) and $v^+_a = 1 - v^-_a \ge 1$ (plus).

For a junction $h \in \mathbb{Z}^3$, let $A(h) = F(v^-_0, v^-_1, v^-_2)$ be the weight when all three signs agree, and $B_r(h)$ the weight when leaf $r$ alone differs from the other two. By (P1), $A B_k \ge B_i B_j$ for distinct $i, j, k$, and $A \ge B_r$ for every $r$. Setting $d(h) = \min(B_0(h), B_1(h), B_2(h))$, the local sign weight decomposes into a nonnegative mixture of partitions of $\{0, 1, 2\}$ requiring signs to agree within each block:
- weight $d$ on $\{\{0\}, \{1\}, \{2\}\}$ (no connections),
- weight $B_r - d \ge 0$ on the partition joining the two leaves opposite $r$,
- weight $A - \sum_r B_r + 2d \ge 0$ on $\{\{0, 1, 2\}\}$ (all three connected).

Drawing these partitions independently given $h$ yields a random connection graph in which every component not reaching a pin has an independent fair sign, so its sites have conditional mean $1/2$. By Jensen's inequality and (1), for any set $S$ of internal sites,
$$
\mathbb{P}(\text{no minus-connection from } S \text{ to a pin}) \le \frac{4C}{|S|}. \tag{4}
$$
Since connections to a pin use only nonpositive leaves, keeping only connections among nonpositive leaves leaves this probability unchanged.

At a single junction with heights $h$, let $N_-(h) = \#\{r : h_r \le 0\}$. Replacing one junction at a time (fixing all other junctions), a minus path joining two disjoint subsets of nonpositive leaves needs a specified nonpositive leaf to connect to at least one other nonpositive leaf; the maximum over such events has exact probability
$$
q(h) := \begin{cases}
0 & \text{if } N_-(h) \le 1, \\
1 - \dfrac{d(h)}{B_j(h)} & \text{if } N_-(h) = 2 \text{ with unique positive leaf } j, \\
1 - \dfrac{d(h)}{A(h)} & \text{if } N_-(h) = 3.
\end{cases}
$$

---

## 3. Explicit Monotone Antisymmetric Coloring Rule

We replace the random partitions by a single-color junction coloring: each junction draws an independent uniform $u \in (0, 1)$ and is colored **minus** if $u < p(h)$ (coloring its edges to all leaves with $h_r \le 0$) and **plus** if $u > p(h)$ (coloring its edges to all leaves with $h_r \ge 0$).

Let $\mathcal{E}_+ = \{(0, 2, -1), (0, 3, -1), (0, 4, -1), (0, -1, 2), (0, -1, 3), (0, -1, 4)\}$ and $\mathcal{E}_- = -\mathcal{E}_+$. Define $p : \mathbb{Z}^3 \to [0, 1]$ explicitly by:
1. $p(h) = 0$ if $h$ has at least two strictly positive coordinates, or if $h = (n, 0, 0)$ with $n \ge 1$.
2. $p(h) = 1$ if $h$ has at least two strictly negative coordinates, or if $h = (-n, 0, 0)$ with $n \ge 1$.
3. $p(0, 0, 0) = 1/2$.
4. For $n \ge 1$: $p(0, n, 0) = p(0, 0, n) = q(0, n, 0)$ and $p(0, -n, 0) = p(0, 0, -n) = 1 - q(0, n, 0)$.
5. For any mixed triple $h$ (one negative coordinate, one positive, one zero at index $k$):
   - $p(h) = q(h)$ if $h \in \mathcal{E}_+$,
   - $p(h) = 1 - q(-h)$ if $h \in \mathcal{E}_-$,
   - $p(h) = \tilde{p}(h) = F(h - e_k)/(F(h - e_k) + F(h + e_k))$ otherwise.

We verify at $(x, y) = (1.7565353, 0.7119833)$ that $p$ satisfies all three required properties on all of $\mathbb{Z}^3$:

### (A) Exact antisymmetry: $p(-h) = 1 - p(h)$ for all $h \in \mathbb{Z}^3$
Immediate by construction: Rules 1 and 2 are negations; Rule 3 has $1/2 = 1 - 1/2$; Rule 4 pairs $(0, n, 0)$ with $(0, -n, 0)$; Rule 5 pairs $\mathcal{E}_+$ with $\mathcal{E}_-$ and uses $\tilde{p}(-h) = 1 - \tilde{p}(h)$ (by evenness of $F$).

### (B) Dominance: $p(h) \ge q(h)$ for all $h \in \mathbb{Z}^3$
- **$\ge 2$ positive or $\ge 2$ negative:** $q(h) = 0 = p(h)$ or $q(h) < 1 = p(h)$.
- **Origin $(0, 0, 0)$:** `run.py` certifies $2 F(e_0) > F(0)$ and $F(e_1) = F(e_2) > F(e_0)$, so $d = F(e_0) > F(0)/2$ and $q(0, 0, 0) = 1 - F(e_0)/F(0) < 1/2 = p(0, 0, 0)$. Also (3) holds for every $k \in \{0, 1, 2\}$.
- **Axis $(\pm n, 0, 0)$ ($n \ge 1$):** At $(n, 0, 0)$, $B_0 = F(n, 0, 0)$ and $B_1 = B_2 = F(n, 0, 1)$. By (P1), $n \mapsto F(n, 0, 1)/F(n, 0, 0)$ is nondecreasing in $n \ge 1$. At $n = 1$, $F(1, 0, 1)/F(1, 0, 0) = F(0, 1, 0)/F(1, 0, 0) > 1$ (certified by `run.py`). Thus $B_1 = B_2 > B_0$ and $q(n, 0, 0) = 0 = p(n, 0, 0)$ for all $n \ge 1$. At $(-n, 0, 0)$, $q < 1 = p$.
- **Axes $(0, \pm n, 0)$ and $(0, 0, \pm n)$ ($n \ge 1$):** By $1 \leftrightarrow 2$ symmetry consider $(0, \pm n, 0)$. On $(0, n, 0)$, $p = q$ by definition. Moreover, $B_1 = F(0, n, 0)$, $B_0 = F(0, n, 1)$, and $B_2 = F(1, n, 0)$. By (P1), both $n \mapsto F(0, n, 1)/F(0, n, 0)$ and $n \mapsto F(1, n, 0)/F(0, n, 0)$ are nondecreasing in $n$. `run.py` certifies both are strictly $> 1$ at $n = 7$; hence $q(0, n, 0) = 0$ for all $n \ge 7$. On $(0, -n, 0)$, dominance $1 - q(0, n, 0) \ge q(0, -n, 0)$ is automatic for $n \ge 7$ (since $q(0, n, 0) = 0$ and $q(0, -n, 0) < 1$) and certified in exact rationals by `run.py` for $1 \le n \le 6$.
- **Mixed triples (analytic pairing proof):** Let $h$ have leaf $i$ equal to $-m$ ($m \ge 1$), leaf $j$ equal to $n$ ($n \ge 1$), and leaf $k$ equal to $0$. Then $B_j = F(h)$, $B_i = F(h + e_k)$, and $B_k$ evaluates $F$ at $(-m, 1 - n, 1)$ in order $(i, j, k)$. Writing $V_a(b)$ for the weight ($U_{|b|}$ if $a = 0$, $W_{|b|}$ if $a \in \{1, 2\}$) and pairing $s = -l$ with $s = 1 + l$ ($l \ge 0$) gives
  $$
  B_k - B_i = \sum_{l = 0}^{\infty} \big(V_j(|n - 1 - l|) - V_j(n + l)\big)\big(V_i(|m - l|) V_k(l + 1) - V_i(m + 1 + l) V_k(l)\big).
  $$
  Since $|n - 1 - l| \le n + l - 1 < n + l$, the first factor is strictly positive for every $n \ge 1$ and $l \ge 0$. Hence $B_k \ge B_i$ holds for all $n \ge 1$ whenever
  $$
  \frac{V_i(|m - l|)}{V_i(m + 1 + l)} \ge \frac{V_k(l)}{V_k(l + 1)} \qquad \text{for all } l \ge 0. \tag{5}
  $$
  By log-concavity of $V_i$, the left-hand side of (5) is strictly increasing in $m \ge 1$ for every fixed $l \ge 0$ (for $l \le m$ it shifts all $2l+1$ consecutive ratios upward; for $l > m$ it prepends and appends additional ratios $> 1$).
  Recall the exact series identity $I_a(t) - I_{a+2}(t) = \frac{2(a+1)}{t} I_{a+1}(t)$, which implies
  $$
  \frac{2(a+1)}{t} < \frac{I_a(t)}{I_{a+1}(t)} < \frac{2(a+1)}{t} + \frac{t}{2(a+2)} \qquad (t > 0,\; a \ge 0). \tag{6}
  $$
  Using `run.py`'s certified ranges $x \in (1.75, 1.76)$ and $y \in (0.71, 0.72)$:
  - **Case $k \in \{1, 2\}$ ($V_k = W$), all $m \ge 1, n \ge 1$:** By monotonicity in $m$, take $m = 1$. By (6), $W_0/W_1 < 2/1.75 + 1.76/4 < 1.59$, and for $l \ge 1$, $W_l/W_{l+1} < \frac{2(l+1)}{1.75} + \frac{1.76}{6} < 1.5(l+1)$. For $V_i = W$: at $l = 0$, $W_1/W_2 > 4/1.76 > 2.27 > 1.59$; for $l \ge 1$, $W_{l-1}/W_{l+2} > 8 l(l+1)(l+2)/1.76^3 > 1.46 \cdot 3(l+1) = 4.38(l+1) > 1.5(l+1)$. For $V_i = U$: at $l = 0$, $U_1/U_2 > (4/0.72)^2 > 30 > 1.59$; for $l \ge 1$, $U_{l-1}/U_{l+2} > (8 l(l+1)(l+2)/0.72^3)^2 > 450(l+1) > 1.5(l+1)$. Thus (5) holds for all $l \ge 0$, so $B_k \ge B_i$, giving $d = \min(B_i, B_j)$ and $q(h) = \max(0, 1 - F(h+e_k)/F(h)) \le \tilde{p}(h) = p(h)$ by (3).
  - **Case $k = 0$ ($V_k = U, V_i = W$), $m \ge 8$ and all $n \ge 1$:** By monotonicity in $m$, take $m = 8$. By (6), $U_0/U_1 < (2/0.71 + 0.72/4)^2 < 9$, and for $l \ge 1$, $U_l/U_{l+1} < (\frac{2(l+1)}{0.71} + \frac{0.72}{6})^2 < 9(l+1)^2$. On the left-hand side: at $l = 0$, $W_8/W_9 > 18/1.76 > 10.22 > 9$; for $l \ge 1$, we have $|8 - l| \le 6 + l$ (both when $l \le 8$ and when $l > 8$), so dropping positive factors $> 1$ gives $W_{|8-l|}/W_{9+l} \ge W_{6+l}/W_{9+l} > 8(l+7)(l+8)(l+9)/1.76^3 > 1.46 \cdot 8 (l+1)^2 = 11.68(l+1)^2 > 9(l+1)^2$. Thus (5) holds for all $l \ge 0$, proving $B_0 \ge B_2$ and hence $q(0, n, -m) \le \tilde{p}(0, n, -m) = p(0, n, -m)$ for all $m \ge 8, n \ge 1$.
  - **Case $k = 0$, $1 \le m \le 7$ and $n \ge 6$:** At $h = (0, n, -m)$, $B_1 = F(0, n, -m)$ and $B_0 = F(1, 1-n, -m) = F(0, n, m+1)$ (by negation and translation by $+1$). By (P1), since $m + 1 > -m$, the ratio $n \mapsto B_0/B_1 = F(0, n, m+1)/F(0, n, -m)$ is nondecreasing in $n$. `run.py` certifies $F(0, 6, m+1) > F(0, 6, -m)$ for every $m \in \{1, \dots, 7\}$, proving $B_0 > B_1$ and hence $d = \min(B_1, B_2)$ and $q(h) \le \tilde{p}(h) = p(h)$ for all $1 \le m \le 7, n \ge 6$.
  - **Case $k = 0$, finite box $1 \le m \le 7$ and $1 \le n \le 5$:** For $(n, m) \in \{(2,1), (3,1), (4,1)\}$, $p = q$ by definition. For $(n, m) \in \{(1,2), (1,3), (1,4)\}$, `run.py` certifies $q(0, m, -1) + q(0, 1, -m) < 1$, giving $p = 1 - q(0, m, -1) > q$. For the remaining 29 pairs $(n, m)$ in the box, `run.py` certifies $q(0, n, -m) < \tilde{p}(0, n, -m) = p(0, n, -m)$.

### (C) Monotonicity: $p(h) \ge p(h + e_r)$ for all $h \in \mathbb{Z}^3$ and $r \in \{0, 1, 2\}$
By antisymmetry $p(-h) = 1 - p(h)$, a unit step $h \to h + e_r$ is equivalent to $(-h - e_r) \to (-h)$. Steps starting at $p = 1$ or ending at $p = 0$ are automatic (covering all transitions involving $\ge 2$ same-sign coordinates or $(\pm n, 0, 0)$). The remaining unit steps up to negation and $1 \leftrightarrow 2$ symmetry are:
1. **$(0, 0, 0) \to (0, 1, 0)$:** `run.py` certifies $q(0, 1, 0) < 1/2$.
2. **$(0, n, 0) \to (0, n+1, 0)$ ($n \ge 1$):** $q(0, n, 0) = \max(0, 1 - \min(F(0, n, 1)/F(0, n, 0), F(1, n, 0)/F(0, n, 0)))$ is nonincreasing in $n$ by (P1).
3. **Mixed to axis: $(-1, n, 0) \to (0, n, 0)$ and $(0, n, -1) \to (0, n, 0)$ ($n \ge 1$):** For $n \ge 7$, $p(0, n, 0) = q(0, n, 0) = 0 \le p$ automatically. For $1 \le n \le 6$, `run.py` certifies $q(0, n, 0) < \tilde{p}(-1, n, 0)$ and $q(0, n, 0) < p(0, n, -1)$.
4. **Within mixed $k \in \{1, 2\}$:** $p = \tilde{p}$ throughout, which is nonincreasing in both nonzero coordinates by (P1).
5. **Within mixed $k = 0$:** Away from $\mathcal{E}_+ \cup \mathcal{E}_-$, $p = \tilde{p}$ is nonincreasing in both nonzero coordinates by (P1). Every unit step touching $\mathcal{E}_-$ is equivalent by negation and $1 \leftrightarrow 2$ symmetry to a unit step touching $\mathcal{E}_+$. For the three points $(0, n, -1)$ ($n = 2, 3, 4$) in $\mathcal{E}_+$, steps changing $h_0$ go to $p = 0$ (up) or from $p = 1$ (down); steps increasing $h_2$ to $0$ are covered in item 3 above; and `run.py` certifies the remaining horizontal chain $1/2 > q(0, 2, -1) > q(0, 3, -1) > q(0, 4, -1) > \tilde{p}(0, 5, -1)$ and vertical entries $\tilde{p}(0, n, -2) > q(0, n, -1)$ ($n = 2, 3, 4$).

Thus $p$ is globally nonincreasing, antisymmetric, dominates $q$ everywhere, and equals $0$ (resp. $1$) whenever at least two leaves are strictly positive (resp. strictly negative).

---

## 4. Contradiction via Uniqueness and Alternating Arms

With the monotone antisymmetric junction coloring $p(h)$ in hand, replacing each junction one at a time conditional on $h$ yields from (4) that for every set $S$ of internal sites,
$$
\mathbb{P}(S \text{ has no minus path to a pin}) \le \frac{4C}{|S|}.
$$
The remainder of the argument follows PR #297655 Section 6 verbatim (requiring only monotonicity, antisymmetry, and $p(h) = 0$ on $\ge 2$ positive leaves / $p(h) = 1$ on $\ge 2$ negative leaves):
1. Recentering about a uniform site in growing boxes and using tightness from (1) gives a translation-invariant local limit of heights and independent junction uniforms with finite-modification absolute continuity.
2. Raising all heights in a square $D$ to $\ge 1$ preserves all existing plus edges and merges all plus components meeting $D$ (since every junction with $\ge 2$ leaves in $D$ has $p(h) = 0$, hence is strictly plus). By the Burton–Keane counting argument, there is almost surely at most one infinite plus component (and by sign symmetry, at most one infinite minus component), and similarly at most one infinite component of each color in the exterior of $D$ (by lowering $D$ to $\le -1$, making every interior junction strictly minus).
3. Conditioning on $|h_a|$ (about $0$), the signs of nonzero heights together with the ordered junction uniforms are positively associated (by (P1)) and sign-symmetric. Taking $D$ large enough that $4C/|D| < (1/16)^4 / 4$, the standard four-arc scanning argument produces four cyclically alternating exits of $D$ with infinite exterior paths of alternating colors (`+, -, +, -`).
4. By exterior uniqueness, the two plus rays join in the exterior and the two minus rays join in the exterior. Since the incidence graph is planar, every junction has a single color (so opposite-color paths cannot share a junction), and every original site has degree $3$ (so opposite-color simple paths cannot cross at an original site), planar separation on the one-point compactified exterior yields a contradiction.

Hence the square-lattice XY model cannot have exponential decay at $\beta = 2.4685186$, proving $T_c \ge 5000000/12342593$.

---

## 5. Upper Endpoint and Error Analysis of `run.py`

Running `python3 -I run.py` verifies all rational inequalities using Python's `fractions.Fraction` with zero floating-point operations:
- **Bessel enclosures:** For $0 < t < 2$ and $n \ge 0$, `bessel_iv(t, n)` sums $J = 30$ terms of $I_n(t) = \sum_{j \ge 0} \frac{(t/2)^{n+2j}}{j!(n+j)!}$. The remainder is bounded by the geometric majorant $T_{J-1}\rho/(1 - \rho)$ with $\rho = (t/2)^2/[J(J + n)] < 1$. Outward rounding onto the grid $10^{-55}\mathbb{Z}$ preserves rigorous inclusion.
- **Star-sum truncation:** For $0 < t < 2$, $I_0(t) = \sum_{j \ge 0} (t/2)^{2j}/(j!)^2 < \sum_{j \ge 0} 1/j! = e < 3$, so $I_n(t) \le \frac{(t/2)^n}{n!} I_0(t) < 3/n!$. For any $(a, b, c)$ with $m = \max(|a|, |b|, |c|)$ and truncation $K = 28$ (all evaluated triples have $m \le 8$, so $\text{rem} = K + 1 - m \ge 21$), every omitted term $|s| \ge K + 1$ has all four Bessel indices at least $|s| - m \ge \text{rem}$, hence summand at most $81/((|s|-m)!)^4$ with ratio at most $1/(\text{rem}+1)^4 < 1/2$. Summing both tails adds at most $324/(\text{rem}!)^4 < 10^{-76}$ to the upper bound of $F(a, b, c)$.
- **Interval propagation:** Every division and minimum in $q(h)$ and $\tilde{p}(h)$ is rounded outward so all inequalities are checked conservatively (`lo > hi` or `hi + hi < 1`).
- **Upper endpoint:** By the Aizenman–Simon comparison $\langle \sigma_0 \cdot \sigma_x \rangle^{\text{XY}}_\beta \le \langle \sigma_0 \sigma_x \rangle^{\text{Ising}}_{\beta/2}$ and $\beta_c^{\text{Ising}} = \frac{1}{2}\ln(1 + \sqrt{2})$, we have $T_c \le 1/\ln(1 + \sqrt{2})$. `run.py` checks $0 < s = 4142135/10^7 < \sqrt{2} - 1$ via $(1+s)^2 < 2$ and sums the positive Taylor terms $2 \sum_{j=1,3,\dots,19} s^j/j > 5000/5673$, certifying $T_c \le 5673/5000$.
