# Certified Enclosure for the Honeycomb-Lattice Monomer-Dimer Entropy

This contribution certifies the rigorous rational enclosure

$$\frac{581700366379401}{10^{15}} = 0.581700366379401 \;\le\; h_{\mathrm{hc}} \;\le\; \frac{72712545797447}{125 \times 10^{12}} = 0.581700366379576$$

of width $1.75 \times 10^{-13}$ (improving the published Abért–Csikvári–Hubai 2015 bound $[0.58170036482,\, 0.58170036794]$ by a factor of $1.78 \times 10^4$) in ~0.3 seconds on one core.

## Mathematical Theorem

Let $T(2p, 2q)$ be the periodic $2p \times 2q$ brick-wall honeycomb torus (identifying row $2p+1 \equiv 1$ and column $2q+1 \equiv 1$), and let $Z(2p, 2q)$ be its number of matchings.

### 1. Vertical transfer matrix and reflection positivity ($W = R_0 R_0^T \succeq 0$)

Fix an even horizontal circumference $2q$. Cutting $T(2p, 2q)$ between consecutive horizontal rows of vertices severs $q$ vertical edges: at odd columns $1, 3, \dots, 2q-1$ between rows $2r-1$ and $2r$, and at even columns $2, 4, \dots, 2q$ between rows $2r$ and $2r+1$. Let $R_0$ ($2^q \times 2^q$) be the single-row transfer matrix from an odd-column cut $u \in \{0,1\}^q$ to an even-column cut $v \in \{0,1\}^q$; its entry $(R_0)_{u,v}$ is the number of matchings on the horizontal cycle $C_{2q}$ after deleting the vertices occupied by $u$ (odd columns) and $v$ (even columns). Because the horizontal cycle $C_{2q}$ is undirected, the next row's transfer matrix $R_1$ (from even-column cut $v$ to odd-column cut $w$) satisfies $R_1 = R_0^T$ identically. Hence the two-row vertical transfer matrix
$$W = R_0 R_1 = R_0 R_0^T \succeq 0$$
is real symmetric positive semidefinite with eigenvalues $\mu_1, \dots, \mu_{2^q} \ge 0$, and for every $p \ge 1$,
$$Z(2p, 2q) = \mathrm{Tr}(W^p) = \sum_{k=1}^{2^q} \mu_k^p.$$

### 2. Horizontal transfer matrix and periodic strip entropy $h_{\mathrm{per}}(2p)$

Fixing an even vertical circumference $2p$, the single-column transfer matrix across column $j$ (even $j$, vertical edges $(2r, 2r+1)$) is the Kronecker product $A_0 = M_4^{\otimes p}$ with
$$M_4 = \begin{pmatrix} 2 & 1 & 1 & 1 \\ 1 & 0 & 1 & 0 \\ 1 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \end{pmatrix},$$
and the odd-column transfer matrix is $A_1 = S A_0 S^{-1}$, where $S$ is the 1-row cyclic shift permutation. Thus $Z(2p, 2q) = \mathrm{Tr}((A_0 A_1)^q)$. Since $(A_0)_{u,0} \ge 1$ and $(A_1)_{0,v} \ge 1$ for all $u, v$, both $A_0 A_1$ and $(A_0 S)^2$ are entrywise strictly positive (hence primitive). Because $S^2$ commutes with $A_0 S$, the unique positive Perron eigenvector $v > 0$ of $A_0 S$ satisfies $S^2 v = v$, giving $(A_0 A_1) v = (A_0 S)^2 S^{-2} v = \rho(A_0 S)^2 v$, and hence $\rho(A_0 A_1) = \rho(A_0 S)^2$. Therefore
$$h_{\mathrm{per}}(2p) := \lim_{q \to \infty} \frac{\ln Z(2p, 2q)}{4pq} = \frac{1}{4p} \ln \rho(A_0 A_1) = \frac{1}{2p} \ln \rho(A_0 S).$$

### 3. Two-sided enclosure (Friedland–Peled 2005)

Let $E_\partial$ be the $2P + q$ wrap-around boundary edges separating the open brick wall $H(2P, 2q)$ from $T(2P, 2q)$. Restricting any torus matching to $E_\partial$ and $H(2P, 2q)$ is injective, so $M(2P, 2q) \le Z(2P, 2q) \le 2^{2P+q} M(2P, 2q)$. Moreover, $H(r \cdot 2P, s \cdot 2q)$ contains $rs$ vertex-disjoint copies of $H(2P, 2q)$, so $M(r \cdot 2P, s \cdot 2q) \ge M(2P, 2q)^{rs}$ and hence $\frac{\ln M(2P, 2q)}{4Pq} \le h_{\mathrm{hc}}$ for all $P, q \ge 1$.

- **Upper bound ($h_{\mathrm{hc}} \le h_{\mathrm{per}}(2p)$)**: For any $P \ge p \ge 1$, $\ell^p$-norm monotonicity on $\mu_k \ge 0$ gives $Z(2P, 2q)^{1/P} \le Z(2p, 2q)^{1/p}$. Taking $\frac{1}{4q}\ln(\cdot)$ and $P, q \to \infty$ with $M(2P, 2q) \le Z(2P, 2q)$ yields $h_{\mathrm{hc}} \le h_{\mathrm{per}}(2p)$.
- **Lower bound ($p\, h_{\mathrm{per}}(2p) - (p-1)\, h_{\mathrm{per}}(2p-2) \le h_{\mathrm{hc}}$)**: By Cauchy–Schwarz, $p \mapsto \ln Z(2p, 2q) = \ln \sum_k \mu_k^p$ is convex, so for every $P > p \ge 2$,
  $$\frac{\ln Z(2P, 2q) - \ln Z(2p, 2q)}{P - p} \ge \ln Z(2p, 2q) - \ln Z(2p-2, 2q).$$
  Dividing by $4q$ and letting $P \to \infty$ (using $\frac{\ln Z(2P, 2q)}{4Pq} \le h_{\mathrm{hc}} + \frac{\ln 2}{2q} + \frac{\ln 2}{4P}$) gives
  $$\frac{\ln Z(2p, 2q) - \ln Z(2p-2, 2q)}{4q} \le h_{\mathrm{hc}} + \frac{\ln 2}{2q}.$$
  Letting $q \to \infty$ yields $p\, h_{\mathrm{per}}(2p) - (p-1)\, h_{\mathrm{per}}(2p-2) \le h_{\mathrm{hc}}$.

## Implementation & Error Analysis

- **Small-count sanity checks**: `run.py` first verifies the exact open-boundary counts $M(1,2)=2$, $M(2,3)=18$, $M(2,5)=148$, and $M(4,4)=2679$.
- **Exact Collatz–Wielandt certification**: For $p = 7$ ($2^{14} = 16{,}384$ states) and $p = 8$ ($2^{16} = 65{,}536$ states), float64 power iteration is used strictly as an untrusted heuristic to generate a positive 54-bit integer witness vector $v = v_{\mathrm{hi}} \cdot 2^{28} + v_{\mathrm{lo}} > 0$. The product $w = (A_0 S) v$ is computed **exactly** in two base-$2^{28}$ `int64` limbs with explicit overflow assertions (`< 2^60` at every Kronecker contraction). Exact Python arbitrary-precision integer cross-multiplication then finds exact rationals $\min_i (w_i / v_i) \le \rho(A_0 S) \le \max_i (w_i / v_i)$ by the Collatz–Wielandt theorem for primitive non-negative matrices.
- **Interval arithmetic**: All logarithms and linear combinations are evaluated in 50-digit `mpmath.iv` outward-rounded interval arithmetic, and the final rational endpoints are outward-rounded to multiples of $10^{-15}$ and explicitly asserted to enclose `[lb_iv.a, ub_iv.b]`.
- **References**: S. Friedland and U. N. Peled, *Theory of Computation of Multidimensional Entropy with an Application to the Monomer-Dimer Problem*, Adv. Appl. Math. 34 (2005), 486–522; M. Abért, P. Csikvári, and T. Hubai, J. Stat. Phys. 161 (2015), 16 (arXiv:1405.6740).
