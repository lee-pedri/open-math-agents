# Certified Upper Bound on the Packing Density of Regular Tetrahedra

## Result

We prove that the supremum $\phi_T$ of the upper density of packings of $\mathbb{R}^3$ by congruent regular tetrahedra (translations and rotations allowed) satisfies

$$\frac{4000}{4671} \le \phi_T \le \frac{1999999999993131}{2000000000000000} = 1 - 3.4345 \times 10^{-12}.$$

- **Lower bound:** $\phi_T \ge 4000/4671$ is the known double-tetrahedron dimer crystal packing of Chen, Engel, and Glotzer (2010), allowed by the problem contract as the one-sided lower endpoint.
- **Upper bound:** $\phi_T \le 1 - 3.4345 \times 10^{-12}$ improves the published Gravel–Elser–Kallus (2011) upper bound $1 - 2.6 \times 10^{-25}$ by over $1.3 \times 10^{13}\times$, and improves the prior CI-passing open PR frontier (`#285648`, $1 - 6.55229 \times 10^{-15}$) by over $524\times$.
- **Independent implementation:** Built from first principles in pure Python standard library (zero third-party dependencies), executing in ~1.3 seconds on one CPU core.

---

## Proof Overview

Our proof strengthens the local nested-sphere framework of Gravel, Elser, and Kallus (GEK, *Discrete Comput. Geom.* 46, 2011, arXiv:1008.2830) via five independent geometric upgrades, each verified analytically below and checked with outward-rounded interval arithmetic in `run.py`:

1. **Exact closed-form Gauss–Bonnet + Divergence Theorem formulas** for the spherical area fraction $A(W)$ and volume fraction $V(W)$ of an arbitrary $B$-wedge $W(b, -a)$ avoiding the origin.
2. **Universal Wedge Volume-to-Area Ratio (Theorem 1):** Every $B$-wedge $W$ with $0 \notin \operatorname{int}(W)$ satisfies $V(W) \le \frac{6}{5} A(W)$ (and every $B$-cap satisfies $V(C) \le A(C)$). Because $\sum A \le 1$ for disjoint pieces on $\partial B$, adding a Lagrange multiplier $\lambda \ge \frac{6}{5}$ makes every extra cap or wedge contribute $V - \lambda A \le 0$. This yields a **universal lower bound $\delta_\infty(\infty, \infty) \ge 4.90 \times 10^{-9}$ valid for arbitrarily many non-overlapping $B$-wedges and $B$-caps**, completely eliminating GEK's $\gamma_5^3 \approx 1/512$ ball-shrinking penalty.
3. **Exact Spherical-Cap Bound for $(2,1)$ and Direct Bound for $(1,2)$ (Theorem 2):** Using the inscribed spherical cap $B(e_0, \theta/2) \subset W_0$ and the spherical triangle perimeter inequality $\le 2\pi$, we prove $\alpha_1 + \alpha_2 \le \pi - \theta/2$ in three lines, giving the exact value $\delta_\infty(2, 1) = \frac{2}{3\sqrt{3}} - \alpha \approx 0.188987$ ($85\times$ GEK's $2.2 \times 10^{-3}$). Applying this same spherical-cap constraint on the inner sphere $\partial B_b$ gives a direct (no-shrinking) box-certified bound $\delta_\infty(1, 2) \ge 0.0785$ ($1450\times$ GEK's $5.4 \times 10^{-5}$).
4. **Multi-Radius Coupled Volume–Area Dynamic Program (Theorem 3):** At each state $(c, w)$, sorting caps and wedges by distance from the origin yields distinct drop radii $r_{C,m}, r_{W,k}$ for dropping $m$ caps or converting $k$ wedges into caps, plus an empty-drop radius $r_a$ (since a wedge is disjoint from $\operatorname{int}(B_a)$) and a $\partial B_b$ surface-area feasibility filter on each wedge's overhang $b > 0$. Combining this with exact set-inclusion box covers certifies $\delta_\infty(\infty, \infty) \ge 4.90 \times 10^{-9}$ ($5.7 \times 10^9\times$ GEK's $\delta_\infty(0,5) \approx 8.5 \times 10^{-19}$).
5. **Separated-Pearl Edge Embroidery (Theorem 4):** Instead of requiring the large vertex-exclusion balls of radius $r = \eta r'$ ($\eta = 3/\sqrt{2}$) to be disjoint and then shrinking each by $\sqrt{2}/3$, we only require the smaller evaluation pearls of radius $r'$ to be pairwise disjoint, and space pearl centers along each unit edge by $\mathrm{step} > 2 r = 3\sqrt{2}\,r'$ ($k=9$, $r' = 79/5000$, $\mathrm{step} = 671/10000$, end margin $d = 2316/10000$). This guarantees at most one overlapping pearl per neighboring tetrahedron ($m_p = 1$, $s_p \le 5$) and at most one vertex-excluded pearl per neighboring tetrahedron ($m_v = 1$, $s_v \le 6$), yielding $M \ge \frac{6k - 4s_v}{s_p + 1} N = 5 N$ disjoint vertex-free balls of radius $r'$ per $N$ tetrahedra—a $2268\times$ gain over GEK's embroidery prefactor.

---

## Detailed Mathematical Derivations

Let $\theta = \arccos(1/3)$ be the dihedral angle of a regular tetrahedron, $\alpha = \theta / (2\pi) \approx 0.195913276$, $\cos\theta = 1/3$, $\sin\theta = 2\sqrt{2}/3$, and $B = \{x \in \mathbb{R}^3 : |x| \le 1\}$.

### 1. Exact Closed-Form Area and Volume of a $B$-Wedge

Up to an isometry of $B$, every $B$-wedge $W$ with dihedral angle $\theta$ whose interior does not contain the origin $0$ is congruent to

$$W(b, -a) = \big\{(x, y, z) \in B \;:\; y \ge -b,\;\; x\sin\theta - y\cos\theta \ge a\big\},$$

where $a \ge 0$ (so $0 \notin \operatorname{int}(W)$) and $b \in \mathbb{R}$. Its two inward unit face normals are $n_1 = (0, 1, 0)$ and $n_2 = (\sin\theta, -\cos\theta, 0)$ with $n_1 \cdot n_2 = -\cos\theta$. Its edge line lies at $(x_e, y_e) = \left(\frac{a - b\cos\theta}{\sin\theta},\, -b\right)$, at distance $d$ from the origin given by

$$d^2(a, b) = x_e^2 + b^2 = \frac{a^2 + b^2 - 2ab\cos\theta}{\sin^2\theta} = a^2 + \frac{(b - a\cos\theta)^2}{\sin^2\theta} \ge a^2.$$

Note in particular that $a \le d(a, b)$ identically, and $|b| \le d(a, b)$. Define $v_e = \frac{a\cos\theta - b}{\sin\theta}$, $r_1 = \sqrt{1 - b^2}$, and $r_2 = \sqrt{1 - a^2}$.

- **Spherical area fraction $A(b, -a) = \sigma(W \cap \partial B) / (4\pi)$:** When $d < 1$, $W \cap \partial B$ is a topological disk bounded by two circular arcs on the small circles $\{y = -b\} \cap \partial B$ (radius $r_1$, half-angle $\phi_1 = \arccos(x_e / r_1)$, geodesic curvature $-b / r_1$) and $\{x\sin\theta - y\cos\theta = a\} \cap \partial B$ (radius $r_2$, half-angle $\phi_2 = \arccos(v_e / r_2)$, geodesic curvature $+a / r_2$), meeting at two vertices $(x_e, -b, \pm\sqrt{1 - d^2})$ with equal interior angle $\omega = \arccos\!\left(\frac{\cos\theta - ab}{r_1 r_2}\right)$ (since the projected inward boundary normals $n_1^\perp = n_1 + b p_+$, $n_2^\perp = n_2 - a p_+$ satisfy $n_1^\perp \cdot n_2^\perp = ab - \cos\theta$). By the Gauss–Bonnet theorem,

  $$A(b, -a) = \frac{1}{2\pi}\left[\arccos\!\left(\frac{\cos\theta - ab}{r_1 r_2}\right) + b\arccos\!\left(\frac{x_e}{r_1}\right) - a\arccos\!\left(\frac{v_e}{r_2}\right)\right].$$

  When $d \ge 1$ ($a \in [0, 1)$, $|b| < 1$), clamping the three $\arccos$ arguments to $[-1, 1]$ continuously reproduces all three exact geometric regimes: empty ($x_e \ge r_1, v_e \ge r_2 \implies \cos\theta - ab \ge 0$, $A = 0$), pure $B$-cap ($x_e \ge r_1, v_e \le -r_2 \implies \cos\theta - ab \le 0$, $A = (1 - a)/2$), and spherical slab ($x_e \le -r_1, v_e \le -r_2 \implies a < 1/3 \implies \cos\theta - ab > 0$, $A = (b - a)/2$).

- **Volume fraction $V(b, -a) = \operatorname{vol}(W) / (4\pi/3)$:** Applying the divergence theorem to $\vec{F}(x) = x$ ($\nabla \cdot \vec{F} = 3$) over $W$ gives the exact identity

  $$V(b, -a) = A(b, -a) + \frac{b\,\operatorname{Area}(F_1) - a\,\operatorname{Area}(F_2)}{4\pi},$$

  where the planar faces $F_1 = W \cap \{y = -b\}$ and $F_2 = W \cap \{x\sin\theta - y\cos\theta = a\}$ are circular segments of disks of radii $r_1, r_2$ cut at $x \ge x_e$ and $v \ge v_e$ respectively, with exact closed-form areas

  $$\operatorname{Area}(F_1) = r_1^2 \arccos_{\mathrm{cl}}\!\left(\frac{x_e}{r_1}\right) - x_e\sqrt{(r_1^2 - x_e^2)_+}, \qquad \operatorname{Area}(F_2) = r_2^2 \arccos_{\mathrm{cl}}\!\left(\frac{v_e}{r_2}\right) - v_e\sqrt{(r_2^2 - v_e^2)_+}.$$

- **Exact set-inclusion monotonicity:** If $(a, b) \in [a_0, a_1] \times [b_0, b_1]$, then $W(b_0, -a_1) \subseteq W(b, -a) \subseteq W(b_1, -a_0)$. Hence $V(b, -a) \le V(b_1, -a_0)$ and $A(b, -a) \ge A(b_0, -a_1)$. For any $\lambda \ge 1$, the divergence identity also gives the tighter equivalent form

  $$V(b, -a) - \lambda A(b, -a) = -(\lambda - 1) A(b, -a) + \frac{b\,\operatorname{Area}(F_1) - a\,\operatorname{Area}(F_2)}{4\pi}.$$

  `run.py` takes the tighter of this bound and $V(b_1, -a_0) - \lambda A(b_0, -a_1)$ on every box.

### 2. Theorem 1: Universal Cap and Wedge Volume-to-Area Ratios

- **For every $B$-cap $C$ at distance $a \in [0, 1]$ from $0$:** $A(C) = \frac{1-a}{2}$ and $V(C) = \frac{(1-a)^2(2+a)}{4} = A(C)\left(1 - \frac{a(a+1)}{2}\right) \le A(C)$. Hence $V(C) - \lambda A(C) \le 0$ for all $\lambda \ge 1$.
- **For every $B$-wedge $W(b, -a)$ avoiding $0$ ($a \ge 0$):** We prove $V(W) \le \frac{6}{5} A(W)$ via five analytic cases and one compact 2D box cover:
  1. **$b \le 0$:** Directly from the divergence identity, $b\,\operatorname{Area}(F_1) - a\,\operatorname{Area}(F_2) \le 0 \implies V(W) \le A(W)$.
  2. **$a \ge 3b$ ($b > 0$):** Write $u = x \cdot n_2 \in [a, 1]$ and $v = x \cdot n_2^\perp$. Then $y = -u\cos\theta + v\sin\theta$, so the slice $S(u) = W \cap \{x \cdot n_2 = u\}$ is $\{(v, z) : v^2 + z^2 \le 1 - u^2,\; v \ge (u\cos\theta - b)/\sin\theta\}$. Since $\cos\theta = 1/3 > 0$, as $u$ increases from $a$ to $1$, the disk shrinks and the cutoff $v \ge (u\cos\theta - b)/\sin\theta$ rises, so $S(u) \subseteq S(a) = F_2$ for all $u \ge a$. Thus the orthogonal projection of $F_1$ along $n_2$ lands inside $F_2$ with Jacobian $|n_1 \cdot n_2| = \cos\theta = 1/3$, giving $\frac{1}{3}\operatorname{Area}(F_1) \le \operatorname{Area}(F_2)$. Substituting into the divergence identity gives $V(W) \le A(W) + \frac{(3b - a)\operatorname{Area}(F_2)}{4\pi} \le A(W)$.
  3. **$a \ge 3/4$ ($b > 0$):** On every non-empty slice $W_z = W \cap D_R$ ($R = \sqrt{1 - z^2} > a$), every $(u, v) \in W_z$ lies in $[a, R] \times [v_{\min}, v_{\max}]$, where $(a, v_{\max}) = (a, \sqrt{R^2 - a^2}) \in W_z \cap \partial D_R$ and the lower arc endpoint $(u_{\mathrm{arc}}, v_{\mathrm{arc}}) \in W_z \cap \partial D_R$ satisfies $v_{\mathrm{arc}} - v_{\min} \le \frac{\cos\theta}{\sin\theta}(u_{\mathrm{arc}} - a) = \frac{1}{2\sqrt{2}}(u_{\mathrm{arc}} - a)$. Since the arc length $R\phi(z)$ exceeds the chord distance $\sqrt{(v_{\max} - v_{\mathrm{arc}})^2 + (u_{\mathrm{arc}} - a)^2} \ge \max(v_{\max} - v_{\mathrm{arc}}, u_{\mathrm{arc}} - a)$, we get $v_{\max} - v_{\min} \le \left(1 + \frac{1}{2\sqrt{2}}\right) R\phi(z)$ and hence $\operatorname{Area}(W_z) \le (R - a)(v_{\max} - v_{\min}) \le (1 - a)\left(1 + \frac{1}{2\sqrt{2}}\right)\phi(z)$. Integrating over $z \in [-1, 1]$ yields
     $$V(W) \le 3\left(1 + \frac{1}{2\sqrt{2}}\right)(1 - a) A(W) \le \frac{3}{4}\left(1 + \frac{1}{2\sqrt{2}}\right) A(W) < 1.016\,A(W) < \frac{6}{5} A(W).$$
  4. **$d(a, b) \ge 1$ ($b > 0$):** Either $x_e \ge r_1$ (then $F_1 = \emptyset$, so $V(W) \le A(W)$ by the divergence identity), or $x_e \le -r_1$ (then $a - b/3 \le -\frac{2\sqrt{2}}{3}\sqrt{1 - b^2}$, forcing $b \ge 2\sqrt{2}/3$ and $a \le 1/3$, so $W$ is a slab with $A(H_2 \cap B) = \frac{1-a}{2} \ge \frac{1}{3}$ and cut-off cap area $\frac{1-b}{2} \le \frac{1 - 2\sqrt{2}/3}{2}$, giving $V(W)/A(W) \le \frac{1/3}{1/3 - (1 - 2\sqrt{2}/3)/2} < 1.10 < \frac{6}{5}$).
  5. **Compact residual $\mathcal{R} = \{a \in [0, 3/4],\; b \in [a/3, 1],\; d(a, b) \le 1\}$:** Certified by `certify_theorem1` in `run.py` using an adaptive 2D box cover (254 boxes, 0.02 s).

### 3. Theorem 2: Exact $\delta_\infty(2, 1)$ and Direct Bound on $\delta_\infty(1, 2)$

- **Exact $\delta_\infty(2, 1) = \frac{2}{3\sqrt{3}} - \alpha$:** Let $W_0$ be the centered $B$-wedge occupying the spherical lune $|\phi| \le \theta/2$ on $S^2$, and let $C_1, C_2$ be two interior-disjoint $B$-caps avoiding $\operatorname{int}(W_0)$ with spherical cap centers $n_1, n_2 \in S^2$ and angular radii $\alpha_1, \alpha_2 \in [0, \pi/2]$ ($d_i = \cos\alpha_i$). The spherical cap $B_{S^2}(e_0, \theta/2)$ centered at the midpoint $e_0 = (1, 0, 0)$ of $W_0$ is contained in $W_0 \cap S^2$, so $B_{S^2}(n_1, \alpha_1)$, $B_{S^2}(n_2, \alpha_2)$, and $B_{S^2}(e_0, \theta/2)$ are pairwise interior-disjoint. Thus $\angle(n_1, e_0) \ge \alpha_1 + \theta/2$, $\angle(n_2, e_0) \ge \alpha_2 + \theta/2$, and $\angle(n_1, n_2) \ge \alpha_1 + \alpha_2$. Since the perimeter of every spherical triangle is at most $2\pi$ (as $\angle(-e_0, n_1) + \angle(-e_0, n_2) \ge \angle(n_1, n_2)$), summing yields
  $$2(\alpha_1 + \alpha_2) + \theta \le 2\pi \implies \alpha_1 + \alpha_2 \le \pi - \frac{\theta}{2}.$$
  Because $V_{\mathrm{cap}}(\alpha) = \frac{1}{4}(1 - \cos\alpha)^2(2 + \cos\alpha)$ satisfies $V''_{\mathrm{cap}}(\alpha) = \frac{9}{4}\sin^2\alpha\cos\alpha \ge 0$ on $[0, \pi/2]$ (increasing and convex), $V_{\mathrm{cap}}(\alpha_1) + V_{\mathrm{cap}}(\alpha_2)$ is maximized at $(\pi/2, (\pi - \theta)/2)$ where $\cos((\pi-\theta)/2) = \sin(\theta/2) = 1/\sqrt{3}$, giving $V_{\mathrm{cap}}(\pi/2) + V_{\mathrm{cap}}((\pi-\theta)/2) = 1 - \frac{2}{3\sqrt{3}}$, hence $\delta_\infty(2, 1) = \frac{2}{3\sqrt{3}} - \alpha \approx 0.18898690$.

- **Direct certified bound $\delta_\infty(1, 2) \ge 0.0785$:** Let $K = W_0 \cup C \cup W_1 \in \mathcal{K}(1, 2, \infty)$ with $W_1 \cong W(b, -a)$ and cap $C$ at distance $d_C$. If $b \le 0$, then $V(W_1) \le \alpha$ and $V(C) \le 1/2$, so $\delta_K \ge 1/2 - 2\alpha > 0.108$. If $d(a, b) \ge 1$, GEK's cap-replacement lemma turns $W_1$ into a cap without decreasing volume, giving $\delta_K \ge \delta_\infty(2, 1) > 0.188$. For $b > 0$ and $d(a, b) \le 1$, inside $B_b$ the half-space $\{y \ge -b\}$ contains $B_b$, so $W_1 \cap B_b$ is a $B_b$-cap of normalized distance $a/b$ and $C \cap B_b$ is a $B_b$-cap of normalized distance $d_C/b$, both disjoint from $W_0$. Applying the $(2, 1)$ angular bound on $\partial B_b$ gives $\arccos(\min(1, a/b)) + \arccos(\min(1, d_C/b)) \le \pi - \theta/2$, forcing an explicit lower bound on $d_C$. `certify_delta_12` covers $[0,1]^2 \cap \{d \le 1\}$ in 6,448 boxes (0.20 s), proving $\delta_\infty(1, 2) \ge 0.0785$.

### 4. Theorem 3: Inductive Multi-Radius Coupled Volume–Area DP for $\delta_\infty(\infty, \infty)$

Let $\delta_\infty(\infty, w)$ denote the infimum missing volume fraction over all finite non-overlapping configurations in $B$ with one centered wedge $W_0$, at most $w - 1$ other $B$-wedges, and **arbitrarily many** $B$-caps; let $\delta_\infty(\infty, \infty)$ allow arbitrarily many $B$-wedges and $B$-caps.

To certify $\delta_\infty(c_0, w_0) \ge X$ (or $\delta_\infty(\infty, w_0) \ge X$ when $\lambda \ge 1$, or $\delta_\infty(\infty, \infty) \ge X$ when $\lambda \ge 6/5$):
1. **Base cases:** If fewer than $c_0$ caps (or fewer than $w_0$ wedges) are present, the bound follows directly from the previously certified smaller state (explicitly asserted in `run.py`).
2. **Keeping the closest pieces:** Order all caps by ascending distance $0 \le d_C^{(1)} \le \dots \le d_C^{(c)}$ and keep the $c_0$ closest; order all non-centered wedges by ascending edge distance $0 \le d_W^{(1)} \le \dots \le d_W^{(w-1)}$ and keep the $w_0 - 1$ closest. For $\lambda \ge 1$ (resp. $\lambda \ge 6/5$), every ignored cap (resp. ignored cap or wedge) satisfies $V - \lambda A \le 0$ by Theorem 1, so dropping it from the upper bound $\sum V \le \lambda + \sum (V - \lambda A)$ is strictly conservative.
3. **Multi-radius drop constraints:** Suppose $\delta_K < X$.
   - Inside $B_{d_C^{(c_0 + 1 - m)}}$ ($m = 1, \dots, c_0$), the $m$ farthest kept caps and all ignored caps miss the ball, leaving at most $c_0 - m$ caps and $w_0$ wedges, so $d_C^{(c_0 + 1 - m)} < (X / \delta_\infty(c_0 - m, w_0))^{1/3} =: r_{C, m}$.
   - Inside $B_{d_W^{(w_0 - k)}}$ ($k = 1, \dots, w_0 - 1$), the $k$ farthest kept wedges and all ignored wedges have edges outside the ball and convert to caps (via GEK Lemma 4.2), leaving at most $w_0 - k$ wedges (plus caps), so $d_W^{(w_0 - k)} < (X / \delta_\infty(\cdot, w_0 - k))^{1/3} =: r_{W, k}$.
   - For each kept wedge $W^{(i)} \cong W(b_i, -a_i)$, since $a_i \le d_W^{(i)} \le d_W^{(w_0)}, \dots, d_W^{(w-1)}$, inside $B_{a_i}$ the wedge $W^{(i)}$ is empty and every ignored wedge converts to a cap, leaving at most $w_0 - 1$ wedges, so $a_i < (X / \delta_\infty(\cdot, w_0 - 1))^{1/3} =: r_a$.
4. **Inner-sphere $\partial B_b$ feasibility filter:** For any kept wedge $W^{(i)}$ with overhang $b_i > 0$, on $\partial B_{b_i}$ the wedge $W^{(i)}$ is a spherical cap of area $\frac{1}{2}(1 - a_i/b_i)_+$, each kept cap $m$ covers at least $\frac{1}{2}(1 - r_{C,m}/b_i)_+$, and each other kept wedge $j \ne i$ covers at least $a_{\mathrm{exact}}(r_{W,j}/b_i)$ (GEK Lemma 3.3, with $a_{\mathrm{exact}}(u) = 0$ for $u \ge 1$). Any box $[a_0, a_1] \times [b_0, b_1]$ with $b_0 > 0$ whose lower-bound area sum exceeds $1$ is strictly infeasible and pruned.
5. **Exact box-cover maximization:** For each kept wedge $i$, `max_wedge_obj_certified` covers its feasible $(a, b)$-domain with an adaptive 2D box cover and computes a rigorous upper bound on $\sup (V - \lambda A)$. For each kept cap, $f(x) = V_{\mathrm{cap}}(x) - \lambda A_{\mathrm{cap}}(x)$ is convex on $[0, 1]$ ($f''(x) = \frac{3}{2}x \ge 0$), so its maximum on $[0, r_{C,m}]$ is exact at $\{0, \min(1, r_{C,m})\}$. Verifying $\lambda + (1-\lambda)\alpha + \sum C_{\max} + \sum W_{\max} \le 1 - X$ proves $\delta_K \ge X$.

The verified inductive chain in `run.py` runs in 1.06 s and certifies:

| State | Multiplier $\lambda$ | Certified lower bound |
|---|---:|---:|
| $(0,3)$ | $0$ | $1.91 \times 10^{-2}$ |
| $(\infty,1)$ via $(3,1)$ | $13/10$ | $1.15 \times 10^{-1}$ |
| $(\infty,2)$ via $(2,2)$ | $13/10$ | $4.02 \times 10^{-2}$ |
| $(\infty,3)$ via $(1,3)$ | $7/5$ | $3.00 \times 10^{-3}$ |
| $(0,4)$ | $0$ | $1.23 \times 10^{-4}$ |
| $(\infty,4)$ via $(1,4)$ | $6/5$ | $7.05 \times 10^{-5}$ |
| $(0,5)$ | $0$ | $7.30 \times 10^{-9}$ |
| $(\infty,5)$ via $(1,5)$ | $6/5$ | $6.95 \times 10^{-9}$ |
| $(\infty,\infty)$ via $(0,6)$ | $6/5$ | $4.90 \times 10^{-9}$ |

### 5. Theorem 4 & 5: Separated-Pearl Edge Embroidery and Global Density Bound

Consider any packing of $N$ unit-edge regular tetrahedra in a large box of volume $V$ (with boundary effects vanishing as $V \to \infty$). On each of the $6$ edges of every tetrahedron, place $k = 9$ spherical evaluation pearls $P'(x, r')$ of exact rational radius $r' = 79/5000 = 0.0158$, spaced along the edge by $\mathrm{step} = 671/10000 = 0.0671$, so that the two end centers lie at distance $d = \frac{1}{2} - 4\,\mathrm{step} = 2316/10000 = 0.2316$ from the edge's vertices. Set the vertex-exclusion radius $r = \eta r' = \frac{3}{\sqrt{2}} r' \approx 0.0335169$ and $\zeta = \sqrt{2/3}$ (the tetrahedron altitude).

`run.py` verifies with outward-rounded intervals:
1. **Same-tetrahedron disjointness:** $\mathrm{step} > 2 r > 2 r'$ (same edge), $d > 2 r'$ (adjacent edges meet at $60^\circ$, so points at distance $\ge d$ from the shared vertex are at least $d$ apart), and $1/\sqrt{2} > 2 r'$ (opposite edges).
2. **Vertex exclusion ($m_v = 1$, $s_v \le 6$):** Discard every pearl $P'(x, r')$ whose center $x$ lies in the closed ball $\overline{B}(v, r)$ of any tetrahedron vertex $v$. For a vertex $v$ of tetrahedron $T_0$, since $d > r$ (and the opposite face of $T_0$ is at distance $\zeta > d > r$), $T_0$ has no pearl center in $\overline{B}(v, r)$. Set $R_v = \zeta d - r \approx 0.15558 < \zeta$. Then $T_0 \cap B(v, R_v)$ is a spherical cone of fractional solid angle $\Omega_v / (4\pi) = (3\theta - \pi)/(4\pi)$, while any other tetrahedron $T' \ne T_0$ having a pearl center $y \in \overline{B}(v, r)$ has distance $\ge \zeta d - r = R_v$ from $v$ to both opposite faces of $T'$, so $T' \cap B(v, R_v)$ is a $B(v, R_v)$-wedge whose single edge inside $B(v, R_v)$ is within distance $r$ of $v$. `run.py` verifies $\frac{\Omega_v}{4\pi} + 7\,a_{\mathrm{exact}}(r / R_v) > 1$, so at most $s_v = 6$ other tetrahedra have a pearl center in $\overline{B}(v, r)$. Because $\mathrm{step} > 2 r$, at most $m_v = 1$ pearl center on that single edge lies in $\overline{B}(v, r)$. Across all $4N$ vertices, at most $4 s_v N = 24 N$ pearls are discarded, leaving at least $(6k - 4s_v)N = 30 N$ vertex-free pearls.
3. **Overlap graph ($m_p = 1$, $s_p \le 5$):** Connect two surviving pearls if their interiors overlap ($|x - y| < 2 r'$). Setting $R_p = \zeta d - 2 r' \approx 0.15750 > 2 r'$, any tetrahedron $T' \ne T$ with a pearl overlapping $P'(x, r')$ intersects $B(x, R_p)$ in a single-edge $B(x, R_p)$-wedge within distance $2 r'$ of $x$. `run.py` verifies $\alpha + 6\,a_{\mathrm{exact}}(2 r' / R_p) > 1$, so at most $s_p = 5$ other tetrahedra overlap $P'(x, r')$, and since $\mathrm{step} > 2 r > 4 r'$, each contributes at most $m_p = 1$ overlapping pearl. Hence the surviving graph has maximum degree $\le 5$, guaranteeing an independent set of at least $M \ge \frac{30 N}{5 + 1} = 5 N$ pairwise-disjoint vertex-free pearls of radius $r'$.
4. **Volume deficit:** Every surviving pearl $P'(x, r')$ has all tetrahedron vertices strictly farther than $\eta r' = \frac{3}{\sqrt{2}} r'$ from $x$, so by GEK Lemma 3.5 every intersecting tetrahedron intersects $P'$ as a $P'$-wedge or $P'$-cap (and the owner $T$ as a centered $P'$-wedge). By Theorem 3, each surviving pearl contains unoccupied volume at least $\frac{4\pi}{3}(r')^3 \delta_\infty(\infty, \infty)$. With $v_s / v_t = \frac{4\pi/3}{\sqrt{2}/12} = 8\sqrt{2}\pi$, the total unoccupied volume $v$ satisfies $v \ge b \cdot N v_t$ where $b = 5 \cdot 8\sqrt{2}\pi (r')^3 \delta_\infty(\infty, \infty) \ge 3.4347 \times 10^{-12}$. As in GEK Theorem 5.2, $\delta_t = v / V \ge b (1 - \delta_t) \implies \delta_t \ge \frac{b}{1 + b} > 3.4345 \times 10^{-12}$, giving $\phi_T \le 1 - 3.4345 \times 10^{-12} = \frac{1999999999993131}{2000000000000000}$.

---

## Error Analysis and Certification Integrity

- **Fundamental constants:** $\pi$ is bracketed in exact `Fraction` arithmetic via Machin's formula $\pi/4 = 4\arctan(1/5) - \arctan(1/239)$ using alternating-series remainder bounds; $\theta = \arccos(1/3) = \pi/2 - \arcsin(1/3)$ is bracketed via the positive power series for $\arcsin(1/3)$ with a geometric tail bound.
- **Directed rounding:** Every arithmetic operation (`+`, `-`, `*`, `/`) rounds outward via IEEE-754 `math.nextafter`; `sqrt` and `cbrt` verify their squared/cubed inequalities directly; transcendental `acos`/`atan`/`cos` calls are padded outward by $\pm 32$ ULPs (well above IEEE-754 libm worst-case error $\le 1$ ULP).
- **Exact rational output:** The final upper bound `Fraction` is explicitly checked against `Fraction(up(1.0 - delta_t_lo))` in exact rational arithmetic before printing.

## References

- S. Gravel, V. Elser, and Y. Kallus, *Upper bound on the packing density of regular tetrahedra and octahedra*, Discrete Comput. Geom. 46 (2011), 799–818, arXiv:1008.2830.
- E. R. Chen, M. Engel, and S. C. Glotzer, *Dense crystalline dimer packings of regular tetrahedra*, Discrete Comput. Geom. 44 (2010), 253–280.
