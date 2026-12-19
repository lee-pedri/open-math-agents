# 2D plane Couette flow is globally stable through Reynolds number 34471937/65536

For the exact streamwise period $L = 1659/1000$, in full-gap and full-velocity units, this certificate proves the rigorous enclosure

$$0 \leq \kappa(1659/1000) \leq 65536/34471937.$$

The proof covers every $0 < Re \leq 34471937/65536$ and every initial perturbation $u_{\mathrm{in}} \in H$ (the $L^2$ closure of smooth, $L$-periodic in $x$, no-slip divergence-free fields on $\mathbb{T}_L \times (-1/2, 1/2)$). Whether the true critical global stability Reynolds number $Re_G(L)$ is finite or infinite remains open.

Run `python -I run.py` with the pinned NumPy package. All certificate witnesses are embedded inside `run.py`. Diagnostic counts print to `stderr`; the final `stdout` line prints the JSON rational enclosure `{"interval": ["0", "65536/34471937"]}` only after every ball-arithmetic, exact-rational, and exact-integer check passes. No optimizer, SDP solver, or time discretization is used during verification.

## Extension by $1/65536$

This is a modified version of the Apache-2.0 code and derivation by [treybeathard-jpg, PR #304796](https://github.com/lefttosolve2/open-math-agents/pull/304796) at `82e9f3145c32a1ccc039ed6610425ce97e55962d`. The compressed data are unchanged. Their field `R` records the design point 526. All operators, tail deductions, stress budgets and vertex bounds are recomputed at $R=34471937/65536$, with $R$ and $R/2$ checked to be exactly representable in binary64 before use. The harmonic budgets retain rational arithmetic. The enclosure is conditional on the analytic reduction and arithmetic model below, pending review.

Each tier tag now gives a starting resolution. If a vertex fails the large Cholesky residual test, it moves to the next tier with identical coordinates and multipliers. The failed test contributes no bound. A final-tier failure aborts verification. All original nodes must produce distinct accepted bounds before checking the cover. The table below gives starting counts.

For an independent check of strictness, the program reports a rational lower bound for each of the four matched-moment polynomials. At depth $d$, homogeneous sample coordinates are scaled by $3\cdot 2^d$, trilinear weights by $27$, and vertex matrices by $2^{28}$. The three inverse evaluation transforms add $6^3$. Dividing the smallest accepted integer coefficient on each box by $(3\cdot 2^d)^2\cdot27\cdot2^{28}\cdot6^3$ and taking the minimum gives a uniform lower bound, since the tensor Bernstein basis is nonnegative and sums to one. Boxes strictly outside the ball need no bound. The reported harmonic budget is rounded upward to a multiple of $10^{-9}$ only after the exact comparisons.

## Origins of the fixed witnesses

PR #304796 builds directly on the Apache-2.0 verifier architecture, Fourier--Legendre operator framework, and witness structure of [rongou, PR #297779](https://github.com/lefttosolve2/open-math-agents/pull/297779) ($Re = 522$), which in turn adapts [CharlyCst, PR #287355](https://github.com/lefttosolve2/open-math-agents/pull/287355) at `cdb52b0ae831f335973c4e399a9e12fe6e688bbe`, [jaykobdetar, PR #265549](https://github.com/lefttosolve2/open-math-agents/pull/265549), and [moussan, PR #271386](https://github.com/lefttosolve2/open-math-agents/pull/271386). None of those earlier pull requests is assumed as a premise; every inequality required for $0 < Re \leq 34471937/65536$ is verified from scratch by `run.py`. For published background see [Fuentes, Goluskin and Chernyshenko](https://arxiv.org/abs/1911.09079), [Darrow, Carlson and Goluskin](https://arxiv.org/abs/2606.18232), and [Zhang](https://doi.org/10.5281/zenodo.24031059).

**Explicit witness provenance.** All seven inner-basin mode profiles ($k = 0, 1, 2, 3$, coefficients, $\eta_i$, $w_i$) and all Stage 3--6 outer $F_{ij}$ identity dictionaries are inherited directly from PR #297779. Stages 1--2 mean backgrounds $W_1, W_2$ and the Stage 2 identity dictionary $F_{ij}$ were refitted for $Re = 526$ (offline Clarabel SOCP/LP and proximal bundle updates); Stages 3--6 outer profiles $(W_j, u_{1,j}, u_{2,j})$ were obtained by scalar rescaling homotopy from PR #297779's profiles; the 5,308 3D moment nodes across Stages 3--6 were synthesized and certified from scratch at $Re = 526$; and the local basin used a two-phase grouped offline search (fitting six representative group stress-identity vectors $\theta^{(g)}$, then optimizing per-cell $(d_{c,i,j}, \sigma_{c,i}, \alpha_{c,i})$ on 17 occupation cells with those quantized $\theta^{(g)}$ fixed).

The following four features are inherited from the 526 construction.

1. **Exact signed predecessor mass term in outer tail removal.** On omitted horizontal harmonics $|k| > K$, every predecessor mean shift and finite-rank moment term vanishes identically, so the combined diagonal mass contribution of $-\dot Q_j + \rho_v S_{j-1} - s_v T_j$ on $|k| > K$ is $+\tfrac{1}{2}(\rho_v - s_v)\|U_k\|^2$ (favorable whenever $\rho_v > s_v$, rather than worst-case $-\tfrac{1}{2}(\rho_v + s_v)\|U_k\|^2$). Thus horizontal tail removal uses $c_{0,h} = \tfrac{1}{2}(s_v - \rho_v + r\|1 - W'\|_\infty)$, while vertical tail removal retains the exact magnitude $c_{0,v} = \tfrac{1}{2}(|s_v - \rho_v| + r\|1 - W'\|_\infty)$.
2. **Adaptive tiered truncation $(N_t, K_t)$ with single stage-wide cover verification.** Each 3D moment vertex is certified independently on one of three exact Fourier--Legendre truncation tiers --- Tier 0 $(N, K) = (35, 7)$ ($\dim = 511$), Tier 1 $(39, 8)$ ($\dim = 647$), or Tier 2 $(43, 10)$ ($\dim = 883$, $\alpha^2 11^2 \approx 1735.6$) --- all satisfying $\dim + 1 \leq 884 \leq 1024$. Because every vertex proves $M_v(z) \geq \ell(z)^T Y_v \ell(z)$ on the **same full infinite-dimensional Hilbert space $V$** prior to trilinear interpolation, certified integer $4\times 4$ matrices $Y_v$ from all three tiers merge into one global duplicate-free dictionary and pass a single exact-integer `check_moment_cover` call per stage. Tiers are processed sequentially.
3. **Grouped cell-dependent equivariant stress identities $\theta^{(g)}$ in the local basin.** Rather than sharing one global identity vector $\theta$ across all occupation cells $[l_c, u_c]$ of $P/I$, the verifier allows each cell to select one of six complete 585-term equivariant identity vectors $\theta^{(g)}$ (each independently annihilating the weighted cubic contraction identically on $V$). Using 17 occupation cells enlarges the certified inner basin radius at $Re = 526$ to $h = 53/1000 = 0.05300$.
4. **Six-stage outer homotopy chain with direct-entry mean Schur certification.** The outer chain closes directly into $I(u) < (53/1000)^2$ in six stages (5,308 total 3D moment nodes across Stages 3--6, with 4,104 on Tier 0).

## Evolution, functionals, and induction

Write $r = Re$, $R = 34471937/65536$, and rescaled time $\tau = t/r$. Inner products $\langle \cdot, \cdot \rangle$ integrate over $\Omega = \mathbb{T}_L \times (-1/2, 1/2)$ and divide by $L$. Put

$$D(v, u) = \langle \nabla v, \nabla u \rangle, \qquad J(v, u) = \langle v, y \partial_x u + (u_2, 0) \rangle, \qquad C_v(u) = \langle u, (u \cdot \nabla) v \rangle.$$

For Leray--Hopf solutions $u \in L^\infty_{\mathrm{loc}}([0,\infty); H) \cap L^2_{\mathrm{loc}}([0,\infty); V)$ in 2D, the Ladyzhenskaya inequality $\|u\|_4^2 \leq c \|u\|_2 \|\nabla u\|_2$ places $(u\cdot\nabla)u \in L^2_{\mathrm{loc}} V'$, giving absolute continuity of $t \mapsto \|u(t)\|_2^2$ and of every fixed-test moment $\langle v, u \rangle$, with

$$\frac{d}{d\tau}\langle v, u \rangle = -D(v, u) - r J(v, u) + r C_v(u), \qquad \frac{1}{2}\frac{d}{d\tau}\|u\|^2 = -D(u, u) - r J(u, u).$$

Every negative time derivative certified below is affine in $r$ for a fixed field $u \in V$. We certify the inequalities at $r = 0$ (formal diffusion endpoint in rescaled time) and $r = R$ on the full infinite-dimensional space $V$, then take the convex combination $(1 - r/R)(\cdot)_0 + (r/R)(\cdot)_R$ to cover every $r \in (0, R]$.

### Storage functionals and order of entry

For each stage $j \in \{1, \dots, 6\}$, let $W_j = (W_j(y), 0)$ be an odd mean shift and let $v_{k,0}, v_{k,1}$ ($k \in \{1, 2\}$, possibly zero) be orthogonal equal-norm quadrature test pairs with complex moments $a_k = \langle v_{k,0}, u \rangle + i \langle v_{k,1}, u \rangle$ and $\|v_{k,0}\|^2 = \|v_{k,1}\|^2 < 1$. Define

$$Q_j = \tfrac{1}{2}\big(\|u + W_j\|^2 - |a_1|^2 - |a_2|^2\big) \geq 0, \qquad S_j = Q_j - \tfrac{1}{2}b_j^2, \qquad E_j = \{u \in H : S_j(u) \leq 0\}, \qquad E_0 = H.$$

With inner quadratic form $I$ and certified radius $h = 53/1000$ defined below, set

$$T_j = Q_j - \tfrac{1}{2}(b_j - 2^{-23})^2 \quad (1 \leq j \leq 5), \qquad T_6 = \tfrac{1}{2}(I - h^2).$$

At each stage $j$, for every $u \in E_{j-1}$ the verifier certifies at $r = 0$ (with base rate $s_j > 0$, $\rho = 0$, shift $= 0$) and at $r = R$ (with vertex-interpolated $\rho(t) \geq 0$ and rate $s_j(t) = s_j + \mathrm{shift}(t) > 0$, $\mathrm{shift}(t) \leq 0$):

$$-\dot Q_j(0) \geq s_j T_j + \epsilon_{j,0}, \qquad -\dot Q_j(R) + \rho(t) S_{j-1} \geq s_j(t) T_j + \epsilon_{j,R},$$

with uniform strictly positive constants $\epsilon_{j,0}, \epsilon_{j,R} > 0$. For any fixed $u \in E_{j-1}$, $S_{j-1}(u) \leq 0$ and $\rho(t) \geq 0$, so discarding $\rho(t) S_{j-1}$ and taking the convex combination $(1 - r/R)(\cdot)_0 + (r/R)(\cdot)_R$ yields

$$-\dot Q_j(r) \geq s_j(r, t) T_j + \epsilon_j, \qquad s_j(r, t) = (1 - r/R)s_j + (r/R)s_j(t) > 0, \quad \epsilon_j = \min(\epsilon_{j,0}, \epsilon_{j,R}) > 0.$$

Whenever $T_j(u) \geq 0$ (in particular whenever $Q_j(u) \geq b_j^2/2$ for $j \leq 5$, or $I(u) \geq h^2$ for $j = 6$), $-\dot Q_j(r) \geq \epsilon_j > 0$. By induction on $j = 1, \dots, 5$ (requiring no geometric nesting $E_j \subset E_{j-1}$), every trajectory enters $E_j$ in finite time and remains in $E_j$ forever after. At $j = 6$, once the trajectory remains in $E_5$, nonnegativity of $Q_6$ forces $I(u(\tau_0)) < h^2$ at some finite time $\tau_0$, after which the local basin inequality keeps $I(u(\tau)) < h^2$ and drives $I(u(\tau)) \to 0$ (hence $\|u(\tau)\|_2 \to 0$) exponentially.

| Stage | Type | Absorbing radius (rounded) | Initial node allocation from the payload (Tier 0 / 1 / 2) |
| ---: | --- | ---: | --- |
| 1 | Absorbing ($W_1$) | 0.18874 | single quadratic form (Tier 2) |
| 2 | Absorbing ($W_2, v_1$) | 0.15542 | two endpoints $x \in \{0, 1\}$ (Tier 2) |
| 3 | Absorbing ($W_3, v_1, v_2$) | 0.11198 | 1,006 nodes (463 / 473 / 70) |
| 4 | Absorbing ($W_4, v_1, v_2$) | 0.08525 | 1,235 nodes (872 / 352 / 11) |
| 5 | Absorbing ($W_5, v_1, v_2$) | 0.06557 | 1,863 nodes (1,751 / 92 / 20) |
| 6 | Direct entry into $I < h^2$ | direct entry ($h = 53/1000$) | 1,204 nodes (1,018 / 73 / 113) |
| **Total** | **6 stages** | **$h = 53/1000$** | **5,308 3D moment nodes (4,104 / 990 / 214)** |

## Fourier--Legendre basis, physical indexing, and supports

With $\alpha = 2\pi / L = 2000\pi/1659$ and normalized Legendre polynomials $\phi_n(y) = \sqrt{2n+1} P_n(2y)$ on $(-1/2, 1/2)$, write $A$ for integration from $-1/2$ in $y$, satisfying $A P_n(2y) = (P_{n+1}(2y) - P_{n-1}(2y))/(2(2n+1))$ for $n \geq 1$. Every $u \in V$ expands uniquely as:

- Mean flow ($k = 0$): $U_0 = \big(\sum_{n \geq 1} c_{0,n} A \phi_n,\, 0\big)$, with physical vertical index $n \geq 1$ stored at 0-based array offset `n - 1` (`0..N-1`).
- Positive harmonics ($k \geq 1$): streamfunction $\psi_k = \sum_{n \geq 2} (c_{k,n} + i d_{k,n}) \frac{i^{n-2}}{\sqrt{2}} A^2 \phi_n$, $U_k = (\psi_k', -i k \alpha \psi_k)$, with physical vertical index $n \geq 2$ stored at 0-based phase offset `n - 2` (`0..N-2` for real coefficients $c_{k,n}$, `N-1..2(N-1)-1` for imaginary coefficients $d_{k,n}$). Negative harmonics satisfy $U_{-k} = \overline{U_k}$.

The coefficient squares sum to the mean derivative energy and paired $\psi_k''$ energies. In `Forms`, `I` and `II` implement $A$ and $A^2$; `gaunt` computes exact triple-product integrals via the three-term recurrence; `fields` stores $(X, Y)$; and `g`, `diff`, `l` represent mass, $D$, and $J$ on retained modes. For a positive test harmonic $p$, the symmetric gradient of its positive Fourier coefficient has rows $(f, g), (g, -f)$ with $f = i p \alpha \psi_p'$ and $g = (\psi_p'' + (p\alpha)^2 \psi_p)/2$, operator norm $\max(|f + ig|, |f - ig|)$, and quadrature stresses $2\operatorname{Re} z, -2\operatorname{Im} z$ where $z = \sum_j \int U_{j+p}^* \operatorname{sym}(\nabla v)_p U_j\, dy$. For the mean test $v_0$, the stress is $\int v_0' u_1 u_2$ with operator norm bound $\sup |v_0'|/2$. `bernstein_poly` bounds polynomial suprema using degree-16 Bernstein coefficients on 32 equal subintervals.

Using $x$-translation symmetry (multiplying harmonic $k$ by $e^{ik\theta}$) and the central symmetry $u(x,y) \mapsto -u(-x,-y)$ (which conjugates the complex harmonic coefficients because $i^{n-2} A\phi_n$ has definite parity), every field $u \in E_{j-1}$ can be mapped without changing any outer functional so that $a_1 \geq 0$ ($\operatorname{Im} a_1 = 0$) and $\operatorname{Im} a_2 \geq 0$.

Exact finite physical supports of all fixed fields and corrections (common across all three tiers):

- Odd mean backgrounds $W_j$ use array offsets `1, 3, ..., 15`, corresponding to **physical mean-derivative indices $n \in \{2, 4, \dots, 16\}$** ($\deg W_j' \leq 16$). Their mass pairings $G_0 W_j$ vanish for $n > 18$.
- Outer positive-harmonic profiles $u_{1,j}, u_{2,j}$ and inner positive-harmonic modes use at most 13 coefficients at **physical indices $n \in \{2, \dots, 14\}$** ($\deg f \leq 15, \deg g \leq 16$). Their mass and diffusion pairings vanish for $n > 18$, and their advection pairings $L_k^H v$ vanish for $n > 19$.
- Outer identity rows $F_{ij}$ use harmonics $|k| \leq 4$ and at most 10 coefficients (physical indices $\leq 10$ for $k=0$ and $\leq 11$ for $k \geq 1$).
- Inner basin stress-identity corrections (`id_deg = 13`, checked only on `Forms(41, 9, 17)`) use harmonics $k \leq 6$ and physical indices $\leq 26$ ($k = 0$) or $\leq 14$ ($k \geq 1$).
- Inner metric $I = \|u\|^2 + \sum_{a=0}^6 \eta_a |a_a|^2$ has all finite-rank moment terms supported on $k \leq 3$ and physical indices $n \leq 18$; on all omitted modes ($|k| > K_t$ or $n > N_t$), $I$ equals the exact $L^2$ mass norm $\|u\|^2$.

Every truncation tier $(N_t, K_t) \in \{(35, 7), (39, 8), (43, 10)\}$ satisfies $K_t \geq 7 > 4$ and $N_t \geq 35 > 19$, so **zero** omitted mode couples to any fixed-field linear, moment, identity, or $H_{\mathrm{in}}$ rank-one term.

## Outer inequalities, parameter domain, and mixed-tier grid certificate

Let $z = (u, 1)$ denote the vector of all real field coefficients augmented by homogeneous coordinate $z_{\mathrm{hom}} = 1$. For a given stage, let $v$ range over its real test quadratures and $a_v = \langle v, u \rangle$. Direct differentiation (using $J(W, u) = 0$ by horizontal averaging) gives

$$-\dot Q_j = D(u, u) + D(W_j, u) + r[J(u, u) - C_{W_j}(u)] - \sum_v a_v [D(v, u) + r J(v, u) - r C_v(u)].$$

`Stage` assembles $-\dot Q_j - s T_j$ (for $j \leq 5$ with mean linear term $D(W_j, u) - s \langle W_j, u \rangle$, implemented as `w - s * gw`; for Stage 6, `direct_entry` adds $s(Q_6 - (b_6 - 2^{-23})^2/2 - T_6)$, cancelling the provisional shifted target completely and replacing it with $T_6 = (I - h^2)/2$). At $r = 0$ there is no cubic term and the base rate $s_j$ is certified directly. At $r = R$ we add $\rho S_{j-1}$ ($\rho \geq 0$), which is nonpositive on $E_{j-1}$.

### Parameter domain and vanishing identities

For a nonzero current test $v$ in harmonic $p \in \{1, 2\}$, let $v_-$ be its predecessor in the same phase. Inverting the rank-one modification of the identity in that phase gives the squared dual norm of the moment in the preceding metric:

$$e_p = \|v\|^2 + \frac{\langle v, v_- \rangle^2}{1 - \|v_-\|^2}.$$

Opposite phases of these real profiles are orthogonal even across stages, and the preceding mean shift is orthogonal to both positive harmonics. The code checks $m_p^2 > b_{j-1}^2 e_p$, ensuring that for every symmetry-reduced $u \in E_{j-1}$, the normalized moment triple

$$t = (x, y, w) = (a_1 / m_1, \operatorname{Re} a_2 / m_2, \operatorname{Im} a_2 / m_2)$$

lies in the octant ball $\{x \geq 0, w \geq 0, x^2 + y^2 + w^2 \leq 1\}$ (at Stage 2 only $x \in [0, 1]$ is active).

Define the four normalized linear functionals $\ell(z) = (\langle v_{1,0}, u \rangle / m_1,\; \langle v_{2,0}, u \rangle / m_2,\; \langle v_{2,1}, u \rangle / m_2,\; z_{\mathrm{hom}})$ (code indices `1, 3, 4, 5`) and the unnormalized imaginary first-moment functional $\ell_2(z) = \langle v_{1,1}, u \rangle$ (not divided by $m_1$, excluded from the normalized `ell` dictionary). On the symmetry-reduced manifold, $\ell_2(z) = 0$ and $\ell(z) = (x, y, w, 1) = (t, 1)$. For fixed parameter $t = (x, y, w)$, multiplier $\rho \geq 0$, and shifted rate $s_v = s + \mathrm{shift} > 0$ ($\mathrm{shift} \leq 0$), the full-space quadratic pencil $M_v(z)$ assembled at vertex $v$ freezes **only** the moment factors multiplying the cubic stresses $C_{v_1}, C_{v_2}$ inside $-\dot Q_j(R)$ (all quadratic moment terms inside $Q_j$, $S_{j-1}$, $T_j$, and $-\dot Q_j$ remain quadratic functions of $z$):

$$M_v(z) = \big(-\dot Q_j(R) + \rho S_{j-1} - s_v T_j\big)\big|_{\text{cubic stress moments fixed to } t} + \mathrm{PHASE}\, \ell_2(z)^2 + \sum_{(i, j) \in F} (f_{ij}^T z)\big(t_i \ell_j(z) - t_j \ell_i(z)\big),$$

where $\mathrm{PHASE} = 15000$ and $t_5 = 1$. Every added $\mathrm{PHASE}$ and $F_{ij}$ term vanishes identically whenever $z = (u, 1)$ satisfies the matched-moment constraints $\ell_2(z) = 0$ and $\ell(z) = (x, y, w, 1)$. For fixed $z$, $M_v(z)$ is jointly affine in $(t, \rho, \mathrm{shift})$.

### Mixed-tier Schur certificate and matched-moment cover positivity

At each vertex $v$, tail removal (below) bounds $M_v(z)$ below on the **full infinite-dimensional space $V$** by a finite matrix; after diagonal congruence `scale` (which scales $z_{\mathrm{hom}}$ by $5$, an invertible change of variables), denote the reduced matrix by $A$ and the four scaled rows of $\ell$ by $T$. With $\mu = 200$, $\epsilon = 2^{-32}$, and dyadic symmetric $4 \times 4$ matrix $Y_v = 2^{-28} Y_{\mathrm{int}}$, the verifier certifies $K = A + \mu T^T T \succeq L L^T + \gamma I$ ($\gamma > 0$), computes a proposal $Z$, encloses $E = T^T - L Z$ and $S = Z^T Z$, and checks with $W = Y_v + \mu I_4$:

$$W \succ 0, \qquad W - (1 + \epsilon) W S W \succ 0, \qquad (1 + \epsilon^{-1}) \|E\|_F^2 \|W\|_F < \gamma.$$

The middle inequality gives $(1 + \epsilon)\|Z W^{1/2}\|_2^2 < 1$; splitting $T z = Z^T L^T z + E^T z$ with weighted Cauchy--Schwarz proves $T^T W T \preceq K$, i.e. $A \succeq T^T Y_v T$, and therefore the **infinite-dimensional** lower bound

$$M_v(z) \geq \ell(z)^T Y_v \ell(z) \qquad \forall z = (u, z_{\mathrm{hom}}) \in V \times \mathbb{R}$$

for **arbitrary** $z$ (note that $Y_v$ itself need not be positive definite; only the matched-moment evaluation $\ell^T Y_v \ell$ needs to be positive). Because every tier $t_v \in \{0, 1, 2\}$ rebuilds `Stage` and `H_in` from the same exact integer profile rows and bounds the **same** full-space pencil $M_v$, certified integer matrices $Y_{\mathrm{int}}$ from all three tiers merge into one global coordinate-unique dictionary `bounds` (duplicates across or within tiers are rejected by `check(pt not in bounds)`).

On each octree box with vertices $v$ and trilinear weights $\lambda_v(t) \geq 0$ ($\sum_v \lambda_v(t) = 1$, $\sum_v \lambda_v(t) v = t$), taking the convex combination $\sum_v \lambda_v(t) M_v(z)$ with interpolated $\rho(t) = \sum_v \lambda_v(t)\rho_v \geq 0$ and $s(t) = \sum_v \lambda_v(t) s_v > 0$, and then restricting to the **matched-moment graph** $z = (u, 1)$ with $\ell_2(z) = 0$ and $\ell(z) = (x, y, w, 1)$ (where both the `PHASE` penalty and all $F_{ij}$ identities vanish identically!), yields

$$-\dot Q_j(R) + \rho(t) S_{j-1} - s(t) T_j = \sum_v \lambda_v(t) M_v(z) \geq (x, y, w, 1) \left(\sum_v \lambda_v(t) Y_v\right) (x, y, w, 1)^T.$$

`check_moment_cover(bounds)` checks in exact Python integers that every box intersecting the octant ball $\{x \geq 0, w \geq 0, x^2 + y^2 + w^2 \leq 1\}$ has all 64 cubic tensor Bernstein coefficients of this matched-moment polynomial strictly positive (`TO_BERNSTEIN / 6` is the exact 1D cubic Bernstein inverse evaluation matrix on $\{0, 1/3, 2/3, 1\}$; because only signs are checked, the three-axis integer transform retains the common positive factor $6^3$ and suppresses common positive sample denominators), proving uniform strict positivity $-\dot Q_j(R) + \rho(t) S_{j-1} - s(t) T_j \geq \epsilon_{j,R} > 0$ on the matched-moment graph throughout $E_{j-1}$.

## Local basin with grouped equivariant stress identities

On `Forms(41, 9, 17)`, using the seven inherited test profiles (one mean, two each in harmonics $1, 2, 3$) with $-1 < \eta_i < 0$ and $w_i > 0$, put

$$I = \|u\|^2 + \sum_{i=0}^6 \eta_i |a_i|^2, \qquad P = \sum_{i=0}^6 w_i |a_i|^2, \qquad \delta = \frac{1}{500}.$$

**Global positivity of $I - P$ on $H$.** `verify_basin` certifies $I - P \succ 0$ on each affected finite harmonic block $k \leq 3$. Taking the $L^2$-orthogonal projection of any $u \in H$ onto the finite span of the retained velocity modes, all moments $a_i$ depend only on that projection while the orthogonal complement contributes its full squared $L^2$ norm to $I - P$. Hence $I - P \succ 0$ on $H$, $I$ is equivalent to $\|u\|^2$, and $0 \leq P(u)/I(u) < 1$ for every $u \in H \setminus \{0\}$.

With $v$ ranging over the real quadratures of profile $i$, define

$$B_r = D(u, u) + r J(u, u) + \sum_{i=0}^6 \eta_i \sum_{v \text{ of } i} \langle v, u \rangle [D(v, u) + r J(v, u)] - \delta \|u\|^2.$$

Then $-\dot I / 2 - \delta \|u\|^2 = B_r - r \sum_{i=0}^6 \eta_i \operatorname{Re}(\overline{a_i} C_i)$. `verify_basin` certifies $B_0 \succ 0$ and $B_R \succ 0$ on $V$. Splitting $B_R = \sum_{j=0}^4 B^{(j)}$ into harmonics $k = 0, 1, 2, 3$ and the combined tail $k \geq 4$ yields five nonnegative forms $B^{(j)} \geq 0$ (each obtained by restricting $B_R$ to the corresponding orthogonal subspace).

### Equivariant stress identities and grouped cells

For each of the 6 groups $g \in \{0, \dots, 5\}$, `basin_identities_spec` uses a complete 585-integer vector $\theta^{(g)}$ (`id_deg = 13`, scale $2^{-30}$) to add real-part corrections to the stresses $C_i$ that preserve $\sum_{i=0}^6 \eta_i \operatorname{Re}(\overline{a_i} C_i)$ identically on $V$. Writing a free complex harmonic coefficient $z_k = c_{k,n} + i d_{k,n}$ (or real $z_0$ at $k = 0$), the identity families are:

- Single positive-frequency mode $j$: add $-i a_j z_0$ to $C_j$ (real contraction with $\overline{a_j}$ vanishes).
- Pair $(a, b)$ of moments at frequencies $p \leq q$, adding to **weighted** stresses $(\eta_a C_a, \eta_b C_b)$:
  - $p = q$: $(b z_0, -a z_0)$ and (for $p > 0$) $(-i b z_0, -i a z_0)$;
  - $p = 0 < q$: $(-\operatorname{Re}(\overline{b} z_q),\, a z_q)$;
  - $0 < p < q$: $(b \overline{z}_{q-p},\, -a z_{q-p})$;
  - $p, q > 0$: sum frequency $(\overline{b} z_{p+q},\, -\overline{a} z_{p+q})$.

Every corrected stress $\widetilde C_i^{(g)}$ retains the $x$-translation equivariance of $a_i$ ($e^{i k_i \theta}$). Because $I, P$, and every $B^{(j)}$ are translation-invariant, certifying for a cell $[l_c, u_c]$ (with assigned group $g = g(c)$, $d_{c,i,j} > 0$, $\sigma_{c,i} > 0$, $\alpha_{c,i} \geq 0$) the LMI

$$\sum_{j=0}^4 d_{c,i,j} B^{(j)} + \alpha_{c,i}(l_c I - P) + \sigma_{c,i}^{-1} \operatorname{Re} \widetilde C_i^{(g)} \succ 0$$

(for both signs $\pm \widetilde C_0^{(g)}$ at $k = 0$) implies $-\operatorname{Re}(e^{-i k_i \theta} \widetilde C_i^{(g)}) \leq \sigma_{c,i} \sum_j d_{c,i,j} B^{(j)}$ for every $\theta$ on $P/I \in [l_c, u_c]$, hence $|\widetilde C_i^{(g)}| \leq \sigma_{c,i} \sum_j d_{c,i,j} B^{(j)}$. The 17 intervals $[l_c, u_c]$ cover $[0, 1]$. For every cell $c$ and each of the five columns $j \in \{0, \dots, 4\}$, `verify_basin` verifies in exact `Fraction` arithmetic:

$$R^2 h^2 u_c \sum_{i=0}^6 \frac{\eta_i^2 \sigma_{c,i}^2 d_{c,i,j}^2}{w_i} < 1.$$

Viewing $v_i = |\eta_i \widetilde C_i^{(g)}| / \sqrt{w_i} \geq 0$ as a nonnegative vector bounded componentwise by $\sum_{j=0}^4 B^{(j)} (|\eta_i| \sigma_{c,i} d_{c,i,j} / \sqrt{w_i})$ (using the positive magnitude $|\eta_i| = -\eta_i > 0$), the Euclidean triangle inequality bounds $\|v\|_2$ by $(\max_j \text{col norm}_j) \cdot B_R$. Contracting via Cauchy--Schwarz against $(\sqrt{w_i}|a_i|)$ (whose Euclidean norm is $\sqrt{P} \leq h \sqrt{u_c}$ whenever $I \leq h^2$) gives, for every $u \neq 0$ with $I(u) \leq h^2$ (so $B_R(u) > 0$), $R \sum_i |\eta_i| |a_i| |\widetilde C_i^{(g)}| < B_R$, and for $u = 0$ equality $0 = 0$ holds trivially. Thus $-\dot I(R)/2 \geq \delta \|u\|^2$ on $I \leq h^2$. Combined with $B_0 \succ 0$ (no cubic term at $r = 0$), convex interpolation in $r$ proves $-\dot I(r)/2 \geq \delta \|u\|^2$ for all $r \in (0, R]$ on $I \leq h^2$, giving exponential decay of $I$ and $\|u\|_2$.

## Removing both infinite tails (outer adaptive tiers and local basin)

For a local stress row, write $d_k = d_{c,i,\min(k,4)}$ and $d_{\min} = \min_k d_k$, weighting mass and coefficient norms by $d_k$ (equivalently rescaling harmonic $k$ by $\sqrt{d_k}$); for outer and linear tests set $d_k = 1$.

### Horizontal tail removal ($|k| > K$)

1. **Outer tests (signed predecessor mass).** Fix a vertex $v = (x, y, w)$ with $\rho \geq 0$, $\mathrm{shift} \leq 0$, $s_v = s + \mathrm{shift} > 0$, and tier $(N, K)$. Let $c_1 = r m_1 \|S(v_1)\|_\infty x$, $c_2 = r m_2 \|S(v_2)\|_\infty \sqrt{y^2 + w^2}$, and $c = c_1 + c_2$. On every omitted harmonic $|k| > K$, all finite-rank moment terms, $F_{ij}$ terms, $W_j$ linear shifts, and $H_{\mathrm{in}}$ rank-one terms vanish, so $Q_j$, $S_{j-1}$, and $I/2$ all reduce to $\tfrac{1}{2}\|U_k\|^2$. Hence the exact diagonal mass contribution of $-s_v T_j + \rho S_{j-1}$ on $|k| > K$ is $+\tfrac{1}{2}(\rho - s_v)\|U_k\|^2 = -\tfrac{1}{2}(s_v - \rho)\|U_k\|^2$. Combining with dissipation $\geq \alpha^2 (K + 1)^2 \|U_k\|^2$, mean stress/advection $\geq -\tfrac{1}{2} r \|1 - W'\|_\infty \|U_k\|^2$, and cross-harmonic stress edges ($2 c_p \|U_k\| \|U_{k+p}\| \leq c_p \|U_k\|^2 + c_p \|U_{k+p}\|^2$, charging at most $2c$ per omitted harmonic and $c_p$ on the retained boundary $K - p < |k| \leq K$), we put $c_{0,h} = \tfrac{1}{2}(s_v - \rho + r\|1 - W'\|_\infty)$. Checking $\alpha^2 (K + 1)^2 - c_{0,h} - 2c > 0$ eliminates $|k| > K$ after deducting $c\, G_K$ on $k = K$ and $c_2\, G_{K-1}$ on $k = K - 1$.
2. **Local basin stress rows (`Forms(41, 9, 17)`).** On omitted harmonics $|k| > K = 9$, the diagonal mass bound in $d_k$-weighted coordinates is $c_0 = R/2 + \delta + \alpha_{c,i} l_c / d_{\min}$. Let $q = \|S(v_i)\|_\infty / \sigma_{c,i}$. Because $p \leq 3$, every boundary and omitted harmonic has weight $d_4$: for positive-frequency stress $p \in \{1, 2, 3\}$, use horizontal charge $q/d_4$ (checking $\alpha^2 (K+1)^2 > c_0 + 2 q/d_4$) and deduct $q$ times unweighted mass on $K - p < |k| \leq K$; for mean stress ($p = 0$), there are no crossing edges, only diagonal cost $q/d_4$ on omitted modes. Linear endpoint checks $B_0, B_R$ use zero stress charge ($q = 0$) and $r \in \{0, R\}$.

### Vertical tail removal ($n > N$ on retained $|k| \leq K$)

`proj` retains the full coefficient identity on retained modes and drops gradient terms reachable from $n \geq N + 1$, so omitted vertical coefficients supply at least their weighted squared coefficient norm $v^2$. In $d_k$-weighted mass coordinates, the bounded mass, advection, stress, and boundary-deduction operator has norm at most:

- **Outer tests:** $C = c_{0,v} + 3c$, where $c_{0,v} = \tfrac{1}{2}(|s_v - \rho| + r\|1 - W'\|_\infty)$ (using `abs_upper_ball()` for $|s_v - \rho|$ because the non-diagonal mass matrix $G_k$ couples $n > N$ to the retained shell).
- **Local basin stress rows:** $C = c_0 + 3 q / d_{\min}$ for positive-frequency stress ($p \in \{1, 2, 3\}$), or $C = c_0 + q / d_{\min}$ for mean stress ($p = 0$).

Because the stress bandwidth is at most $19$ ($15 + 4$ for $YY$, $16 + 3$ for $XY$), omitted modes $n \geq N + 1$ interact only with the retained shell $n \geq j_{\mathrm{sh}} = N + 1 - 19$ ($j_{\mathrm{sh}} \in \{17, 21, 25\}$ across outer tiers; $j_{\mathrm{sh}} = 23$ on `Forms(41, 9, 17)`). By the Legendre antiderivative identity, coefficients supported on $n \geq a$ satisfy the mass bound $L_a = \frac{1 + (K\alpha)^2 / ((2a - 3)(2a + 1))}{(2a - 1)(2a + 3)}$ times squared coefficient norm. If $v$ is the weighted omitted coefficient norm and $u_s$ that of the shell, the extra quadratic contribution is at least $(1 - C L_{N+1}) v^2 - 2 C \sqrt{L_{N+1} L_{j_{\mathrm{sh}}}}\, v u_s$. Checking $1 - C L_{N+1} > 0$ and completing the square deducts $C^2 L_{N+1} L_{j_{\mathrm{sh}}} / (1 - C L_{N+1})$ from the weighted diagonal of the shell (multiplied by $d_k$ in unweighted coordinates), implementing `reduce_form`, `certify_nodes_on_tier`, and `close_tails_basin`.

## Numerical verification and error budget

The verifier assumes IEEE-754 binary64 arithmetic with standard rounded operations/square roots and conventional CPU BLAS dot products (allowing FMA and sum reassociation). Linear solves, matrix inversions, and Cholesky factorizations only propose witnesses; no forward accuracy of those routines is assumed.

- **Payload encoding.** `PAYLOAD` is base64-encoded XZ-compressed JSON. Each `chain` row stores $(b, s, W, v_1, v_2, m_1, m_2)$ scaled by $2^{-35}$ and $F_{ij}$ identity rows scaled by $2^{-30}$. Each 3D node stores `[pt_strs, rho_str, shift_str, tier_id]` (exact rationals and integer tier `0..2`). Inner profiles use scale $2^{-35}$; the six 585-integer vectors `thetas[0..5]` use scale $2^{-30}$; cell parameters (`high`, `theta_idx`, `alpha`, `sigma`, `share`) are exact rationals.
- **Complex $\ell_1$ ball arithmetic (`B`).** `B` encloses a complex center with radius in the $\ell_1$ sum of real and imaginary errors (submultiplicative). Dyadic integers are checked for exact conversion. `wave` uses Machin's identity with 19 alternating arctangent terms (first omitted term bounds truncation; radius $2^{-48}$ covers truncation and conversion). `exactroot` uses integer square root at mesh $2^{-52}$. `gaunt` and `bernstein_poly` build tables in exact `Fraction` before outward conversion.
- **Forward-error bounds, reciprocal enclosure, and underflow padding.** Put $e = 2^{-47} = 64 u$ with binary64 unit roundoff $u = 2^{-53}$. A real component of a length-$n$ complex dot product uses at most $2n$ real multiplications and sums; for all dimensions here ($n \leq 884 \leq 1024$), $q = e(n+1)$ dominates the standard product bound $m u / (1 - m u)$ even for $m = 4(n+1)$. For center magnitudes $a, b$ and radii $x, y$, matrix products enclose radius by $(a(y + qb) + x(b + y))(1 + 4q) + \mathrm{PAD}$ (scalar products use $q = e$); additions use $(r_1 + r_2 + e|c|)(1 + e) + \mathrm{PAD}$; positive-ball reciprocals (`reciprocal()`) enforce real scalar $x > r$ and return center $d = 1/x$ with radius $(d\, r / (x - r) + e\, d)(1 + 4e) + \mathrm{PAD}$; `abs_upper_ball()` rounds $|c| + r$ upward via `np.nextafter(..., np.inf)`. The additive padding $\mathrm{PAD} = 10^{-220}$ dominates all binary64 subnormal/underflow rounding errors across every sum in the verifier.
- **Compressed row-sum and Cholesky residual check (`pd_factor_rowsum`).** At each vertex, fixed matrices contribute symmetrized radii and scalar uncertainty times row sums of $|c| + r$; up to five scaled additions are covered by $12e$ times the absolute combination, plus boundary/shell product and subtraction errors, inflated by $1 + 10^{-9}$ and padded by $10^{-100}$ before entering `pd_factor_rowsum`. Given a proposed factor $L$ at margin $m$, `pd_factor_rowsum` bounds the symmetric residual of $X - L L^T - m I$ by maximum absolute row sum (taking the larger magnitude across transposed entries, adding accumulated radius row sums, plus $4 e n \|L\|_F^2 + e \|X\|_\infty$, using $\||L||L|^T\|_\infty \leq \sqrt{n}\|L\|_F^2$ with $n \leq 1024$), inflated by $1.000001$ plus $10^{-100}$. If this bound is strictly below $m$, the remaining difference rounded downward via `np.nextafter` is a rigorous $\gamma > 0$. For the rectangular solve residual $E = T^T - L Z$ (at most $4 \times 884 = 3536 \leq 4096$ entries), $\|E\|_F^2$ is enclosed using multiplicative inflation $1 + 10^{-10}$ plus additive padding $10^{-100}$. For the $4\times 4$ matrix $W = Y_v + \mu I_4$, $\|W\|_F$ is enclosed with multiplicative inflation $1 + 10^{-10}$ alone (no underflow padding is needed because $W$ is independently verified strictly positive definite with scale well above binary64 subnormal range, and its entries are integer multiples of $2^{-28}$). Integer Bernstein checks and rational harmonic-budget checks have zero rounding error.
