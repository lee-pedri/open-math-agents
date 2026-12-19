# Certified Exact-Rational Enclosure for the Two-Electron Critical Nuclear Charge $Z_c$

This contribution certifies the rigorous rational enclosure

$$\frac{1}{2} \;\le\; Z_c \;\le\; \frac{182207}{200000} = 0.911035 \qquad \bigl(\text{run output: } \bigl[\tfrac{1}{2},\, \tfrac{455517}{500000}\bigr] = [0.5,\, 0.9110340]\bigr)$$

for the critical nuclear charge $Z_c = \inf\{Z > 0 : \inf\sigma(H_Z) < -Z^2/2\}$ of the nonrelativistic infinite-mass two-electron atom $H_Z = -\frac{1}{2}\Delta_1 - \frac{1}{2}\Delta_2 - \frac{Z}{r_1} - \frac{Z}{r_2} + \frac{1}{r_{12}}$ on $L^2(\mathbb{R}^6)$, improving the `0.9111` progress bar to within $5.8 \times 10^{-6}$ of the numerical value $0.911028224077\ldots$ in ~6 seconds with zero floating-point trust in the certification.

## Method

### 1. Lower bound ($Z_c \ge 1/2$)

By Lieb's theorem on maximum negative ionization (E. H. Lieb, *Bound on the maximum negative ionization of atoms and molecules*, Phys. Rev. A 29, 3018 (1984)), any bound state of $N$ electrons with nuclear charge $Z$ satisfies $N < 2Z + 1$. For $N = 2$, this gives $Z > 1/2$ for every binding charge, hence $Z_c \ge 1/2$.

### 2. Upper bound ($Z_c \le 455517/500000 = 0.9110340 < 182207/200000$) via exact rational perimetric integration

By the Rayleigh–Ritz variational principle, any nonzero $\psi \in H^1(\mathbb{R}^6)$ satisfying
$$\langle \psi,\, H_Z \psi \rangle < -\frac{Z^2}{2} \|\psi\|_{L^2(\mathbb{R}^6)}^2$$
proves $\inf\sigma(H_Z) < -Z^2/2$ and therefore $Z_c \le Z$.

We construct $\psi$ as a real integer linear combination of $N = 90$ exchange-symmetric, multi-scale asymmetric Hylleraas basis functions:
$$\phi_p(r_1, r_2, r_{12}) = e^{-a_p r_1 - b_p r_2} r_1^{i_p} r_2^{j_p} r_{12}^{k_p} + e^{-b_p r_1 - a_p r_2} r_1^{j_p} r_2^{i_p} r_{12}^{k_p}$$
with exact rational exponents $(a, b) \in \{(91/100,\, 1/4),\; (91/100,\, 7/100),\; (19/20,\, 3/5)\}$ and total polynomial degree $i + j + k \le \Omega$ ($\Omega = 4, 4, 3$ respectively). The asymmetric scales $(a \approx Z,\; b \ll Z)$ capture the tightly bound inner $1s$ electron together with the diffuse outer electron near $Z_c$. Every basis function lies in $H^1(\mathbb{R}^6)$.

In S-wave $(r_1, r_2, r_{12})$ coordinates, the volume element is $8\pi^2 r_1 r_2 r_{12}\, dr_1\, dr_2\, dr_{12}$ and the kinetic energy density is
$$\frac{1}{2}\bigl(|\nabla_1 \psi|^2 + |\nabla_2 \psi|^2\bigr) = \frac{1}{2}\bigl(\psi_1^2 + \psi_2^2 + 2\psi_u^2\bigr) + \frac{r_1^2 + u^2 - r_2^2}{2 r_1 u}\psi_1\psi_u + \frac{r_2^2 + u^2 - r_1^2}{2 r_2 u}\psi_2\psi_u.$$
Multiplying by $8 r_1 r_2 u$ eliminates all denominators from the overlap, kinetic, nuclear-attraction, and electron-repulsion integrands. Passing to perimetric coordinates $x = r_2 + r_{12} - r_1$, $y = r_1 + r_{12} - r_2$, $z = r_1 + r_2 - r_{12} \in [0, \infty)^3$ (where $r_1 = (y+z)/2$, $r_2 = (x+z)/2$, $r_{12} = (x+y)/2$, and $dr_1\, dr_2\, dr_{12} = \frac{1}{4} dx\, dy\, dz$) reduces every required moment integral
$$M(i, j, k;\, \alpha, \beta) = 8 \int r_1^i r_2^j r_{12}^k e^{-\alpha r_1 - \beta r_2}\, dr_1\, dr_2\, dr_{12}$$
to a finite binomial sum of products of exact 1D gamma integrals $\int_0^\infty t^n e^{-p t}\, dt = n! / p^{n+1}$, which are **exact rational numbers** for all rational $\alpha, \beta > 0$.

## Error Analysis

- **Heuristic search (untrusted)**: `run.py` solves the preconditioned $90 \times 90$ generalized eigenvalue problem in `float64` at $Z = 0.911035$ solely to propose an integer coefficient vector $c \in \mathbb{Z}^{90}$.
- **Exact rational certification (zero rounding error)**: All moment tables $M(i, j, k;\, \alpha, \beta)$ and the four exact quadratic forms $Q_S = \|\psi\|_2^2/\pi^2$, $Q_T = \langle \psi, T\psi\rangle/\pi^2$, $Q_{V_{\mathrm{nuc}}}$, and $Q_{V_{\mathrm{ee}}}$ are evaluated entirely in Python's exact `fractions.Fraction` arithmetic. `run.py` explicitly asserts $Q_S > 0$ and
  $$Q_T + Z_{\mathrm{hi}} Q_{V_{\mathrm{nuc}}} + Q_{V_{\mathrm{ee}}} + \frac{Z_{\mathrm{hi}}^2}{2} Q_S < 0$$
  at $Z_{\mathrm{hi}} = 455517/500000 = 0.9110340$ with zero floating-point approximation.
