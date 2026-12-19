# Certified Two-Sided Enclosure for the Shastry–Sutherland Dimer Phase Boundary

This contribution certifies the rigorous rational enclosure

$$\frac{2939}{5000} = 0.5878 \;\le\; g_d \;\le\; \frac{143}{200} = 0.715 \qquad \bigl(\text{run output: } \bigl[\tfrac{2939}{5000},\, \tfrac{357447}{500000}\bigr]\bigr)$$

for the exact extent $g_d = \sup\{g \ge 0 : e_0(g) = -3/8\}$ of the dimer-singlet ground-state phase in the spin-$1/2$ Shastry–Sutherland model, running in under 0.5 seconds with zero floating-point trust in either bound. (Note: this is a fast, self-contained exact rational enclosure improving the textbook bounds $[1/2, 1]$; it does not claim to improve the 31/32-site published bounds $[0.5914, 0.7050]$ or larger pending PRs.)

## Method

### 1. Lower bound ($g_d \ge 2939/5000 = 0.5878$) via exact rational $LDL^T$ on an 8-site cluster cover

On the Shastry–Sutherland lattice $\mathbb{Z}^2$, every dimer $D$ defines an 8-site cluster centered on $D = D_0 = (0, 1)$, consisting of:
- the central dimer $D_0 = (0, 1)$ with weight $w_0 = 65/100$;
- the two flanking orthogonal dimers $D_1 = (2, 3)$ and $D_4 = (4, 5)$ whose bases form triangles with sites $0$ and $1$ of $D_0$, each with weight $w_A = (1 - w_0)/2 = 7/40$;
- the two tip sites $6, 7$ belonging to the two orthogonal dimers whose tips form triangles on the base $D_0$;
- the 4 square bonds $(0,6), (1,6), (0,7), (1,7)$ where $D_0$ is the triangle base, each with weight $g_1 = 288/1000$;
- the 4 square bonds $(0,2), (0,3), (1,4), (1,5)$ where $D_1$ or $D_4$ is the triangle base, each with weight $g_2 = g_{\mathrm{lo}} - g_1 = 2998/10000$.

Summing the cluster Hamiltonians $H_D(g_{\mathrm{lo}})$ over all dimers $D$ of an $N$-site torus ($N/2$ dimers):
- Each dimer appears once as $D_0$, once as $D_1$, and once as $D_4$, so its total weight is $w_0 + 2w_A = 1$.
- Each square bond belongs to a unique triangle $(B, t)$ (base dimer $B$, tip site $t$), so it appears once with weight $g_1$ (in $H_B$) and once with weight $g_2$ (in the cluster centered at the dimer containing $t$), total weight $g_1 + g_2 = g_{\mathrm{lo}}$.

Hence $H(g_{\mathrm{lo}}) = \sum_D H_D(g_{\mathrm{lo}})$ identically. Because $H_D(g_{\mathrm{lo}})$ is $\mathrm{SU}(2)$-invariant on an even number of spin-$1/2$ sites ($N = 8$), every irreducible total-spin multiplet ($S = 0, 1, 2, 3, 4$) contains an $S^z = 0$ weight state; thus $H_D(g_{\mathrm{lo}}) + \frac{3}{4} I \succeq 0$ on $(\mathbb{C}^2)^{\otimes 8}$ if and only if its restriction to the $\binom{8}{4} = 70$-dimensional $S^z = 0$ subspace is positive semidefinite. `run.py` certifies $(H_D(2939/5000) + \frac{3}{4} I)|_{S^z = 0} \succeq 0$ via **exact rational pivoted $LDL^T$ factorization** over `fractions.Fraction` (rank $68/70$, exact 2-dimensional dimer-singlet kernel). Summing over all $N/2$ dimers yields $H(2939/5000) \ge -\frac{3}{4}\cdot\frac{N}{2} = -\frac{3}{8} N$, proving $e_0(2939/5000) = -3/8$ and $g_d \ge 2939/5000$.

### 2. Upper bound ($g_d \le 143/200 = 0.715$) via an exact spin-flip-even $4 \times 4$ tiled variational state

Partition $\mathbb{Z}^2$ into disjoint $4 \times 4$ (16-site) tiles shifted by $(1, 0)$ (period 4 in $x$ and $y$). Each tile contains 4 internal dimers and 24 internal square bonds. Using float64 shifted power iteration strictly as an untrusted heuristic in the $\binom{16}{8} = 12{,}870$-dimensional $S^z = 0$ subspace, `run.py` constructs a nonzero **exact integer vector** $|\psi\rangle \in \mathbb{Z}^{12870}$ and explicitly asserts spin-flip symmetry $\psi_{\bar{s}} = \psi_s$ for all basis states $s$.

Because $|\psi\rangle$ lies in $S^z = 0$ and satisfies $X^{\otimes 16}|\psi\rangle = |\psi\rangle$:
- $\langle \psi | S_i^\pm | \psi \rangle = 0$ identically (since $S_i^\pm$ shifts $S^z$ by $\pm 1$);
- $\langle \psi | S_i^z | \psi \rangle = 0$ identically (since $X^{\otimes 16} S_i^z X^{\otimes 16} = -S_i^z$).

Therefore, on the infinite product state $|\Psi\rangle = \bigotimes_t |\psi\rangle_t$ tiled over all $4 \times 4$ blocks, every inter-tile bond $(i \in t_1, j \in t_2)$ has exact expectation value $\langle \Psi | \mathbf{S}_i \cdot \mathbf{S}_j | \Psi \rangle = \langle \psi | \mathbf{S}_i | \psi \rangle \cdot \langle \psi | \mathbf{S}_j | \psi \rangle = 0$. `run.py` evaluates $\langle \psi | 4 H_{\mathrm{dm}} | \psi \rangle$, $\langle \psi | 4 H_{\mathrm{sq}} | \psi \rangle$, and $\langle \psi | \psi \rangle$ in **exact Python arbitrary-precision integers** and certifies in exact `Fraction` arithmetic that the energy per site at $g_{\mathrm{hi}} = 357447/500000 < 143/200$ satisfies $e(g_{\mathrm{hi}}) < -3/8$, proving $g_d \le g_{\mathrm{hi}} < 143/200$.

## Error Analysis

- **Lower bound**: Zero rounding error — matrix construction and pivoted $LDL^T$ factorization are performed entirely in exact `fractions.Fraction` arithmetic.
- **Upper bound**: Zero rounding error in the certification — floating-point arithmetic is used only to propose an integer vector $|\psi\rangle$; spin-flip symmetry, norm positivity, and the Rayleigh-quotient inequality $e(g_{\mathrm{hi}}) < -3/8$ are verified solely in exact Python integer and `Fraction` arithmetic.
