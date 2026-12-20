# Spin-1/2 Pyrochlore Heisenberg Antiferromagnet: Certified Variational Upper Bound

This contribution certifies the exact rational enclosure for the ground-state energy per spin $e_0$ of the nearest-neighbor spin-$1/2$ Heisenberg antiferromagnet on the pyrochlore lattice ($H = \sum_{\langle i,j\rangle} \mathbf{S}_i \cdot \mathbf{S}_j$):

$$
-\frac{3}{4} \le e_0 \le -\frac{305376437}{625000000} = -0.4886022992.
$$

This is a single-sided upper-bound improvement over the previous open-PR frontier (`-0.4885108254` in PR `#300513`), lowering the certified upper endpoint by $9.14738 \times 10^{-5}$ per spin while retaining the elementary exact Anderson lower bound $-3/4$.

## Provenance and Attribution

Apache-2.0. The exact-integer ring-tensor PEPS certification framework in `run.py` (`atom`, `gram`, `opnorm`, `boundary`, `graph`, `edge_orbits`, `circuits`, `estimate`) is adapted from `lefttosolve2/open-math-agents` PR `#300513` (`treybeathard-jpg`), which carries forward the upper-bound certifier of PR `#296447` (`rongou`), building on PR `#294666` (`7fff-zip`), PR `#287021` (`Ajaypal260`), and PR `#220834` (`mrcoven94`).

Our new contribution replaces the variational ring tensor and gauge parameters with a newly optimized $SU(2)$-invariant, $D_6$-covariant $D=5$ ring tensor (`RING`, `PARAMS = (10000000, 376408, 165438)`), together with updated reference shift `REFERENCE = -488646` and two-sided deletion ratio `RATIO = 1000690` ($\rho = 1.000690$).

## Lower Bound ($e_0 \ge -3/4$)

The pyrochlore lattice partitions into corner-sharing up- and down-tetrahedra, with each spin belonging to two tetrahedra (one up, one down), so $N/2$ tetrahedra partition all $3N$ nearest-neighbor bonds. On a single four-spin tetrahedron,

$$
4 H_{\text{tet}} + 6 I = 2 \mathbf{S}_{\text{tot}}^2 = 2 (S_{\text{tot}}^z)^2 + S_{\text{tot}}^+ S_{\text{tot}}^- + S_{\text{tot}}^- S_{\text{tot}}^+ \succeq 0,
$$

which `lower_tetrahedron()` verifies directly in exact integer arithmetic on the 16-dimensional four-spin basis. Thus $H_{\text{tet}} \ge -\frac{3}{2} I$ and $e_0 \ge \frac{1}{2}(-\frac{3}{2}) = -\frac{3}{4}$.

## Upper Bound ($e_0 \le -305376437/625000000$)

### Variational Ring-Tensor PEPS Construction

Following the hard-hexagon covering of the pyrochlore lattice on periodic tori modulo $LA$ ($L \in 6\mathbb{Z}$, $4L^3$ spins, $2L^3$ tetrahedra), each six-spin ring carries a local tensor $Y/\sqrt{N}$ with bond dimension $D = 5$ (virtual space $0 \oplus 1 \oplus 0$: singlet vacuum $0$, triplet $1,2,3$, excited singlet $4$) supported on the 265 virtual tuples with at most two nonzero virtual indices.

We constructed the exact 70-dimensional $SU(2)$-invariant, $D_6$-antisymmetric subspace (negating under cyclic rotation of spins/ports by 1 and under reflection $i \mapsto 1-i$ on spins, $i \mapsto -i$ on ports) and optimized the 70 variational amplitudes in the self-consistent gauge $v_i = \sqrt{(M_I)_{ii}/N}$ by minimizing the zero-external-leg energy $e_{\text{tree}}$ with a smooth two-leg Frobenius penalty $\lambda \sum_{p \in \{1,2,3\}} m_p f(\{0,p\})^2$ ($\lambda = 0.012$) plus single-leg gauge regularization $f(\{0\})^2 \to 0$. The resulting continuous tensor was quantized to exact $D_6$-antisymmetric 32-bit integers (`|y| <= 2^21`, `N <= 2^45`) by orbit averaging, and the unit gauge vector was encoded as the exact rational Pythagorean tuple

$$
v = \frac{(m^2 - 3a^2 - b^2,\ 2ma,\ 2ma,\ 2ma,\ 2mb)}{m^2 + 3a^2 + b^2}, \qquad (m, a, b) = (10000000,\ 376408,\ 165438).
$$

### Exact-Integer Certification

With `REFERENCE = -488646` ($r = -0.488646$), `RATIO = 1000690` ($\rho = 1.000690$), and base geometric decay $\alpha = 0.56$, `run.py` certifies the variational energy in exact integer and rational arithmetic:

1. **Exact symmetry and local norms (`atom`, `gram`, `opnorm`, `tensors`)**: Verifies exact $D_6$ antisymmetry of `RING`, computes all 32 Möbius-inverted doubled Gram matrices $G_S$ with $PD = uu^t + PR$ ($R = D - uu^t \succeq 0$), bounds all 63 Frobenius norms $f(I)$ by upward integer square roots, certifies all 1-leg operator norms $w(S)$ via exact 24×24 strict diagonal dominance checks on $2^{98} C_0 - a D D^t$, and bounds all marked-edge norms $c(S, T)$ for $B_{xy} = \mathbf{T}_x \cdot \mathbf{T}_y + (h_x + h_y)/6 - 2r I$.
2. **Inductive boundary bounds and two-sided deletion ratio (`boundary`, `estimate`)**: Verifies the base geometric induction $\rho \sum_S a(I,S) 0.56^{|S|} \le 0.56^{|I|}$, computes the 52-pass $(s,d,e)$ inductive table ($s+d \le 18$) and 20-pass two-single refinements, and certifies the two-sided ratio $\ell = \rho/(2\rho-1) \le Z(G-x)/Z(G) \le \rho$ on all eight root types of the periodic 6-regular triangle-free ring graph (positive deletion test slack).
3. **Signed path separation (`circuits`, `estimate`)**: Separates all 0-leg and 2-leg 1..4-edge simple paths $W_\gamma$ with exact signed weights $U(s_\gamma, n)$ across the 7 symmetry-reduced marked-edge orbits (multiplicity 48), bounding all remaining terms by the inductive residual recursion `isolate` and rounding the resulting exact rational upper bound outward onto the $10^{-10}$ grid to obtain `-305376437/625000000` (`-0.4886022992`).

## Reproducibility

```bash
python3 -I evidence/physics/ground-state-energy-spin-half-pyrochlore-heisenberg-antiferromagnet/lee-pedri-1/run.py
```

Verified locally in ~254 seconds on a single CPU core (Python 3 + NumPy, no network, assertions enabled), outputting:

```json
{"interval": ["-3/4", "-305376437/625000000"]}
```
