# Finite pressure descent on a realizing Wilson family

**The mass gap remains open.** The new Lean proofs reduce this route to a finite window of signed Wilson energy comparisons. They do not prove those comparisons. The [existence interface](../wightman.md) is an external input.

## Eight steps

| Step | Finding | Lean or remaining input |
|---|---|---|
| 1. Fix the run | Given a realizing run, its bare interval, uniform logarithmic running, mesh growth and the axioms on every admissible refinement follow. No new existence proof. | [setup](../../../ym/lean/wightman/pressure_descent.lean#L25) |
| 2. Choose a scale | Set $L_0=1$, so $t=D_N$ in two-link units. This meets the transfer cutoff $t≥2000$ eventually. The auxiliary physical sides are 2 and 6. | [setup](../../../ym/lean/wightman/pressure_descent.lean#L25), [P](../../../ym/lean/wightman/pressure_descent.lean#L158) |
| 3. Bound the start | Open uniformly in mesh and period. The bulk cancellation is checked conditionally. | [initial](../../../ym/lean/wightman/pressure_descent.lean#L38) |
| 4. Change scale | Exact identity and the general estimate $0≤P(t)$, $P(3t)≤330P(t)$ for $t≥3$. The factor allows growth. | [triple](../../../ym/lean/wightman/pressure_descent.lean#L44), [growth](../../../ym/lean/wightman/pressure_descent.lean#L116) |
| 5. Isolate interaction | Exact three-volume mean-energy identity with all extensive terms canceled. Its sign is open. | [gain_exact](../../../ym/lean/wightman/pressure_descent.lean#L90) |
| 6. Bound errors | Coupling quadrature and cumulative sampling errors proved. No uniform bound on the physical approximation errors of a proposed blocking argument. | [accuracy](../../../ym/lean/wightman/pressure_grid.lean#L66), [grid_window](../../../ym/lean/wightman/pressure_certificate.lean#L47) |
| 7. Contract | A bound at or below 0.03 implies a bound of 0.0005 at 444 times the scale. Reaching 0.03 from above remains open. | [activate](../../../ym/lean/wightman/pressure_descent.lean#L146), [countermodel](../../../ym/lean/wightman/pressure_plateau.lean) |
| 8. Stop | Conditional finite stopping, selection at one fixed scale, and implication for physical decay are proved. No successful horizon for an actual run has been certified. | [stop, finish and all_groups](../../../ym/lean/wightman/pressure_descent.lean#L173), [affine](../../../ym/lean/wightman/pressure_certificate.lean#L76) |

## What has to be proved for the Wilson measure

Hold $p,N$ fixed and write $F(t)=\log Z_{2t}(β_{N,p})$, $P(t)=81F(t)-F(3t)$. Use $t_k=3^kD_N$. The same bare coupling is used on every auxiliary box.

At the starting scale write $f=(2D_N)^4 f_∞(β_{N,p})$. The two estimates
$$
 F(D_N)-f≤U,\qquad F(3D_N)-81f≥0
$$
give $M=81U$. If the conditional [physical-history bound (3)](shift-calendar-pressure.md) holds at $c=2$, then $U=16C_2$ suffices, hence $M=1296C_2$. The [simultaneous density representation](shift-calendar.md) on auxiliary tori and the uniform estimates supporting it are not supplied by the Lean realization interface. Finiteness box by box gives no such $M$.

Let $E_t(b)$ be the expectation of the **total action including $β_{N,p}$** on side $2t$, with Gibbs weight at $bβ_{N,p}$. The exact identity is
$$
P(t)-P(3t)=\int_0^1 [82 E_{3t}(b)-81 E_t(b)-E_{9t}(b)]\,db.
$$
The coefficient of a common energy per site vanishes since $82·81-81-81^2=0$. A bound on the magnitude of the extensive energy alone loses the cancellation. A positive signed lower bound on the integral is the missing dynamical input.

One sufficient certificate has a fixed integer $K$ and numbers $M,δ,E$ on arbitrarily large periods, with arbitrarily fine cutoffs inside each such period. They must satisfy
$$
P(t_0)≤M,\qquad
δ≤P(t_k)-P(t_{k+1})+e_k\quad(k<K,\ P(t_k)>0.03),\qquad
\sum_{k<K}e_k≤E,\qquad M+E≤Kδ+0.03.
$$
The signed errors may vary with the box. If the threshold is hit early, the existing transfer results first give $P(444t_k)≤0.0005$ and preserve that bound on each subsequent tripling. Otherwise the inequalities telescope until $K$. Either way the **same** final physical integer $L=444·3^K$ works, even when the first success varies with the mesh. The spectral lower bound is $\log(1900/96)/(2L)$.

In particular the proposed affine estimate $P(3t)≤qP(t)+ε$ with $q≤1$ and $ε<0.03(1-q)$ suffices while $P(t)>0.03$. The guaranteed decrement is $δ=0.03(1-q)-ε$. No estimate is required after entry. The reduction from 0.03 uses the existing [symmetric_standard and symmetric_of_standard](../../../ym/lean/ym_mass_gap/thermal_bridge/pressure.lean) at factors 148 and 3.

## Error accounting

Replace each coupling integral by the mean of its $J$ left-endpoint samples. The tangent inequalities give an error between zero and $(E_t(0)-E_t(1))/J$ for each such energy integral. For an action bounded by $B$, the resulting pressure error is at most $162·12B(2t)^4/J$. One can set any desired positive error $η$ and take $J$ large enough for $t_K$. The same grid then works at all earlier scales. Adjacent errors cancel in the summed decrease, leaving at most $2η$. The initial reading costs another $η$. This certifies the quadrature alone. Exact Haar expectations at every grid point and bounds uniform in the ordered limits remain necessary for this implementation.

## Why the transfer facts do not close step 7

The [checked transfer example](../../../ym/lean/wightman/pressure_plateau.lean) has log partition table
$$
 Z_D(a,b,c,t)=\log(1+\exp(-abct/D^5)).
$$
It satisfies the axis symmetries and trace representation with a single nonzero excited ratio $\exp(-abc/D^5)<1$ for positive sides. The pressure is bounded above by 81. Nevertheless, for every fixed $L$ it is eventually at least 20 for **all** $t≤LD$. No finite physical window suffices. This excludes a deduction from these abstract transfer assumptions and boundedness alone. It does not satisfy the Wilson construction requirements.

## Verification

Run `CHECK_SHIFT=pressure sh checks/openai_continuum.sh` from the repository root for the pressure modules against the pinned interface. The command accepts a local upstream Lean source directory as its optional argument. The theorem `all_groups` requires a realizing run with `Descent` for every simple group. No unconditional proof of `Descent` is claimed.
