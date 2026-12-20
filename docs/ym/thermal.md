# The independent thermal approach

[Wilson and transfer modules](../../ym/lean/ym_mass_gap/thermal) · [Physical-scale estimate](../../ym/lean/ym_mass_gap/thermal_bridge) · [Continuum implication](../../ym/lean/ym_mass_gap/final.lean) · [Finite boxes](boxes.md) · [Vacuum approach](vacuum.md)

The transfer properties used below are now [theorems for every compact gauge group](boxes.md). That note also says when a box passes the test, and what a path or a strip of couplings without singularities would give.

A standard lattice spectroscopy calculation estimates the energy seen by an operator from its Euclidean correlation at large time. The operator’s overlap determines which states it sees. [Athenodorou and Teper, equation (3)](https://arxiv.org/pdf/2106.00364#page=7) give an example with several lattice spacings. Here we seek a rigorous bound that holds for a total family as the cutoff is removed.

## What we use

1. **Thermal trace.** On a spatial cube of side $3t$, compare one and two time periods. With $Z$ the ordinary partition function at the same coupling, the test is
   $2\log Z((3t)^3,t)-\log Z((3t)^3,2t)\le 10^{-3}$. Positive transfer and exchange of axes turn this into suppression of the excited trace on larger boxes. See [the defect](../../ym/lean/ym_mass_gap/thermal_bridge/defect.lean) and [the transfer assumptions](../../quantum/lean/gromov/quantum/thermal.lean).
2. **Symmetric boxes.** [The pressure comparison](../../ym/lean/ym_mass_gap/thermal_bridge/pressure.lean) uses $P_L=81\log Z(L^4)-\log Z((3L)^4)$. A bound $P_L\le 3/2000$ suffices at the corresponding table length. A successful rectangular test also gives the symmetric bound after tripling. [The trajectory equivalence](../../ym/lean/ym_mass_gap/thermal_bridge/trajectory.lean) concerns existence of a bounded physical duration. It does not assert equality of the best durations.
3. **Wilson response.** With individual link lengths and the $SU(2)$ half-trace convention, [differentiating the actual finite integral](../../ym/lean/ym_mass_gap/thermal_bridge/wilson.lean) gives

$$
\frac{dP_L}{db}=486L^4
\big(\langle p\rangle_{L,b}-\langle p\rangle_{3L,b}\big).
$$

The readings average over all plaquettes. The sign matters. One [sufficient bound](../../ym/lean/ym_mass_gap/thermal_bridge/scale.lean) when $e^{-L}<P_L<3/2000$ is

$$
P_L'(b)\le v(b)P_L(b)\big(z+C\sqrt z\big),\qquad z=-\log P_L(b).
$$

The proposed log scale $\Phi$ has derivative $v$ and must respect $\Phi(b_{p,N})-\Phi(0)\le\log D_N+B$ at the physical couplings. The constants, physical size, table stride and order of limits are specified by [`Wilson.Calibrated`](../../ym/lean/ym_mass_gap/thermal_bridge/trajectory.lean). This estimate remains open.

## From finite boxes to the sector

[Periods](../../ym/lean/ym_mass_gap/thermal/periods.lean) and [slabs](../../ym/lean/ym_mass_gap/thermal/slab.lean) compare two consecutive differences of correlations. The differences cancel a constant vacuum part. [Periodic moments](../../ym/lean/ym_mass_gap/periodic.lean), [one symmetric torus](../../ym/lean/ym_mass_gap/periodic_square.lean) and [phase selection](../../ym/lean/ym_mass_gap/periodic_phase.lean) address different parts of the matching. Physical identification with the continuum vacuum remains an input.

[`from_thermal`](../../ym/lean/ym_mass_gap/final.lean) combines calibration at duration $A$ with that identification to give $m\ge \log(125/98)/A$. This is conditional. The Wilson calculation is specific to $SU(2)$, and a successful trace test would leave the mechanism of vacuum cancellation to be explained. The [optional connection](../../ym/lean/ym_mass_gap/final/windows.lean) needs the magnetic-force measurements to converge to the same three readings.

From the math directory run `./verify.sh ym-thermal`. The narrower tests are `ym-periodic`, `rigidity-step` and `ym-thermal-bridge`.
