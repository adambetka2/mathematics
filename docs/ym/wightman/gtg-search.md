# Gauge tensor geometry and the physical Wilson estimate

20 December 2026 · [Current endpoints](../status.md) · [Earlier GTG](../rigidity/gauge-tensor-geometry.md)

## Target and audit rule

Keep the same compact group, reference, stress token, periods, couplings and realizing refinement throughout each proof attempt. A route passes if it supplies the missing dynamics of the [continuum transfer](../../../ym/lean/wightman/shift_closure.lean) for each required group. The order of quantifiers is part of the test. The gap conclusion must concern the selected physical Hilbert space. Assumptions of the construction and any translation into the separate local interface must be tracked. No claim about the full theorem follows from a trial with just one group or a finite list of cutoffs.

The search organization follows the [OpenAI cycle double cover prompt](https://cdn.openai.com/pdf/04d1d1e4-bc75-476a-97cf-49055cd98d31/cdc_prompt.pdf). Classify methods by the inequality supplying the missing input. Separate exact consequences, proposals, falsifications and independent audits. Reopen an unsuccessful mechanism only with new input.

## Outcome

**The physical Wilson decay estimate is still open.** With $D_n$ the reflected spatial difference of energy-density pairs in [the pinned hierarchy](../status.md#one-physical-measurement), the missing estimate is $D_{n+1}\le e^{-\gamma}D_n$ for one $\gamma>0$ at arbitrarily late $n$. Reflection positivity makes $\log(D_n/D_{n+1})$ nonincreasing. The [finite comparison](../../../ym/lean/wightman/shift_stress.lean) requires arbitrarily large refined periods and arbitrarily fine meshes in that order at each successful $n$. The comparison measures the low-energy support of the unselected stress response. It suffices for a selected gap at least $\gamma/2$.

Equivalently in the paper shell argument, the weighted mean $A(t)$ of $m^2/E$ would have to satisfy $\limsup A(t)>0$. The two-probe estimate gives $\limsup t^3 A(t)>0$. A pole-free gapless continuum remains possible, and even in the pole case the exponent three is sharp for the general charge argument. A proof needs Wilson dynamics controlling how much of the normalized signal can move to arbitrarily small invariant masses.

## Results and limitations

| Method | Outcome |
|---|---|
| [One averaged probe](gtg-charge.md), [two probes](gtg-energy.md), [time filters](gtg-energy-filter.md) | Fourth-moment estimate and a recurring power-three bound in physical units. A free scalar with improved stress attains the power. |
| [Continuum gauge tensors](gtg-continuum.md) | Rotation charge and a cubic color observable. The signed translation flux can be small relative to the shell norm. |
| [Spatial spin geometry](gtg-star.md), [electric law](gtg-electric.md), [signed force](gtg-force.md) | On a fixed SU(2) square the leading raised cost cancels. The limiting one-step correlation ratio is about 0.015 for the centered force, followed by a power-law tail in the cutoff-first limit. These limits do not control physical separations. |
| [Interference and signed stress filters](gtg-interference.md) | The physical spectral edge can be tested using increasingly many signed combinations of readings in a bounded interval. A finite budget produces a positive apparent loss even for a gapless control. |
| [Pin information](gtg-information.md), [local density](gtg-decoupling.md), [recovery](gtg-cleaning.md) | Fixed patches can lose access to all slow information while it remains available to their exterior. A fixed number of links shrinks in physical units. |
| [Circuits and numerical methods](gtg-circuits.md) | Polynomial filters and signed contractions expose sensitivity to small spectral weights. |
| [Swap](gtg-swap.md), [center sectors](gtg-recoupling.md), [all-time projection](gtg-time-code.md), [spin codes](gtg-coded-transfer.md) | Raw positive swaps fail. Projections preserve the thermal comparison, leaving the normalized weights and intertwiners inside the retained sectors uncontrolled. |
| [Calibration draft](gtg-calibration.md), [calendar pressure](shift-calendar-pressure.md), [directional purity](physical-purity.md) | A bound on pressure at fixed physical size still needs a smallness estimate to apply thermal amplification. |

## Verification

Run `sh checks/gtg_star.sh` and `sh checks/gtg_energy.sh` for the [four corner inequalities](../../../ym/lean/ym_mass_gap/shift/gtg_star.lean) and [five energy results](../../../ym/lean/ym_mass_gap/shift/gtg_energy.lean). These statements have explicit inputs. Their kernel checks do not certify the surrounding analytic estimates. The [spin checks](../../../ym/data/gtg-star.txt) and [force checks](../../../ym/data/gtg-force.txt) test finite algebra and Gaussian quadrature, without a numerical Wilson gap claim.
