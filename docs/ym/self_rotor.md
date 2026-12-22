# Can the field supply the rotor?

[Single continuum target](../../ym/lean/MassGap/Final.lean) · [Proof modules](../../ym/lean/MassGap/SelfRotor.lean) · [Statement checks](../../ym/lean/MassGap/SelfRotor/StatementAudit.lean) · [Verification targets](../../checks/targets.tsv)

A derivative of the Wilson magnetic energy supplies a rotating adjoint vector on the spatial lattice. Gauss's law bounds the energy of an isolated adjoint insertion. The measurable field has to return to a singlet. Two rapidly decaying charged legs can leave a slowly decaying neutral excitation.

## The calculation

1. [Force and color](rotor/force.md) derives the Casimir cost $C_A/6$ in electric time. The commutator $[K,X]=-XV$ replaces the differentiated state by a short integral of the field's own magnetic force. With polynomial prefactors and the stated matching, a centered two-point signal at fixed physical separation reduces to an integrated connected four-point function.
2. [A control with a second minimum](rotor/control.md) tests the missing step. A squared-plaquette potential admits a slow singlet even when the colored leg is expensive. [One-square numerics](../../ym/data/self-rotor/square.txt) illustrate the separation. This modified action is a control for the proposed mechanism.
3. [Excluding rough clusters](rotor/excursions.md) and [rare local readings](rotor/rare.md) examine where a low-energy mode could hide. These paper arguments require the stated reflection and patch estimates. They leave collective fluctuations on larger scales unresolved.

## What reaches the continuum

[Charge](../../ym/lean/MassGap/SelfRotor/Charge.lean), [Lie](../../ym/lean/MassGap/SelfRotor/Lie.lean) and [Pair](../../ym/lean/MassGap/SelfRotor/Pair.lean) check the algebra and norm estimates under their hypotheses. [Cumulant](../../ym/lean/MassGap/SelfRotor/Cumulant.lean) controls errors in the cutoff limit at fixed positive time. [Diagonal](../../ym/lean/MassGap/SelfRotor/Diagonal.lean) and [Combine](../../ym/lean/MassGap/SelfRotor/Combine.lean) transfer late drops or a signed shear bound to the same continuum sector. [Defect](../../ym/lean/MassGap/SelfRotor/Defect.lean), [Heat](../../ym/lean/MassGap/SelfRotor/Heat.lean), [Rare](../../ym/lean/MassGap/SelfRotor/Rare.lean) and [Control](../../ym/lean/MassGap/SelfRotor/Control.lean) give conditional estimates for the stress tests above.

The [three-time calculation](final/three_times.md) gives another way to test a return. It uses two successive differences to cancel a constant vacuum term. The time spacing must be common to a dense set of states, including superpositions. The continuous-time Hamiltonian and the Euclidean Wilson slab are separate regulators. Identifying either with the prescribed continuum observables is an open step.

Run `./verify.sh selfrotor` from the math directory and `uv run python ym/experiments/self_rotor/square.py` to repeat the checks. The simulations probe one square. The kernels verify the Lean implications. Neither establishes the physical matching or long-time estimate for four-dimensional Yang–Mills.
