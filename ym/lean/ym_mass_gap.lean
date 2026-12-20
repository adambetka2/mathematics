module

public import ym_mass_gap.defs
public import ym_mass_gap.classical_result.all_points_ym
public import ym_mass_gap.classical_result.blowup
public import ym_mass_gap.classical_result.instantons
public import ym_mass_gap.classical_result.asymptotic_freedom
public import ym_mass_gap.quantum.osreconstruction
public import ym_mass_gap.quantum.su2_harmonic
public import ym_mass_gap.quantum.ym2_d
public import ym_mass_gap.lattice.wilson4_d
public import ym_mass_gap.lattice.mass_gap_transfer

@[expose] public section

/-!
# Yang–Mills geometry and transfer estimates

We study classical gauge constraints, a character model on a two-dimensional
cylinder and four-dimensional Wilson lattice expectations. The strong-coupling
result bounds the transfer form for `0 < β < 1 / 72` in lattice units.
The separate diagonal model calibrates its time step to a given decay rate.

The real-time-parameter OS structures impose positivity and the semigroup law.
Strong continuity at zero and a nonzero excitation require separate proofs.
`UniformRGCrossover4D` leaves the discrete systems free. The companion
`ym/lean/crossover/crossover.lean` proves that existence of this data for
positive parameters is equivalent to the abstract decay estimate. Construction
of a nontrivial four-dimensional continuum Yang–Mills theory remains open here.
See `ym/README.md` for the precise scope of each module.
-/

end
