import gromov.local_decomp.flat_germ_three
import gromov.local_decomp.torus_three_seven

/-!
Independent axiom & statement audit for Gromov Item 4 (`n = 3, q = 7`):
- Verifies all exported theorems in `Multiplier37`, `FlatGermThreeCert`, `FlatGermThree`,
  and `TorusThreeSeven` match the exact unmodified definitions in `statement.lean` and
  depend ONLY on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`
  (zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`).
-/

set_option autoImplicit false

open scoped ContDiff Manifold
open Gromov.LocalDecomp
open Gromov.LocalDecomp.Multiplier37
open Gromov.LocalDecomp.FlatGermThreeCert
open Gromov.LocalDecomp.FlatGermThree
open Gromov.LocalDecomp.TorusThreeSeven

-- Type-check exact unmodified target propositions
example : UniversalRegularFlatGerm 3 7 := universalRegularFlatGerm_three
example : RegularFlatGerm 3 7 := regularFlatGerm_three
example {g : Gromov.Targets.R 3 → Gromov.Targets.Mat 3} (hg : RiemannianAt g 0) :
    LocalIsometricEmbedding g 7 := local_isometric_embedding_three hg
example {M : Type} [Nonempty M] [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Gromov.Targets.R 3) M]
    [IsManifold 𝓘(ℝ, Gromov.Targets.R 3) ∞ M]
    {g : Gromov.Targets.Tensors 3 M} (hg : Decomp75.RiemannianTensor g) :
    WeightedPullbackDecomp M g 4 (fun _ => 7) := decomp75_three hg
example : Gromov.Targets.SmoothMap 3 coneTorus37 := coneTorus37_smooth
example : Gromov.Targets.same (Gromov.Targets.metric coneTorus37) (Torus.flatTorusMetric 3) :=
  coneTorus37_flat
example : ¬ ∃ E, AdjointKernel coneTorus37Coord E := coneTorus37_no_adjoint_kernel
example : ¬ ∃ E, PeriodicAdjointKernel coneTorus37Coord E := coneTorus37_no_periodic_adjoint_kernel

-- Axiom audit (every theorem must report ONLY `[propext, Classical.choice, Quot.sound]`)
#print axioms multiplier37_mem_coeffs
#print axioms multiplier37_mem_ideal
#print axioms limit_three_ge_eight
#print axioms detAVal_real_ne_zero
#print axioms discSymbolVal_real_ne_zero
#print axioms QNumVal_real_det_ne_zero
#print axioms multiplier37_mem_ideal_uncond
#print axioms coneTorus37Coord_multiplier_ne_zero
#print axioms universalRegularFlatGerm_three
#print axioms regularFlatGerm_three
#print axioms local_isometric_embedding_three
#print axioms decomp75_three
#print axioms coneTorus37_smooth
#print axioms coneTorus37_flat
#print axioms coneTorus37_nonplanar
#print axioms multiplier_annihilates_adjointKernel
#print axioms coneTorus37_no_adjoint_kernel
#print axioms coneTorus37_no_periodic_adjoint_kernel
#print axioms coneTorus37_universal_regular_dense_open
#print axioms product_flat_torus_obstructed
#print axioms t2_equivariant_flat_torus_obstructed
#print axioms t2_equivariant_flat_torus_periodic_obstructed
