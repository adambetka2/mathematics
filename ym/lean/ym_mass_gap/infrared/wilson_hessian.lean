module

public import ym_mass_gap.infrared.wilson_virial
public import ym_mass_gap.quantum_rigidity.multiscale_complex_riccati_bridge

/-! Symmetric Hessian and gradient estimates for one Wilson link. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.MultiscaleComplexRiccati

namespace YMMassGap.Infrared

variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
variable {N : ℕ} {hN : 2 ≤ N} {C : Core (LieAxis L (N ^ 2 - 1)) A}

/-- Squared symmetric Hessian of the log vacuum with one index at link `e`.
Mixed derivatives on different links commute in a Lie frame. -/
def linkBending {d : ℕ} (C : Core (LieAxis L d) A) (e : L) : ℝ := by
  classical
  exact linkSymHess C C.ℓ e + linkCrossHess C C.ℓ e

/-- The commutator contributes `N/4` times the squared link gradient. -/
theorem link_hessian_split (frame : LieFrame (suN N hN) C) (e : L) :
    ∑ a, C.raw C.ℓ (e, a) = linkBending C e +
      ((N : ℝ) / 4) * ∑ a, C.avg (C.score (e, a) ^ 2) := by
  classical
  have h := lieFrame_link_local_riccati_tax frame (suN_hasAdjointCasimir N hN) e
  simp only [linkBending, Core.score, sq (C.X _ _)]
  rw [← show linkGradSq C C.ℓ e = ∑ a, C.avg (C.X (e, a) C.ℓ * C.X (e, a) C.ℓ) from rfl, h,
    linkLapAvg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hi := C.contact (e, a)
  rw [Core.force, map_neg, map_neg, neg_neg] at hi
  exact hi.trans (by ring)

/-- Wilson virial identity and gradient bound at every nonnegative coupling.
The gradient coefficient is `3` for SU(2) and `4 (1 - 1/N²)` in general. -/
theorem wilson_hessian_bounds (frame : LieFrame (suN N hN) C) {e : L} {rest : A} {b : ℝ}
    (W : Fin 4 → WilsonInsertion C hN e)
    (hV : C.V = rest - b • ∑ p, (W p).trace)
    (hrest : ∀ a, C.X (e, a) rest = 0) (hb : 0 ≤ b) :
    linkBending C e + ((N : ℝ) / 4) * ∑ a, C.avg (C.score (e, a) ^ 2) =
      (fundCasimir N / 2) * b * ∑ p, C.avg (W p).trace ∧
    linkBending C e + ((N : ℝ) / 4) * ∑ a, C.avg (C.score (e, a) ^ 2) ≤ 2 * fundCasimir N * b ∧
    (∑ a, C.avg (C.score (e, a) ^ 2)) ≤ 8 * fundCasimir N * b / N := by
  classical
  have bound := (wilson_link_bounds W hV hrest hb).1
  rw [← link_hessian_split frame e]
  refine ⟨wilson_link_virial W hV hrest, bound, ?_⟩
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hpos : 0 ≤ linkBending C e :=
    add_nonneg (linkSymHess_nonneg C C.ℓ e) (linkCrossHess_nonneg C C.ℓ e)
  rw [link_hessian_split frame e] at bound
  rw [le_div_iff₀ hn]
  linarith only [hpos, bound]

end YMMassGap.Infrared
