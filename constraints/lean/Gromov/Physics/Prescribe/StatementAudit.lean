import Gromov.Physics.Prescribe
set_option autoImplicit false
noncomputable section

open Gromov.Physics Einstein Einstein.FlatCorrection Shrinking WeakConstraint Curvature Prescribe
open scoped RealInnerProductSpace
open MeasureTheory

example :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ c η : ℝ, 0 < c ∧ 0 < η ∧
    ∀ m : ℕ, ∀ A : Lp ℝ 2 (volume.restrict unitBall) →L[ℝ] (Fin m → ℝ),
      ∃ U : Submodule ℝ Out, IsClosed (U : Set Out) ∧ ¬FiniteDimensional ℝ U ∧
      (∀ w : U, A w.val = 0) ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∃ u : U → (H02 Sym2Tensor × H01 Sym2Tensor), u 0 = 0 ∧
        (∀ w : U, ‖w‖ ≤ c*r^3*(|t|+r) →
          Solves t r 1 (u w) 0 ∧ Known (u w) (actual (u w)) ∧
          ∀ z ∈ U, ⟪actual (u w) - w.val,z⟫ = 0) ∧
        ∀ w v : U, ‖w‖ ≤ c*r^3*(|t|+r) → ‖v‖ ≤ c*r^3*(|t|+r) →
          ‖w-v‖ ≤ K*‖u w - u v‖ ∧ ‖u w - u v‖ ≤ K*‖w-v‖ ∧
          ‖w-v‖ ≤ ‖actual (u w)-actual (u v)‖ ∧
          ‖actual (u w)-actual (u v)-(w.val-v.val)‖ ≤ ε*‖w-v‖ := by
  obtain ⟨K,hK,H⟩ := prescribe
  refine ⟨K,hK,fun ε hε => ?_⟩
  obtain ⟨c,η,hc,hη,_,h⟩ := H ε hε
  refine ⟨c,η,hc,hη,fun m A => ?_⟩
  obtain ⟨U,hu,h'⟩ := h (Fin m → ℝ) A
  refine ⟨U,h'.closed,h'.infinite,hu,fun t r ht hr hr' => ?_⟩
  obtain ⟨σ,hs⟩ := h'.choose t r 1 ht hr hr' one_pos
  simpa only [d,mul_assoc c] using hs.vacuum

example {K c η ε : ℝ} {U : Submodule ℝ Out} (h : Prescribe.Choice K c η ε U)
    (hc : 0 < c) (t r s : ℝ) (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ η) (hs : 0 < s) :
    ∃ σ : Y × U → X, ∀ (f : Y) (u : U),
      s*(‖f‖+‖CostLaw.Q t r f‖+‖u‖) ≤ c*(r^3*(|t|+r)) →
      (Solves t r s (σ (f,u)) f ∧ Known (s • σ (f,u)) (actual (s • σ (f,u))) ∧
        ∀ z ∈ U, ⟪s⁻¹ • actual (s • σ (f,u)) - u.val,z⟫ = 0) ∧
      ‖σ (f,u)‖ ≤ K*(‖f‖+‖CostLaw.Q t r f‖+‖u‖) ∧
      ∀ x, Realizes t r s x (f,u) → ‖f‖+‖CostLaw.Q t r f‖+‖u‖ ≤ K*‖x‖ := by
  obtain ⟨σ,hσ⟩ := h.choose t r s ht hr hr' hs
  exact ⟨σ,fun f u he =>
    ⟨hσ.solves (f,u) he,hσ.size hc hr (p := (f,u)) he,hσ.lower (f,u) he⟩⟩
