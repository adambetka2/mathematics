import Gromov.Physics.Freedom
set_option autoImplicit false
noncomputable section

open Gromov.Physics Einstein Einstein.FlatCorrection Shrinking Curvature Freedom
open scoped RealInnerProductSpace
open MeasureTheory

example :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ m : ℕ, ∀ A : Lp ℝ 2 (volume.restrict unitBall) →L[ℝ] (Fin m → ℝ),
      ∃ U : Submodule ℝ Out, IsClosed (U : Set Out) ∧ ¬FiniteDimensional ℝ U ∧
      (∀ u : U, A u.val = 0) ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∃ S : Y × U →L[ℝ] X, ∀ f : Y, ∀ u : U,
          L t r (S (f,u)) = f ∧ (∀ z ∈ U, ⟪tensor (S (f,u)) - u.val,z⟫ = 0) ∧
          ‖S (f,u)‖ ≤ K*(‖f‖+‖CostLaw.Q t r f‖+‖u‖) ∧
          ‖tensor (S (0,u)) - u.val‖ ≤ ε*‖u‖ := by
  obtain ⟨K,hK,H⟩ := Freedom.linear
  refine ⟨K,hK,fun ε hε => ?_⟩
  obtain ⟨η,hη,_,h⟩ := H ε hε
  refine ⟨η,hη,fun m A => ?_⟩
  obtain ⟨U,P,hw,h'⟩ := h (Fin m → ℝ) A
  refine ⟨U,hw.closed,hw.infinite,hw.silent,fun t r ht hr hr' => ?_⟩
  obtain ⟨S,hs⟩ := h' t r ht hr hr'
  exact ⟨S, fun f u => ⟨congrArg Prod.fst (hs.right (f,u)),
    (hs.proj.iff _ u).mp (congrArg Prod.snd (hs.right (f,u))),
    hs.pay (f,u),hs.err u⟩⟩
