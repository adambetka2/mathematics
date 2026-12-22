import Gromov.Physics.CostLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory Gromov.Physics Gromov.Physics.Einstein.FlatCorrection
open Gromov.Physics.Shrinking Gromov.Physics.Sensors Gromov.Physics.CostLaw

example : ∃ C δ : ℝ, 1 ≤ C ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
      ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧
        (∀ f, ‖R f‖ ≤ 14*C^3*(‖f‖+‖Q t r f‖)) ∧
        (∀ x, ‖L t r x‖+‖Q t r (L t r x)‖ ≤ 2*C*‖x‖) ∧ ‖R.comp (L t r)‖ ≤ 28*C^4 := by
  obtain ⟨C,δ,hc,hδ,hδ',H⟩ := right_inverse
  refine ⟨C,δ,hc,hδ,hδ',fun t r ht hr hr' => ?_⟩
  obtain ⟨R,hR⟩ := H t r ht hr hr'
  exact ⟨R,hR.right,hR.upper,hR.lower,hR.retract⟩

example (d : Fin 9) :
    ∃ S : Submodule ℝ (L2B ℝ × L2B EuclVec), (∀ f, f ∈ S ↔
      ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
        ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ δ →
          ∃ x : H02 Sym2Tensor × H01 Sym2Tensor,
            L t r x = f ∧ (Real.sqrt r)^d.val * ‖x‖ ≤ D) ∧
        Module.finrank ℝ (Y ⧸ S) = (![26,24,16,15,10,8,2,2,0] : Fin 9 → ℕ) d := ranks d

example (φ : CcInfB ℝ) (hφ : (∫ x, φ.1 x) = 1) :
    (∀ t : ℝ, |t| ≤ 1 → ∃ D δ : ℝ, 0 < D ∧ 0 < δ ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∃ x, L t r x = dipole φ ∧ r^2 * ‖x‖ ≤ D) ∧
    Order (dipole φ) 5 ∧ ¬Order (dipole φ) 4 ∧
    (∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ r : ℝ, 0 < r → r ≤ δ →
      ∀ x, L (Real.sqrt r) r x = dipole φ → c ≤ (Real.sqrt r)^5 * ‖x‖) :=
  dipole_sharp φ hφ

example : ∃ K δ : ℝ, 0 < K ∧ 0 < δ ∧ δ ≤ 1/2 ∧
    ∀ r : ℝ, 0 < r → r ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
      ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧
        ∀ (f : Y) (M : ℝ), ((∃ x, L 0 r x = f ∧ ‖x‖ ≤ M) ∧
          (∃ x, L 1 r x = f ∧ ‖x‖ ≤ M) ∧
          (∃ x, L (Real.sqrt r) r x = f ∧ ‖x‖ ≤ M)) → ‖R f‖ ≤ K*M := three

example : ∃ f g h : Y, SmoothSource f ∧ SmoothSource g ∧ SmoothSource h ∧
    ∀ K : ℝ, 0 < K → ∃ δ : ℝ, 0 < δ ∧
    ∀ r : ℝ, 0 < r → r ≤ δ → ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
      ∃ z, (z = f ∨ z = g ∨ z = h) ∧ ∃ M t : ℝ, 0 < M ∧ |t| ≤ 1 ∧
        (∃ x, L u r x = z ∧ ‖x‖ ≤ M) ∧ (∃ x, L v r x = z ∧ ‖x‖ ≤ M) ∧
        ∀ x, L t r x = z → K*M < ‖x‖ := by
  obtain ⟨f,g,h,hf,hg,hh,H⟩ := no_two
  refine ⟨f,g,h,hf,hg,hh,fun K hk => ?_⟩
  obtain ⟨δ,hδ,H'⟩ := H K hk
  refine ⟨δ,hδ,fun r hr hr' u v hu hv => ?_⟩
  obtain ⟨z,hz,hz'⟩ : ∃ z, (z = f ∨ z = g ∨ z = h) ∧ Miss K r u v z := by
    rcases H' r hr hr' u v hu hv with w|w|w
    · exact ⟨f,Or.inl rfl,w⟩
    · exact ⟨g,Or.inr (Or.inl rfl),w⟩
    · exact ⟨h,Or.inr (Or.inr rfl),w⟩
  obtain ⟨M,t,hm,ht,h₁,h₂,h₃⟩ := hz'
  exact ⟨z,hz,M,t,hm,ht,h₁,h₂,fun x hx => lt_of_not_ge fun hn => h₃ ⟨x,hx,hn⟩⟩
