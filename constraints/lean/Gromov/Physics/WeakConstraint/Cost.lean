module

public import Gromov.Physics.WeakConstraint.Family

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

variable {δ A B K c η t r s M : ℝ} {g f : Y}

theorem mem_region (t r : ℝ) (hB : 0 < B) (hs : 0 < s) :
    M ≤ region t r s B ↔ B*s*M ≤ d t r := le_div_iff₀' (by positivity)

namespace Family

variable (H : Family δ A B K c η g) (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ η) (hs : 0 < s)

include H ht hr hr' hs

theorem solve (x : X) (hx : L t r x = f) (hn : 2*‖x‖ ≤ region t r s B) :
    ∃ y, scaled t r s y = f ∧ ‖y‖ ≤ 2*‖x‖ ∧ ‖s • y‖ < δ := by
  obtain ⟨R,hR,_,h⟩ := H.coordinates t r ht hr hr'
  obtain ⟨hh,h'⟩ := h s hs
  obtain ⟨y,⟨hy,he⟩,_⟩ := hh.inverse hn
  refine ⟨y,?_,?_,h' y hy⟩
  · rw [split t r hs,← maps hR,he,hx]
  · have hb := (hh.norm hy).1
    rw [he] at hb
    linarith

theorem reverse (x : X) (hx : scaled t r s x = f) (hn : ‖x‖ ≤ region t r s B) :
    ∃ y, L t r y = f ∧ ‖y‖ ≤ 2*‖x‖ := by
  obtain ⟨R,hR,_,h⟩ := H.coordinates t r ht hr hr'
  rw [split t r hs] at hx
  exact ⟨change R (nonlinear t r s) x,(maps hR _ _).trans hx,
    by linarith [(h s hs).1.norm hn,norm_nonneg x]⟩

theorem upper (hf : 2*B*K*s*‖f‖ ≤ (d t r)^2) :
    ∃ x, scaled t r s x = f ∧ d t r*‖x‖ ≤ 2*K*‖f‖ ∧ ‖s • x‖ < δ := by
  obtain ⟨R,hR,hu,_⟩ := H.coordinates t r ht hr hr'
  have hn : 2*‖R f‖ ≤ region t r s B := by
    apply (mem_region _ _ H.Bpos hs).mpr
    apply le_of_mul_le_mul_left _ (d_pos t hr)
    have hB := H.Bpos
    linarith only [mul_le_mul_of_nonneg_left (hu f) (by positivity : 0 ≤ 2*B*s),hf]
  obtain ⟨x,hx,hb,hm⟩ := H.solve ht hr hr' hs (R f) (hR f) hn
  exact ⟨x,hx,by linarith only [hu f,mul_le_mul_of_nonneg_left hb (d_pos t hr).le],hm⟩

theorem witness {ε : ℝ} (hε : 0 < ε) (he : 2*B*K*s*ε ≤ (d t r)^2)
    (x : X) (hx : scaled t r s x = ε • g) : (c/2)*ε ≤ d t r*‖x‖ := by
  have hh (z : X) (hz : L t r z = ε • g) : c*ε ≤ d t r * ‖z‖ := by
    have hg : L t r (ε⁻¹ • z) = g := by rw [map_smul,hz,inv_smul_smul₀ hε.ne']
    have hu := H.lower _ _ ht hr hr' _ hg
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),mul_left_comm,inv_mul_eq_div,
      le_div_iff₀ hε] at hu
    exact hu
  by_cases hn : ‖x‖ ≤ region t r s B
  · obtain ⟨y,hy,hb⟩ := H.reverse ht hr hr' hs x hx hn
    linarith only [hh y hy,mul_le_mul_of_nonneg_left hb (d_pos t hr).le]
  · obtain ⟨R,hR,hu,_⟩ := H.coordinates t r ht hr hr'
    have h1 := H.lower _ _ ht hr hr' _ (hR g)
    have h2 := hu g
    rw [H.unit,mul_one] at h2
    have hp := H.Bpos
    have hc := H.cpos
    have hl := lt_of_not_ge ((mem_region t r hp hs).not.mp hn)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < B*s)
    linarith only [mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : 0 ≤ 2*B*s*ε),
      he,mul_le_mul_of_nonneg_left hl.le (d_pos t hr).le, sq_nonneg (d t r)]

end Family

theorem sharp :
    ∃ δ η D K c : ℝ, ∃ g : Y,
    0 < δ ∧ 0 < η ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧ ‖g‖ = 1 ∧
    (∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)) ∧
    ∀ t r s : ℝ, |t| ≤ 1 → 0 < r → r ≤ η → 0 < s →
    (∀ f : Y, D*s*‖f‖ ≤ (d t r)^2 →
      ∃ x, scaled t r s x = f ∧ d t r*‖x‖ ≤ K*‖f‖ ∧ ‖s • x‖ < δ) ∧
    ∀ ε : ℝ, 0 < ε → D*s*ε ≤ (d t r)^2 →
      ∀ x, scaled t r s x = ε • g → c*ε ≤ d t r*‖x‖ := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  have hB := H.Bpos
  have hK := H.Kpos
  have hc := H.cpos
  have hδ := (H.regular 0 η (by simp) H.cut le_rfl).pos
  exact ⟨δ,η,2*B*K,2*K,c/2,g,hδ,H.cut,by positivity,by positivity,by positivity,H.unit,H.smooth,
    fun _ _ _ ht hr hr' hs =>
      ⟨fun _ => H.upper ht hr hr' hs,fun _ => H.witness ht hr hr' hs⟩⟩

end Gromov.Physics.WeakConstraint
