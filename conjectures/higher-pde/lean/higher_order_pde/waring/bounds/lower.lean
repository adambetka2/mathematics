module

public import higher_order_pde.waring.bounds.reduce

@[expose] public section

/-! Dimension bound for any smooth local solution on the total space,
including nonlinear formulas and those defined only away from zero. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Bounds
open Finset Module

open Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ} {H : Bundle n p → R q}

def vert (n p : ℕ) : Slots n p →L[ℝ] Bundle n p :=
  ContinuousLinearMap.inr ℝ _ _

def verticals (H : Bundle n p → R q) (z : Bundle n p) (i : Fin q) (a : Slots n p) :=
  cols H z i (vert n p a)

variable {z : Bundle n p} {t : Finset (Fin q)}

theorem Here.orth (h : Here H z) (hp : 0 < p) (ht : ∀ i ∉ t, ∀ v, cols H z i v = 0) :
    Orth (verticals H z) (powers (cols H z) (p-1)) t := by
  intro a
  funext v
  have hh := h.vertical v (vert n p a) rfl
  rw [power_deriv] at hh
  have hh' : (p:ℝ) * (∑ i, verticals H z i a * powers (cols H z) (p-1) i v) = 0 := by
    rw [mul_sum]
    refine Eq.trans ?_ hh
    apply sum_congr rfl
    intro i _
    unfold verticals powers cols
    ring
  have h₀ := (mul_eq_zero.mp hh').resolve_left (by positivity)
  rw [← sum_subset (subset_univ t) (fun i _ hi => by
    simp [verticals,ht i hi])] at h₀
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using h₀

lemma full_rank (hi : Function.Injective (fderiv ℝ H z)) (ht : ∀ i ∉ t, ∀ v, cols H z i v = 0) :
    n + symDim n p ≤ rk (cols H z) t := by
  let L (i : Fin q) := ((ContinuousLinearMap.proj i : R q →L[ℝ] ℝ).comp
    (fderiv ℝ H z)).toLinearMap
  have hk (x : Bundle n p) (hx : ∀ i ∈ t, L i x = 0) : x = 0 := by
    apply hi
    rw [map_zero]
    funext i
    by_cases h : i ∈ t
    · exact hx i h
    · exact ht i h x
  have hh := rank_of_injection L t hk
  change finrank ℝ (Bundle n p) ≤ rk (cols H z) t at hh
  simpa only [Bundle,R,Slots,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
    symSlotP_card] using hh

lemma vertical_rank (hi : Function.Injective (fderiv ℝ H z)) (ht : ∀ i ∉ t, ∀ v, cols H z i v = 0) :
    symDim n p ≤ rk (verticals H z) t := by
  let L (i : Fin q) := ((ContinuousLinearMap.proj i : R q →L[ℝ] ℝ).comp
    ((fderiv ℝ H z).comp (vert n p))).toLinearMap
  have hk (x : Slots n p) (hx : ∀ i ∈ t, L i x = 0) : x = 0 := by
    have hh : vert n p x = 0 := by
      apply hi
      rw [map_zero]
      funext i
      by_cases h : i ∈ t
      · exact hx i h
      · exact ht i h _
    exact congrArg Prod.snd hh
  have hh := rank_of_injection L t hk
  change finrank ℝ (Slots n p) ≤ rk (verticals H z) t at hh
  simpa only [Slots,Module.finrank_pi,symSlotP_card] using hh

theorem Here.lower (h : Here H z) (hp : 2 ≤ p) (hH : ContDiff ℝ ∞ H) :
    p * symDim n p + n ≤ q := by
  have hp₀ : 0 < p := by omega
  obtain ⟨F,y,s,hF,hy,he,ht⟩ := reduce h hH hp₀
  have hi := hy.immersion hp hF
  have h₁ := full_rank hi ht
  have h₂ := vertical_rank hi ht
  have h₃ := hy.orth hp₀ ht
  have hl (i : Fin q) (v w : Bundle n p) (r : ℝ) :
      cols F y i (v + r • w) = cols F y i v + r * cols F y i w := by
    simp [cols]
  have hr := rank_cost hl (vert n p) (b := verticals F y) (fun _ _ => rfl)
    (k := p-1) (by omega) (by simpa only [Nat.sub_add_cancel hp₀] using he) h₃
  have hv := Nat.mul_le_mul_left (p-1) h₂
  rw [Nat.sub_mul,one_mul] at hv
  have hq := card_le_univ s
  rw [Fintype.card_fin] at hq
  omega

theorem section_bound (hn : 0 < n) (hp : 2 ≤ p) {F : Input n p → R q}
    (hF : ContDiff ℝ ∞ F) (he : SectionAt p F) :
    p * symDim n p + n ≤ q := by
  have hh : Here (restrict F) 0 :=
    Eventually.of_forall (induces_of_section hn hF he)
  exact hh.lower hp (restrict_reg hF)

end HigherOrderPDE.Waring.Bounds
