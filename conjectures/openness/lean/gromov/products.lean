module

public import gromov.control

@[expose] public section

/-! Bilinear and composition estimates, retaining the scale above the low norm. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Targets Filter Metric Set Topology

namespace Gromov.Nash

variable {n q k j : ℕ} {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : R n → F} {g : R n → G} {x : R n} {B C t : ℝ}

abbrev Lin (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := E →L[ℝ] F

lemma Growth.bilin (h : Growth k j f x B t) (h' : Growth k j g x C t)
    (ht : 1 ≤ t) (hf : Reg f x) (hg : Reg g x) (L : F →L[ℝ] G →L[ℝ] H) :
    Growth k j (fun y => L (f y) (g y)) x (‖L‖ * 2^(k+j) * B * C) t := by
  obtain ⟨U,hu,hx,hs⟩ := hf.openSet
  obtain ⟨V,hv,hy,hr⟩ := hg.openSet
  have hw := hu.inter hv
  have hxw : x ∈ U ∩ V := ⟨hx,hy⟩
  have hp := h.low.nonneg
  have hq := h'.low.nonneg
  have hz : 0 ≤ t := zero_le_one.trans ht
  intro i hi
  have e := L.norm_iteratedFDerivWithin_le_of_bilinear (hs.mono inter_subset_left)
    (hr.mono inter_subset_right) hw.uniqueDiffOn hxw (n := i) (by simp)
  have he {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (u : R n → A) (a : ℕ) :=
    iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := u) a hw hxw
  simp only [he] at e
  refine e.trans ?_
  calc
    _ ≤ ‖L‖ * ∑ a ∈ Finset.range (i+1), (i.choose a : ℝ) * (B * C * t^(i-k)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg L)
      refine Finset.sum_le_sum fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      calc
        _ ≤ (i.choose a : ℝ) * (B * t^(a-k)) * (C * t^(i-a-k)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (h a (by omega)) (by positivity))
            (h' (i-a) (by omega)) (by positivity) (by positivity)
        _ = (i.choose a : ℝ) * (B*C*t^(a-k+(i-a-k))) := by rw [pow_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by omega)) (by positivity))
          (by positivity)
    _ = ‖L‖ * 2^i * B * C * t^(i-k) := by
      rw [← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]
      ring
    _ ≤ _ := by gcongr; norm_num

lemma Growth.comp {u : F → G} (h : Growth 0 j f x B t) (ht : 1 ≤ t)
    (hB : 1 ≤ B) (hf : Reg f x) (hu : Reg u (f x)) (h' : Control j u (f x) C) :
    Growth 0 j (u ∘ f) x (j.factorial * C * B^j) t := by
  obtain ⟨U,huo,hux,hus⟩ := hu.openSet
  obtain ⟨V,hvo,hvx,hvs⟩ := hf.openSet
  obtain ⟨W,hw,hwo,hwx⟩ := _root_.mem_nhds_iff.mp
    (hf.atPt.continuousAt (huo.mem_nhds hux))
  have hs := hvo.inter hwo
  have hx : x ∈ V ∩ W := ⟨hvx,hwx⟩
  have hm : MapsTo f (V ∩ W) U := fun _ h => hw h.2
  have hp := h'.nonneg
  have ht' : 0 ≤ t := zero_le_one.trans ht
  have hB' : 0 ≤ B := zero_le_one.trans hB
  intro i hi
  rw [Nat.zero_add] at hi
  have e := norm_iteratedFDerivWithin_comp_le (n := i) hus (hvs.mono inter_subset_left)
    (by simp) huo.uniqueDiffOn hs.uniqueDiffOn hm hx (C := C) (D := B*t)
    (fun a ha => by rw [iteratedFDerivWithin_of_isOpen a huo hux]; exact h' a (ha.trans hi))
    (fun a ha ha' => by
      rw [iteratedFDerivWithin_of_isOpen a hs hx,mul_pow]
      exact (h a (by omega)).trans (mul_le_mul_of_nonneg_right
        (le_self_pow₀ hB (by omega)) (pow_nonneg ht' _)))
  rw [iteratedFDerivWithin_of_isOpen i hs hx,mul_pow,← mul_assoc] at e
  refine e.trans ?_
  rw [Nat.sub_zero]
  have hij := Nat.factorial_le hi
  gcongr

lemma Reg.jet_reg (hf : Reg f x) (k : ℕ) : Reg (jet k f) x :=
  hf.mono fun _ hy => jet_smooth hy k

theorem tower_estimate (n : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] (k j : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {f : R n → F} {x : R n} {B t : ℝ},
      Reg f x → 1 ≤ t → Growth k j f x B t → Growth 0 j (jet k f) x (C*B) t := by
  induction j generalizing k with
  | zero =>
    refine ⟨1,le_rfl,fun {f x B t} _ _ h i hi => ?_⟩
    rw [show i = 0 by omega,norm_iteratedFDeriv_zero,Nat.sub_zero,pow_zero,mul_one,one_mul]
    exact control_iff.mp h.low
  | succ j ih =>
    obtain ⟨C,hC,H⟩ := ih (k+1)
    let L : Lin (Tower n (k+1) F) (Lin (R n) (Tower n k F)) := (rate n k F).flip
    refine ⟨max 1 (‖L‖*C),le_max_left _ _,fun {f x B t} hf ht h i hi => ?_⟩
    have hB := h.low.nonneg
    cases i with
    | zero =>
      rw [norm_iteratedFDeriv_zero,Nat.sub_zero,pow_zero,mul_one]
      exact (control_iff.mp h.low).trans (le_mul_of_one_le_left hB (le_max_left _ _))
    | succ i =>
      have he : fderiv ℝ (jet k f) =ᶠ[𝓝 x] L ∘ jet (k+1) f := by
        filter_upwards [hf] with y hy
        exact ContinuousLinearMap.ext fun v => rate_jet hy k v
      have h' : Growth (k+1) j f x (B*t) t := by
        intro a ha
        rw [mul_assoc,← pow_succ']
        exact (h a (by omega)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ ht (by omega)) hB)
      have hd := (H hf ht h').clm (G := R n →L[ℝ] Tower n k F) (hf.jet_reg _).atPt L
      rw [← norm_iteratedFDeriv_fderiv,(he.iteratedFDeriv ℝ i).eq_of_nhds]
      refine (hd i (by omega)).trans ?_
      rw [Nat.sub_zero,Nat.sub_zero,pow_succ]
      have ht' := zero_le_one.trans ht
      calc
        _ = (‖L‖*C)*B*(t^i*t) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _

end Gromov.Nash
end
