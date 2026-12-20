module

public import gromov.curved.slice.flow

@[expose] public section

/-! A noncentral prime in a formal slice of dimension n+1 has height at most n. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ K : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

omit [CharZero K] in
lemma coordinates {Y : Ideal (Series σ K)} {F : Series σ K}
    (h : ∀ a, coeff a F ≠ 0 → ∃ i, 1 ≤ a i ∧ X i ∈ Y) : F ∈ Y := by
  classical
  let pick (a : Power σ) (ha : coeff a F ≠ 0) := (h a ha).choose
  let piece (i : σ) : Series σ K := fun a =>
    if ha : coeff (a + unit i) F ≠ 0 then
      if pick (a + unit i) ha = i then coeff (a + unit i) F else 0
    else 0
  have he (a : Power σ) (i : σ) :
      coeff a (X i * piece i) =
      if ha : coeff a F ≠ 0 then (if pick a ha = i then coeff a F else 0) else 0 := by
    rw [X_def,coeff_monomial_mul]
    by_cases hi : unit i ≤ a
    · rw [ite_eq_left hi,one_mul]
      change piece i (a - unit i) = _
      simp only [piece,tsub_add_cancel_of_le hi]
    · rw [ite_eq_right hi]
      split
      · rename_i ha
        have hn : pick a ha ≠ i := fun e => hi (Finsupp.single_le_iff.mpr
          (e ▸ (h a ha).choose_spec.1))
        rw [ite_eq_right hn]
      · rfl
  have eq : F = ∑ i, X i * piece i := by
    ext a
    rw [map_sum]
    simp only [he]
    by_cases ha : coeff a F = 0 <;> simp [ha]
  rw [eq]
  apply Y.sum_mem
  intro i _
  by_cases hi : X i ∈ Y
  · exact Y.mul_mem_right _ hi
  have hp : piece i = 0 := by
    ext a
    rw [map_zero]
    change piece i a = 0
    unfold piece
    split
    · rename_i ha
      split
      · rename_i he
        exact (hi (he ▸ (h _ ha).choose_spec.2)).elim
      · rfl
    · rfl
  rw [hp,mul_zero]
  exact Y.zero_mem

omit [Fintype σ] [DecidableEq σ] [CharZero K] in
lemma centered {Y : Ideal (Series σ K)} (hp : Y.IsPrime) {F : Series σ K} (h : F ∈ Y) :
    constantCoeff F = 0 := by
  by_contra hn
  exact hp.ne_top (Y.eq_top_of_isUnit_mem h (isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hn)))

omit [CharZero K] in
theorem height {Y : Ideal (Series σ K)} (hp : Y.IsPrime) (h : ∃ i, X i ∉ Y) :
    Y.height + 1 ≤ (Fintype.card σ : ℕ∞) := by
  classical
  let J := RingHom.ker (constantCoeff : Series σ K →+* K)
  have he : Y < J := by
    refine lt_of_le_not_ge (fun _ hz => centered hp hz) ?_
    obtain ⟨i,hi⟩ := h
    exact fun hh => hi (hh (constantCoeff_X _))
  have hj : J.IsPrime := RingHom.ker_isPrime _
  let s := Finset.univ.image (X : σ → Series σ K)
  have hs : Ideal.span (s : Set (Series σ K)) = J := by
    have hm (i : σ) : (X i : Series σ K) ∈ (s : Set _) :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    refine le_antisymm (Ideal.span_le.mpr ?_) ?_
    · intro z hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
      exact constantCoeff_X i
    · intro F hF
      apply coordinates
      intro a ha
      have hn : a ≠ 0 := fun h => ha (by rw [h,coeff_zero_eq_constantCoeff_apply]; exact hF)
      obtain ⟨i,hi⟩ := DFunLike.ne_iff.mp hn
      exact ⟨i,Nat.one_le_iff_ne_zero.mpr hi,Ideal.subset_span (hm i)⟩
  have hh := Ideal.height_add_one_le_of_lt_of_isPrime he
  apply hh.trans
  rw [← hs]
  apply (Ideal.height_span_le_card_of_span_ne_top (by rw [hs]; exact hj.ne_top)).trans
  exact_mod_cast (Finset.card_image_le.trans (le_of_eq (Finset.card_univ (α := σ))) :
    s.card ≤ Fintype.card σ)

end Gromov.Curved.Conormal.Slice
end
