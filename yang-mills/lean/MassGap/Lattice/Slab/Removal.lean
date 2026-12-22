module

public import MassGap.Lattice.Slab.Weighted

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Eliminate

variable {E : Type*} [Fintype E] {S A F : (E → SU2) → ℝ} {d : ℝ}

lemma one_integral (hd : Window d)
    (hs : Measurable S) (hsb : ∃ B, ∀ U, |S U| ≤ B)
    (ha : Measurable A) (ha' : ∀ U, |A U| ≤ 6*d)
    (hf : Measurable F) (hf' : ∀ U, |F U| ≤ 1)
    (hz : gibbsExpect S (fun U => F U * A U) = 0) :
    |gibbsExpect S (fun U => F U * gibbsWeight A U) - gibbsExpect S F| ≤ (6*d)^2 := by
  let G := fun U => F U * gibbsWeight A U
  let H := fun U => F U * A U
  have hg : Measurable G := hf.mul (Real.continuous_exp.measurable.comp ha)
  have hh : Measurable H := hf.mul ha
  have hg' (U) : |G U| ≤ Real.exp (6*d) := by
    unfold G gibbsWeight
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (Real.exp_pos _).le (hf' U)).trans
      (Real.exp_le_exp.mpr ((le_abs_self _).trans (ha' U)))
  have hh' (U) : |H U| ≤ 6*d := by
    unfold H
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf' U)).trans (ha' U)
  have h := abs_gibbsExpect_le hs hsb ((hg.sub hf).sub hh) (M := (6*d)^2) (fun U => by
    change |G U - F U - H U| ≤ _
    rw [show G U - F U - H U = F U * (Real.exp (A U) - 1 - A U) by
      unfold G gibbsWeight H; ring, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hf' U)).trans
      (exp_weight_error (ha' U) (by linarith [hd.2])).2)
  change |gibbsExpect S (fun U => G U - F U - H U)| ≤ _ at h
  rw [gibbsExpect_sub (F := fun U => G U - F U) hs hsb (hg.sub hf)
    ⟨_,fun U => (abs_sub _ _).trans (add_le_add (hg' U) (hf' U))⟩ hh ⟨_,hh'⟩,
    gibbsExpect_sub hs hsb hg ⟨_,hg'⟩ hf ⟨_,hf'⟩] at h
  change gibbsExpect S H = 0 at hz
  rw [hz,sub_zero] at h
  exact h

theorem cost (hd : Window d)
    (hs : Measurable S) (hsb : ∃ B, ∀ U, |S U| ≤ B)
    (ha : Measurable A) (ha' : ∀ U, |A U| ≤ 6*d)
    (hf : Measurable F) (hf' : ∀ U, |F U| ≤ 1)
    (h0 : gibbsExpect S A = 0) (h1 : gibbsExpect S (fun U => F U * A U) = 0) :
    |gibbsExpect (fun U => S U + A U) F - gibbsExpect S F| ≤ 80*d^2 := by
  let Z := gibbsExpect S (gibbsWeight A)
  let N := gibbsExpect S (fun U => F U * gibbsWeight A U)
  have hz : |Z - 1| ≤ (6*d)^2 := by
    have hh := one_integral hd hs hsb ha ha' (F := fun _ => 1) measurable_const
      (fun _ => by norm_num) (by simpa using h0)
    simp only [one_mul,gibbsExpect_const hs hsb] at hh
    exact hh
  have hx : 9/10 ≤ Z := by
    have hb := pow_le_pow_left₀ hd.1.le hd.2.le 2
    linarith only [hb,(abs_le.mp hz).1]
  have hi : |N - gibbsExpect S F| ≤ (6*d)^2 := one_integral hd hs hsb ha ha' hf hf' h1
  have hh : |gibbsExpect S F*(Z-1)| ≤ (6*d)^2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_gibbsExpect_le hs hsb hf hf')).trans hz
  have hr : gibbsExpect (fun U => S U + A U) F * Z = N := reweight hs hsb ha ⟨_,ha'⟩
  apply le_of_mul_le_mul_right _ (show 0 < Z by linarith)
  rw [← abs_of_pos (show 0 < Z by linarith), ← abs_mul, sub_mul, hr,
    abs_of_pos (show 0 < Z by linarith),
    show N - gibbsExpect S F * Z = N - gibbsExpect S F - gibbsExpect S F*(Z-1) by ring]
  refine (abs_sub _ _).trans ((add_le_add hi hh).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg d)]

variable {K : ℕ}

lemma six (e : CubeLink K) : (touches e).card ≤ 6 := by
  let z := cubeToZ4 K e.1
  let s := (Finset.univ.erase e.2) ×ˢ (Finset.univ : Finset Bool)
  let index := fun i : Fin 4 × Bool =>
    ((if i.2 then z else backSiteZ4 z i.1), (min e.2 i.1, max e.2 i.1))
  have sub : (touches e).card ≤ (s.image index).card := by
    refine Finset.card_le_card_of_injOn (fun q => (cubeToZ4 K q.1,q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq,hmem⟩ := Finset.mem_filter.mp hq
      have hp := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
      change (z,e.2) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 at hmem
      simp only [plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hmem
      rcases hmem with ⟨hz,he⟩ | ⟨hz,he⟩ | ⟨hz,he⟩ | ⟨hz,he⟩
      · exact Finset.mem_image.mpr ⟨(q.2.2,true),by simp [s,he,hp.ne'],
          by simp [index,hz,he,min_eq_left hp.le,max_eq_right hp.le]⟩
      · exact Finset.mem_image.mpr ⟨(q.2.1,false),by simp [s,he,hp.ne],
          by simp [index,hz,he,min_eq_right hp.le,max_eq_left hp.le,backSiteZ4_stepSiteZ4]⟩
      · exact Finset.mem_image.mpr ⟨(q.2.2,false),by simp [s,he,hp.ne'],
          by simp [index,hz,he,min_eq_left hp.le,max_eq_right hp.le,backSiteZ4_stepSiteZ4]⟩
      · exact Finset.mem_image.mpr ⟨(q.2.1,true),by simp [s,he,hp.ne],
          by simp [index,hz,he,min_eq_right hp.le,max_eq_left hp.le]⟩
    · intro p _ q _ h
      exact Prod.ext (cubeToZ4_injective K (congrArg Prod.fst h))
        (by simpa using congrArg Prod.snd h)
  exact sub.trans (Finset.card_image_le.trans (by simp [s,Finset.card_erase_of_mem]))

end Eliminate

end YMMassGap.Slab
end
