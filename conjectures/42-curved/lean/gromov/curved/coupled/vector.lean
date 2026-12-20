module

public import gromov.curved.coupled.root

@[expose] public section

/-! The scalar identity forces a nonzero constant term. Independently, four transverse changes rule out a projectively constant vector quadratic. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}

def Identity (U : Data K) := ∀ y, test U.2.1 (quadLine U y) = 0

lemma Free.visible (h : Free U) (hz : Identity U) :
    ∃ i, U.1 i ≠ 0 := by
  by_contra! h0
  obtain ⟨i,hi⟩ := h.simple (r := 0) (by simp [quadLine,h0])
  obtain ⟨x,y,z,w,δ,hn,hv⟩ := h (spike 0) (spike 1) (spike 2) (couple (unit i) (unit i))
  have he (j) := hv.1 j
  have hx : x = 0 := by simpa [h0,spike,couple,unit] using (he 0).symm
  have hy : y = 0 := by simpa [h0,spike,couple,unit] using (he 1).symm
  have hw : z = 0 := by simpa [h0,spike,couple,unit] using (he 2).symm
  subst x y z
  simp only [zero_smul,add_zero,zero_add] at hv
  have hw' : w ≠ 0 := by simpa using hn
  have hh (t : K) (ht : δ t = 0) : quadLine U t i = 0 := by
    have ha (j) : δ (quadLine U t j) = 0 := by
      rw [hv.line,ht,line_scale,couple_zero,mul_zero,zero_mul,add_zero]
    have hb := test_field hv ha
    rw [hz t,map_zero] at hb
    simpa [test_scale,couple_test,pairing_unit,hw'] using hb.symm
  have h₁ := hh 1 (by simp)
  have h₂ := hh (-1) (by simp)
  apply hi
  simp only [quadLine,Mixed.slope] at h₁ h₂ ⊢
  linear_combination (h₁ - h₂)/2

lemma Free.diverge (h : Free U) {i : H} (hi : U.1 i ≠ 0) :
    ∃ j y, U.1 i * quadLine U y j - U.1 j * quadLine U y i ≠ 0 := by
  by_contra! hz
  obtain ⟨x,y,z,w,δ,hn,hv⟩ := h (0,0,unit (nxt i)) (0,0,unit (prv i))
    (0,arrow (unit (nxt i)),0) (0,arrow (unit (prv i)),0)
  have he (j : H) (t : K) := congrArg δ (hz j t)
  have h0 (k) : δ (U.1 k) = 0 := by simp [hv.1]
  have ha (k) : axial (0 : Block K) k = 0 := sub_self _
  obtain ⟨hn',hp,hnp⟩ := cycle i
  have h₀ := he (nxt i) 1
  have h₁ := he (nxt i) (-1)
  have h₂ := he (prv i) 1
  have h₃ := he (prv i) (-1)
  simp only [map_sub,map_zero,Derivation.leibniz,smul_eq_mul,h0,hv.line,map_neg,
    Derivation.map_one_eq_zero,neg_zero,zero_mul,mul_zero,add_zero] at h₀ h₁ h₂ h₃
  simp only [quadLine,mul_zero,add_zero,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,axial_add,axial_scale,axial_arrow,
    ha,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,zero_add] at h₀ h₁ h₂ h₃
  simp [unit,hnp,Ne.symm hn',Ne.symm hp,Ne.symm hnp,hi] at h₀ h₁ h₂ h₃
  rcases hn with hx|hy|hz'|hw
  · apply hx
    linear_combination (h₀+h₁)/2
  · apply hy
    linear_combination (h₂+h₃)/2
  · apply hz'
    linear_combination (h₀-h₁)/2
  apply hw
  linear_combination (h₂-h₃)/2

end Gromov.Curved.Conormal.Coupled
end
