module

public import gromov.curved.mixed.family

@[expose] public section

/-! Two spare conditions cannot force the quadratic vector to stay on one line. Normalize at zero and differentiate the proportionality equations. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K]
variable {U : Data K}

def unit (i : H) : H → K := Pi.single i 1

lemma Rich.live (h : Rich U) : ∃ i, U.1 i ≠ 0 := by
  obtain ⟨x,y,z,δ,hn,hv⟩ := h (unit 0,0,0) (unit 1,0,0) (unit 2,0,0)
  by_contra! hz
  have he (j) := hv.1 j
  have hx := he 0
  have hy := he 1
  have hw := he 2
  simp [unit,hz] at hx hy hw
  simp [← hx,← hy,← hw] at hn

omit [CharZero K] in
lemma cycle (i : H) : nxt i ≠ i ∧ prv i ≠ i ∧ nxt i ≠ prv i := by
  fin_cases i <;> decide

lemma Rich.diverge (h : Rich U) {i : H} (hi : U.1 i ≠ 0) :
    ∃ j y, U.1 i * quadLine U y j - U.1 j * quadLine U y i ≠ 0 := by
  by_contra! hz
  obtain ⟨x,y,z,δ,hn,hv⟩ := h (0,0,unit (nxt i)) (0,0,unit (prv i)) (0,arrow (unit (nxt i)),0)
  have he (j : H) (t : K) (ht : δ t = 0) :
      U.1 i * (t * (z * unit (nxt i) j) +
        t^2 * (x * unit (nxt i) j + y * unit (prv i) j)) -
      U.1 j * (t * (z * unit (nxt i) i) +
        t^2 * (x * unit (nxt i) i + y * unit (prv i) i)) = 0 := by
    have hu := congrArg δ (hz j t)
    have h0 (k) : δ (U.1 k) = 0 := by simp [hv.1]
    have ha (k) : axial (0 : Block K) k = 0 := sub_self _
    simp only [map_sub,map_zero,Derivation.leibniz,smul_eq_mul,h0,hv.line,ht,
      zero_mul,mul_zero,add_zero] at hu
    simp only [quadLine,Prod.fst_add,Prod.snd_add,Prod.smul_fst,
      Prod.smul_snd,axial_add,axial_scale,axial_arrow,ha,Pi.add_apply,Pi.smul_apply,
      Pi.zero_apply,smul_eq_mul,zero_add,mul_zero,add_zero] at hu
    exact hu
  obtain ⟨hn',hp,hnp⟩ := cycle i
  have ha := he (nxt i) 1 (by simp)
  have hb := he (nxt i) (-1) (by simp)
  have hc := he (prv i) 1 (by simp)
  simp [unit,hnp,Ne.symm hn',Ne.symm hp,Ne.symm hnp,hi] at ha hb hc
  rcases hn with hx|hy|hz'
  · apply hx
    linear_combination (ha+hb)/2
  · exact hy hc
  apply hz'
  linear_combination (ha-hb)/2

end Gromov.Curved.Conormal.Mixed
end
