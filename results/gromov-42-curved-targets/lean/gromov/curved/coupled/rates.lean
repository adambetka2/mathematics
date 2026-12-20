module

public import gromov.curved.coupled.vector

@[expose] public section

/-! If the scalar test vanished identically, its three independent symmetric responses would force free motion of every coefficient of the vector quadratic. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}

open Polynomial

def Rates (U : Data K) := ∀ a b c : H → K, ∃ δ : Derivation ℚ K K,
    (∀ i, δ (U.1 i) = a i) ∧ (∀ i, δ (axial U.2.1 i) = b i) ∧ ∀ i, δ (U.2.2 i) = c i

lemma Free.rates (h : Free U) (hz : Identity U) : Rates U := by
  obtain ⟨i,hi⟩ := h.visible hz
  obtain ⟨j,t,ht⟩ := h.diverge hi
  let P := scalarLine U i
  let Q := C (U.1 i) * scalarLine U j - C (U.1 j) * scalarLine U i
  have hp : eval 0 P ≠ 0 := by simpa [P,eval_scalarLine,quadLine] using hi
  have hq : eval 0 Q = 0 := by simp [Q,eval_scalarLine,quadLine,mul_comm]
  have hu : Q ≠ 0 := by
    intro he
    apply ht
    simpa only [Q,eval_sub,eval_mul,eval_scalarLine,eval_C,eval_zero] using congrArg (eval t) he
  let w : H → K := U.1 i • unit (K := K) j - U.1 j • unit (K := K) i
  have hw (r : K) : pairing w (quadLine U r) = eval r Q := by
    rw [show ∀ v, pairing w v = U.1 i * pairing (unit j) v - U.1 j * pairing (unit i) v by
      intro v; simp only [w,pairing,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]; ring]
    simp only [Q,pairing_unit,eval_sub,eval_mul,eval_C,eval_scalarLine]
  intro a b c
  obtain ⟨x,y,z,d,δ,hn,hv⟩ :=
    h (couple (unit i) (unit i)) (couple (unit i) w) (couple w w) (a,arrow b,c)
  have hd : d ≠ 0 := by
    intro he
    subst d
    rw [zero_smul,add_zero] at hv
    have hh := independent_products hp hq hu (x := x) (y := y) (z := z) (by
      intro n
      have ha (j : H) : δ (quadLine U n j) = 0 := by
        rw [hv.line]
        simp only [line_add,line_scale,couple_zero,mul_zero,add_zero]
        simp
      have he := test_field hv ha
      rw [hz n,map_zero] at he
      simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,test_add,test_scale,
        couple_test,hw,pairing_unit] at he
      simp only [P,eval_scalarLine]
      linear_combination -he/2)
    simp [hh.1,hh.2.1,hh.2.2] at hn
  have hc (v w : H → K) (j : H) : axial (couple v w).2.1 j = 0 := by
    simp only [couple,axial]; ring
  refine ⟨d⁻¹ • δ,fun j => ?_,fun j => ?_,fun j => ?_⟩
  · simp [hv.1,couple,inv_mul_cancel_left₀ hd]
  · rw [_root_.smul_apply,hv.ax]
    simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,axial_add,axial_scale,
      hc,axial_arrow,mul_zero,zero_add,smul_eq_mul,inv_mul_cancel_left₀ hd]
  simp [hv.2.2,couple,inv_mul_cancel_left₀ hd]

end Gromov.Curved.Conormal.Coupled
end
