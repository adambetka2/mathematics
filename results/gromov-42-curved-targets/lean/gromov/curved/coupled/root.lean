module

public import gromov.curved.coupled.four

@[expose] public section

/-! Three root coordinates alone use the entire budget at a repeated root. One transverse change of the derivative then rules out repetition. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Mixed
variable {K : Type} [Field K] [CharZero K] {U : Data K} {T : Block K} {r : K}

def Free (U : Data K) := ∀ P Q R S : Data K,
  ∃ (x y z w : K) (δ : Derivation ℚ K K), (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) ∧
    Evolves U δ (x • P + y • Q + z • R + w • S)

lemma Four.plain (h : Four U T r) : Free U := by
  intro P Q R S
  have ht : traceless (0 : Block K) := by simp [traceless]
  obtain ⟨x,y,z,w,δ,hn,hv,_⟩ := h P Q R S _ _ ht ht
  exact ⟨x,y,z,w,δ,hn,hv⟩

lemma Free.simple (h : Free U) (hz : ∀ i, quadLine U r i = 0) :
    ∃ i, slope U r i ≠ 0 := by
  by_contra! h0
  have hh (m : H) : ∃ w c : K, w ≠ 0 ∧ ∀ j, w * unit m j + c * U.2.2 j = 0 := by
    obtain ⟨x,y,z,w,δ,hn,hv⟩ := h (spike 0) (spike 1) (spike 2) (adjust r (arrow (unit m)))
    have he := root_eq hv hz
    simp only [line_add,line_scale,spike_value,adjust_zero,h0,mul_zero,add_zero] at he
    have hx : x = 0 := by simpa [unit] using he 0
    have hy : y = 0 := by simpa [unit] using he 1
    have hZ : z = 0 := by simpa [unit] using he 2
    subst x y z
    simp only [zero_smul,add_zero,zero_add] at hv
    refine ⟨w,2 * δ r,by simpa using hn,fun j => ?_⟩
    have h2 : δ 2 = 0 := by rw [one_add_one_eq_two.symm]; simp
    have ha := congrArg δ (h0 j)
    simp only [Mixed.slope,map_zero,map_add,hv.ax,Derivation.leibniz,smul_eq_mul,hv.2.2,
      Prod.smul_snd,Prod.smul_fst,adjust,axial_scale,axial_arrow,Pi.smul_apply,Pi.zero_apply,
      h2,mul_zero,add_zero,zero_add] at ha
    simpa [mul_assoc,mul_comm,mul_left_comm] using ha
  obtain ⟨w,c,hw,he⟩ := hh 0
  obtain ⟨v,d,hv,hf⟩ := hh 1
  have hc : c ≠ 0 := by
    intro hz'
    simpa [hz',hw,unit] using he 0
  have hs : U.2.2 1 = 0 := by simpa [unit,hc] using he 1
  simpa [unit,hs,hv] using hf 1

omit [CharZero K] in
lemma combine (x y : K) : x • first 1 0 + y • first 0 1 = first x y ∧
    x • second 1 0 + y • second 0 1 = second x y := by
  constructor <;> funext i j <;> simp only [first,second,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    split_ifs <;> simp

lemma Four.joint (h : Four U T r) (hz : ∀ i, quadLine U r i = 0) :
    ∃ (δ : Derivation ℚ K K) (x y : K), (x ≠ 0 ∨ y ≠ 0) ∧ δ r = 0 ∧
      Evolves U δ (x • adjust r (first 1 0) + y • adjust r (first 0 1)) ∧
      ∀ i j, δ (T i j) = second x y i j := by
  obtain ⟨i,hi⟩ := h.plain.simple hz
  obtain ⟨x,y,z,w,δ,hn,hv,ht⟩ := h (adjust r (first 1 0)) (adjust r (first 0 1))
    (spike (nxt i)) (spike (prv i)) (second 1 0) (second 0 1)
    (by simp [traceless,second]) (by simp [traceless,second])
  obtain ⟨hn',hp,hnp⟩ := cycle i
  have he := root_eq hv hz
  simp only [line_add,line_scale,spike_value,adjust_zero,mul_zero,zero_add] at he
  have hδ : δ r = 0 := by simpa [unit,Ne.symm hn',Ne.symm hp,hi] using he i
  have hz' : z = 0 := by simpa [hδ,unit,hnp] using he (nxt i)
  have hw : w = 0 := by simpa [hδ,unit,Ne.symm hnp] using he (prv i)
  subst z w
  exact ⟨δ,x,y,by simpa using hn,hδ,by simpa using hv,by rw [← (combine x y).2]; exact ht hδ⟩

end Gromov.Curved.Conormal.Coupled
end
