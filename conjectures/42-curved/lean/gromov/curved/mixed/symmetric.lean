module

public import gromov.curved.mixed.directions

@[expose] public section

/-! Independent symmetric variations leave the vector quadratic fixed. Differentiating the scalar equation then tests three products of linear functions. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

variable {K : Type} [Field K] [CharZero K]
variable {U : Data K}

def couple (v w : H → K) : Data K :=
  (0,fun i j => v i * w j + w i * v j,0)

omit [CharZero K] in
lemma couple_zero (v w : H → K) (y : K) (i : H) :
    quadLine (couple v w) y i = 0 := by
  simp only [quadLine,axial,couple,Pi.zero_apply]
  ring

omit [CharZero K] in
lemma couple_test (v w a : H → K) :
    test (couple v w).2.1 a = 2 * pairing v a * pairing w a := by
  simp only [test,couple,pairing]
  ring

omit [CharZero K] in
lemma test_add (B C : Block K) (a : H → K) : test (B+C) a = test B a + test C a := by
  simp only [test,pairing,Pi.add_apply]; ring

omit [CharZero K] in
lemma test_scale (x : K) (B : Block K) (a : H → K) : test (x • B) a = x * test B a := by
  simp only [test,pairing,Pi.smul_apply,smul_eq_mul]; ring

lemma test_field {a : H → K} {V : Data K} {δ : Derivation ℚ K K} (h : Evolves U δ V)
    (ha : ∀ i, δ (a i) = 0) : δ (test U.2.1 a) = test V.2.1 a := by
  simp only [test,pairing,map_add,Derivation.leibniz,smul_eq_mul,ha,h.2.1,
    mul_zero,add_zero]

theorem Rich.products (h : Rich U) (hz : ∀ y, test U.2.1 (quadLine U y) = 0)
    (v w : H → K) :
    ∃ x y z : K, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ ∀ n : ℕ,
      x * pairing v (quadLine U n)^2 +
      y * pairing v (quadLine U n) * pairing w (quadLine U n) +
      z * pairing w (quadLine U n)^2 = 0 := by
  obtain ⟨x,y,z,δ,hn,hv⟩ := h (couple v v) (couple v w) (couple w w)
  refine ⟨x,y,z,hn,fun n => ?_⟩
  have ha (i : H) : δ (quadLine U n i) = 0 := by
    rw [hv.line]
    simp only [line_add,line_scale,couple_zero,mul_zero,add_zero]
    simp
  have he := test_field hv ha
  rw [hz,map_zero] at he
  simp only [Prod.snd_add,Prod.fst_add,Prod.smul_snd,Prod.smul_fst,test_add,test_scale,
    couple_test] at he
  linear_combination -he/2

end Gromov.Curved.Conormal.Mixed
end
