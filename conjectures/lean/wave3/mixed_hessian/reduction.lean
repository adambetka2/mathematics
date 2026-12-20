module
public import wave3.mixed_hessian.compact
@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Matrix Real Wave3.FreeTori
def leftRow (L : ℝ) (z : Domain) (i : Fin 4) : Block → ℝ :=
  let P := angle (carrier i.castSucc) z
  (-L⁻¹) • (Pi.single (.inl i) (cos P) + Pi.single (.inr i.castSucc) (sin P))

def bottomRow (z : Domain) (i : Fin 5) : Block → ℝ :=
  Fin.lastCases (Pi.single (.inr 4) (-1:ℝ))
    (fun j => Pi.single (.inl j) (sin (angle (carrier j.castSucc) z)) +
      Pi.single (.inr j.castSucc) (-cos (angle (carrier j.castSucc) z))) i

def transform (L : ℝ) (z : Domain) : Matrix Block Block ℝ :=
  of (Sum.elim (leftRow L z) (bottomRow z))

lemma transform_eq (L : ℝ) (hL : 0 < L) (z : Domain) :
    transform L z * mixed col (F L) z = adjusted L⁻¹ (phaseX z) (phaseY z) := by
  ext i j : 1
  let k := (col j).1
  let l := (col j).2
  let A (i : Block) := H (F L i) (.inl k) (.inr l) z
  cases i with
  | inl i =>
    change leftRow L z i ⬝ᵥ A = _
    simp only [leftRow,smul_dotProduct,add_dotProduct,single_dotProduct,smul_eq_mul,
      A,F,Sum.elim_inl,Sum.elim_inr,adjusted,of_apply,upper]
    have he := (main L i.castSucc k l z).1
    rw [neg_mul,← mul_neg,he,mul_add,← mul_assoc,inv_mul_cancel₀ hL.ne',one_mul]
  | inr i =>
    change bottomRow z i ⬝ᵥ A = lower i (phaseX z) (phaseY z) k l
    refine Fin.lastCases ?_ (fun u => ?_) i
    · have h0 : angle (carrier 4) z = 0 := by
        have h : ∀ i, carrier 4 i = 0 := by decide
        simp [angle_apply,h]
      have he := (main L 4 k l z).2
      simp only [h0,sin_zero,cos_zero,neg_zero,zero_mul,zero_add,one_mul] at he
      simp only [bottomRow,Fin.lastCases_last,single_dotProduct,neg_one_mul]
      exact he
    · simp only [bottomRow,Fin.lastCases_castSucc,add_dotProduct,single_dotProduct,
        A,F,Sum.elim_inl,Sum.elim_inr]
      rw [← (main L u.castSucc k l z).2]
      ring

theorem sufficient (h : ∀ t s, (leading t s).det ≠ 0) : ThreeByThree := by
  obtain ⟨L,hL,hgood⟩ := uniform h
  refine ⟨F L,periodic L,fun e z => ?_⟩
  have hn := hgood (phaseX z) (phaseY z)
  rw [← transform_eq L hL z,det_mul] at hn
  have h0 := right_ne_zero_of_mul hn
  have eq : mixed e (F L) z =
      (mixed col (F L) z).submatrix (Equiv.refl _) (e.trans col.symm) := by
    ext i j : 1
    simp [mixed]
  intro hz
  have ha := Matrix.abs_det_submatrix_equiv_equiv (Equiv.refl _) (e.trans col.symm)
    (mixed col (F L) z)
  rw [← eq,hz,abs_zero] at ha
  exact h0 (abs_eq_zero.mp ha.symm)
end Wave3.MixedHessian
