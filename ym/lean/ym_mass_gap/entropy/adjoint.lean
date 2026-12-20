module

public import ym_mass_gap.entropy.transport

/-! A charged time-step estimate, independent of the two boundary fields.
The parallel transport is part of the observable. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Real
open YMMassGap.MasterAssembly.SU2SchwingerDyson
namespace YMMassGap.LinkRotation

theorem jump_inner (g p q : SU2) :
    jump g p q = 1 - qdot (g*q).1 (p*g).1 := by
  rw [qdot_su2_eq_normTrace_mul_inv, mul_inv_rev, ← mul_assoc]
  rfl

theorem jump_sum (g p q : SU2) :
    jump g p q + ∑ i, jump (imagUnit i*g) p q =
      4*(1 - SU2.normTrace p * SU2.normTrace q) := by
  have coord (a b : SU2) (k) : (a*b).1 k = SU2.qmul a.1 b.1 k := rfl
  have mul (a b : SU2) : (a*b).1 = SU2.qmul a.1 b.1 := funext (coord _ _)
  rw [Fin.sum_univ_three]
  simp only [jump_inner,mul]
  simp [imagUnit,qdot,SU2.qmul,SU2.normTrace]
  linear_combination (-4*p.1 0*q.1 0)*g.2

private def diff (g p q : SU2) (j : Fin 4) := (g*q).1 j - (p*g).1 j

private theorem identity (g p q : SU2) :
    2*jump g p q = diff g p q 0 ^ 2 + diff g p q 1 ^ 2 +
      diff g p q 2 ^ 2 + diff g p q 3 ^ 2 := by
  have h := chord (g*q) (p*g)
  rw [mul_inv_rev,← mul_assoc] at h
  unfold jump diff
  simp only [qnormSq,qdot,Pi.sub_apply] at h
  linarith only [h]

theorem jump_quad (i : Fin 3) (g p q : SU2) (s : ℝ) :
    sin s^2*jump (imagUnit i*g) p q ≤ 2*jump g p q + 2*jump (rotPath i s*g) p q := by
  have d (k) : diff (rotPath i s*g) p q k =
      cos s*diff g p q k + sin s*diff (imagUnit i*g) p q k := by
    unfold diff
    have mul (a b : SU2) (j) : (a*b).1 j = SU2.qmul a.1 b.1 j := rfl
    simp only [mul]
    fin_cases k <;> simp only [SU2.qmul,rotPath_mul_coord] <;> ring
  have h (k) : sin s ^ 2 * diff (imagUnit i*g) p q k ^ 2 ≤
      2 * diff g p q k ^ 2 + 2 * diff (rotPath i s*g) p q k ^ 2 := by
    have l := mul_le_mul_of_nonneg_right (show cos s ^ 2 ≤ 1 by
      nlinarith [sin_sq_add_cos_sq s,sq_nonneg (sin s)]) (sq_nonneg (diff g p q k))
    rw [d k]
    linarith only [l,sq_nonneg (2*cos s*diff g p q k + sin s*diff (imagUnit i*g) p q k)]
  linarith only [h 0,h 1,h 2,h 3,identity g p q,identity (rotPath i s*g) p q,
    congrArg (fun z => sin s^2*z) (identity (imagUnit i*g) p q)]

variable {L T : ℕ} [NeZero L] [NeZero T]

/-- For purely imaginary unit endpoint fields the left side is four.
Both fields may use all links other than the transported one. -/
theorem adjoint_step (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b)
    (e : Link4 L T) (p q : Config4 L T → SU2)
    (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ h U, p (singleLinkMul e h U) = p U)
    (hq : ∀ h U, q (singleLinkMul e h U) = q U) :
    wilsonExpect4 L T b (fun U => 4*(1 - SU2.normTrace (p U) * SU2.normTrace (q U))) ≤
      loss b * wilsonExpect4 L T b (fun U => jump (U e) (p U) (q U)) := by
  apply average hL hT hb e
  · unfold jump
    have := SU2.continuous_normTrace
    fun_prop
  · intro U
    exact sub_nonneg.mpr ((le_abs_self _).trans (SU2.abs_normTrace_le_one _))
  · intro i U s
    simp only [hp,hq]
    simpa only [singleLinkMul,↓reduceIte] using jump_quad i (U e) (p U) (q U) s
  · intro U
    simp only [hp,hq,singleLinkMul,↓reduceIte]
    exact jump_sum _ _ _

end YMMassGap.LinkRotation
