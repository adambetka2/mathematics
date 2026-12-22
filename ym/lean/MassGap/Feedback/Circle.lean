module

public import MassGap.Feedback.Law
public import MassGap.Feedback.Incidence

@[expose] public section
noncomputable section
set_option autoImplicit false
open Real
namespace YMMassGap.Feedback

variable {T : ℕ} [NeZero T]
def dist (t : Fin T) := min t.val (T-t.val)
def bell (l x : ℝ) := exp (l*x) + exp (-(l*x))
def plane (l : ℝ) (t : Fin T) := bell l (dist t)

omit [NeZero T] in
theorem plane_pos (l : ℝ) (t : Fin T) : 0 < plane l t := by unfold plane bell; positivity

theorem bell_le {l x y : ℝ} (hl : 0 ≤ l) (hx : 0 ≤ x) (h : x ≤ y) :
    bell l x ≤ bell l y := by
  have he := exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hl)
  have hc : 1 ≤ exp (l*x)*exp (l*y) := by
    rw [← exp_add]
    exact one_le_exp (by nlinarith)
  rw [bell,bell,exp_neg,exp_neg]
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hc)]

theorem bell_step (l x : ℝ) :
    bell l (x+1) + bell l (x-1) = (exp l + exp (-l))*bell l x := by
  unfold bell
  rw [mul_add,mul_sub,mul_one,neg_add,neg_sub,sub_eq_add_neg,sub_eq_add_neg]
  simp only [exp_add]
  ring

theorem positions (t : Fin T) :
    (dist (finSuccMod t) ≤ dist t + 1 ∧ dist (finPredMod t) ≤ dist t + 1) ∧
    (dist t = 0 ∨ dist (finSuccMod t) + 1 ≤ dist t ∨ dist (finPredMod t) + 1 ≤ dist t) := by
  have hs : (finSuccMod t).val = if t.val + 1 < T then t.val + 1 else 0 := by
    change (t.val+1)%T = _
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [show t.val+1 = T by omega,Nat.mod_self]
  have hp : (finPredMod t).val = if t.val = 0 then T-1 else t.val-1 := by
    change (t.val+T-1)%T = _
    split
    · rw [show t.val+T-1 = T-1 by omega,Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mod_eq_sub_mod (by omega),show t.val+T-1-T = t.val-1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  unfold dist
  rw [hs,hp]
  split_ifs <;> omega

theorem recur {l : ℝ} (hl : 0 ≤ l) (t : Fin T) :
    plane l (finSuccMod t) + plane l (finPredMod t) ≤
    (exp l + exp (-l))*plane l t := by
  obtain ⟨⟨hs,hp⟩,h⟩ := positions t
  unfold plane
  rw [← bell_step]
  have h₁ := bell_le hl (Nat.cast_nonneg (α:=ℝ) (dist (finSuccMod t)))
    (show (dist (finSuccMod t):ℝ) ≤ dist t + 1 by exact_mod_cast hs)
  have h₂ := bell_le hl (Nat.cast_nonneg (α:=ℝ) (dist (finPredMod t)))
    (show (dist (finPredMod t):ℝ) ≤ dist t + 1 by exact_mod_cast hp)
  rcases h with hz|hh|hh
  · have he : bell l ((dist t:ℝ)-1) = bell l (dist t+1) := by
      simp [hz,bell,add_comm]
    rw [he]
    exact add_le_add h₁ h₂
  · rw [add_comm (bell l ((dist t:ℝ)+1))]
    exact add_le_add (bell_le hl (Nat.cast_nonneg _) (le_sub_iff_add_le.mpr
      (by exact_mod_cast hh))) h₂
  · exact add_le_add h₁ (bell_le hl (Nat.cast_nonneg _) (le_sub_iff_add_le.mpr
      (by exact_mod_cast hh)))

omit [NeZero T] in
theorem plane_upper {l : ℝ} (hl : 0 ≤ l) {t : Fin T} {R : ℕ} (ht : dist t ≤ R) :
    plane l t ≤ 2*exp (l*R) := by
  refine (bell_le hl (Nat.cast_nonneg _) (Nat.cast_le.mpr ht)).trans ?_
  unfold bell
  have he := exp_le_exp.mpr (neg_le_self (by positivity : 0 ≤ l*R))
  linarith

theorem wrapped {n : ℤ} {R : ℕ} (h : n.natAbs ≤ R) (hd : 2*R < T) :
    dist (intModFin T n) = n.natAbs := by
  by_cases hn : 0 ≤ n
  · have he : (intModFin T n).val = n.toNat := by
      change (n % (T:ℤ)).toNat = _
      rw [Int.emod_eq_of_lt hn (by omega)]
    unfold dist
    rw [he]
    omega
  · have he : (intModFin T n).val = (n+T).toNat := by
      change (n % (T:ℤ)).toNat = _
      have hm : n % (T:ℤ) = n+T := by
        conv_lhs => rw [show n = (T:ℤ)*(-1)+(n+T) by ring]
        rw [Int.mul_add_emod_self_left,Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hm]
    unfold dist
    rw [he]
    omega
end YMMassGap.Feedback
