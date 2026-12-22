module

public import MassGap.Bending.Spin.FusionBound

@[expose] public section
noncomputable section
set_option autoImplicit false
open Finset
namespace YMMassGap.Bending.YM.Spin

def readPrice {E : Type*} [Fintype E] (n : E → ℕ) :=
  (∑ e, price (n e))/(∑ e, cas (n e))

theorem below (n : ℕ) : price n ≤ 3/2*(n:ℝ) ∧ 3/2*(n:ℝ) ≤ cas n := by
  rcases n with _|n
  · norm_num [price,cas]
  · have h : (0:ℝ) ≤ n := by positivity
    unfold price cas
    push_cast
    rw [div_le_iff₀ (by positivity)]
    constructor <;> nlinarith

theorem rebate {n : ℕ} (h : 2 ≤ n) :
    price n + 1/3 ≤ 3/2*(n:ℝ) ∧ 3/2*(n:ℝ)+1 ≤ cas n := by
  have hn : (2:ℝ) ≤ n := by exact_mod_cast h
  unfold price cas
  rw [← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  constructor <;> nlinarith

variable {E : Type*} [Fintype E]

theorem price_one (n : E → ℕ) : readPrice n ≤ 1 := by
  have hh : 0 ≤ ∑ e, cas (n e) := sum_nonneg fun _ _ => by unfold cas;positivity
  rcases hh.eq_or_lt with h|h
  · rw [readPrice,← h,div_zero];norm_num
  · exact (div_le_one h).mpr (sum_le_sum fun _ _ => price_le _)

theorem grade {n : E → ℕ} {a : ℝ} (ha : (∑ e, (n e:ℝ)) ≤ 4*a)
    (j : E) (hj : 2 ≤ n j) :
    readPrice n ≤ 1-4/(3*(6*a+1)) := by
  classical
  have hn : 0 ≤ ∑ e, (n e:ℝ) := sum_nonneg fun _ _ => by positivity
  have hp : (∑ e, price (n e)) + 1/3 ≤ 3/2*∑ e, (n e:ℝ) := by
    rw [mul_sum,← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun e => 3/2*(n e:ℝ)) (mem_univ j)]
    linarith only [(rebate hj).1, sum_le_sum (s:=univ.erase j) (fun i _ => (below (n i)).1)]
  have hc : 3/2*(∑ e, (n e:ℝ))+1 ≤ ∑ e, cas (n e) := by
    rw [mul_sum,← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun e => cas (n e)) (mem_univ j)]
    linarith only [(rebate hj).2, sum_le_sum (s:=univ.erase j) (fun i _ => (below (n i)).2)]
  have h₀ : 0 < ∑ e, cas (n e) := by linarith
  have hu : 0 ≤ 1-4/(3*(6*a+1)) := by
    have hh := single_le_sum (f:=fun i => (n i:ℝ)) (fun _ _ => by positivity) (mem_univ j)
    have hj' : (2:ℝ) ≤ n j := by exact_mod_cast hj
    rw [sub_nonneg,div_le_iff₀ (by linarith)]
    linarith
  rw [readPrice,div_le_iff₀ h₀]
  refine le_trans (le_sub_iff_add_le.mpr hp) (le_trans ?_ (mul_le_mul_of_nonneg_left hc hu))
  have hpos : 0 < 3*(6*a+1) := by linarith
  rw [sub_mul,one_mul,div_mul_eq_mul_div (4:ℝ),le_sub_comm,div_le_iff₀ hpos]
  linarith

theorem cubic_payment {n : E → ℕ} (h : (∑ e, (n e:ℝ)) ≤ 12) (j : E) (i : ℕ)
    (hi : 2*i ≤ n j) : readPrice n ≤ factor (2/57) i := by
  by_cases h₀ : i = 0
  · simpa [factor,h₀] using price_one n
  have hh := grade (n:=n) (a:=3) (by linarith) j (by omega)
  simpa [factor,h₀] using (show readPrice n ≤ (1-2*(2/57):ℝ) by linarith)

theorem grade_add {n p q : E → ℕ} {a b : ℝ} (h : ∀ i, n i ≤ p i+q i)
    (hp : (∑ i, (p i:ℝ)) ≤ 4*a) (hq : (∑ i, (q i:ℝ)) ≤ 4*b) :
    (∑ i, (n i:ℝ)) ≤ 4*(a+b) := by
  have hh : ∑ i, (n i:ℝ) ≤ ∑ i, ((p i:ℝ)+(q i:ℝ)) :=
    sum_le_sum fun i _ => by exact_mod_cast h i
  rw [sum_add_distrib] at hh
  linarith

def ratio (single double : ℝ) :=
  (single*price 1+double*price 2)/(single*cas 1+double*cas 2)

theorem rows :
    ratio 0 4 = 2/3 ∧ ratio 6 0 = 1 ∧ ratio 6 1 = 35/39 ∧
    (18*ratio 0 4+12*(6*ratio 6 0+6*ratio 6 1))/36 = 161/39 := by
  norm_num [ratio,price,cas]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

structure Second (Q : X) (b : ℝ) where
  repeated : X
  lo : Fin 12 → X
  hi : Fin 12 → X
  value : Q = (b/6)^2 • (repeated + ∑ j, (lo j + hi j))
  rep : ‖repeated‖ ≤ 18*ratio 0 4
  low : ∀ j, ‖lo j‖ ≤ 6*ratio 6 0
  high : ∀ j, ‖hi j‖ ≤ 6*ratio 6 1

theorem second_bound {Q : X} {b : ℝ} (W : Second Q b) : ‖Q‖ ≤ (161/39)*b^2 := by
  have he : ‖∑ j, (W.lo j + W.hi j)‖ ≤ ∑ _ : Fin 12, (6*ratio 6 0+6*ratio 6 1) :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ =>
      (norm_add_le _ _).trans (add_le_add (W.low i) (W.high i)))
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at he
  refine W.value ▸ ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add W.rep he))
    (sq_nonneg _)).trans_eq ?_
  linarith only [congrArg (fun x => x*b^2) rows.2.2.2]

end YMMassGap.Bending.YM.Spin
