import Three

noncomputable section
set_option autoImplicit false
open Finset
namespace YM.Orders3
open Exterior Three Newton Gap

theorem sign {ι : Type*} [Fintype ι] (m r : ι → ℝ) (δ : ℝ)
    (h0 : ∑ i, m i = 0) (h1 : ∀ i, r i ≤ 1) (h2 : ∀ i, m i < 0 → r i ≤ 1-2*δ) :
    ∑ i, |m i| * r i ≤ (1-δ)*∑ i, |m i| := by
  calc
    _ ≤ ∑ i, ((1-δ)*|m i| + δ*m i) := by
      refine sum_le_sum fun i _ => ?_
      rcases lt_or_ge (m i) 0 with h|h
      · rw [abs_of_neg h]
        linarith only [mul_le_mul_of_nonneg_left (h2 i h) (neg_nonneg.mpr h.le)]
      · rw [abs_of_nonneg h]
        linarith only [mul_le_mul_of_nonneg_left (h1 i) h]
    _ = _ := by rw [sum_add_distrib,← mul_sum,← mul_sum,h0,mul_zero,add_zero]

theorem tag {a b e d n p : ℝ} (ha : 8/3 ≤ a) (hb : 8/3 ≤ b) (h : (a+b-e)/2 < 0)
    (hd : 1 ≤ d) (hn : n ≤ 4*d)
    (hh : 8/3 < e → p+2/3 ≤ 8/3*n ∧ 8/3*n+2/3 ≤ e) :
    p/e ≤ 1-2*(1/(16*d+1)) := by
  have he : 8/3 < e := by linarith
  rw [← mul_div_assoc,mul_one]
  exact output_discount hd hn (hh he).1 (hh he).2 (by linarith)

def w : ℕ → ℝ
  | 1 => 2538000000/1000000000
  | 2 => 545679628/1000000000
  | 3 => 282639775/1000000000
  | 4 => 177686745/1000000000
  | 5 => 124526693/1000000000
  | 6 => 93392043/1000000000
  | 7 => 73345552/1000000000
  | 8 => 59554653/1000000000
  | 9 => 49592262/1000000000
  | 10 => 42120346/1000000000
  | _ => 0

def conv (a : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range (n-1), a (i+1)*a (n-(i+1))
def rate (n : ℕ) : ℝ := K 3*(1-1/(16*n+1))
def M : ℝ := 398654/100000
def r : ℝ := 68704/1000000
def h : ℝ := 768/1000

theorem initial :
    9*(282/1000) ≤ w 1 ∧ seed*(282/1000)^2 ≤ w 2 ∧
    (∑ i ∈ range 11, w i) ≤ M := by
  norm_num [Finset.sum_range_succ,M,seed,w]

set_option maxHeartbeats 1800000 in
theorem weights (n : ℕ) (hl : 3 ≤ n) (hu : n ≤ 10) :
    rate n * conv w n ≤ w n := by
  have hcase : n=3 ∨ n=4 ∨ n=5 ∨ n=6 ∨ n=7 ∨ n=8 ∨ n=9 ∨ n=10 := by omega
  rcases hcase with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [conv, rate, Finset.sum_range_succ, w, K, g]

def rest (a : ℕ → ℝ) := ∑ i ∈ range 11, ∑ j ∈ range 11,
  if 10 < i+j then K 3*a i*a j else 0

set_option maxHeartbeats 2200000 in
theorem tail : rest w ≤ r := by
  norm_num [rest,r,Finset.sum_range_succ,w,K,g]

theorem fits :
    r+2*K 3*M*h+K 3*h^2 ≤ h ∧ 2*K 3*M+2*K 3*h < 1 ∧
    947/100000 ≤ 1-2*K 3*(M+h) ∧ (101:ℝ)/1000 < 4*cas 3 1*(947/100000) := by
  norm_num [r,M,h,K,g,cas]

theorem compare (x : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 282/1000)
    (hz : x 0 = 0) (ho : x 1 ≤ 9*b) (ht : x 2 ≤ seed*b^2)
    (hstep : ∀ n : ℕ, 3 ≤ n → n ≤ 10 → x n ≤ rate n * conv x n)
    (n : ℕ) (hn : n ≤ 10) : x n ≤ w n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h3 : 3 ≤ n
    · have hrate : 0 ≤ rate n := by
        unfold rate
        apply mul_nonneg (Colors.scale (N:=3) (by norm_num)).1.le
        rw [sub_nonneg,div_le_iff₀ (by positivity)]
        linarith [(show (0:ℝ) ≤ n by positivity)]
      refine (hstep n h3 hn).trans (le_trans (mul_le_mul_of_nonneg_left ?_ hrate) (weights n h3 hn))
      refine sum_le_sum fun i hi => ?_
      have hl := mem_range.mp hi
      have ha := ih (i+1) (by omega) (by omega)
      exact mul_le_mul ha (ih (n-(i+1)) (by omega) (by omega)) (hx _) ((hx _).trans ha)
    have hcase : n=0 ∨ n=1 ∨ n=2 := by omega
    rcases hcase with rfl|rfl|rfl
    · norm_num [hz,w]
    · exact ho.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 9)).trans initial.1)
    · exact ht.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hu 2)
        (by norm_num [seed] : 0 ≤ seed)).trans initial.2.1)

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def partialSum (z : ℕ → X) := ∑ i ∈ range 11, z i

omit [NormedSpace ℝ X] in
theorem cost (z : ℕ → X) (hw : ∀ i, i ≤ 10 → ‖z i‖ ≤ w i) :
    ‖partialSum z‖ ≤ M := by
  refine (norm_sum_le _ _).trans (le_trans ?_ initial.2.2)
  exact sum_le_sum fun i hi => hw i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem unpaid (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (z : ℕ → X) (v : X)
    (quad : ∀ x y, ‖B x y‖ ≤ K 3*‖x‖*‖y‖)
    (hw : ∀ i, i ≤ 10 → ‖z i‖ ≤ w i)
    (he : residual B v (partialSum z) =
       ∑ i ∈ range 11, ∑ j ∈ range 11, if 10 < i+j then B (z i) (z j) else 0) :
    ‖residual B v (partialSum z)‖ ≤ r := by
  rw [he]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum ?_) tail)
  intro i hi
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro j hj
  split_ifs
  · have hk := (Colors.scale (N:=3) (by norm_num)).1
    have hu := hw i (Nat.le_of_lt_succ (mem_range.mp hi))
    have hb := hw j (Nat.le_of_lt_succ (mem_range.mp hj))
    exact (quad _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left hu hk.le) hb
      (norm_nonneg _) (mul_nonneg hk.le ((norm_nonneg _).trans hu)))
  · simp

theorem sectors [CompleteSpace X] (B : X →ₗ[ℝ] X →ₗ[ℝ] X) (C : X →ₗ[ℝ] Y →ₗ[ℝ] Y)
    (v : X) (z : ℕ → X) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 282/1000)
    (quad : ∀ x y, ‖B x y‖ ≤ K 3*‖x‖*‖y‖)
    (mix : ∀ x y, ‖C x y‖ ≤ K 3*‖x‖*‖y‖)
    (hz : z 0 = 0) (ho : ‖z 1‖ ≤ 9*b) (ht : ‖z 2‖ ≤ seed*b^2)
    (hstep : ∀ n : ℕ, 3 ≤ n → n ≤ 10 →
       ‖z n‖ ≤ rate n * conv (fun i => ‖z i‖) n)
    (he : residual B v (partialSum z) =
       ∑ i ∈ range 11, ∑ j ∈ range 11, if 10 < i+j then B (z i) (z j) else 0) :
    ∃ u, v+B u u = u ∧ ‖u-partialSum z‖ ≤ 768/1000 ∧
      ∀ (lam G : ℝ) (f y : Y), 0 ≤ lam → 0 < G → y ≠ 0 →
      G*‖f‖ ≤ ‖y‖ → drift C u y = lam • f → G*(947/100000) ≤ lam := by
  have hw := compare (fun i => ‖z i‖) (fun i => norm_nonneg _) hb hu (by simp [hz]) ho ht hstep
  have hm := cost z hw
  have hr := unpaid B z v quad hw he
  have hk := (Colors.scale (N:=3) (by norm_num)).1
  have hM := (norm_nonneg _).trans hm
  have ht' (x : X) : ‖x - (LinearMap.id : X →ₗ[ℝ] X) (linear B (partialSum z) x)‖ ≤
      2*K 3*M*‖x‖ := by
    simp only [LinearMap.id_apply,linear,sub_sub_cancel]
    refine (norm_add_le _ _).trans ?_
    linarith only [quad (partialSum z) x,quad x (partialSum z),mul_le_mul_of_nonneg_right hm
      (show 0 ≤ K 3*‖x‖ by positivity)]
  obtain ⟨u,hn,hf⟩ := solve B LinearMap.id v (partialSum z) hk.le (by positivity)
    (show 0 ≤ h by norm_num [h]) (fun _ _ h => h) hr ht' quad fits.1 fits.2.1
  refine ⟨u,hf,hn,?_⟩
  intro lam G f y hlam hG hy hg heig
  have hx : ‖u‖ ≤ M+h := by linarith only [hn,hm,norm_sub_norm_le u (partialSum z)]
  have hs := direct C u hk.le hlam hG mix hx hy hg heig
  linarith only [hs,mul_le_mul_of_nonneg_left fits.2.2.1 hG.le]

end YM.Orders3

#print axioms YM.Orders3.sign
#print axioms YM.Orders3.tag
#print axioms YM.Orders3.initial
#print axioms YM.Orders3.weights
#print axioms YM.Orders3.tail
#print axioms YM.Orders3.fits
#print axioms YM.Orders3.compare
#print axioms YM.Orders3.cost
#print axioms YM.Orders3.unpaid
#print axioms YM.Orders3.sectors
