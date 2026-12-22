module

public import Gromov.Quantum.Translate
public import Mathlib.Data.Nat.Choose.Central

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Finset

namespace Gromov.Quantum.Green

abbrev Point := ℤ × ℤ
def east : Point := (1,0)
def north : Point := (0,1)

def laplacian (f : Point → ℝ) (x : Point) : ℝ :=
  4 * f x - (f (x + east) + f (x + -east) + f (x + north) + f (x + -north))

def coin : ℕ → ℤ → ℝ
  | 0, x => if x = 0 then 1 else 0
  | n+1, x => (coin n (x-1) + coin n (x+1))/2

theorem coin_nonneg (n : ℕ) (x : ℤ) : 0 ≤ coin n x := by
  induction n generalizing x with
  | zero => rw [coin]; split <;> norm_num
  | succ n ih => rw [coin]; exact div_nonneg (add_nonneg (ih _) (ih _)) (by norm_num)

theorem coin_support (n : ℕ) (x : ℤ) (h : x < -(n:ℤ) ∨ (n:ℤ) < x) :
    coin n x = 0 := by
  induction n generalizing x with
  | zero => rw [coin, ite_eq_right (by omega)]
  | succ n ih => rw [coin, ih _ (by omega), ih _ (by omega), zero_add, zero_div]

theorem coin_choose (n k : ℕ) :
    coin n (2*(k:ℤ)-n) = (n.choose k:ℝ) / 2^n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp [coin]
    | succ k => simp [coin, Nat.choose_eq_zero_of_lt]; omega
  | succ n ih =>
    rw [coin, pow_succ]
    cases k with
    | zero =>
      rw [coin_support n _ (by omega),
        show 2*((0:ℕ):ℤ)-(↑(n+1:ℕ):ℤ)+1 = 2*((0:ℕ):ℤ)-n by omega, ih]
      simp
      ring
    | succ k =>
      rw [show 2*(↑(k+1:ℕ):ℤ)-(↑(n+1:ℕ):ℤ)-1 = 2*(k:ℤ)-n by omega,
        show 2*(↑(k+1:ℕ):ℤ)-(↑(n+1:ℕ):ℤ)+1 = 2*(↑(k+1:ℕ):ℤ)-n by omega,
        ih, ih, Nat.choose_succ_succ, Nat.cast_add, ← add_div, div_div]

def walk (n : ℕ) (x : Point) : ℝ :=
  coin n (x.1+x.2) * coin n (x.1-x.2)

theorem walk_nonneg (n : ℕ) (x : Point) : 0 ≤ walk n x :=
  mul_nonneg (coin_nonneg _ _) (coin_nonneg _ _)

theorem walk_zero (x : Point) : walk 0 x = if x = 0 then 1 else 0 := by
  rcases x with ⟨i,j⟩
  simp only [walk, coin, Prod.mk_eq_zero]
  split_ifs <;> norm_num <;> omega

theorem walk_succ (n : ℕ) (x : Point) :
    walk (n+1) x = (walk n (x+east) + walk n (x+ -east) +
      walk n (x+north) + walk n (x+ -north))/4 := by
  rcases x with ⟨i,j⟩
  simp only [walk, coin, east, north, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
    Prod.snd_neg, neg_zero, add_zero]
  rw [show i+1+j = i+j+1 by omega, show i+1-j = i-j+1 by omega,
      show i+ -1+j = i+j-1 by omega, show i+ -1-j = i-j-1 by omega,
      show i+(j+1) = i+j+1 by omega, show i-(j+1) = i-j-1 by omega,
      show i+(j+ -1) = i+j-1 by omega, show i-(j+ -1) = i-j+1 by omega]
  ring

theorem walk_return (n : ℕ) :
    walk (2*n) 0 = ((n.centralBinom:ℝ) / 4^n)^2 := by
  have hh := coin_choose (2*n) n
  rw [show 2*(n:ℤ)- ↑(2*n:ℕ) = 0 by omega, pow_mul,
    show (2:ℝ)^2 = 4 by norm_num] at hh
  simp [walk, hh, Nat.centralBinom_eq_two_mul_choose, sq]

theorem return_lower (n : ℕ) : 1 ≤ (4*(n:ℝ)+1) * walk (2*n) 0 := by
  induction n with
  | zero => simp [walk_zero]
  | succ n ih =>
    rw [walk_return] at ih ⊢
    have hc : ((n:ℝ)+1) * ((n+1).centralBinom:ℝ) =
        2*(2*(n:ℝ)+1) * (n.centralBinom:ℝ) := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ n
    rw [Nat.cast_succ, pow_succ, (eq_div_iff_mul_eq (by positivity : (n:ℝ)+1 ≠ 0)).2
      ((mul_comm _ _).trans hc)]
    refine ih.trans ?_
    field_simp
    rw [pow_succ (4:ℝ) n]
    linarith only [sq_nonneg ((n.centralBinom:ℝ)*(4^n))]

theorem walk_mass (n : ℕ) (s : Finset Point) : ∑ x ∈ s, walk n x ≤ 1 := by
  induction n generalizing s with
  | zero =>
    simp_rw [walk_zero]
    rw [sum_ite_eq']
    split <;> norm_num
  | succ n ih =>
    have hh (e : Point) : ∑ x ∈ s, walk n (x+e) ≤ 1 := by
      have h := ih (s.image fun x => x+e)
      rwa [sum_image (add_left_injective e).injOn] at h
    simp_rw [walk_succ, ← sum_div, sum_add_distrib]
    linarith only [hh east, hh (-east), hh north, hh (-north)]

def visits (N : ℕ) (x : Point) : ℝ := ∑ t ∈ range (N+1), walk t x

theorem visits_zero (x : Point) : visits 0 x = if x = 0 then 1 else 0 := by
  simp [visits, walk_zero]

theorem visits_nonneg (N : ℕ) (x : Point) : 0 ≤ visits N x :=
  sum_nonneg fun _ _ => walk_nonneg _ _

theorem visits_succ (N : ℕ) (x : Point) : visits (N+1) x = visits N x + walk (N+1) x :=
  sum_range_succ _ _

theorem visits_mono (x : Point) : Monotone (fun N => visits N x) :=
  monotone_nat_of_le_succ fun N => by
    rw [visits_succ]
    exact le_add_of_nonneg_right (walk_nonneg _ _)

theorem visits_pos (N : ℕ) : 0 < visits N 0 :=
  lt_of_lt_of_le (by simp [visits_zero] : 0 < visits 0 0) (visits_mono 0 (Nat.zero_le _))

theorem visits_lower (n : ℕ) : Translate.radialSum n ≤ 5 * visits (2*n) 0 := by
  induction n with
  | zero => simp [Translate.radialSum, visits_zero]
  | succ n ih =>
    have h : 1 / ((n:ℝ)+1) ≤ 5 * walk (2*(n+1)) 0 := by
      rw [div_le_iff₀ (by positivity)]
      have hr := return_lower (n+1)
      rw [Nat.cast_succ] at hr
      linarith only [hr, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (walk_nonneg (2*(n+1)) 0)]
    rw [show Translate.radialSum (n+1) = Translate.radialSum n + 1/((n:ℝ)+1)
      from sum_range_succ _ _]
    rw [show 2*(n+1) = 2*n+1+1 by omega, visits_succ, visits_succ]
    rw [show 2*(n+1) = 2*n+1+1 by omega] at h
    linarith only [h,ih,walk_nonneg (2*n+1) 0]

theorem visits_atTop : Tendsto (fun n => visits n 0) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨m,hm⟩ := (Translate.radialSum_atTop.eventually (eventually_ge_atTop (5*b))).exists
  filter_upwards [eventually_ge_atTop (2*m)] with n hn
  exact le_trans (by linarith only [hm,visits_lower m] : b ≤ visits (2*m) 0)
    (visits_mono 0 hn)

theorem visits_rec (N : ℕ) (x : Point) :
    visits (N+1) x = (visits N (x+east) + visits N (x+ -east) +
      visits N (x+north) + visits N (x+ -north))/4 + walk 0 x := by
  unfold visits
  rw [sum_range_succ']
  simp_rw [walk_succ, ← sum_div, sum_add_distrib]

theorem visits_max (N : ℕ) (x : Point) : visits N x ≤ visits N 0 := by
  induction N generalizing x with
  | zero =>
    rw [visits_zero, visits_zero]
    split_ifs <;> norm_num
    contradiction
  | succ N ih =>
    by_cases h : x = 0
    · exact le_of_eq (congrArg _ h)
    refine le_trans ?_ (visits_mono 0 (Nat.le_succ N))
    rw [visits_rec, walk_zero, ite_eq_right h]
    linarith only [ih (x+east), ih (x+ -east), ih (x+north), ih (x+ -north)]

def cutoff (N : ℕ) (x : Point) : ℝ := visits N x / visits N 0

theorem cutoff_zero (N : ℕ) : cutoff N 0 = 1 := div_self (visits_pos N).ne'

theorem cutoff_nonneg (N : ℕ) (x : Point) : 0 ≤ cutoff N x :=
  div_nonneg (visits_nonneg N x) (visits_pos N).le

theorem cutoff_le (N : ℕ) (x : Point) : cutoff N x ≤ 1 :=
  (div_le_one (visits_pos N)).2 (visits_max N x)

theorem cutoff_support (N : ℕ) (x : Point)
    (hx : x.1 < -(N:ℤ) ∨ (N:ℤ) < x.1 ∨ x.2 < -(N:ℤ) ∨ (N:ℤ) < x.2) :
    cutoff N x = 0 := by
  unfold cutoff visits
  rw [sum_eq_zero, zero_div]
  intro t ht
  have h := mem_range.mp ht
  unfold walk
  by_cases hh : x.1+x.2 < -(t:ℤ) ∨ (t:ℤ) < x.1+x.2
  · rw [coin_support _ _ hh, zero_mul]
  · rw [coin_support t (x.1-x.2) (by omega), mul_zero]

theorem laplacian_eq (N : ℕ) (x : Point) :
    laplacian (cutoff N) x = 4*(walk 0 x - walk (N+1) x) / visits N 0 := by
  have hr := visits_rec N x
  rw [visits_succ] at hr
  unfold laplacian cutoff
  rw [← add_div, ← add_div, ← add_div, ← mul_div_assoc, ← sub_div]
  congr 1
  linarith only [hr]

theorem laplacian_l1 (N : ℕ) (s : Finset Point) :
    ∑ x ∈ s, |laplacian (cutoff N) x| ≤ 8 / visits N 0 := by
  have hh (x : Point) : |laplacian (cutoff N) x| ≤
      4*(walk 0 x + walk (N+1) x) / visits N 0 := by
    rw [laplacian_eq, abs_div, abs_of_pos (visits_pos _), abs_mul,
      abs_of_pos (show (0:ℝ) < 4 by norm_num)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (abs_sub_le_iff.2 ⟨by linarith only [walk_nonneg (N+1) x],
        by linarith only [walk_nonneg 0 x]⟩) (by norm_num)) (visits_pos _).le
  refine le_trans (sum_le_sum (fun x _ => hh x)) ?_
  rw [← sum_div, ← mul_sum, sum_add_distrib]
  exact div_le_div_of_nonneg_right (by linarith only [walk_mass 0 s, walk_mass (N+1) s])
    (visits_pos _).le

theorem laplacian_limit (s : ℕ → Finset Point) :
    Tendsto (fun N => ∑ x ∈ s N, |laplacian (cutoff N) x|) atTop (𝓝 0) := by
  have hh : Tendsto (fun N => 8 / visits N 0) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp visits_atTop).const_mul 8
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) (fun N => laplacian_l1 N (s N))

theorem cutoff_neighbor {x y : Point}
    (h : y = x+east ∨ y = x+ -east ∨ y = x+north ∨ y = x+ -north)
    (hx : Tendsto (fun N => cutoff N x) atTop (𝓝 1)) :
    Tendsto (fun N => cutoff N y) atTop (𝓝 1) := by
  have hl : Tendsto (fun N => |laplacian (cutoff N) x|) atTop (𝓝 0) := by
    simpa using laplacian_limit (fun _ => {x})
  have hb : Tendsto (fun N => 4 * cutoff N x - 3 - |laplacian (cutoff N) x|) atTop (𝓝 1) := by
    convert (((hx.const_mul 4).sub_const 3).sub hl) using 1
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds ?_
    (fun N => cutoff_le N y)
  intro N
  have hh := le_abs_self (laplacian (cutoff N) x)
  unfold laplacian at *
  rcases h with rfl|rfl|rfl|rfl <;>
    linarith only [hh, cutoff_le N (x+east), cutoff_le N (x+ -east),
      cutoff_le N (x+north), cutoff_le N (x+ -north)]

theorem cutoff_limit (x : Point) :
    Tendsto (fun N => cutoff N x) atTop (𝓝 1) := by
  rcases x with ⟨i,j⟩
  have hi : Tendsto (fun N => cutoff N (i,0)) atTop (𝓝 1) := by
    induction i using Int.induction_on with
    | zero =>
      change Tendsto (fun N => cutoff N 0) atTop (𝓝 1)
      simp [cutoff_zero]
    | succ i ih => exact cutoff_neighbor (.inl (by simp [east])) ih
    | pred i ih => exact cutoff_neighbor (.inr (.inl (by simp [east,sub_eq_add_neg]))) ih
  induction j using Int.induction_on with
  | zero => exact hi
  | succ j ih => exact cutoff_neighbor (.inr (.inr (.inl (by simp [north])))) ih
  | pred j ih => exact cutoff_neighbor (.inr (.inr (.inr (by simp [north,sub_eq_add_neg])))) ih

def box (N : ℕ) : Finset Point := Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ)

theorem laplacian_support (N : ℕ) (x : Point) (h : x ∉ box (N+1)) :
    laplacian (cutoff N) x = 0 := by
  simp only [box, mem_product, mem_Icc] at h
  unfold laplacian
  have he : cutoff N (x+east) = 0 := cutoff_support N _ (by simp [east]; omega)
  have hw : cutoff N (x+ -east) = 0 := cutoff_support N _ (by simp [east]; omega)
  have hn : cutoff N (x+north) = 0 := cutoff_support N _ (by simp [north]; omega)
  have hs : cutoff N (x+ -north) = 0 := cutoff_support N _ (by simp [north]; omega)
  rw [cutoff_support N x (by omega), he, hw, hn, hs]
  norm_num

theorem laplacian_tsum :
    Tendsto (fun N => ∑' x, |laplacian (cutoff N) x|) atTop (𝓝 0) := by
  apply (laplacian_limit fun N => box (N+1)).congr
  exact fun N => (tsum_eq_sum fun x hx => by rw [laplacian_support N x hx, abs_zero]).symm

def variation (N : ℕ) (s : Finset Point) (a : Point → ℝ) (d : Point) : ℝ :=
  ∑ x ∈ s, a x * (cutoff N (x+d) - cutoff N x)

theorem variation_bound (N : ℕ) (s : Finset Point) {a : Point → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (ha : ∀ x ∈ s, |a x| ≤ C) :
    |variation N s a east + variation N s a (-east) +
      variation N s a north + variation N s a (-north)| ≤ C * (8 / visits N 0) := by
  unfold variation
  rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (laplacian_l1 N s) hc)
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hh := mul_le_mul_of_nonneg_right (ha x hx) (abs_nonneg (laplacian (cutoff N) x))
  rw [← abs_mul, ← abs_neg (a x * _)] at hh
  convert hh using 2
  unfold laplacian
  ring

def directions : Fin 4 → Point := ![east, -east, north, -north]

theorem budget_limit (C : ℝ) :
    Tendsto (fun N => C * (8 / visits N 0)) atTop (𝓝 0) := by
  simpa [div_eq_mul_inv] using
    ((tendsto_inv_atTop_zero.comp visits_atTop).const_mul 8).const_mul C

theorem hellinger_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v : H} {w : Fin 4 → H} {m : Fin 4 → ℝ} {p C : ℝ} {a : Point → ℝ}
    (N : ℕ) (s : Finset Point) (hc : 0 ≤ C) (ha : ∀ x ∈ s, |a x| ≤ C)
    (hv : ‖v‖ = 1) (hw : ∀ d, ‖w d‖ = 1)
    (hm : ∀ d, inner ℝ v (w d) = Real.exp (m d-p))
    (hg : ∀ d, p + variation N s a (directions d) / 2 ≤ m d) :
    ∑ d, ‖v-w d‖^2 ≤ C * (8 / visits N 0) := by
  apply Translate.sum_le hv hw hm (g := fun d => variation N s a (directions d)) hg
  rw [Fin.sum_univ_four]
  exact (neg_le_abs _).trans (variation_bound N s hc ha)

end Gromov.Quantum.Green
