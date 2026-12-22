module

public import Gromov.Quantum.TraceBands

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Finset
namespace Gromov.Quantum.Softening

theorem crossing {N k : ℕ} {ι : Type*} [Fintype ι]
    (hits : Fin N → ι → ℕ)
    (visible : ∀ i, ∃ e f, e ≠ f ∧ 0 < hits i e ∧ 0 < hits i f)
    (parity : ∀ i e, Even (hits i e))
    (available : (∑ i, ∑ e, hits i e) ≤ 2*(k+2)) :
    2*N-2 ≤ k := by
  classical
  have two (i) (e) (h : 0 < hits i e) : 2 ≤ hits i e := by
    obtain ⟨a, ha⟩ := parity i e
    omega
  have each (i) : 4 ≤ ∑ e, hits i e := by
    obtain ⟨e, f, hef, he, hf⟩ := visible i
    have hh : ∑ l ∈ ({e,f} : Finset ι), hits i l ≤ ∑ l, hits i l :=
      sum_le_sum_of_subset (subset_univ _)
    rw [sum_pair hef] at hh
    exact le_trans (by have := two i e he; have := two i f hf; omega) hh
  have ht := (sum_le_sum (s := univ) (fun i _ => each i)).trans available
  simp at ht
  omega

theorem energy {ι : Type*} [Fintype ι] (Z : ι → ι → ℝ) (v : ι → ℝ)
    {j e : ℝ} (rows : ∀ i, ∑ l, Z i l = j) (cols : ∀ l, ∑ i, Z i l = j)
    (eigen : ∀ i, ∑ l, Z i l*v l = e*v i) :
    (∑ i, ∑ l, Z i l * (v i-v l)^2) = 2*(j-e)*(∑ i, v i^2) := by
  have h₁ : ∑ i, ∑ l, v i^2*Z i l = j * ∑ i, v i^2 := by
    simp_rw [← mul_sum, rows]
    rw [← sum_mul, mul_comm]
  have h₂ : ∑ i, ∑ l, v l^2*Z i l = j * ∑ i, v i^2 := by
    rw [sum_comm]
    simp_rw [← mul_sum, cols]
    rw [← sum_mul, mul_comm]
  have h₃ : ∑ i, ∑ l, (2*v i)*(Z i l*v l) = 2*e*(∑ i, v i^2) := by
    simp_rw [← mul_sum, eigen]
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring
  calc
    _ = ∑ i, ∑ l, (v i^2*Z i l + v l^2*Z i l - (2*v i)*(Z i l*v l)) :=
      sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
    _ = _ := by simp_rw [sum_sub_distrib, sum_add_distrib, h₁, h₂, h₃]; ring

theorem stiffness {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1/800) :
    (128/9+183808/81)*b^4 + 9/4*(16*b)^6 < b^2/252 := by
  have h2 : b^2 ≤ (1/800:ℝ)^2 := by nlinarith
  have h4 := mul_le_mul_of_nonneg_right h2 (sq_nonneg b)
  have h6 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ b^4 by positivity)
  linarith only [h4, h6, pow_pos hb 2]

theorem select {j e normSq cost main err : ℝ}
    (hn : 0 < normSq) (hc : 0 ≤ cost) (hm : err < main)
    (bound : (main-err)*cost ≤ (j-e)*normSq)
    (first : j ≤ e) : j = e ∧ cost = 0 := by
  have hnn := mul_nonneg (sub_nonneg.mpr hm.le) hc
  have hj : e ≤ j := sub_nonneg.mp
    (nonneg_of_mul_nonneg_left (hnn.trans bound) hn)
  have he := le_antisymm first hj
  rw [he, sub_self, zero_mul] at bound
  exact ⟨he, le_antisymm (nonpos_of_mul_nonpos_right bound (sub_pos.mpr hm)) hc⟩

theorem tail {r : ℕ} {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (A B C : ℕ → ℝ) (agree : ∀ k < r, A k = B k)
    (hC : ∀ k, 0 ≤ C k)
    (ha : ∀ k, |A k| ≤ C k * q^k) (hb : ∀ k, |B k| ≤ C k * q^k)
    (s : Finset ℕ) (hs : ∑ k ∈ s, C k ≤ 1/4) :
    |(∑ k ∈ s, A k) - ∑ k ∈ s, B k| ≤ q^r/2 := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ k ∈ s, |A k - B k| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ s, C k*(2*q^r) := by
      apply sum_le_sum
      intro k _
      by_cases hk : k < r
      · rw [agree k hk, sub_self, abs_zero]
        exact mul_nonneg (hC k) (by positivity)
      · have hk' := pow_le_pow_of_le_one hq hq' (le_of_not_gt hk)
        have hu := mul_le_mul_of_nonneg_left hk' (hC k)
        have htr := abs_sub_le (A k) 0 (B k)
        simp only [sub_zero, zero_sub, abs_neg] at htr
        linarith only [ha k, hb k, hu, htr]
    _ ≤ _ := by
      rw [← sum_mul]
      linarith only [mul_le_mul_of_nonneg_right hs (show 0 ≤ 2*q^r by positivity)]

theorem root_shift (F : ℝ → ℝ) {x y d : ℝ} (root : F y = 0)
    (slope : |x-y|/4 ≤ |F x-F y|) (h : |F x| ≤ d/2) :
    |x-y| ≤ 2*d := by
  rw [root, sub_zero] at slope
  linarith

def loss (x y : ℝ) := max (Real.log x - Real.log y) 0

theorem log_cost {x y d : ℝ} (hx : 2 ≤ x) (hy : 2 ≤ y)
    (hd : |x-y| ≤ 2*d) : loss x y ≤ d := by
  have h0 : 0 ≤ d := by linarith [abs_nonneg (x-y)]
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  apply max_le _ h0
  rw [← Real.log_div hp.ne' hq.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hq]
  nlinarith [(abs_le.mp hd).2]

theorem total {q : ℝ} {D : ℕ} (hq : 0 ≤ q) (hq' : q < 1)
    (m : ℕ → ℝ) (h : ∀ i, 2 ≤ m i)
    (steps : ∀ i, |m i - m (i+1)| ≤ 2*q^(D+4*i)) (n : ℕ) :
    ∑ i ∈ range n, loss (m i) (m (i+1)) ≤ q^D/(1-q^4) := by
  have hq4 : 0 < 1-q^4 := sub_pos.mpr (pow_lt_one₀ hq hq' (by decide))
  have sharper (k : ℕ) :
      ∑ i ∈ range k, loss (m i) (m (i+1)) ≤ (q^D-q^(D+4*k))/(1-q^4) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, show D+4*(k+1) = D+4*k+4 by omega, pow_add _ (D+4*k) 4]
      refine (add_le_add ih (log_cost (h k) (h (k+1)) (steps k))).trans ?_
      apply le_of_eq
      field_simp
      ring
  exact (sharper n).trans
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hq4.le)

theorem series {r : ℕ} {q a b : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1)
    (A B C : ℕ → ℝ) (agree : ∀ k < r, A k = B k)
    (hC : ∀ k, 0 ≤ C k)
    (ha : ∀ k, |A k| ≤ C k * q^k) (hb : ∀ k, |B k| ≤ C k * q^k)
    (hs : ∀ s : Finset ℕ, ∑ k ∈ s, C k ≤ 1/4) (hA : HasSum A a) (hB : HasSum B b) :
    |a-b| ≤ q^r/2 :=
  le_of_tendsto ((hA.tendsto_sum_nat.sub hB.tendsto_sum_nat).abs)
    (Filter.Eventually.of_forall fun n => tail hq hq' A B C agree hC ha hb (range n) (hs _))

theorem from_coefficients {q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (N : ℕ) (hN : 6 ≤ N) (m : ℕ → ℝ) (F : ℕ → ℝ → ℝ)
    (h : ∀ i, 2 ≤ m i) (root : ∀ i, F i (m i) = 0)
    (slope : ∀ i, |m i - m (i+1)|/4 ≤ |F (i+1) (m i) - F (i+1) (m (i+1))|)
    (A B : ℕ → ℕ → ℝ) (C : ℕ → ℝ)
    (same : ∀ i k, k < 2*(N+2*i)-2 → A i k = B i k)
    (hC : ∀ k, 0 ≤ C k) (hs : ∀ s : Finset ℕ, ∑ k ∈ s, C k ≤ 1/4)
    (ha : ∀ i k, |A i k| ≤ C k * q^k) (hb : ∀ i k, |B i k| ≤ C k * q^k)
    (hA : ∀ i, HasSum (A i) (1-m i/3-F i (m i)))
    (hB : ∀ i, HasSum (B i) (1-m i/3-F (i+1) (m i))) (n : ℕ) :
    ∑ i ∈ range n, loss (m i) (m (i+1)) ≤ q^(2*N-2)/(1-q^4) := by
  apply total hq hq' m h _ n
  intro i
  apply root_shift (F (i+1)) (root (i+1)) (slope i)
  have he : ∀ k < 2*N-2+4*i, A i k = B i k :=
    fun k hk => same i k (by omega)
  have he' := series hq hq'.le (A i) (B i) C he hC (ha i) (hb i) hs (hA i) (hB i)
  rw [root i, sub_zero, sub_sub_cancel] at he'
  exact he'

theorem reserve_step {x y s t : ℝ} (ht : 0 < t) (hst : t ≤ s)
    (hx : s ≤ x) (h : x-y ≤ s-t) :
    t ≤ y ∧ loss x y ≤ Real.log s - Real.log t := by
  have hy : t ≤ y := by linarith
  have hs := ht.trans_le hst
  refine ⟨hy, max_le ?_ (sub_nonneg.mpr (Real.log_le_log ht hst))⟩
  rw [← Real.log_div (hs.trans_le hx).ne' (ht.trans_le hy).ne', ← Real.log_div hs.ne' ht.ne']
  apply Real.log_le_log (div_pos (hs.trans_le hx) (ht.trans_le hy))
  rw [div_le_div_iff₀ (ht.trans_le hy) ht]
  nlinarith only [mul_le_mul_of_nonneg_right h ht.le,
    mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hst)]

theorem reserve (m r : ℕ → ℝ) (init : r 0 ≤ m 0)
    (pos : ∀ i, 0 < r i) (dec : ∀ i, r (i+1) ≤ r i)
    (steps : ∀ i, m i-m (i+1) ≤ r i-r (i+1)) (n : ℕ) :
    r n ≤ m n ∧ ∑ i ∈ range n, loss (m i) (m (i+1)) ≤ Real.log (r 0) - Real.log (r n) := by
  induction n with
  | zero => simp [init]
  | succ k ih =>
    obtain ⟨h₁,h₂⟩ := reserve_step (pos (k+1)) (dec k) ih.1 (steps k)
    refine ⟨h₁, ?_⟩
    rw [sum_range_succ]
    linarith only [ih.2, h₂]

theorem release (F G : ℝ → ℝ) {x y d : ℝ} (hd : 0 ≤ d)
    (hx : 0 ≤ F x) (hy : G y = 0) (h : F x - G x ≤ d)
    (hg : y ≤ x → G x ≤ G y - (x-y)) : x-y ≤ d := by
  rcases le_total y x with h' | h'
  · linarith only [hx, hy, h, hg h']
  · linarith

theorem errors {c : ℝ} (m u : ℕ → ℝ)
    (floorBound : ∀ i, 2 ≤ m i) (err : ∀ i, |m i - c| ≤ u i) (n : ℕ) :
    ∑ i ∈ range n, loss (m i) (m (i+1)) ≤ ∑ i ∈ range (n+1), u i := by
  have hn (i) := (abs_nonneg _).trans (err i)
  have fine (k : ℕ) : (∑ i ∈ range k, loss (m i) (m (i+1))) + u 0/2 ≤
      (∑ i ∈ range (k+1), u i) - u k/2 := by
    induction k with
    | zero => simp; linarith
    | succ k ih =>
      have hh := abs_sub_le (m k) c (m (k+1))
      rw [abs_sub_comm c] at hh
      have step := log_cost (d := (u k + u (k+1))/2) (floorBound k) (floorBound (k+1))
        (by linarith only [hh, err k, err (k+1)])
      rw [sum_range_succ _ k, sum_range_succ u (k+1)]
      linarith only [ih, step]
  linarith only [fine n, hn 0, hn n]

theorem grid_total {c C D r N : ℝ} (m : ℕ → ℝ)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hr : 0 ≤ r) (hr' : r < 1) (hN : 2 < N)
    (floorBound : ∀ i, 2 ≤ m i)
    (err : ∀ i : ℕ, |m i - c| ≤ C/(N+2*i)^2 + D*r^i) (n : ℕ) :
    ∑ i ∈ range n, loss (m i) (m (i+1)) ≤ C/(2*(N-2)) + D/(1-r) := by
  let f (i : ℕ) := C/(2*(N+2*i-2)) + D*r^i/(1-r)
  have hpos : 0 < 1-r := by linarith
  have ipos (i : ℕ) : 0 < N + 2*i - 2 := by
    have := Nat.cast_nonneg (α := ℝ) i
    linarith
  have hp (i : ℕ) : 0 ≤ f i := by
    have := ipos i
    unfold f
    positivity
  have hi (i : ℕ) : C/(N+2*i)^2 + D*r^i ≤ f i - f (i+1) := by
    have h₀ := ipos i
    have h₁ : 0 < N+2*i := by linarith
    have ha : C/(N+2*i)^2 ≤ C/((N+2*i)*(N+2*i-2)) :=
      div_le_div_of_nonneg_left hC (by positivity) (by nlinarith)
    refine (add_le_add_left ha _).trans (le_of_eq ?_)
    dsimp [f]
    rw [Nat.cast_add, Nat.cast_one, pow_succ, show N+2*((i:ℝ)+1)-2 = N+2*i by ring]
    field_simp
    ring
  refine (errors m _ floorBound err n).trans ((sum_le_sum (fun i _ => hi i)).trans ?_)
  rw [sum_range_sub' f (n+1)]
  have he : f 0 = C/(2*(N-2)) + D/(1-r) := by simp [f]
  rw [he]
  exact sub_le_self _ (hp _)

theorem momentum {h d K : ℝ} (hh : 0 < h)
    (plus : 0 ≤ h*d + K*h^2/2) (minus : 0 ≤ -h*d + K*h^2/2) :
    |d| ≤ K*h/2 := by
  apply (mul_le_mul_iff_right₀ hh).mp
  rw [show h * |d| = |h*d| by rw [abs_mul, abs_of_pos hh]]
  rw [abs_le]
  constructor <;> linarith

theorem scaled_rate_bound {L m A w C Z u v : ℝ} (hL : 0 < L) (hm : 0 < m)
    (hw : 0 ≤ w) (hc : 0 ≤ C) (hz : 1 ≤ Z)
    (hu : -w ≤ u) (hv : v ≤ C/L^2)
    (active : Z*((A-m)/L) = u-v) :
    max (1-A/m) 0 / L ≤ (w+C/L^2)/m := by
  have hr : 0 ≤ w+C/L^2 := by positivity
  have hd : (m-A)/L ≤ w+C/L^2 := by
    apply (mul_le_mul_iff_right₀ (show 0 < Z by linarith)).mp
    have hid : Z*((m-A)/L) = v-u := by
      rw [show m-A = -(A-m) by ring, neg_div, mul_neg, active]
      ring
    rw [hid]
    linarith only [hu, hv, mul_le_mul_of_nonneg_right hz hr]
  rw [div_le_iff₀ hL]
  apply max_le _ (by positivity)
  rw [div_le_iff₀ hL] at hd
  rw [div_mul_eq_mul_div, le_div_iff₀ hm, sub_mul, div_mul_cancel₀ _ hm.ne']
  linarith

end Gromov.Quantum.Softening
