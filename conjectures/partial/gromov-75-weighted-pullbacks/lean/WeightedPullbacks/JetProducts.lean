module

public import WeightedPullbacks.FormalMetrics

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

lemma delta_times (i : Fin n) (x y : Scalar n ℝ) :
    delta i (times x y) = times (delta i x) y + times x (delta i y) := by
  funext b
  exact times_next x y b i

lemma times_assoc (x y z : Scalar n ℝ) :
    times (times x y) z = times x (times y z) := by
  funext b
  induction b using mi_induction generalizing x y z with
  | base => simp only [times_zero,mul_assoc]
  | step b i ih =>
    rw [times_next, times_next x (times y z),delta_times,delta_times,times_add_left,times_add,
      ih, ih, ih,add_assoc]

lemma times_vanish (x y : Scalar n ℝ) (r s : ℕ)
    (hx : ∀ b, deg b < r → x b = 0) (hy : ∀ b, deg b < s → y b = 0)
    (b : MI n) (h : deg b < r+s) : times x y b = 0 := by
  induction b using mi_induction generalizing x y r s with
  | base =>
    have h0 : deg (0 : MI n) = 0 := by simp [deg]
    rw [times_zero]
    by_cases hr : 0 < r
    · rw [hx 0 (by omega),zero_mul]
    · rw [hy 0 (by omega),mul_zero]
  | step b i ih =>
    rw [deg_step] at h
    rw [times_next,ih _ _ (r-1) s _ hy (by omega), ih _ _ r (s-1) hx _ (by omega), zero_add]
    · intro e he
      exact hy (e+unitMI i) (by rw [deg_step]; omega)
    · intro e he
      exact hx (e+unitMI i) (by rw [deg_step]; omega)

lemma order_one (f g : Scalar n ℝ) (i : Fin n) :
    times f g (unitMI i) = f (unitMI i) * g 0 + f 0 * g (unitMI i) := by
  rw [← zero_add (unitMI i),times_next,times_zero,times_zero]
  simp [delta]

lemma change_unit (x u y : Scalar n ℝ) (m : ℕ) (hm : 0 < m)
    (hu : ∀ b, deg b < m → u b = 0) (b : MI n) (hb : deg b ≤ m) :
    times (times (x+u) (x+u)) y b =
      times (times x x) y b + 2 * x 0 * u b * y 0 := by
  have he (f : Scalar n ℝ) :
      times (times f u) y b = f 0 * u b * y 0 := by
    rw [times_assoc,show times u y = times y u from funext (times_symm _ _),times_principal _ (times y u) b,
      times_principal _ _ b (fun e he => hu e (he.trans_le hb))]
    · ring
    · intro e he
      exact times_local _ _ e (fun s hs => hu s ((deg_mono hs).trans_lt (he.trans_le hb)))
  have hz : u 0 = 0 := hu 0 (by simpa [deg] using hm)
  rw [show times (x+u) (x+u) = times x x + times u x + (times x u + times u u) by
        ext; simp only [times_add,times_add_left,Pi.add_apply],
      show times u x = times x u from funext (times_symm u x),
      times_add_left,times_add_left,times_add_left,he,he,hz]
  ring

lemma change_product (W f g u v : Scalar n ℝ) (m : ℕ) (hm : 3 ≤ m)
    (hu : ∀ e, deg e + 1 < m → u e = 0) (hv : ∀ e, deg e + 1 < m → v e = 0)
    (b : MI n) (hb : deg b ≤ m) :
    times W (times (f+u) (g+v)) b =
      times W (times f g) b + times (times W g) u b + times (times W f) v b := by
  have hz : times W (times u v) b = 0 := by
    apply times_local
    intro e he
    have := deg_mono he
    exact times_vanish u v (m-1) (m-1) (fun q hq => hu q (by omega))
      (fun q hq => hv q (by omega)) e (by omega)
  rw [show times (f+u) (g+v) = times f g + times u g + (times f v + times u v) by
        ext; simp only [times_add,times_add_left,Pi.add_apply],
    show times u g = times g u from funext (times_symm u g),
    times_add,times_add,times_add,hz,add_zero,times_assoc,times_assoc]

end Wave3.Pullbacks.Frame
end
