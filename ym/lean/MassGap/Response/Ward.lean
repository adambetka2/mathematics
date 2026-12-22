module

public import MassGap.Bending.Square
public import MassGap.Response.Limit

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Response

structure Stress (S : Spectrum) (X : ℝ → ℝ) where
  radial : ℝ → ℝ
  shear : ℝ → ℝ
  spin : ∀ t, S.cut < t → 0 ≤ shear t
  pos : ∀ t, S.cut < t → 0 ≤ X t
  anti : ∀ t u, S.cut < t → t ≤ u → X u ≤ X t
  first : ∀ t, S.cut < t → -t*S.N t+6*S.D t = radial t
  second : ∀ t, S.cut < t →
    HasDerivAt radial ((5/3*X t + shear t - 4*radial t)/t) t

variable {S : Spectrum} {X : ℝ → ℝ} (W : Stress S X) {t u : ℝ}

def weighted (S : Spectrum) (t u : ℝ) := (Square.r t u)^6*S.D (Square.r t u)
def Stress.firstRadial (t u : ℝ) := (Square.r t u)^4*W.radial (Square.r t u)/2
def Stress.curvature (t u : ℝ) :=
  (Square.r t u)^2 * (5/3*X (Square.r t u)+W.shear (Square.r t u))/4

theorem weighted_deriv (ht : S.cut < t) (hu : 0 ≤ u) :
    HasDerivAt (weighted S t) (W.firstRadial t u) u := by
  have hp := S.cut_nonneg.trans_lt ht
  have hr := hp.trans_le (Square.near (t:=t) hu)
  have he := W.first _ (ht.trans_le (Square.near hu))
  have hd := ((Square.dr hp hu).pow 6).mul (Square.radial_deriv S ht hu)
  have hx : W.firstRadial t u =
      ((6:ℕ):ℝ)*Square.r t u^(6-1)*(1/(2*Square.r t u))*S.D (Square.r t u)+
      Square.r t u^6*(-S.N (Square.r t u)*(1/(2*Square.r t u))) := by
    rw [Stress.firstRadial,← he]
    norm_num
    field_simp
    ring
  rw [hx]
  exact hd

theorem weighted_second (ht : S.cut < t) (hu : 0 ≤ u) :
    HasDerivAt (W.firstRadial t) (W.curvature t u) u := by
  have hp := S.cut_nonneg.trans_lt ht
  have hr := hp.trans_le (Square.near (t:=t) hu)
  have hd := (((Square.dr hp hu).pow 4).mul
    ((W.second _ (ht.trans_le (Square.near hu))).comp u (Square.dr hp hu))).div_const 2
  have hx : W.curvature t u =
      (((4:ℕ):ℝ)*Square.r t u^(4-1)*(1/(2*Square.r t u))*W.radial (Square.r t u)+
        Square.r t u^4*(((5/3*X (Square.r t u)+W.shear (Square.r t u)
        -4*W.radial (Square.r t u))/Square.r t u)*(1/(2*Square.r t u))))/2 := by
    unfold Stress.curvature
    norm_num
    field_simp
    ring
  rw [hx]
  exact hd

theorem square_mean {f g k : ℝ → ℝ}
    (h₁ : ∀ x ≥ 0, HasDerivAt f (g x) x)
    (h₂ : ∀ x ≥ 0, HasDerivAt g (k x) x) (hu : 0 < u) :
    ∃ z ∈ Ioo 0 (2*u), f 0 - 2*f u + f (2*u) = u^2*k z := by
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (fun v => f (v+u)-f v) (g (x+u)-g x) x := by
    have hh := ((h₁ (x+u) (by linarith)).comp x ((hasDerivAt_id' x).add_const u)).sub (h₁ x hx)
    simpa only [mul_one,Function.comp_def,Pi.sub_apply] using! hh
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope (fun v => f (v+u)-f v)
    (fun v => g (v+u)-g v) hu (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx => hd x hx.1.le)
  obtain ⟨z,hz,hf⟩ := exists_hasDerivAt_eq_slope g k (show x < x+u by linarith)
    (fun y hy => (h₂ y (hx.1.le.trans hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => h₂ y (hx.1.le.trans hy.1.le))
  rw [sub_zero,zero_add,← two_mul,eq_div_iff hu.ne'] at he
  rw [add_sub_cancel_left,eq_div_iff hu.ne'] at hf
  exact ⟨z,⟨hx.1.trans hz.1,by linarith only [hx.2,hz.2]⟩,by
    linarith only [he,congrArg (fun a => a*u) hf]⟩

def difference (S : Spectrum) (t u : ℝ) :=
  weighted S t 0 - 2*weighted S t u + weighted S t (2*u)

include W

theorem separated (ht : S.cut < t) (hu : 0 < u) :
    ∃ z ∈ Ioo 0 (2*u), difference S t u = u^2 * W.curvature t z :=
  square_mean (fun _ hx => weighted_deriv W ht hx) (fun _ hx => weighted_second W ht hx) hu

theorem trace_bound (ht : S.cut < t) (hu : 0 < u) :
    5/12*u^2*t^2*X (Square.r t (2*u)) ≤ difference S t u := by
  obtain ⟨z,hz,he⟩ := separated W ht hu
  have hp := S.cut_nonneg.trans_lt ht
  have hr : t ≤ Square.r t z := Square.near hz.1.le
  have h₁ : Square.r t z ≤ Square.r t (2*u) :=
    Real.sqrt_le_sqrt (by linarith only [hz.2])
  have ha := W.anti _ _ (ht.trans_le hr) h₁
  have hb := W.pos _ (ht.trans_le (hr.trans h₁))
  have hc := W.spin _ (ht.trans_le hr)
  have hd := mul_le_mul (pow_le_pow_left₀ hp.le hr 2)
    (show 5/3*X (Square.r t (2*u)) ≤ 5/3*X (Square.r t z)+W.shear (Square.r t z)
      by linarith only [ha,hc]) (by positivity) (sq_nonneg _)
  rw [he,Stress.curvature]
  linarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg u)]

end YMMassGap.Response
