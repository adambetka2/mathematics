module

public import MassGap.Response.Moments

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Response

theorem derivative_limit {F G : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {c t d : ℝ}
    (ht : c < t) (hd : HasDerivAt f (-d) t)
    (hc : ∀ s, c < s → Tendsto (fun n => F n s) atTop (𝓝 (f s)))
    (hf : ∀ n s, c < s → HasDerivAt (F n) (-G n s) s)
    (hm : ∀ n x y, c < x → x ≤ y → G n y ≤ G n x) :
    Tendsto (fun n => G n t) atTop (𝓝 d) := by
  have sec (n : ℕ) {x y : ℝ} (hx : c < x) (hxy : x < y) :
      G n y ≤ (F n x-F n y)/(y-x) ∧ (F n x-F n y)/(y-x) ≤ G n x := by
    obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (F n) (fun u => -G n u) hxy
      (fun a ha => (hf n _ (hx.trans_le ha.1)).continuousAt.continuousWithinAt)
      (fun a ha => hf n _ (hx.trans ha.1))
    have hr : (F n x-F n y)/(y-x) = G n z := by
      rw [← neg_sub (F n y),neg_div,← he,neg_neg]
    rw [hr]
    exact ⟨hm n _ _ (hx.trans hz.1) hz.2.le,hm n _ _ hx hz.1.le⟩
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hl := hd.tendsto_slope_zero_right.neg
    rw [neg_neg] at hl
    have hp : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin
    obtain ⟨h,hh,he⟩ := (hp.and (hl.eventually_const_lt ha)).exists
    have hg : a < (f t-f (t+h))/h := by
      simpa only [smul_eq_mul,← neg_sub (f (t+h)),neg_div,div_eq_inv_mul,mul_neg] using he
    have hu := ((hc t ht).sub (hc (t+h) (by linarith))).div_const h
    filter_upwards [hu.eventually_const_lt hg] with n hn
    have hs := (sec n ht (show t < t+h by linarith)).2
    rw [add_sub_cancel_left] at hs
    exact hn.trans_le hs
  · intro a ha
    have hl := hd.tendsto_slope_zero_left.neg
    rw [neg_neg] at hl
    have hp : ∀ᶠ h in 𝓝[<] (0:ℝ), h < 0 := self_mem_nhdsWithin
    have hx : ∀ᶠ h in 𝓝[<] (0:ℝ), c-t < h := by
      exact mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by linarith : c-t < 0))
    obtain ⟨h,hh,hh',he⟩ := (hp.and (hx.and (hl.eventually_lt_const ha))).exists
    have hg : (f (t+h)-f t)/(-h) < a := by
      simpa only [smul_eq_mul,div_neg,div_eq_inv_mul,inv_neg,neg_mul] using he
    have ht' : c < t+h := by linarith
    have hu := ((hc (t+h) ht').sub (hc t ht)).div_const (-h)
    filter_upwards [hu.eventually_lt_const hg] with n hn
    have hs := (sec n ht' (show t+h < t by linarith)).1
    rw [show t-(t+h) = -h by ring] at hs
    exact hs.trans_lt hn

structure Refinement (A : ℕ → Spectrum) (S : Spectrum) : Prop where
  cut : ∀ n, (A n).cut ≤ S.cut
  corr : ∀ t, S.cut < t → Tendsto (fun n => (A n).D t) atTop (𝓝 (S.D t))

variable {A : ℕ → Spectrum} {S : Spectrum} {t : ℝ} (R : Refinement A S)
include R

theorem first_convergence (ht : S.cut < t) :
    Tendsto (fun n => (A n).N t) atTop (𝓝 (S.N t)) :=
  derivative_limit (F:=fun n => (A n).D) (G:=fun n => (A n).N) ht (S.deriv ht) R.corr
    (fun n _ hs => (A n).deriv ((R.cut n).trans_lt hs))
    (fun n _ _ hx hxy => (A n).moment_anti ((R.cut n).trans_lt hx) hxy)

theorem second_convergence (ht : S.cut < t) :
    Tendsto (fun n => second (A n) t) atTop (𝓝 (second S t)) :=
  derivative_limit (F:=fun n => (A n).N) (G:=fun n => second (A n)) ht
    (second_deriv S ht).2 (fun _ hs => first_convergence R hs)
    (fun n _ hs => (second_deriv _ ((R.cut n).trans_lt hs)).2)
    (fun n _ _ hx hxy => second_anti _ ((R.cut n).trans_lt hx) hxy)

theorem mean_convergence (ht : S.cut < t) :
    Tendsto (fun n => (A n).M t) atTop (𝓝 (S.M t)) :=
  (first_convergence R ht).div (R.corr t ht) (S.pos ht).ne'

theorem square_convergence (ht : S.cut < t) :
    Tendsto (fun n => second (A n) t / (A n).D t) atTop (𝓝 (second S t / S.D t)) :=
  (second_convergence R ht).div (R.corr t ht) (S.pos ht).ne'

end YMMassGap.Response
