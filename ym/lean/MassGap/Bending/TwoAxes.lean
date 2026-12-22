module

public import MassGap.Bending.Barrier

@[expose] public section
noncomputable section
set_option autoImplicit false
open Complex Set Metric Filter Topology

namespace YMMassGap.Bending.Ward

def majorant (q δ L : ℝ) (n : ℕ) (w : ℂ) : ℂ :=
  ((4*q:ℝ):ℂ)*w - ((2*q/L:ℝ):ℂ)*w^2 - (δ:ℂ)*tower (n+1) L w

variable {q δ L : ℝ} {w : ℂ} {n : ℕ}

theorem majorant_diff (hL : 0 < L) (hx : 0 ≤ w.re) :
    DifferentiableAt ℂ (majorant q δ L n) w := by
  unfold majorant
  exact DifferentiableAt.sub (by fun_prop)
    ((differentiableAt_const _).mul (tower_diff _ hL hx))

theorem majorant_re (q δ L : ℝ) (n : ℕ) (w : ℂ) :
    (majorant q δ L n w).re = 4*q*w.re + (2*q/L)*(‖w‖^2-2*w.re^2) -
      δ*(tower (n+1) L w).re := by
  simp only [majorant,sub_re,ofReal_re,ofReal_im,pow_two,mul_re,zero_mul,sub_zero]
  have hs := Complex.sq_norm_sub_sq_re w
  rw [pow_two,pow_two,pow_two] at hs
  rw [show ‖w‖*‖w‖ = w.re*w.re+w.im*w.im by linarith]
  ring

theorem rim (hq : 0 < q) (hδ : 0 < δ) (hd : 2*δ ≤ q) (hL : 0 < L)
    (hx : 0 ≤ w.re) (hr : ‖w‖ = L) :
    q*L ≤ (majorant q δ L n w).re := by
  rw [majorant_re,hr]
  have hx' := w.re_le_norm.trans_eq hr
  have he : 2*q/L * L^2 = 2*q*L := by field_simp
  have h₁ : 2*q/L * (2*w.re^2) ≤ 4*q*w.re := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hL]
    nlinarith only [mul_le_mul_of_nonneg_left hx' (show 0 ≤ q*w.re by positivity)]
  rw [mul_sub,he]
  linarith only [h₁, mul_le_mul_of_nonneg_left (tower_bound (n+1) hL hx) hδ.le,
    mul_le_mul_of_nonneg_right hd hL.le]

theorem axes (hq : 0 < q) (hδ : 0 < δ) (hL : 0 < L) (hx : w.re = 0) :
    -4*δ*‖w‖ ≤ (majorant q δ L n w).re := by
  rw [majorant_re,hx]
  have h₁ : (tower (n+1) L w).re ≤ 4*‖w‖ := by
    refine (tower_axis _ hL hx).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg ‖w‖]
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),zero_add,sub_zero]
  linarith only [mul_le_mul_of_nonneg_left h₁ hδ.le,
    show 0 ≤ 2*q/L*‖w‖^2 by positivity]

theorem inner (hq : 0 < q) (hδ : 0 < δ) (hL : 0 < L)
    (hn : 16*q ≤ δ*(n:ℝ)) (hs : 8*q*(1/2:ℝ)^n ≤ δ)
    (hx : 0 ≤ w.re) (hr : ‖w‖ = L*(1/2:ℝ)^n) :
    (majorant q δ L n w).re ≤ -δ*‖w‖/4 := by
  rw [majorant_re]
  have h₀ : (2*q/L)*‖w‖ ≤ δ/4 := by
    rw [hr, show 2*q/L*(L*(1/2:ℝ)^n) = 2*q*(1/2:ℝ)^n by field_simp]
    linarith
  linarith only [mul_le_mul_of_nonneg_left (tower_inner n hL hx hr) hδ.le,
    mul_le_mul_of_nonneg_right hn hx, mul_le_mul_of_nonneg_right h₀ (norm_nonneg w),
    show 0 ≤ 2*q/L*w.re^2 by positivity]

theorem disk_max {ρ A : ℝ} {f : ℂ → ℂ} {X : ℂ → ℝ} (hc : Continuous X)
    (hf : ∀ z, ‖z‖ ≤ ρ → 0 ≤ X z → DifferentiableAt ℂ f z)
    (hb : ∀ z, ‖z‖ ≤ ρ → 0 ≤ X z → (‖z‖ = ρ ∨ X z = 0) → ‖f z‖ ≤ A)
    {z : ℂ} (hz : ‖z‖ ≤ ρ) (hx : 0 ≤ X z) : ‖f z‖ ≤ A := by
  let U := {z : ℂ | ‖z‖ ≤ ρ} ∩ {z | 0 ≤ X z}
  have cl : IsClosed U := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const hc)
  have bd : Bornology.IsBounded U := (isBounded_closedBall (x := (0:ℂ)) (r := ρ)).subset
    (fun z hz => by simpa [mem_closedBall] using hz.1)
  apply norm_le_of_forall_mem_frontier_norm_le bd _ _ (subset_closure (show z ∈ U from ⟨hz,hx⟩))
  · apply DifferentiableOn.diffContOnCl
    rw [cl.closure_eq]
    exact fun z hz => (hf z hz.1 hz.2).differentiableWithinAt
  · intro u hu
    obtain ⟨hu₁,hu₂⟩ := cl.frontier_subset hu
    apply hb u hu₁ hu₂
    by_contra! h
    apply hu.2
    exact mem_interior_iff_mem_nhds.mpr (Filter.inter_mem
      (continuous_norm.continuousAt.eventually (ge_mem_nhds (lt_of_le_of_ne hu₁ h.1)))
      (hc.continuousAt.eventually (le_mem_nhds (lt_of_le_of_ne hu₂ (Ne.symm h.2)))))

variable {ρ A s : ℝ} {f : ℂ → ℂ}

theorem sector (hq : 0 < q) (hδ : 0 < δ) (hd : 2*δ ≤ q) (hρ : 0 < ρ)
    (hs : 0 ≤ s) (hA : 0 ≤ A) (hf : ∀ z, ‖z‖ ≤ ρ → DifferentiableAt ℂ f z)
    (hg : ∀ z, ‖z‖ ≤ ρ → ‖f z‖ ≤ A*Real.exp (s*(q*‖z‖^2)))
    (ha : ∀ z, ‖z‖ ≤ ρ → (z^2).im = 0 → ‖f z‖ ≤ A*Real.exp (s*(-4*δ*‖z‖^2)))
    (n : ℕ) {z : ℂ} (hz : ‖z‖ ≤ ρ) :
    ∃ w : ℂ, 0 ≤ w.re ∧ ‖w‖ = ‖z‖^2 ∧
      ‖f z‖ ≤ A*Real.exp (s*(majorant q δ (ρ^2) n w).re) := by
  obtain ⟨c,hc,hcz,hc₀⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ 0 ≤ (c*z^2).re ∧
      ∀ u : ℂ, (c*u^2).re = 0 → (u^2).im = 0 := by
    rcases le_total (z^2).im 0 with h|h
    · exact ⟨I,norm_I,by simpa,fun u hu => by simpa using hu⟩
    · exact ⟨-I,by simp,by simpa,fun u hu => by simpa using hu⟩
  let W := fun u : ℂ => c*u^2
  let P := majorant q δ (ρ^2) n
  let g := fun u : ℂ => f u * Complex.exp (-((s:ℂ)*P (W u)))
  have hn (u : ℂ) : ‖W u‖ = ‖u‖^2 := by rw [show W u = c*u^2 from rfl,norm_mul,hc,one_mul,norm_pow]
  have iff' (u : ℂ) : ‖g u‖ ≤ A ↔ ‖f u‖ ≤ A*Real.exp (s*(P (W u)).re) := by
    simp only [g,norm_mul,norm_exp,neg_re,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      Real.exp_neg,← div_eq_mul_inv]
    exact div_le_iff₀ (Real.exp_pos _)
  refine ⟨W z,hcz,hn z,(iff' z).mp ?_⟩
  refine disk_max (X:=fun u => (W u).re) (by unfold W;fun_prop) ?_ ?_ hz hcz
  · intro u hu hx
    have hp : DifferentiableAt ℂ (fun a => P (W a)) u :=
      (majorant_diff (sq_pos_of_pos hρ) hx).comp u (by unfold W;fun_prop)
    exact (hf u hu).mul (((differentiableAt_const _).mul hp).neg.cexp)
  · intro u hu hx he
    apply (iff' u).mpr
    rcases he with he | he
    · refine (hg u hu).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ hs)) hA)
      rw [he]
      exact rim hq hδ hd (sq_pos_of_pos hρ) hx (by rw [hn,he])
    · refine (ha u hu (hc₀ u he)).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ hs)) hA)
      simpa only [hn] using axes (n:=n) hq hδ (sq_pos_of_pos hρ) he

theorem two_axes (hq : 0 < q) (hδ : 0 < δ) (hd : 2*δ ≤ q) (hρ : 0 < ρ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (f : ℂ → ℂ) (A s : ℝ), 0 ≤ s → 0 ≤ A →
      (∀ z, ‖z‖ ≤ ρ → DifferentiableAt ℂ f z) →
      (∀ z, ‖z‖ ≤ ρ → ‖f z‖ ≤ A*Real.exp (s*(q*‖z‖^2))) →
      (∀ z, ‖z‖ ≤ ρ → (z^2).im = 0 → ‖f z‖ ≤ A*Real.exp (s*(-4*δ*‖z‖^2))) →
      ‖f 0‖ ≤ A*Real.exp (s*(-κ)) := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (8*q)
  obtain ⟨n,hn,hs⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (16*q/δ))).and (ht.eventually
    (ge_mem_nhds (show 8*q*0 < δ by linarith)))).exists
  have hn' : 16*q ≤ δ*(n:ℝ) := by rw [mul_comm δ];exact (div_le_iff₀ hδ).mp hn
  let r := ρ^2*(1/2:ℝ)^n
  have hr : 0 < r := by unfold r; positivity
  have hr' : √r ≤ ρ := Real.sqrt_le_iff.mpr ⟨hρ.le,
    mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))⟩
  refine ⟨δ*r/4,by positivity,?_⟩
  intro f A s hp hA hf hg ha
  refine disk_max (X:=fun _ => 1) continuous_const (fun z hz _ => hf z (hz.trans hr')) ?_
    (z:=0) (by simp) (by norm_num)
  intro z hz _ he
  have hnz : ‖z‖^2 = r := by rw [he.resolve_right one_ne_zero,Real.sq_sqrt hr.le]
  obtain ⟨w,hw,hwr,hh⟩ := sector hq hδ hd hρ hp hA hf hg ha n (hz.trans hr')
  refine hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ hp)) hA)
  have he' := inner hq hδ (sq_pos_of_pos hρ) hn' hs hw (hwr.trans hnz)
  rw [hwr,hnz] at he'
  linarith

end YMMassGap.Bending.Ward
