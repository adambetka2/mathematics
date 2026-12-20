module

public import Mathlib.Analysis.Complex.PhragmenLindelof
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Schwarz

/-!
# Exponential type in the time separation is a closed linear condition

Use the right half-plane, with positive real arguments for Euclidean
time and purely imaginary ones for real time. Once the decay rate is
known along the Euclidean ray the constant can be replaced by any
bound along the real-time axis. In particular uniform approximation
by waves of the required type is enough.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Complex Asymptotics Bornology Set Filter
open scoped Topology

namespace YMMassGap.Shift.Wave

def half : Set ℂ := {z | 0 < z.re}
def closed : Set ℂ := {z | 0 ≤ z.re}

theorem close_half : closure half = closed := closure_setOfPred_lt_re _

variable {γ K C : ℝ} {f g : ℂ → ℂ}

/-- Phragmén-Lindelöf with two different constants on the two rays.
The constant along the Euclidean ray disappears. -/
theorem sharpen (hd : DiffContOnCl ℂ f half) (hg : 0 ≤ γ)
    (bound : ∀ z ∈ closed, ‖f z‖ ≤ K)
    (realTime : ∀ x : ℝ, ‖f (x*I)‖ ≤ C)
    (ray : ∃ M : ℝ, ∀ᶠ x : ℝ in atTop, Real.exp (γ*x)*‖f x‖ ≤ M)
    {z : ℂ} (hz : z ∈ closed) : Real.exp (γ*z.re)*‖f z‖ ≤ C := by
  let F : ℂ → ℂ := fun z => Complex.exp (γ*z) * f z
  have d : DiffContOnCl ℂ F half :=
    (differentiable_id.const_mul (γ:ℂ)).cexp.diffContOnCl.smul hd
  have e (w : ℂ) : ‖F w‖ = Real.exp (γ*w.re)*‖f w‖ := by
    unfold F
    rw [norm_mul,Complex.norm_exp,Complex.re_ofReal_mul]
  rw [← e]
  refine PhragmenLindelof.right_half_plane_of_bounded_on_real d
    ⟨1,one_lt_two,γ,Asymptotics.IsBigO.of_bound K ?_⟩ ?_ ?_ hz
  · apply eventually_inf_principal.mpr
    filter_upwards with w hw
    rw [e,Real.rpow_one,Real.norm_eq_abs, Real.abs_exp,mul_comm]
    have h := bound w (show 0 ≤ w.re from le_of_lt hw)
    exact mul_le_mul h (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (re_le_norm _) hg))
      (Real.exp_pos _).le ((norm_nonneg _).trans h)
  · obtain ⟨M,hm⟩ := ray
    refine ⟨M,?_⟩
    change ∀ᶠ x : ℝ in atTop, ‖F x‖ ≤ M
    simpa only [e, ofReal_re] using hm
  · intro x
    simpa [e] using realTime x

def Fast (γ : ℝ) (f : ℂ → ℂ) :=
  DiffContOnCl ℂ f half ∧ ∃ M : ℝ, ∀ z ∈ closed, Real.exp (γ*z.re)*‖f z‖ ≤ M

theorem Fast.zero (γ : ℝ) : Fast γ 0 := by
  exact ⟨(differentiable_const _).diffContOnCl,0,by simp⟩

theorem Fast.add (hf : Fast γ f) (hg : Fast γ g) : Fast γ (f+g) := by
  obtain ⟨df,A,a⟩ := hf
  obtain ⟨dg,B,b⟩ := hg
  refine ⟨df.add dg,A+B,fun z hz => ?_⟩
  exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.exp_pos _).le).trans
    ((mul_add ..).le.trans (add_le_add (a z hz) (b z hz)))

theorem Fast.smul (hf : Fast γ f) (c : ℂ) : Fast γ (c • f) := by
  obtain ⟨df,A,a⟩ := hf
  refine ⟨df.const_smul c,‖c‖*A,fun z hz => ?_⟩
  rw [Pi.smul_apply,norm_smul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (a z hz) (norm_nonneg _)

theorem Fast.sub (hf : Fast γ f) (hg : Fast γ g) : Fast γ (f-g) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hf.add (hg.smul (-1))

theorem Fast.strong (hf : Fast γ f) (hg : 0 ≤ γ) (h : ∀ x : ℝ, ‖f (x*I)‖ ≤ K) :
    ∀ z ∈ closed, Real.exp (γ*z.re)*‖f z‖ ≤ K := by
  obtain ⟨d,M,hm⟩ := hf
  have b (z) (hz : z ∈ closed) : ‖f z‖ ≤ M :=
    (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp_iff.mpr (mul_nonneg hg (show 0 ≤ z.re from hz)))).trans (hm z hz)
  have r : ∀ᶠ x : ℝ in atTop, Real.exp (γ*x)*‖f x‖ ≤ M := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    exact hm x (show 0 ≤ (x:ℂ).re from hx)
  exact fun _ hz => sharpen d hg b h ⟨M,r⟩ hz

theorem fast_limit (hg : 0 ≤ γ) (hd : DiffContOnCl ℂ f half)
    (b : ∀ z ∈ closed, ‖f z‖ ≤ K)
    (h : ∀ ε : ℝ, 0 < ε → ∃ g, Fast γ g ∧ ∀ z ∈ closed, ‖f z - g z‖ ≤ ε) :
    Fast γ f := by
  refine ⟨hd,K,fun z hz => ?_⟩
  let q := Real.exp (γ*z.re)
  have hq : 0 < q := Real.exp_pos _
  apply le_of_forall_pos_le_add
  intro ε he
  let δ := ε / (q+1)
  obtain ⟨g,good,bg⟩ := h δ (by unfold δ; positivity)
  have c (x : ℝ) : ‖g (x*I)‖ ≤ K+δ := by
    have e : (x:ℂ)*I ∈ closed := by simp [closed]
    exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add (b _ e) (bg _ e))
  have a : q*‖g z‖ ≤ K+δ := good.strong hg c z hz
  have r : ‖f z‖ ≤ ‖g z‖ + δ :=
    (norm_le_norm_add_norm_sub' _ _).trans (add_le_add le_rfl (bg z hz))
  have e : δ*(q+1) = ε := div_mul_cancel₀ _ (by positivity)
  change q * ‖f z‖ ≤ _
  linarith only [a,e,mul_le_mul_of_nonneg_left r hq.le]

end YMMassGap.Shift.Wave
