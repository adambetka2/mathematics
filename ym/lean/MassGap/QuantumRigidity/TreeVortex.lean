module

public import MassGap.QuantumRigidity.NonperturbativeRGStep
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators Matrix
open Set Real Filter Topology Metric MeasureTheory Matrix
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Torus YMMassGap.StripResponse
open YMMassGap.MultiscalePolymer
open YMMassGap.QuantumRigidity
open YMMassGap.QuantumRigidity.NonPerturbativeRGStep

namespace YMMassGap.QuantumRigidity.BKARTreeVortexBridge

section BKARAndBrydgesTree

def clusterKernel {V C : Type*} [DecidableEq C] (part : V → C) (x y : V) : ℝ :=
  if part x = part y then 1 else 0

theorem schur_product_cluster_partition_psd {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C]
    (G : V → V → ℝ) (hG_psd : ∀ u : V → ℝ, 0 ≤ ∑ x : V, ∑ y : V, u x * G x y * u y)
    (part : V → C) (ψ : V → ℝ) :
    0 ≤ ∑ x : V, ∑ y : V, ψ x * (clusterKernel part x y * G x y) * ψ y := by
  have hkernel : ∀ x y : V,
      clusterKernel part x y =
        ∑ c : C, (if part x = c then (1 : ℝ) else 0) * (if part y = c then 1 else 0) := by
    intro x y
    unfold clusterKernel
    rw [Finset.sum_eq_single_of_mem (part x) (Finset.mem_univ _)]
    · by_cases h : part x = part y <;> simp [h, eq_comm]
    · intro c _ hc; simp [Ne.symm hc]
  have hexp : (∑ x : V, ∑ y : V, ψ x * (clusterKernel part x y * G x y) * ψ y) =
      ∑ c : C, ∑ x : V, ∑ y : V,
        ((if part x = c then ψ x else 0) * G x y * (if part y = c then ψ y else 0)) := by
    simp_rw [hkernel]
    have h1 : ∀ x y : V,
        ψ x * ((∑ c : C, (if part x = c then (1 : ℝ) else 0) * (if part y = c then 1 else 0)) * G x y) * ψ y =
        ∑ c : C, (if part x = c then ψ x else 0) * G x y * (if part y = c then ψ y else 0) := by
      intro x y
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases hx : part x = c <;> by_cases hy : part y = c <;> simp [hx, hy]
    simp_rw [h1]
    calc (∑ x : V, ∑ y : V, ∑ c : C,
            (if part x = c then ψ x else 0) * G x y * (if part y = c then ψ y else 0))
        = ∑ x : V, ∑ c : C, ∑ y : V,
            (if part x = c then ψ x else 0) * G x y * (if part y = c then ψ y else 0) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ c : C, ∑ x : V, ∑ y : V,
            (if part x = c then ψ x else 0) * G x y * (if part y = c then ψ y else 0) :=
          Finset.sum_comm
  rw [hexp]
  exact Finset.sum_nonneg fun c _ => hG_psd (fun x => if part x = c then ψ x else 0)

theorem bkar_convex_cluster_interpolation_psd {V C ι : Type*}
    [Fintype V] [Fintype C] [Fintype ι] [DecidableEq C]
    (G : V → V → ℝ) (hG_psd : ∀ u : V → ℝ, 0 ≤ ∑ x : V, ∑ y : V, u x * G x y * u y)
    (part : ι → V → C) (p : ι → ℝ) (hp : ∀ r, 0 ≤ p r) (ψ : V → ℝ) :
    0 ≤ ∑ x : V, ∑ y : V,
      ψ x * ((∑ r : ι, p r * clusterKernel (part r) x y) * G x y) * ψ y := by
  have hexp : (∑ x : V, ∑ y : V,
        ψ x * ((∑ r : ι, p r * clusterKernel (part r) x y) * G x y) * ψ y) =
      ∑ r : ι, p r * (∑ x : V, ∑ y : V, ψ x * (clusterKernel (part r) x y * G x y) * ψ y) := by
    have h1 : ∀ x y : V,
        ψ x * ((∑ r : ι, p r * clusterKernel (part r) x y) * G x y) * ψ y =
        ∑ r : ι, p r * (ψ x * (clusterKernel (part r) x y * G x y) * ψ y) := by
      intro x y
      rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [h1]
    calc (∑ x : V, ∑ y : V, ∑ r : ι, p r * (ψ x * (clusterKernel (part r) x y * G x y) * ψ y))
        = ∑ x : V, ∑ r : ι, ∑ y : V, p r * (ψ x * (clusterKernel (part r) x y * G x y) * ψ y) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ r : ι, ∑ x : V, ∑ y : V, p r * (ψ x * (clusterKernel (part r) x y * G x y) * ψ y) :=
          Finset.sum_comm
      _ = ∑ r : ι, p r * (∑ x : V, ∑ y : V, ψ x * (clusterKernel (part r) x y * G x y) * ψ y) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          simp_rw [← Finset.mul_sum]
  rw [hexp]
  exact Finset.sum_nonneg fun r _ =>
    mul_nonneg (hp r) (schur_product_cluster_partition_psd G hG_psd (part r) ψ)

theorem cluster_decoupling_ftc_identity (Z Z' : ℝ → ℂ) (Z_C Z_rest : ℂ)
    (h0 : Z 0 = Z_C * Z_rest)
    (hderiv : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt Z (Z' s) s)
    (hint : IntervalIntegrable Z' volume (0 : ℝ) 1) :
    Z 1 = Z_C * Z_rest + ∫ s in (0 : ℝ)..1, Z' s := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [h0] at hftc
  calc Z 1 = Z_C * Z_rest + (Z 1 - Z_C * Z_rest) := by ring
    _ = Z_C * Z_rest + ∫ s in (0 : ℝ)..1, Z' s := by rw [hftc]

theorem brydges_lambert_w_tree_fixed_point {μ c lam : ℝ} {T : ℕ → ℝ}
    (hlam_nn : 0 ≤ lam) (hlam_le : lam ≤ Real.exp (-(μ + c + 1)))
    (h0 : T 0 ≤ Real.exp (μ + c))
    (hstep : ∀ n, T (n + 1) ≤ Real.exp (μ + c) * Real.exp (lam * T n)) :
    (∀ n : ℕ, T n ≤ Real.exp (μ + c + 1)) ∧
    (∀ n : ℕ, T (n + 1) - Real.exp (μ + c) ≤
      Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1)) := by
  have hbound : ∀ n : ℕ, T n ≤ Real.exp (μ + c + 1) := by
    intro n
    induction n with
    | zero =>
      exact h0.trans (Real.exp_le_exp.mpr (by linarith))
    | succ n ih =>
      have hprod : lam * T n ≤ 1 := by
        calc lam * T n
            ≤ lam * Real.exp (μ + c + 1) := mul_le_mul_of_nonneg_left ih hlam_nn
          _ ≤ Real.exp (-(μ + c + 1)) * Real.exp (μ + c + 1) :=
              mul_le_mul_of_nonneg_right hlam_le (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc T (n + 1)
          ≤ Real.exp (μ + c) * Real.exp (lam * T n) := hstep n
        _ ≤ Real.exp (μ + c) * Real.exp 1 :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hprod) (Real.exp_pos _).le
        _ = Real.exp (μ + c + 1) := (Real.exp_add (μ + c) 1).symm
  refine ⟨hbound, fun n => ?_⟩
  have h1 := hstep n
  have h2 : Real.exp (lam * T n) ≤ Real.exp (lam * Real.exp (μ + c + 1)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hbound n) hlam_nn)
  have h3 : Real.exp (μ + c) * Real.exp (lam * T n) ≤
      Real.exp (μ + c) * Real.exp (lam * Real.exp (μ + c + 1)) :=
    mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  linarith

theorem brydges_tree_polymer_satisfies_4d_kp_margin
    {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w : Γ → ℂ)
    {c μ lam : ℝ} (hc : 0 < c) (hμ : 0 < μ)
    (hnonempty : ∀ γ ∈ U, (supp γ).Nonempty)
    (hlam : lam ≤ Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))))
    (htree_sum : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖ ≤
      Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1)) :
    KPMargin supp U w c μ := by
  refine ⟨hc.le, hμ, hnonempty, fun _ => hc.le, fun x => ?_⟩
  have harg_pos : 0 < 1 + Real.exp (-μ) * (1 - Real.exp (-c)) := by
    have h1 : Real.exp (-c) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have h2 : 0 < 1 - Real.exp (-c) := by linarith
    positivity
  have hprod_le : lam * Real.exp (μ + c + 1) ≤ Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))) := by
    calc lam * Real.exp (μ + c + 1)
        ≤ (Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c)))) *
            Real.exp (μ + c + 1) :=
          mul_le_mul_of_nonneg_right hlam (Real.exp_pos _).le
      _ = (Real.exp (-(μ + c + 1)) * Real.exp (μ + c + 1)) *
            Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))) := by ring
      _ = Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))) := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hexp_le : Real.exp (lam * Real.exp (μ + c + 1)) - 1 ≤
      Real.exp (-μ) * (1 - Real.exp (-c)) := by
    have h1 := Real.exp_le_exp.mpr hprod_le
    rw [Real.exp_log harg_pos] at h1
    linarith
  have hrhs_eq : Real.exp (μ + c) * (Real.exp (-μ) * (1 - Real.exp (-c))) = Real.exp c - 1 := by
    rw [Real.exp_add, mul_assoc, mul_left_comm (Real.exp c) (Real.exp (-μ))]
    have h1 : Real.exp μ * Real.exp (-μ) = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp c * Real.exp (-c) = 1 := by rw [← Real.exp_add]; simp
    rw [mul_sub, mul_one, ← mul_assoc, h1, one_mul, h2]
  have hrewrite : (∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖((Real.exp (μ * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w γ‖ * Real.exp (∑ _y ∈ supp γ, c)) =
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖ := by
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Finset.sum_const, nsmul_eq_mul]
    calc Real.exp (μ * ((supp γ).card : ℝ)) * ‖w γ‖ * Real.exp (((supp γ).card : ℝ) * c)
        = (Real.exp (μ * ((supp γ).card : ℝ)) * Real.exp (((supp γ).card : ℝ) * c)) * ‖w γ‖ := by
          ring
      _ = Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖ := by
          rw [← Real.exp_add]; congr 2; ring
  rw [hrewrite]
  calc ∑ γ ∈ U.filter (fun γ => x ∈ supp γ), Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖
      ≤ Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1) := htree_sum x
    _ ≤ Real.exp (μ + c) * (Real.exp (-μ) * (1 - Real.exp (-c))) :=
        mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
    _ = Real.exp c - 1 := hrhs_eq

theorem brydges_tree_polymer_self_reproducing_4d_rg
    {Vf Vc Γ : Type*} [Fintype Vf] [Fintype Vc] [DecidableEq Vf] [DecidableEq Vc] [DecidableEq Γ]
    (supp : Γ → Finset Vf) (proj : Vf → Vc) (U Λ : Finset Γ) (w : Γ → ℂ)
    {c μ lam : ℝ} (hc : 0 < c) (hμ : 0 < μ) (hΛ : Λ ⊆ U)
    (hnonempty : ∀ γ ∈ U, (supp γ).Nonempty)
    (hlam : lam ≤ Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))))
    (htree_sum : ∀ x : Vf,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        Real.exp ((μ + c) * ((supp γ).card : ℝ)) * ‖w γ‖ ≤
      Real.exp (μ + c) * (Real.exp (lam * Real.exp (μ + c + 1)) - 1))
    (hfiber : ∀ b : Vc, (Finset.univ.filter (fun x : Vf => proj x = b)).card ≤ 16)
    (hscale : ∀ γ ∈ interBlock supp proj Λ,
      2 * ((coarseSupp supp proj γ).card : ℝ) ≤ ((supp γ).card : ℝ))
    (hthresh_4d : c + Real.log 16 ≤ μ) :
    KPMargin supp U w c μ ∧
    KPMargin (coarseSupp supp proj) (interBlock supp proj Λ) (renormActivity supp proj Λ w) c μ := by
  have hM := brydges_tree_polymer_satisfies_4d_kp_margin supp U w hc hμ hnonempty hlam htree_sum
  exact ⟨hM, one_scale_4d_self_reproducing proj hM hΛ hfiber hscale hthresh_4d⟩

theorem combes_thomas_to_brydges_tree_coupling_threshold
    {C_prop c μ β : ℝ} (hC : 0 ≤ C_prop) (hc : 0 < c)
    (hβ :
      let lam_max : ℝ :=
        Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c)))
      0 < β ∧ (C_prop / lam_max) ^ 2 ≤ β) :
    C_prop / Real.sqrt β ≤
      Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))) := by
  set lam_max : ℝ :=
    Real.exp (-(μ + c + 1)) * Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c)))
  have h1c : 0 < 1 - Real.exp (-c) := by linarith [Real.exp_lt_one_iff.mpr (by linarith : -c < 0)]
  have hlog_pos : 0 < Real.log (1 + Real.exp (-μ) * (1 - Real.exp (-c))) := by
    have hprod_pos : 0 < Real.exp (-μ) * (1 - Real.exp (-c)) := mul_pos (Real.exp_pos _) h1c
    exact Real.log_pos (by linarith)
  have hlam_pos : 0 < lam_max := mul_pos (Real.exp_pos _) hlog_pos
  have hsqrt_ge : C_prop / lam_max ≤ Real.sqrt β := by
    rw [← Real.sqrt_sq (div_nonneg hC hlam_pos.le)]
    exact Real.sqrt_le_sqrt hβ.2
  have hmul : C_prop ≤ Real.sqrt β * lam_max := (div_le_iff₀ hlam_pos).mp hsqrt_ge
  exact (div_le_iff₀ (Real.sqrt_pos.mpr hβ.1)).mpr (by linarith)

end BKARAndBrydgesTree

section AllBetaVortexAndDS

theorem rp_vortex_free_energy_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ψ₁ ψ₂ : E) {Z_per Z_twist : ℝ}
    (hper1 : Z_per = ‖ψ₁‖ ^ 2) (hper2 : Z_per = ‖ψ₂‖ ^ 2)
    (htw : Z_twist = inner ℝ ψ₁ ψ₂) :
    |Z_twist| ≤ Z_per ∧ (0 < Z_twist → 0 ≤ Real.log (Z_per / Z_twist)) := by
  have hcs : |Z_twist| ≤ ‖ψ₁‖ * ‖ψ₂‖ := by
    rw [htw]; exact abs_real_inner_le_norm ψ₁ ψ₂
  have hnorm_eq : ‖ψ₁‖ = ‖ψ₂‖ := by
    have hsq : ‖ψ₁‖ ^ 2 = ‖ψ₂‖ ^ 2 := hper1.symm.trans hper2
    nlinarith [norm_nonneg ψ₁, norm_nonneg ψ₂]
  have hle : |Z_twist| ≤ Z_per := by
    calc |Z_twist| ≤ ‖ψ₁‖ * ‖ψ₂‖ := hcs
      _ = ‖ψ₁‖ ^ 2 := by rw [← hnorm_eq, sq]
      _ = Z_per := hper1.symm
  refine ⟨hle, fun hpos => ?_⟩
  have hle' : Z_twist ≤ Z_per := (le_abs_self Z_twist).trans hle
  exact Real.log_nonneg ((one_le_div hpos).mpr hle')

theorem real_tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hprod : HasDerivAt (fun s : ℝ => s * Real.cosh s) (1 * Real.cosh t + t * Real.sinh t) t :=
      h1.mul (Real.hasDerivAt_cosh t)
    have htot : HasDerivAt g (1 * Real.cosh t + t * Real.sinh t - Real.cosh t) t :=
      hprod.sub (Real.hasDerivAt_sinh t)
    have heq : (1 : ℝ) * Real.cosh t + t * Real.sinh t - Real.cosh t = t * Real.sinh t := by ring
    rwa [heq] at htot
  have hmono : MonotoneOn g (Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).differentiableAt.differentiableWithinAt) fun t ht => ?_
    rw [interior_Icc] at ht
    rw [(hderiv t).deriv]
    exact mul_nonneg ht.1.le (Real.sinh_nonneg_iff.mpr ht.1.le)
  have hg0 : g 0 = 0 := by simp [g]
  have hgu : 0 ≤ g u := by
    have := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    rw [hg0] at this; exact this
  rw [Real.tanh_eq_sinh_div_cosh, div_le_iff₀ (Real.cosh_pos u)]
  dsimp only [g] at hgu
  linarith

theorem su2_electric_magnetic_tanh_duality {Z_per Z_twist : ℝ}
    (hZtw : 0 < Z_twist) (hlt : Z_twist < Z_per) :
    let F_vort : ℝ := Real.log (Z_per / Z_twist)
    let F_elec : ℝ := Real.log (((Z_per + Z_twist) / 2) / ((Z_per - Z_twist) / 2))
    0 < F_vort ∧
    Real.exp (-F_elec) = Real.tanh (F_vort / 2) ∧
    Real.exp (-F_elec) ≤ F_vort / 2 ∧
    Real.log (2 / F_vort) ≤ F_elec := by
  intro F_vort F_elec
  have hZper : 0 < Z_per := lt_trans hZtw hlt
  have hFv_pos : 0 < F_vort := Real.log_pos ((one_lt_div hZtw).mpr hlt)
  have hsum_pos : 0 < Z_per + Z_twist := by linarith
  have hdiff_pos : 0 < Z_per - Z_twist := by linarith
  have hexp_Fe : Real.exp (-F_elec) = (Z_per - Z_twist) / (Z_per + Z_twist) := by
    dsimp only [F_elec]
    have hsimp : ((Z_per + Z_twist) / 2) / ((Z_per - Z_twist) / 2) =
        (Z_per + Z_twist) / (Z_per - Z_twist) := by field_simp [hdiff_pos.ne']
    rw [hsimp, Real.exp_neg, Real.exp_log (div_pos hsum_pos hdiff_pos), inv_div]
  have htanh_eq : Real.tanh (F_vort / 2) = (Z_per - Z_twist) / (Z_per + Z_twist) := by
    have hden : 0 < Real.exp (F_vort / 2) + Real.exp (-(F_vort / 2)) := by positivity
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have h1 : (Real.exp (F_vort / 2) - Real.exp (-(F_vort / 2))) / 2 /
        ((Real.exp (F_vort / 2) + Real.exp (-(F_vort / 2))) / 2) =
        (Real.exp F_vort - 1) / (Real.exp F_vort + 1) := by
      have hm1 : Real.exp (F_vort / 2) * Real.exp (F_vort / 2) = Real.exp F_vort := by
        rw [← Real.exp_add]; congr 1; ring
      have hm2 : Real.exp (-(F_vort / 2)) * Real.exp (F_vort / 2) = 1 := by
        rw [← Real.exp_add]; simp
      have hp : Real.exp F_vort + 1 ≠ 0 := by positivity
      field_simp [hden.ne', hp]
      calc (Real.exp (F_vort / 2) - Real.exp (-(F_vort / 2))) * (Real.exp F_vort + 1)
          = (Real.exp (F_vort / 2) - Real.exp (-(F_vort / 2))) *
              (Real.exp (F_vort / 2) * Real.exp (F_vort / 2) +
               Real.exp (-(F_vort / 2)) * Real.exp (F_vort / 2)) := by rw [hm1, hm2]
        _ = (Real.exp (F_vort / 2) * Real.exp (F_vort / 2) -
             Real.exp (-(F_vort / 2)) * Real.exp (F_vort / 2)) *
              (Real.exp (F_vort / 2) + Real.exp (-(F_vort / 2))) := by ring
        _ = (Real.exp F_vort - 1) * (Real.exp (F_vort / 2) + Real.exp (-(F_vort / 2))) := by
            rw [hm1, hm2]
        _ = (Real.exp (F_vort / 2) + Real.exp (-(F_vort / 2))) * (Real.exp F_vort - 1) :=
            mul_comm _ _
    rw [h1]
    dsimp only [F_vort]
    rw [Real.exp_log (div_pos hZper hZtw)]
    field_simp [hZtw.ne', hsum_pos.ne']
  have hdual : Real.exp (-F_elec) = Real.tanh (F_vort / 2) := hexp_Fe.trans htanh_eq.symm
  have hle_half : Real.exp (-F_elec) ≤ F_vort / 2 := by
    rw [hdual]
    exact real_tanh_le_self_of_nonneg (by linarith)
  have hlog_bound : Real.log (2 / F_vort) ≤ F_elec := by
    have hlog := Real.log_le_log (Real.exp_pos _) hle_half
    rw [Real.log_exp] at hlog
    have hinv : Real.log (2 / F_vort) = -Real.log (F_vort / 2) := by
      rw [← Real.log_inv, inv_div]
    linarith
  exact ⟨hFv_pos, hdual, hle_half, hlog_bound⟩

theorem vortex_condensation_implies_area_law_confinement
    {F_vort F_elec A₀ σ L : ℝ}
    (hFv : 0 < F_vort) (hA : 0 < A₀) (hL : 0 < L)
    (hcond : F_vort ≤ A₀ * L ^ 2 * Real.exp (-(σ * L ^ 2)))
    (hdual : Real.log (2 / F_vort) ≤ F_elec) :
    σ * L ^ 2 - Real.log (A₀ * L ^ 2 / 2) ≤ F_elec := by
  have hAL2 : 0 < A₀ * L ^ 2 := by positivity
  have hdiv : 2 / (A₀ * L ^ 2 * Real.exp (-(σ * L ^ 2))) ≤ 2 / F_vort :=
    div_le_div_of_nonneg_left (by norm_num) hFv hcond
  have hlog := Real.log_le_log (by positivity) hdiv
  have hlhs : Real.log (2 / (A₀ * L ^ 2 * Real.exp (-(σ * L ^ 2)))) =
      σ * L ^ 2 - Real.log (A₀ * L ^ 2 / 2) := by
    have heq : 2 / (A₀ * L ^ 2 * Real.exp (-(σ * L ^ 2))) =
        Real.exp (σ * L ^ 2) / (A₀ * L ^ 2 / 2) := by
      rw [Real.exp_neg]
      field_simp [hAL2.ne', (Real.exp_pos (σ * L ^ 2)).ne']
    rw [heq, Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  linarith

theorem u1_twist_barrier_obstructs_area_law {F_vort F_elec c₀ : ℝ}
    (hc0 : 0 < c₀) (hbar : c₀ ≤ F_vort)
    (hdual : Real.exp (-F_elec) = Real.tanh (F_vort / 2)) :
    0 < Real.tanh (c₀ / 2) ∧ F_elec ≤ -Real.log (Real.tanh (c₀ / 2)) := by
  have htanh_mono : ∀ {a b : ℝ}, a ≤ b → Real.tanh a ≤ Real.tanh b := by
    intro a b hab
    have hd : ∀ t : ℝ, HasDerivAt Real.tanh ((Real.cosh t) ^ 2)⁻¹ t := by
      intro t
      rw [show Real.tanh = fun s => Real.sinh s / Real.cosh s by
        funext s; exact Real.tanh_eq_sinh_div_cosh s]
      have hq := (Real.hasDerivAt_sinh t).div (Real.hasDerivAt_cosh t) (Real.cosh_pos t).ne'
      have hid : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
        have hsc := Real.cosh_sq_sub_sinh_sq t
        linarith [sq (Real.cosh t), sq (Real.sinh t)]
      rw [hid, one_div] at hq
      exact hq
    exact monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hd t).deriv]; positivity)
      ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  have htanh_pos : 0 < Real.tanh (c₀ / 2) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith)) (Real.cosh_pos _)
  have hle : Real.tanh (c₀ / 2) ≤ Real.exp (-F_elec) := by
    rw [hdual]; exact htanh_mono (by linarith)
  have hlog := Real.log_le_log htanh_pos hle
  rw [Real.log_exp] at hlog
  exact ⟨htanh_pos, by linarith⟩

theorem dobrushin_shlosman_maximum_principle_decay {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (C : V → V → ℝ) (v : V → ℝ) (x₀ : V) {κ θ : ℝ}
    (hκ : 0 ≤ κ) (hθ : θ < 1)
    (hCnn : ∀ x y, 0 ≤ C x y) (hvnn : ∀ x, 0 ≤ v x)
    (hmix : ∀ x, x ≠ x₀ → v x ≤ ∑ y : V, C x y * v y)
    (hcontract : ∀ x, x ≠ x₀ → ∑ y : V, C x y * Real.exp (κ * d x y) ≤ θ) :
    ∀ x : V, v x ≤ v x₀ * Real.exp (-(κ * d x x₀)) := by
  let w : V → ℝ := fun x => Real.exp (κ * d x x₀) * v x
  have hne : (Finset.univ : Finset V).Nonempty := ⟨x₀, Finset.mem_univ x₀⟩
  obtain ⟨xstar, _, hmax⟩ := Finset.exists_max_image Finset.univ w hne
  have hw_nn : ∀ x : V, 0 ≤ w x := fun x => mul_nonneg (Real.exp_pos _).le (hvnn x)
  have hwxstar_le : w xstar ≤ w x₀ := by
    by_cases hx : xstar = x₀
    · rw [hx]
    · have hstep : w xstar ≤ θ * w xstar := by
        calc w xstar
            = Real.exp (κ * d xstar x₀) * v xstar := rfl
          _ ≤ Real.exp (κ * d xstar x₀) * ∑ y : V, C xstar y * v y :=
              mul_le_mul_of_nonneg_left (hmix xstar hx) (Real.exp_pos _).le
          _ = ∑ y : V, (C xstar y * Real.exp (κ * d xstar x₀)) * v y := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ ≤ ∑ y : V, (C xstar y * Real.exp (κ * d xstar y)) * w y := by
              refine Finset.sum_le_sum fun y _ => ?_
              have hexp_tri : Real.exp (κ * d xstar x₀) ≤
                  Real.exp (κ * d xstar y) * Real.exp (κ * d y x₀) := by
                rw [← Real.exp_add]
                exact Real.exp_le_exp.mpr (by nlinarith [hd_tri xstar y x₀])
              dsimp only [w]
              have h1 := mul_le_mul_of_nonneg_left hexp_tri (hCnn xstar y)
              have h2 := mul_le_mul_of_nonneg_right h1 (hvnn y)
              linarith
          _ ≤ ∑ y : V, (C xstar y * Real.exp (κ * d xstar y)) * w xstar := by
              refine Finset.sum_le_sum fun y _ =>
                mul_le_mul_of_nonneg_left (hmax y (Finset.mem_univ y))
                  (mul_nonneg (hCnn xstar y) (Real.exp_pos _).le)
          _ = (∑ y : V, C xstar y * Real.exp (κ * d xstar y)) * w xstar := by
              rw [← Finset.sum_mul]
          _ ≤ θ * w xstar := mul_le_mul_of_nonneg_right (hcontract xstar hx) (hw_nn xstar)
      have hw0 : w xstar = 0 := by nlinarith [hw_nn xstar]
      rw [hw0]
      exact hw_nn x₀
  intro x
  have hwx : Real.exp (κ * d x x₀) * v x ≤ v x₀ := by
    have h1 := (hmax x (Finset.mem_univ x)).trans hwxstar_le
    simpa [w, hd_zero] using h1
  calc v x = (Real.exp (κ * d x x₀) * v x) * Real.exp (-(κ * d x x₀)) := by
        rw [mul_right_comm, ← Real.exp_add]; simp
    _ ≤ v x₀ * Real.exp (-(κ * d x x₀)) :=
        mul_le_mul_of_nonneg_right hwx (Real.exp_pos _).le

theorem dobrushin_shlosman_uniform_contraction_resolvent {V : Type*} [Fintype V]
    (C : V → V → ℝ) (v : V → ℝ) {δ_max α : ℝ}
    (hα : α < 1) (hCnn : ∀ x y, 0 ≤ C x y) (hvnn : ∀ x, 0 ≤ v x)
    (hrow : ∀ x, ∑ y : V, C x y ≤ α)
    (hstep : ∀ x, v x ≤ δ_max + ∑ y : V, C x y * v y) :
    ∀ x : V, v x ≤ δ_max / (1 - α) := by
  intro x
  have hne : (Finset.univ : Finset V).Nonempty := ⟨x, Finset.mem_univ x⟩
  obtain ⟨xstar, _, hmax⟩ := Finset.exists_max_image Finset.univ v hne
  have h1 : v xstar ≤ δ_max + α * v xstar := by
    calc v xstar
        ≤ δ_max + ∑ y : V, C xstar y * v y := hstep xstar
      _ ≤ δ_max + ∑ y : V, C xstar y * v xstar := by
          gcongr with y _
          · exact hCnn xstar y
          · exact hmax y (Finset.mem_univ y)
      _ = δ_max + (∑ y : V, C xstar y) * v xstar := by rw [← Finset.sum_mul]
      _ ≤ δ_max + α * v xstar := by
          gcongr
          · exact hvnn xstar
          · exact hrow xstar
  have h1α : 0 < 1 - α := by linarith
  have hle : v xstar ≤ δ_max / (1 - α) := (le_div_iff₀ h1α).mpr (by linarith)
  exact (hmax x (Finset.mem_univ x)).trans hle

theorem complete_three_regime_mass_gap_synthesis
    {g : Gauge} {Ref : Reference g} (Q : Theory Ref)
    (F : Vacuum.Family Q.sector)
    {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → V → ℝ) (hd_zero : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (C_ds : V → V → ℝ) (v : V → ℝ) (x₀ : V) {κ_ds θ : ℝ}
    (hκ : 0 ≤ κ_ds) (hθ : θ < 1)
    (hCnn : ∀ x y, 0 ≤ C_ds x y) (hvnn : ∀ x, 0 ≤ v x)
    (hmix : ∀ x, x ≠ x₀ → v x ≤ ∑ y : V, C_ds x y * v y)
    (hcontract : ∀ x, x ≠ x₀ → ∑ y : V, C_ds x y * Real.exp (κ_ds * d x y) ≤ θ)
    {η_para η_dia cA β_crit β₀ μstar Δ_lat : ℝ} {K_cross : ℕ}
    {β_eff : ℕ → ℝ} {InKPBasin : ℕ → Prop}
    (hdom : η_dia < η_para) (hcA : 0 < cA) (hμ : 0 < μstar)
    (h0_eq : β_eff 0 = β₀) (h0_ge : β_crit ≤ β₀) (hkp0 : InKPBasin 0)
    (hstep_beta : ∀ k, β_crit < β_eff k →
      β_eff (k + 1) ≤ β_eff k - ((η_para - η_dia) * cA / 2))
    (hstep_kp : ∀ k, β_crit < β_eff k → InKPBasin k → InKPBasin (k + 1))
    (hcross : ∀ K_UV : ℕ, β_eff K_UV ≤ β_crit → InKPBasin K_UV →
      μstar / (2 : ℝ) ^ (K_UV + K_cross) ≤ Δ_lat)
    (hsurv : F.Survives (μstar / ((2 : ℝ) ^ (K_cross + 1) *
      Real.exp (-(Real.log 2 / ((η_para - η_dia) * cA / 2)) * β_crit)))) :
    (∀ x : V, v x ≤ v x₀ * Real.exp (-(κ_ds * d x x₀))) ∧
    (let γ_half : ℝ := (η_para - η_dia) * cA / 2
     let τ_total : ℝ := (2 : ℝ) ^ (K_cross + 1) * Real.exp (-(Real.log 2 / γ_half) * β_crit)
     0 < μstar / τ_total ∧
     μstar / τ_total ≤ Δ_lat / Real.exp (-(Real.log 2 / γ_half) * β₀) ∧
     ∃ m : ℝ, Final.AtMass Q m ∧ μstar / τ_total ≤ m) :=
  ⟨dobrushin_shlosman_maximum_principle_decay d hd_zero hd_tri C_ds v x₀ hκ hθ hCnn hvnn hmix
     hcontract,
   crossover_bridge_to_strong_coupling_and_mass_gap Q F hdom hcA hμ h0_eq h0_ge hkp0
     hstep_beta hstep_kp hcross hsurv⟩

end AllBetaVortexAndDS

end YMMassGap.QuantumRigidity.BKARTreeVortexBridge
