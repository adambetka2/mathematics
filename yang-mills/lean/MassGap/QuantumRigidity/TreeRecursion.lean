module

public import MassGap.QuantumRigidity.BlockStepBounds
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
open YMMassGap.QuantumRigidity.BlockStepBounds

namespace YMMassGap.QuantumRigidity.TreeRecursion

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

theorem tree_recursion_bound {μ c lam : ℝ} {T : ℕ → ℝ}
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

end BKARAndBrydgesTree

section AllBetaVortexAndDS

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

end AllBetaVortexAndDS

end YMMassGap.QuantumRigidity.TreeRecursion
