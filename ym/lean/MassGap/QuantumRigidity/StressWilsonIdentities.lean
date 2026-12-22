module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false

open scoped BigOperators InnerProductSpace
open Finset MeasureTheory Real ComplexConjugate

namespace YMMassGap.StressWilsonBridge

theorem one_plaquette_collar_locality
    {Ω_int Ω_col Ω_ext : Type*} [MeasurableSpace Ω_int] {μ : Measure Ω_int}
    (V_int : Ω_int → Ω_col → ℝ) (V_ext : Ω_col → Ω_ext → ℝ)
    (R : Ω_int → Ω_col → ℝ)
    (_hZ_pos : ∀ c, 0 < ∫ y, Real.exp (-V_int y c) ∂μ) :
    let w : Ω_int → Ω_col → Ω_ext → ℝ := fun x c e => Real.exp (-V_int x c - V_ext c e)
    (∀ x c e, w x c e / (∫ y, w y c e ∂μ) =
      Real.exp (-V_int x c) / (∫ y, Real.exp (-V_int y c) ∂μ)) ∧
    (∀ c e₁ e₂,
      (∫ x, R x c * (w x c e₁ / (∫ y, w y c e₁ ∂μ)) ∂μ) =
      (∫ x, R x c * (w x c e₂ / (∫ y, w y c e₂ ∂μ)) ∂μ)) := by
  intro w
  have hfac : ∀ x c e, w x c e = Real.exp (-V_ext c e) * Real.exp (-V_int x c) := fun x c e => by
    dsimp [w]
    rw [show -V_int x c - V_ext c e = -V_ext c e + -V_int x c by ring, Real.exp_add]
  have hcond : ∀ x c e, w x c e / (∫ y, w y c e ∂μ) =
      Real.exp (-V_int x c) / (∫ y, Real.exp (-V_int y c) ∂μ) := by
    intro x c e
    have hZ : ∫ y, w y c e ∂μ = Real.exp (-V_ext c e) * ∫ y, Real.exp (-V_int y c) ∂μ := by
      simp_rw [hfac]
      rw [integral_const_mul]
    rw [hfac, hZ, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  refine ⟨hcond, fun c e₁ e₂ => ?_⟩
  simp_rw [hcond]

theorem weighted_poisson_solvable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src tgt : E → V) (v₀ : V)
    (hconn : ∀ v : V, Relation.ReflTransGen
      (fun a b => ∃ e : E, (src e = a ∧ tgt e = b) ∨ (tgt e = a ∧ src e = b)) v₀ v)
    (p r : V → ℝ) (hp : ∀ v, 0 < p v) (hr_zero : ∑ v : V, p v * r v = 0) :
    ∃ φ : V → ℝ, (∑ v : V, φ v = 0) ∧
      ∀ v : V, (p v)⁻¹ *
        ((∑ e : E, if tgt e = v then (φ (tgt e) - φ (src e)) else 0) -
         (∑ e : E, if src e = v then (φ (tgt e) - φ (src e)) else 0)) = -r v := by

  let grad : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun φ => WithLp.toLp 2 fun e => φ (tgt e) - φ (src e)
      map_add' := fun φ₁ φ₂ => by ext e; simp; ring
      map_smul' := fun c φ => by ext e; simp [smul_eq_mul]; ring }
  let div : EuclideanSpace ℝ E →ₗ[ℝ] EuclideanSpace ℝ V :=
    { toFun := fun u => WithLp.toLp 2 fun v =>
        (∑ e : E, if tgt e = v then u e else 0) - (∑ e : E, if src e = v then u e else 0)
      map_add' := fun u₁ u₂ => by
        ext v; simp only [PiLp.add_apply]
        have h1 : ∀ e : E, (if tgt e = v then u₁ e + u₂ e else 0) =
            (if tgt e = v then u₁ e else 0) + (if tgt e = v then u₂ e else 0) :=
          fun e => by split_ifs <;> ring
        have h2 : ∀ e : E, (if src e = v then u₁ e + u₂ e else 0) =
            (if src e = v then u₁ e else 0) + (if src e = v then u₂ e else 0) :=
          fun e => by split_ifs <;> ring
        simp_rw [h1, h2, Finset.sum_add_distrib]; ring
      map_smul' := fun c u => by
        ext v; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∀ e : E, (if tgt e = v then c * u e else 0) =
            c * (if tgt e = v then u e else 0) := fun e => by split_ifs <;> ring
        have h2 : ∀ e : E, (if src e = v then c * u e else 0) =
            c * (if src e = v then u e else 0) := fun e => by split_ifs <;> ring
        simp_rw [h1, h2, ← Finset.mul_sum]; ring }
  let L : EuclideanSpace ℝ V →ₗ[ℝ] EuclideanSpace ℝ V := div.comp grad
  have hadj : ∀ (u : EuclideanSpace ℝ E) (ψ : EuclideanSpace ℝ V),
      ⟪div u, ψ⟫_ℝ = ⟪u, grad ψ⟫_ℝ := by
    intro u ψ
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    calc ∑ v : V, ψ v * (div u) v
        = (∑ v : V, ∑ e : E, if tgt e = v then ψ v * u e else 0) -
          (∑ v : V, ∑ e : E, if src e = v then ψ v * u e else 0) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          dsimp [div]; rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun e _ => by split_ifs <;> ring
      _ = (∑ e : E, ψ (tgt e) * u e) - (∑ e : E, ψ (src e) * u e) := by
          congr 1
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => by simp
          · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun e _ => by simp
      _ = ∑ e : E, (grad ψ) e * u e := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun e _ => by dsimp [grad]; ring

  have hL_symm : ∀ φ ψ, ⟪L φ, ψ⟫_ℝ = ⟪φ, L ψ⟫_ℝ := fun φ ψ => by
    dsimp [L]; rw [hadj, real_inner_comm, ← hadj, real_inner_comm]
  have hker_L : ∀ φ : EuclideanSpace ℝ V, L φ = 0 → ∀ v : V, φ v = φ v₀ := by
    intro φ hLφ v
    have h0 : ⟪grad φ, grad φ⟫_ℝ = 0 := by
      rw [← hadj]; change ⟪L φ, φ⟫_ℝ = 0; rw [hLφ, inner_zero_left]
    have hgrad0 : grad φ = 0 := inner_self_eq_zero.mp h0
    have hedge : ∀ e : E, φ (tgt e) = φ (src e) := fun e => by
      have : (grad φ) e = 0 := by rw [hgrad0]; rfl
      dsimp [grad] at this; linarith
    have hreach := hconn v
    induction hreach with
    | refl => rfl
    | tail _ hstep ih =>
      rcases hstep with ⟨e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · rw [← h2, hedge e, h1, ih]
      · rw [← h2, ← hedge e, h1, ih]

  have horth_L : (LinearMap.range L)ᗮ = LinearMap.ker L := by
    ext ψ
    simp only [Submodule.mem_orthogonal, LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · intro hψ
      have h0 : ⟪L ψ, L ψ⟫_ℝ = 0 := by
        rw [hL_symm, real_inner_comm]; exact hψ _ ⟨L ψ, rfl⟩
      exact inner_self_eq_zero.mp h0
    · intro hLψ y ⟨φ, hφ⟩
      rw [← hφ, hL_symm, hLψ, inner_zero_right]

  let rhs : EuclideanSpace ℝ V := WithLp.toLp 2 fun v => -(p v * r v)
  have hrhs_mem : rhs ∈ LinearMap.range L := by
    have hmem_oo : rhs ∈ (LinearMap.range L)ᗮᗮ := by
      rw [horth_L, Submodule.mem_orthogonal]
      intro ψ hψ
      have hconst := hker_L ψ (LinearMap.mem_ker.mp hψ)
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial, rhs]
      calc ∑ v : V, -(p v * r v) * ψ v
          = ∑ v : V, -(p v * r v) * ψ v₀ :=
            Finset.sum_congr rfl fun v _ => by rw [hconst v]
        _ = -(∑ v : V, p v * r v) * ψ v₀ := by
            rw [← Finset.sum_mul, ← Finset.sum_neg_distrib]
        _ = 0 := by rw [hr_zero, neg_zero, zero_mul]
    rwa [Submodule.orthogonal_orthogonal] at hmem_oo
  obtain ⟨φ₀, hφ₀⟩ := hrhs_mem

  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨v₀⟩)
  set m := (∑ v : V, φ₀ v) / (Fintype.card V : ℝ)
  refine ⟨fun v => φ₀ v - m, ?_, fun v => ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    dsimp [m]; field_simp [hcard_pos.ne']; ring
  · have hEq : (L φ₀) v = -(p v * r v) := by rw [hφ₀]
    have hdiff : ∀ e : E, (φ₀ (tgt e) - m) - (φ₀ (src e) - m) = φ₀ (tgt e) - φ₀ (src e) :=
      fun e => by ring
    simp_rw [hdiff]
    have hLval : (∑ e : E, if tgt e = v then φ₀ (tgt e) - φ₀ (src e) else 0) -
        (∑ e : E, if src e = v then φ₀ (tgt e) - φ₀ (src e) else 0) = -(p v * r v) := hEq
    rw [hLval]
    have hpv : p v ≠ 0 := (hp v).ne'
    field_simp [hpv]

theorem half_partition_conditional_score {ι : Type*} [Fintype ι]
    (Z_half ν : ℝ → ℝ) (K : ℝ → ι → ℝ)
    {Z_tot ν' d0v : ℝ} (V_dot : ι → ℝ)
    (hZtot : 0 < Z_tot)
    (hZ_pos : ∀ t, 0 < Z_half t)
    (hν_pos : ∀ t, 0 < ν t)
    (hK_pos : ∀ t z, 0 < K t z)
    (hrefl : ∀ t, (Z_half t) ^ 2 = Z_tot * ν t)
    (hnorm : ∀ t, ∑ z : ι, K t z = Z_half t)
    (hν_deriv : HasDerivAt ν ν' 0)
    (hK_deriv : ∀ z, HasDerivAt (fun t => Real.log (K t z)) (-V_dot z) 0) :
    let k : ℝ → ι → ℝ := fun t z => K t z / Z_half t
    let f : ℝ := d0v - ν' / ν 0
    let log_k_dot : ι → ℝ := fun z => -V_dot z - (1 / 2 : ℝ) * (ν' / ν 0)
    (∀ z, HasDerivAt (fun t => Real.log (k t z)) (log_k_dot z) 0) ∧
    (∀ z, (1 / 2 : ℝ) * d0v + V_dot z = (1 / 2 : ℝ) * f - log_k_dot z) ∧
    (∑ z : ι, k 0 z * log_k_dot z = 0) := by
  intro k f log_k_dot

  have hlogZ : ∀ t, Real.log (Z_half t) = (1 / 2 : ℝ) * (Real.log Z_tot + Real.log (ν t)) := by
    intro t
    have h1 : Real.log ((Z_half t) ^ 2) = Real.log (Z_tot * ν t) := congrArg Real.log (hrefl t)
    rw [Real.log_pow, Real.log_mul hZtot.ne' (hν_pos t).ne'] at h1
    push_cast at h1; linarith
  have hZ_log_deriv : HasDerivAt (fun t => Real.log (Z_half t)) ((1 / 2 : ℝ) * (ν' / ν 0)) 0 := by
    have h1 : HasDerivAt (fun t => (1 / 2 : ℝ) * (Real.log Z_tot + Real.log (ν t)))
        ((1 / 2 : ℝ) * (0 + ν' / ν 0)) 0 :=
      ((hasDerivAt_const 0 (Real.log Z_tot)).add (hν_deriv.log (hν_pos 0).ne')).const_mul (1 / 2 : ℝ)
    have hfun : (fun t => (1 / 2 : ℝ) * (Real.log Z_tot + Real.log (ν t))) =
        fun t => Real.log (Z_half t) := funext fun t => (hlogZ t).symm
    rw [hfun, zero_add] at h1
    exact h1

  have hk_log_deriv : ∀ z, HasDerivAt (fun t => Real.log (k t z)) (log_k_dot z) 0 := by
    intro z
    have hfun : (fun t => Real.log (K t z) - Real.log (Z_half t)) = fun t => Real.log (k t z) := by
      ext t; dsimp [k]; rw [Real.log_div (hK_pos t z).ne' (hZ_pos t).ne']
    have hsub := HasDerivAt.fun_sub (hK_deriv z) hZ_log_deriv
    rwa [hfun] at hsub
  refine ⟨hk_log_deriv, fun z => by dsimp [f, log_k_dot]; ring, ?_⟩

  have hk_deriv : ∀ z, HasDerivAt (fun t => k t z) (k 0 z * log_k_dot z) 0 := by
    intro z
    have hk_pos0 : ∀ t, 0 < k t z := fun t => div_pos (hK_pos t z) (hZ_pos t)
    have hfun : (fun t => Real.exp (Real.log (k t z))) = fun t => k t z := by
      ext t; exact Real.exp_log (hk_pos0 t)
    have hexp := (hk_log_deriv z).exp
    rw [hfun, Real.exp_log (hk_pos0 0)] at hexp
    exact hexp.congr_deriv (by ring)
  have hsum_deriv : HasDerivAt (fun t => ∑ z : ι, k t z) (∑ z : ι, k 0 z * log_k_dot z) 0 :=
    HasDerivAt.fun_sum fun z _ => hk_deriv z
  have hsum_one : (fun t => ∑ z : ι, k t z) = fun _ => (1 : ℝ) := by
    ext t; dsimp [k]
    rw [← Finset.sum_div, hnorm t, div_self (hZ_pos t).ne']
  rw [hsum_one] at hsum_deriv
  exact hsum_deriv.unique (hasDerivAt_const (0 : ℝ) (1 : ℝ))

theorem open_slab_conditional_score_and_cost
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (V : ℝ → ι → ℝ) (V' : ι → ℝ)
    (hV : ∀ u, HasDerivAt (fun t => V t u) (V' u) 0) :
    let K : ℝ → ℝ := fun t => ∑ u : ι, Real.exp (-V t u)
    let p : ι → ℝ := fun u => Real.exp (-V 0 u) / K 0
    HasDerivAt (fun t => Real.log (K t)) (- ∑ u : ι, p u * V' u) 0 := by
  intro K p
  have hK0 : 0 < K 0 := Finset.sum_pos (fun u _ => Real.exp_pos _) Finset.univ_nonempty
  have hKd : HasDerivAt K (∑ u : ι, Real.exp (-V 0 u) * (-V' u)) 0 :=
    HasDerivAt.fun_sum fun u _ => (hV u).neg.exp
  have hlog := hKd.log hK0.ne'
  refine hlog.congr_deriv ?_
  dsimp [p]
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ => by ring

theorem conditional_slab_gram_loewner
    {Ω β κ : Type*} [Fintype Ω] [Fintype β] [DecidableEq β] [Fintype κ]
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (f : Ω → β) (S₀ : Ω → ℝ) (v : κ → β → ℝ) (A : β → ℝ)
    (hfib_pos : ∀ b, 0 < ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω) :
    let W : β → ℝ := fun b => ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω
    let S : β → ℝ := fun b => (∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * S₀ ω) / W b
    (∀ k : κ, ∑ ω : Ω, w ω * (v k (f ω) * S₀ ω * A (f ω)) =
      ∑ ω : Ω, w ω * (v k (f ω) * S (f ω) * A (f ω))) ∧
    (∀ c : κ → ℝ,
      ∑ ω : Ω, w ω * (∑ k : κ, c k * v k (f ω) * S (f ω)) ^ 2 ≤
      ∑ ω : Ω, w ω * (∑ k : κ, c k * v k (f ω) * S₀ ω) ^ 2) := by
  intro W S
  have hpart : ∀ g : Ω → ℝ, ∑ ω : Ω, g ω =
      ∑ b : β, ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), g ω := fun g => by
    exact (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) g).symm
  have hS_mul : ∀ b : β, W b * S b = ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * S₀ ω :=
    fun b => mul_div_cancel₀ _ (hfib_pos b).ne'
  refine ⟨fun k => ?_, fun c => ?_⟩
  · rw [hpart (fun ω => w ω * (v k (f ω) * S₀ ω * A (f ω))),
        hpart (fun ω => w ω * (v k (f ω) * S (f ω) * A (f ω)))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hlhs : ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * (v k (f ω) * S₀ ω * A (f ω)) =
        (v k b * A b) * ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * S₀ ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]; ring
    have hrhs : ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * (v k (f ω) * S (f ω) * A (f ω)) =
        (v k b * A b) * (W b * S b) := by
      dsimp [W]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      rw [(Finset.mem_filter.mp hω).2]; ring
    rw [hlhs, hrhs, hS_mul b]
  · rw [hpart (fun ω => w ω * (∑ k : κ, c k * v k (f ω) * S (f ω)) ^ 2),
        hpart (fun ω => w ω * (∑ k : κ, c k * v k (f ω) * S₀ ω) ^ 2)]
    refine Finset.sum_le_sum fun b _ => ?_
    set α := ∑ k : κ, c k * v k b
    have hL : ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b),
        w ω * (∑ k : κ, c k * v k (f ω) * S (f ω)) ^ 2 = α ^ 2 * (W b * (S b) ^ 2) := by
      dsimp [W]; rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hfb := (Finset.mem_filter.mp hω).2
      have hsum : ∑ k : κ, c k * v k (f ω) * S (f ω) = α * S b := by
        dsimp [α]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hfb]
      rw [hsum]; ring
    have hR : ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b),
        w ω * (∑ k : κ, c k * v k (f ω) * S₀ ω) ^ 2 =
        α ^ 2 * ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * (S₀ ω) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω hω => ?_
      have hfb := (Finset.mem_filter.mp hω).2
      have hsum : ∑ k : κ, c k * v k (f ω) * S₀ ω = α * S₀ ω := by
        dsimp [α]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => by rw [hfb]
      rw [hsum]; ring
    rw [hL, hR]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg α)

    have hvar : 0 ≤ ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * (S₀ ω - S b) ^ 2 :=
      Finset.sum_nonneg fun ω _ => mul_nonneg (hw ω) (sq_nonneg _)
    have hexp : ∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * (S₀ ω - S b) ^ 2 =
        (∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * (S₀ ω) ^ 2) -
        2 * S b * (∑ ω ∈ Finset.univ.filter (fun ω => f ω = b), w ω * S₀ ω) +
        (S b) ^ 2 * W b := by
      dsimp [W]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [hexp, ← hS_mul b] at hvar
    linarith

theorem invariant_gradient_equivariance_and_flow
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (U : E ≃ₗᵢ[ℝ] E) (Φ : E → ℝ) (gradΦ : E → E)
    (hinv : ∀ x, Φ (U x) = Φ x)
    (hgrad : ∀ x, HasFDerivAt Φ (innerSL ℝ (gradΦ x)) x) :
    (∀ x, gradΦ (U x) = U (gradΦ x)) ∧
    (∀ (x v : E) (γ : ℝ → E), γ 0 = x → HasDerivAt γ v 0 → (∀ t, Φ (γ t) = Φ x) →
      ⟪gradΦ x, v⟫_ℝ = 0) ∧
    (∀ (φ : ℝ → E) (t : ℝ), HasDerivAt φ (-gradΦ (φ t)) t →
      HasDerivAt (fun s => U (φ s)) (-gradΦ (U (φ t))) t) := by
  have heq : ∀ x, gradΦ (U x) = U (gradΦ x) := by
    intro x
    have hcomp : HasFDerivAt (fun y => Φ (U y))
        ((innerSL ℝ (gradΦ (U x))).comp U.toContinuousLinearEquiv.toContinuousLinearMap) x :=
      (hgrad (U x)).comp x U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hfun : (fun y => Φ (U y)) = Φ := funext hinv
    rw [hfun] at hcomp
    have huniq := hcomp.unique (hgrad x)

    have hinner : ∀ w : E, ⟪gradΦ (U x), w⟫_ℝ = ⟪U (gradΦ x), w⟫_ℝ := by
      intro w
      have hw := congrArg (fun L : E →L[ℝ] ℝ => L (U.symm w)) huniq
      simp only [ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
        ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, LinearIsometryEquiv.apply_symm_apply] at hw
      rw [hw]
      have := U.inner_map_map (gradΦ x) (U.symm w)
      simpa using this.symm
    have h0 : ⟪gradΦ (U x) - U (gradΦ x), gradΦ (U x) - U (gradΦ x)⟫_ℝ = 0 := by
      rw [inner_sub_left, hinner, sub_self]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  refine ⟨heq, ?_, ?_⟩
  · intro x v γ hγ0 hγd hconst
    have hgx : HasFDerivAt Φ (innerSL ℝ (gradΦ x)) (γ 0) := by rw [hγ0]; exact hgrad x
    have hcomp : HasDerivAt (fun t => Φ (γ t)) (innerSL ℝ (gradΦ x) v) 0 :=
      hgx.comp_hasDerivAt (0 : ℝ) hγd
    have hfun : (fun t => Φ (γ t)) = fun _ => Φ x := funext hconst
    rw [hfun] at hcomp
    have h0 := hcomp.unique (hasDerivAt_const (0 : ℝ) (Φ x))
    simpa [innerSL_apply_apply] using h0
  · intro φ t hφ
    have h1 : HasDerivAt (fun s => U (φ s)) (U (-gradΦ (φ t))) t :=
      U.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hφ
    exact h1.congr_deriv (by rw [map_neg, heq (φ t)])

theorem periodic_pin_projection_and_reflection
    {Y X : Type*} [Fintype Y] [Fintype X]
    (w : Y → X → ℝ) {Z : ℝ} (_hZ : 0 < Z)
    (hZ_half : ∀ y, 0 < ∑ x : X, w y x)
    (A : Y → X → ℂ) :
    let Z_half : Y → ℝ := fun y => ∑ x : X, w y x
    let F : Y → ℂ := fun y => ((Z_half y : ℂ)⁻¹) * ∑ x : X, (w y x : ℂ) * A y x
    let mu : Y → X → X → ℝ := fun y xp xm => (w y xp * w y xm) / Z
    (∀ g : Y → ℂ,
      ∑ y : Y, ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (g y) * A y xp) =
      ∑ y : Y, ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (g y) * F y)) ∧
    (∑ y : Y, ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (A y xm) * A y xp) =
      ∑ y : Y, ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * F y)) ∧
    (∀ R : Y → X → ℝ,
      ∑ y : Y, ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * ((R y xp : ℂ) + (R y xm : ℂ))) =
      2 * ∑ y : Y, ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (A y xp) * (R y xm : ℂ))) := by
  intro Z_half F mu
  have hF_sum : ∀ y : Y, ∑ x : X, (w y x : ℂ) * A y x = (Z_half y : ℂ) * F y := fun y => by
    dsimp [F]
    have hne : (Z_half y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hZ_half y).ne'
    rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hF_conj_sum : ∀ y : Y, ∑ x : X, (w y x : ℂ) * conj (A y x) = (Z_half y : ℂ) * conj (F y) := by
    intro y
    have h1 := congrArg (starRingEnd ℂ) (hF_sum y)
    simp only [map_sum, map_mul, Complex.conj_ofReal] at h1
    exact h1
  have hZh_c : ∀ y : Y, (Z_half y : ℂ) = ∑ x : X, (w y x : ℂ) := fun y => by
    dsimp [Z_half]; push_cast; rfl
  have hprod_sum : ∀ (c : ℂ) (f₁ f₂ : X → ℂ),
      c * ((∑ xp : X, f₁ xp) * (∑ xm : X, f₂ xm)) =
        ∑ xp : X, ∑ xm : X, c * (f₁ xp * f₂ xm) := fun c f₁ f₂ => by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun xp _ => Finset.mul_sum ..
  refine ⟨fun g => ?_, ?_, fun R => ?_⟩
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hlhs : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (g y) * A y xp) =
        ((Z : ℂ)⁻¹ * conj (g y)) * ((∑ xp : X, (w y xp : ℂ) * A y xp) * (Z_half y : ℂ)) := by
      rw [hZh_c y, hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    have hrhs : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (g y) * F y) =
        ((Z : ℂ)⁻¹ * conj (g y) * F y) * ((Z_half y : ℂ) * (Z_half y : ℂ)) := by
      rw [hZh_c y, hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    rw [hlhs, hrhs, hF_sum y]; ring
  · refine Finset.sum_congr rfl fun y _ => ?_
    have hlhs : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (A y xm) * A y xp) =
        (Z : ℂ)⁻¹ * ((∑ xp : X, (w y xp : ℂ) * A y xp) * (∑ xm : X, (w y xm : ℂ) * conj (A y xm))) := by
      rw [hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    have hrhs : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * F y) =
        ((Z : ℂ)⁻¹ * conj (F y) * F y) * ((Z_half y : ℂ) * (Z_half y : ℂ)) := by
      rw [hZh_c y, hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    rw [hlhs, hrhs, hF_sum y, hF_conj_sum y]; ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    set SR : ℂ := ∑ x : X, (w y x : ℂ) * (R y x : ℂ)
    have h1 : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * (R y xp : ℂ)) =
        ((Z : ℂ)⁻¹ * conj (F y)) * (SR * (Z_half y : ℂ)) := by
      rw [hZh_c y]; dsimp [SR]; rw [hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    have h2 : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * (R y xm : ℂ)) =
        ((Z : ℂ)⁻¹ * conj (F y)) * ((Z_half y : ℂ) * SR) := by
      rw [hZh_c y]; dsimp [SR]; rw [hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    have hsplit : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * ((R y xp : ℂ) + (R y xm : ℂ))) =
        (∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * (R y xp : ℂ))) +
        (∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (F y) * (R y xm : ℂ))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xp _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun xm _ => by ring
    have hrhs : ∑ xp : X, ∑ xm : X, (mu y xp xm : ℂ) * (conj (A y xp) * (R y xm : ℂ)) =
        (Z : ℂ)⁻¹ * ((∑ xp : X, (w y xp : ℂ) * conj (A y xp)) * SR) := by
      dsimp [SR]; rw [hprod_sum]
      refine Finset.sum_congr rfl fun xp _ => Finset.sum_congr rfl fun xm _ => ?_
      dsimp [mu]; push_cast; ring
    rw [hsplit, h1, h2, hrhs, hF_conj_sum y]; ring

theorem wilson_slab_boundary_projection
    {S_int Pins Ext : Type*} [Fintype Ext]
    (w_S : S_int → Pins → ℝ) (w_E : Pins → Ext → ℝ)
    (M : Pins → Ext → ℂ)
    (hwS_pos : ∀ s p, 0 < w_S s p)
    (_hZE_pos : ∀ p, 0 < ∑ e : Ext, w_E p e) :
    ∀ s p,
      (∑ e : Ext, ((w_S s p * w_E p e : ℝ) : ℂ) * M p e) /
        ((∑ e : Ext, w_S s p * w_E p e : ℝ) : ℂ) =
      (∑ e : Ext, (w_E p e : ℂ) * M p e) / ((∑ e : Ext, w_E p e : ℝ) : ℂ) := by
  intro s p
  have hnum : ∑ e : Ext, ((w_S s p * w_E p e : ℝ) : ℂ) * M p e =
      (w_S s p : ℂ) * ∑ e : Ext, (w_E p e : ℂ) * M p e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by push_cast; ring
  have hden : ((∑ e : Ext, w_S s p * w_E p e : ℝ) : ℂ) =
      (w_S s p : ℂ) * ((∑ e : Ext, w_E p e : ℝ) : ℂ) := by
    rw [← Finset.mul_sum]; push_cast; rfl
  rw [hnum, hden, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (hwS_pos s p).ne')]

theorem character_transfer_psd {Ω R A : Type*} [Fintype Ω] [Fintype R] [Fintype A]
    (w : Ω → ℝ) (c : R → ℝ) (hc : ∀ r, 0 ≤ c r) (Φ : R → A → Ω → ℝ) :
    let K : Ω → Ω → ℝ := fun x y => w x * (∑ r : R, c r * ∑ a : A, Φ r a x * Φ r a y) * w y
    (∀ x y, K x y = K y x) ∧
    (∀ f : Ω → ℝ, 0 ≤ ∑ x : Ω, ∑ y : Ω, f x * K x y * f y) ∧
    (∀ (f : Ω → ℝ) (lam : ℝ), (∃ x, f x ≠ 0) →
      (∀ x, ∑ y : Ω, K x y * f y = lam * f x) → 0 ≤ lam) := by
  intro K
  have hsymm : ∀ x y, K x y = K y x := fun x y => by
    dsimp [K]
    have hsum : ∑ r : R, c r * ∑ a : A, Φ r a x * Φ r a y =
        ∑ r : R, c r * ∑ a : A, Φ r a y * Φ r a x :=
      Finset.sum_congr rfl fun r _ => congrArg (c r * ·)
        (Finset.sum_congr rfl fun a _ => mul_comm _ _)
    rw [hsum]; ring
  have hpsd : ∀ f : Ω → ℝ, 0 ≤ ∑ x : Ω, ∑ y : Ω, f x * K x y * f y := by
    intro f
    have hrew : ∑ x : Ω, ∑ y : Ω, f x * K x y * f y =
        ∑ r : R, c r * ∑ a : A, (∑ x : Ω, f x * w x * Φ r a x) ^ 2 := by
      calc ∑ x : Ω, ∑ y : Ω, f x * K x y * f y
          = ∑ x : Ω, ∑ y : Ω, ∑ r : R, ∑ a : A,
              c r * ((f x * w x * Φ r a x) * (f y * w y * Φ r a y)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            dsimp [K]
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ x : Ω, ∑ r : R, ∑ y : Ω, ∑ a : A,
              c r * ((f x * w x * Φ r a x) * (f y * w y * Φ r a y)) :=
            Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ r : R, ∑ x : Ω, ∑ y : Ω, ∑ a : A,
              c r * ((f x * w x * Φ r a x) * (f y * w y * Φ r a y)) := Finset.sum_comm
        _ = ∑ r : R, c r * ∑ a : A, (∑ x : Ω, f x * w x * Φ r a x) ^ 2 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            calc ∑ x : Ω, ∑ y : Ω, ∑ a : A,
                    c r * ((f x * w x * Φ r a x) * (f y * w y * Φ r a y))
                = ∑ x : Ω, ∑ a : A, ∑ y : Ω,
                    c r * ((f x * w x * Φ r a x) * (f y * w y * Φ r a y)) :=
                  Finset.sum_congr rfl fun x _ => Finset.sum_comm
              _ = ∑ a : A, ∑ x : Ω, ∑ y : Ω,
                    c r * ((f x * w x * Φ r a x) * (f y * w y * Φ r a y)) := Finset.sum_comm
              _ = c r * ∑ a : A, (∑ x : Ω, f x * w x * Φ r a x) ^ 2 := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun x _ => ?_
                  rw [Finset.mul_sum]
    rw [hrew]
    exact Finset.sum_nonneg fun r _ =>
      mul_nonneg (hc r) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  refine ⟨hsymm, hpsd, fun f lam ⟨x₀, hx₀⟩ heig => ?_⟩
  have hnorm_pos : 0 < ∑ x : Ω, (f x) ^ 2 :=
    Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨x₀, Finset.mem_univ _, sq_pos_of_ne_zero hx₀⟩
  have hquad : ∑ x : Ω, ∑ y : Ω, f x * K x y * f y = lam * ∑ x : Ω, (f x) ^ 2 := by
    calc ∑ x : Ω, ∑ y : Ω, f x * K x y * f y
        = ∑ x : Ω, f x * ∑ y : Ω, K x y * f y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Ω, f x * (lam * f x) := Finset.sum_congr rfl fun x _ => by rw [heig x]
      _ = lam * ∑ x : Ω, (f x) ^ 2 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  have h0 := hpsd f
  rw [hquad] at h0
  nlinarith

theorem skew_tiled_and_mixed_trace_expansions {n : ℕ}
    (lam : Fin n → ℝ) (B A : Fin n → Fin n → ℂ)
    (hskew : ∀ i j, B j i = -B i j) :
    (∀ i, B i i = 0) ∧
    (∀ (J h : ℕ), 2 ≤ J →
      - ∑ l ∈ Finset.Icc 1 (J - 1),
          ∑ i : Fin n, ∑ j : Fin n,
            conj (B i j) * ((lam j : ℂ) ^ (2 * h * (l - 1))) * B j i *
              ((lam i : ℂ) ^ (2 * h * (J - l - 1))) =
      2 * ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        (conj (B i j) * B i j) *
          ∑ l ∈ Finset.range (J - 1),
            ((lam i : ℂ) ^ (2 * h * (J - 2 - l))) * ((lam j : ℂ) ^ (2 * h * l))) ∧
    (∀ (a c : ℕ),
      ∑ i : Fin n, ∑ j : Fin n,
        conj (B i j) * ((lam j : ℂ) ^ a) * A j i * ((lam i : ℂ) ^ c) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
        conj (B i j) *
          (((lam i : ℂ) ^ c) * ((lam j : ℂ) ^ a) * A j i -
           ((lam j : ℂ) ^ c) * ((lam i : ℂ) ^ a) * A i j)) := by
  have hdiag : ∀ i, B i i = 0 := fun i => by
    have h := hskew i i
    have h2 : B i i + B i i = 0 := by linear_combination h
    have h2' : (2 : ℂ) * B i i = 0 := by linear_combination h2
    exact (mul_eq_zero.mp h2').resolve_left (by norm_num)

  have hsplit_pair : ∀ F : Fin n → Fin n → ℂ, (∀ i, F i i = 0) →
      ∑ i : Fin n, ∑ j : Fin n, F i j =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), (F i j + F j i) := by
    intro F hF0
    have htri : ∀ i : Fin n, ∑ j : Fin n, F i j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F i j) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), F i j) := by
      intro i
      have h1 : ∀ j : Fin n, F i j =
          (if i < j then F i j else 0) + (if j < i then F i j else 0) := fun j => by
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hF0 i]
        · simp [hgt, not_lt.mpr hgt.le]
      rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter]
    simp_rw [htri, Finset.sum_add_distrib]

    have hswap : ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => j < i), F i j =
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), F j i := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
    rw [hswap, ← Finset.sum_add_distrib]
  refine ⟨hdiag, fun J h hJ => ?_, fun a c => ?_⟩
  ·
    have hneg : - ∑ l ∈ Finset.Icc 1 (J - 1),
        ∑ i : Fin n, ∑ j : Fin n,
          conj (B i j) * ((lam j : ℂ) ^ (2 * h * (l - 1))) * B j i *
            ((lam i : ℂ) ^ (2 * h * (J - l - 1))) =
        ∑ i : Fin n, ∑ j : Fin n,
          (conj (B i j) * B i j) *
            ∑ l ∈ Finset.range (J - 1),
              ((lam i : ℂ) ^ (2 * h * (J - 2 - l))) * ((lam j : ℂ) ^ (2 * h * l)) := by
      rw [← Finset.sum_neg_distrib]
      have hreidx : ∑ l ∈ Finset.Icc 1 (J - 1),
          - ∑ i : Fin n, ∑ j : Fin n,
              conj (B i j) * ((lam j : ℂ) ^ (2 * h * (l - 1))) * B j i *
                ((lam i : ℂ) ^ (2 * h * (J - l - 1))) =
          ∑ l ∈ Finset.range (J - 1),
            ∑ i : Fin n, ∑ j : Fin n,
              (conj (B i j) * B i j) *
                (((lam i : ℂ) ^ (2 * h * (J - 2 - l))) * ((lam j : ℂ) ^ (2 * h * l))) := by
        refine Finset.sum_nbij' (fun l => l - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
        · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega
        · intro l hl; rw [Finset.mem_Icc] at hl; omega
        · intro k _; omega
        · intro l hl
          rw [Finset.mem_Icc] at hl
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hskew i j, show J - l - 1 = J - 2 - (l - 1) by omega]
          ring
      rw [hreidx, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum ..).symm
    rw [hneg]

    rw [hsplit_pair _ (fun i => by simp [hdiag i])]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hBsym : conj (B j i) * B j i = conj (B i j) * B i j := by
      rw [hskew i j, map_neg]; ring
    have hSsym : ∑ l ∈ Finset.range (J - 1),
        ((lam j : ℂ) ^ (2 * h * (J - 2 - l))) * ((lam i : ℂ) ^ (2 * h * l)) =
        ∑ l ∈ Finset.range (J - 1),
          ((lam i : ℂ) ^ (2 * h * (J - 2 - l))) * ((lam j : ℂ) ^ (2 * h * l)) := by
      refine Finset.sum_nbij' (fun l => J - 2 - l) (fun l => J - 2 - l) ?_ ?_ ?_ ?_ ?_
      · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
      · intro l hl; rw [Finset.mem_range] at hl ⊢; omega
      · intro l hl; rw [Finset.mem_range] at hl; omega
      · intro l hl; rw [Finset.mem_range] at hl; omega
      · intro l hl; rw [Finset.mem_range] at hl
        rw [show J - 2 - (J - 2 - l) = l by omega, mul_comm]
    rw [hBsym, hSsym]; ring
  ·
    rw [hsplit_pair _ (fun i => by simp [hdiag i])]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hskew i j, map_neg]; ring

theorem interpolation_nearly_linear_rate
    {ε D s v err c_v C_g C_p C_t : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (hD : 2 ≤ D) (hs : 1 ≤ s)
    (hcv : 0 < c_v) (hCg : 0 ≤ C_g) (hCp : 0 ≤ C_p) (hCt : 0 ≤ C_t)
    (hv : c_v * D ^ (1 - ε / 2) ≤ v)
    (herr : err ≤ C_g * (2 * s / v) + C_p * (s * Real.log D / D) + C_t * D ^ (-3 : ℝ)) :
    err ≤ (2 * C_g / c_v + C_p * (2 / ε) + C_t) * s * D ^ (-1 + ε) := by
  have hD_pos : 0 < D := by linarith
  have hD_ge1 : 1 ≤ D := by linarith
  have hv_pos : 0 < v := lt_of_lt_of_le (mul_pos hcv (Real.rpow_pos_of_pos hD_pos _)) hv

  have h1 : C_g * (2 * s / v) ≤ (2 * C_g / c_v) * s * D ^ (-1 + ε) := by
    have hrpow_le : D ^ (-1 + ε / 2) ≤ D ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
    have hinv : (D ^ (1 - ε / 2))⁻¹ = D ^ (-1 + ε / 2) := by
      rw [← Real.rpow_neg hD_pos.le]; congr 1; ring
    have hv_inv : 1 / v ≤ c_v⁻¹ * D ^ (-1 + ε / 2) := by
      rw [one_div, ← hinv, ← mul_inv]
      exact inv_anti₀ (mul_pos hcv (Real.rpow_pos_of_pos hD_pos _)) hv
    have hmul : 2 * s / v ≤ (2 / c_v) * s * D ^ (-1 + ε) := by
      calc 2 * s / v = (2 * s) * (1 / v) := by ring
        _ ≤ (2 * s) * (c_v⁻¹ * D ^ (-1 + ε / 2)) :=
            mul_le_mul_of_nonneg_left hv_inv (by positivity)
        _ ≤ (2 * s) * (c_v⁻¹ * D ^ (-1 + ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrpow_le (by positivity)) (by positivity)
        _ = (2 / c_v) * s * D ^ (-1 + ε) := by rw [div_eq_mul_inv]; ring
    calc C_g * (2 * s / v)
        ≤ C_g * ((2 / c_v) * s * D ^ (-1 + ε)) := mul_le_mul_of_nonneg_left hmul hCg
      _ = (2 * C_g / c_v) * s * D ^ (-1 + ε) := by ring

  have h2 : C_p * (s * Real.log D / D) ≤ (C_p * (2 / ε)) * s * D ^ (-1 + ε) := by
    have hlog_le : Real.log D ≤ (2 / ε) * D ^ ε := by
      have hε_pos : 0 < ε / 2 := by linarith
      have hexp : (ε / 2) * Real.log D ≤ D ^ (ε / 2) := by
        have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hD_pos (ε / 2))
        rw [Real.log_rpow hD_pos] at h
        linarith
      have hmono : D ^ (ε / 2) ≤ D ^ ε := Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
      have hcomb : (ε / 2) * Real.log D ≤ D ^ ε := hexp.trans hmono
      have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : (0 : ℝ) ≤ 2 / ε)
      have hcan : (2 / ε) * ((ε / 2) * Real.log D) = Real.log D := by field_simp [hε0.ne']
      linarith
    have hD_inv : D ^ ε / D = D ^ (-1 + ε) := by
      rw [div_eq_mul_inv, show D⁻¹ = D ^ (-1 : ℝ) by rw [Real.rpow_neg_one],
        ← Real.rpow_add hD_pos]; congr 1; ring
    have hstep : s * Real.log D / D ≤ (2 / ε) * s * D ^ (-1 + ε) := by
      calc s * Real.log D / D
          ≤ s * ((2 / ε) * D ^ ε) / D :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_le (by linarith)) hD_pos.le
        _ = (2 / ε) * s * (D ^ ε / D) := by ring
        _ = (2 / ε) * s * D ^ (-1 + ε) := by rw [hD_inv]
    calc C_p * (s * Real.log D / D)
        ≤ C_p * ((2 / ε) * s * D ^ (-1 + ε)) := mul_le_mul_of_nonneg_left hstep hCp
      _ = (C_p * (2 / ε)) * s * D ^ (-1 + ε) := by ring

  have h3 : C_t * D ^ (-3 : ℝ) ≤ C_t * s * D ^ (-1 + ε) := by
    have hrpow : D ^ (-3 : ℝ) ≤ D ^ (-1 + ε) :=
      Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith)
    have hs1 : D ^ (-1 + ε) ≤ s * D ^ (-1 + ε) := by
      have := mul_le_mul_of_nonneg_right hs (Real.rpow_pos_of_pos hD_pos (-1 + ε)).le
      linarith
    calc C_t * D ^ (-3 : ℝ)
        ≤ C_t * (s * D ^ (-1 + ε)) := mul_le_mul_of_nonneg_left (hrpow.trans hs1) hCt
      _ = C_t * s * D ^ (-1 + ε) := by ring
  linarith

end YMMassGap.StressWilsonBridge
