module

public import SU2U1Separation.Certificate
public import MassGap.VolumeGap.Statement

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open scoped Classical BigOperators RealInnerProductSpace
open Real Finset YMMassGap.ClayTrack YMMassGap.MultiscalePolymer YMMassGap.VolumeGap

namespace Results.YMFrontierPush.FiniteKRG

section TwoScaleRG

structure ObservableSpace.{u} where
  Obs : Type u
  Var : Obs → ℝ
  Dir : Obs → ℝ

lemma poincare_of_obsSpace_eq.{u} {S₀ S₁ : ObservableSpace.{u}} (h : S₀ = S₁) {M : ℝ}
    (hp : ∀ f : S₀.Obs, S₀.Var f ≤ M * S₀.Dir f) :
    ∀ f : S₁.Obs, S₁.Var f ≤ M * S₁.Dir f := by
  subst h
  exact hp

structure TwoScaleRGStep.{u} (fine coarse : ObservableSpace.{u}) where
  P : fine.Obs → coarse.Obs
  condVar : fine.Obs → ℝ
  θ : ℝ
  γ_fluct : ℝ
  θ_pos : 0 < θ
  γ_fluct_pos : 0 < γ_fluct
  var_decomp : ∀ f : fine.Obs, fine.Var f ≤ coarse.Var (P f) + condVar f
  fluct_gap : ∀ f : fine.Obs, condVar f ≤ (1 / γ_fluct) * fine.Dir f
  dirichlet_distort : ∀ f : fine.Obs, coarse.Dir (P f) ≤ θ * fine.Dir f

theorem one_step_two_scale_poincare.{u} {fine coarse : ObservableSpace.{u}}
    (step : TwoScaleRGStep fine coarse) {γ_coarse : ℝ} (hγ : 0 < γ_coarse)
    (hcoarse : ∀ g : coarse.Obs, coarse.Var g ≤ (1 / γ_coarse) * coarse.Dir g) :
    let γ_fine : ℝ := (step.θ / γ_coarse + 1 / step.γ_fluct)⁻¹
    0 < γ_fine ∧
    (∀ f : fine.Obs, fine.Var f ≤ (step.θ / γ_coarse + 1 / step.γ_fluct) * fine.Dir f) ∧
    (∀ f : fine.Obs, fine.Var f ≤ (1 / γ_fine) * fine.Dir f) := by
  intro γ_fine
  have hsum_pos : 0 < step.θ / γ_coarse + 1 / step.γ_fluct :=
    add_pos (div_pos step.θ_pos hγ) (div_pos one_pos step.γ_fluct_pos)
  have hγ_fine_pos : 0 < γ_fine := inv_pos.mpr hsum_pos
  have hbound : ∀ f : fine.Obs,
      fine.Var f ≤ (step.θ / γ_coarse + 1 / step.γ_fluct) * fine.Dir f := fun f => by
    have h1 := step.var_decomp f
    have h2 := hcoarse (step.P f)
    have h3 := step.fluct_gap f
    have h4 := step.dirichlet_distort f
    have hinv_nn : 0 ≤ 1 / γ_coarse := div_nonneg zero_le_one hγ.le
    have h5 : (1 / γ_coarse) * coarse.Dir (step.P f) ≤
        (1 / γ_coarse) * (step.θ * fine.Dir f) :=
      mul_le_mul_of_nonneg_left h4 hinv_nn
    calc fine.Var f
        ≤ coarse.Var (step.P f) + step.condVar f := h1
      _ ≤ (1 / γ_coarse) * coarse.Dir (step.P f) + (1 / step.γ_fluct) * fine.Dir f :=
          add_le_add h2 h3
      _ ≤ (1 / γ_coarse) * (step.θ * fine.Dir f) + (1 / step.γ_fluct) * fine.Dir f :=
          add_le_add h5 le_rfl
      _ = (step.θ / γ_coarse + 1 / step.γ_fluct) * fine.Dir f := by ring
  refine ⟨hγ_fine_pos, hbound, fun f => ?_⟩
  have hinv_eq : 1 / γ_fine = step.θ / γ_coarse + 1 / step.γ_fluct := by
    simp only [γ_fine, one_div, inv_inv]
  rw [hinv_eq]
  exact hbound f

def invGapSum (K : ℕ) (θ γ_fluct : Fin K → ℝ) (γ_K : ℝ) : ℝ :=
  (∏ j : Fin K, θ j) / γ_K +
    ∑ j : Fin K, (∏ i ∈ Finset.univ.filter (· < j), θ i) / γ_fluct j

lemma invGapSum_zero (θ γ_fluct : Fin 0 → ℝ) (γ_0 : ℝ) :
    invGapSum 0 θ γ_fluct γ_0 = 1 / γ_0 := by
  simp [invGapSum]

lemma filter_lt_succ_eq_insert {K : ℕ} (j : Fin K) :
    Finset.univ.filter (fun i : Fin (K + 1) => i < j.succ) =
      insert 0 ((Finset.univ.filter (fun i : Fin K => i < j)).map
        ⟨Fin.succ, Fin.succ_injective K⟩) := by
  ext x
  refine Fin.cases ?_ ?_ x
  · simp [Fin.succ_pos]
  · intro i
    simp [Fin.succ_lt_succ_iff]

lemma invGapSum_succ (K : ℕ) (θ γ_fluct : Fin (K + 1) → ℝ) (γ_K : ℝ) :
    invGapSum (K + 1) θ γ_fluct γ_K =
      θ 0 * invGapSum K (fun j => θ j.succ) (fun j => γ_fluct j.succ) γ_K + 1 / γ_fluct 0 := by
  unfold invGapSum
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  have hzero_filt : Finset.univ.filter (fun i : Fin (K + 1) => i < (0 : Fin (K + 1))) = ∅ := by
    ext i
    simp
  rw [hzero_filt, Finset.prod_empty]
  have hsucc_sum :
      ∑ j : Fin K,
        (∏ i ∈ Finset.univ.filter (fun i : Fin (K + 1) => i < j.succ), θ i) / γ_fluct j.succ =
      θ 0 * ∑ j : Fin K,
        (∏ i ∈ Finset.univ.filter (fun i : Fin K => i < j), θ i.succ) / γ_fluct j.succ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [filter_lt_succ_eq_insert j]
    have hnotmem : (0 : Fin (K + 1)) ∉
        (Finset.univ.filter (fun i : Fin K => i < j)).map ⟨Fin.succ, Fin.succ_injective K⟩ := by
      simp
    rw [Finset.prod_insert hnotmem, Finset.prod_map]
    change (θ 0 * ∏ i ∈ Finset.univ.filter (fun i : Fin K => i < j), θ i.succ) / γ_fluct j.succ =
      θ 0 * ((∏ i ∈ Finset.univ.filter (fun i : Fin K => i < j), θ i.succ) / γ_fluct j.succ)
    ring
  rw [hsucc_sum]
  ring

private lemma prod_le_prod_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

lemma invGapSum_pos {K : ℕ} {θ γ_fluct : Fin K → ℝ} {γ_K : ℝ}
    (hθ : ∀ j : Fin K, 0 < θ j) (hγf : ∀ j : Fin K, 0 < γ_fluct j) (hγK : 0 < γ_K) :
    0 < invGapSum K θ γ_fluct γ_K := by
  unfold invGapSum
  have h1 : 0 < (∏ j : Fin K, θ j) / γ_K :=
    div_pos (Finset.prod_pos fun j _ => hθ j) hγK
  have h2 : 0 ≤ ∑ j : Fin K, (∏ i ∈ Finset.univ.filter (· < j), θ i) / γ_fluct j :=
    Finset.sum_nonneg fun j _ =>
      div_nonneg (Finset.prod_nonneg fun i _ => (hθ i).le) (hγf j).le
  linarith

lemma invGapSum_mono {K : ℕ} {θ₁ θ₂ γ_f₁ γ_f₂ : Fin K → ℝ} {γ_K₁ γ_K₂ : ℝ}
    (hθ₁_pos : ∀ j : Fin K, 0 < θ₁ j) (hθ_le : ∀ j : Fin K, θ₁ j ≤ θ₂ j)
    (hγf₂_pos : ∀ j : Fin K, 0 < γ_f₂ j) (hγf_le : ∀ j : Fin K, γ_f₂ j ≤ γ_f₁ j)
    (hγK₂_pos : 0 < γ_K₂) (hγK_le : γ_K₂ ≤ γ_K₁) :
    invGapSum K θ₁ γ_f₁ γ_K₁ ≤ invGapSum K θ₂ γ_f₂ γ_K₂ := by
  unfold invGapSum
  have hprod_all : ∏ j : Fin K, θ₁ j ≤ ∏ j : Fin K, θ₂ j :=
    prod_le_prod_of_nonneg Finset.univ (fun j _ => (hθ₁_pos j).le) (fun j _ => hθ_le j)
  have hprod_all_nn : 0 ≤ ∏ j : Fin K, θ₂ j :=
    Finset.prod_nonneg fun j _ => (lt_of_lt_of_le (hθ₁_pos j) (hθ_le j)).le
  have hterm1 : (∏ j : Fin K, θ₁ j) / γ_K₁ ≤ (∏ j : Fin K, θ₂ j) / γ_K₂ :=
    div_le_div₀ hprod_all_nn hprod_all hγK₂_pos hγK_le
  have hterm2 :
      ∑ j : Fin K, (∏ i ∈ Finset.univ.filter (· < j), θ₁ i) / γ_f₁ j ≤
      ∑ j : Fin K, (∏ i ∈ Finset.univ.filter (· < j), θ₂ i) / γ_f₂ j := by
    refine Finset.sum_le_sum fun j _ => ?_
    have hp : ∏ i ∈ Finset.univ.filter (· < j), θ₁ i ≤
        ∏ i ∈ Finset.univ.filter (· < j), θ₂ i :=
      prod_le_prod_of_nonneg (Finset.univ.filter (· < j))
        (fun i _ => (hθ₁_pos i).le) (fun i _ => hθ_le i)
    have hp_nn : 0 ≤ ∏ i ∈ Finset.univ.filter (· < j), θ₂ i :=
      Finset.prod_nonneg fun i _ => (lt_of_lt_of_le (hθ₁_pos i) (hθ_le i)).le
    exact div_le_div₀ hp_nn hp (hγf₂_pos j) (hγf_le j)
  exact add_le_add hterm1 hterm2

structure FiniteKRGChain.{u} (K : ℕ) where
  scale : Fin (K + 1) → ObservableSpace.{u}
  step : ∀ j : Fin K, TwoScaleRGStep (scale j.castSucc) (scale j.succ)
  γ_K : ℝ
  γ_K_pos : 0 < γ_K
  ir_poincare : ∀ g : (scale (Fin.last K)).Obs,
    (scale (Fin.last K)).Var g ≤ (1 / γ_K) * (scale (Fin.last K)).Dir g

def FiniteKRGChain.θ.{u} {K : ℕ} (C : FiniteKRGChain.{u} K) : Fin K → ℝ :=
  fun j => (C.step j).θ

def FiniteKRGChain.γ_fluct.{u} {K : ℕ} (C : FiniteKRGChain.{u} K) : Fin K → ℝ :=
  fun j => (C.step j).γ_fluct

def FiniteKRGChain.gap0.{u} {K : ℕ} (C : FiniteKRGChain.{u} K) : ℝ :=
  (invGapSum K C.θ C.γ_fluct C.γ_K)⁻¹

def FiniteKRGChain.tail.{u} {K : ℕ} (C : FiniteKRGChain.{u} (K + 1)) : FiniteKRGChain.{u} K where
  scale := fun i => C.scale i.succ
  step := fun j => C.step j.succ
  γ_K := C.γ_K
  γ_K_pos := C.γ_K_pos
  ir_poincare := C.ir_poincare

theorem finite_k_rg_inverse_gap_bound.{u} :
    ∀ (K : ℕ) (C : FiniteKRGChain.{u} K),
      0 < invGapSum K C.θ C.γ_fluct C.γ_K ∧
      0 < C.gap0 ∧
      (∀ f : (C.scale 0).Obs,
        (C.scale 0).Var f ≤ invGapSum K C.θ C.γ_fluct C.γ_K * (C.scale 0).Dir f) ∧
      (∀ f : (C.scale 0).Obs,
        (C.scale 0).Var f ≤ (1 / C.gap0) * (C.scale 0).Dir f)
  | 0, C => by
    have hpos : 0 < invGapSum 0 C.θ C.γ_fluct C.γ_K := by
      rw [invGapSum_zero]
      exact div_pos one_pos C.γ_K_pos
    have hgap_pos : 0 < C.gap0 := inv_pos.mpr hpos
    have hbd : ∀ f : (C.scale 0).Obs,
        (C.scale 0).Var f ≤ invGapSum 0 C.θ C.γ_fluct C.γ_K * (C.scale 0).Dir f := by
      rw [invGapSum_zero]
      exact C.ir_poincare
    refine ⟨hpos, hgap_pos, hbd, fun f => ?_⟩
    simpa [FiniteKRGChain.gap0, one_div, inv_inv] using hbd f
  | K + 1, C => by
    have ih := finite_k_rg_inverse_gap_bound K C.tail
    have hstep := one_step_two_scale_poincare (C.step 0) ih.2.1 ih.2.2.2
    have hθ_tail : C.tail.θ = fun j => C.θ j.succ := rfl
    have hγf_tail : C.tail.γ_fluct = fun j => C.γ_fluct j.succ := rfl
    have hrec :
        (C.step 0).θ / C.tail.gap0 + 1 / (C.step 0).γ_fluct =
        invGapSum (K + 1) C.θ C.γ_fluct C.γ_K := by
      rw [invGapSum_succ, ← hθ_tail, ← hγf_tail]
      change C.θ 0 / (invGapSum K C.tail.θ C.tail.γ_fluct C.γ_K)⁻¹ + 1 / C.γ_fluct 0 = _
      rw [div_inv_eq_mul]
    have hpos : 0 < invGapSum (K + 1) C.θ C.γ_fluct C.γ_K := by
      rw [← hrec]
      exact add_pos (div_pos (C.step 0).θ_pos ih.2.1) (div_pos one_pos (C.step 0).γ_fluct_pos)
    have hgap_pos : 0 < C.gap0 := inv_pos.mpr hpos
    have hbd : ∀ f : (C.scale 0).Obs,
        (C.scale 0).Var f ≤ invGapSum (K + 1) C.θ C.γ_fluct C.γ_K * (C.scale 0).Dir f := by
      intro f
      rw [← hrec]
      exact hstep.2.1 f
    refine ⟨hpos, hgap_pos, hbd, fun f => ?_⟩
    simpa [FiniteKRGChain.gap0, one_div, inv_inv] using hbd f

theorem finite_k_rg_volume_uniform_gap.{u, v} {ι : Type v} (K : ℕ)
    (C : ι → FiniteKRGChain.{u} K) {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR)
    (hθ_le : ∀ (L : ι) (j : Fin K), (C L).θ j ≤ θ_max)
    (hγf_ge : ∀ (L : ι) (j : Fin K), γ_f ≤ (C L).γ_fluct j)
    (hγIR_ge : ∀ L : ι, γ_IR ≤ (C L).γ_K) :
    let γ_unif : ℝ := (invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR)⁻¹
    0 < γ_unif ∧
    (∀ L : ι, γ_unif ≤ (C L).gap0) ∧
    (∀ (L : ι) (f : ((C L).scale 0).Obs), 0 ≤ ((C L).scale 0).Dir f →
      ((C L).scale 0).Var f ≤ (1 / γ_unif) * ((C L).scale 0).Dir f) := by
  intro γ_unif
  have hsum_unif_pos : 0 < invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR :=
    invGapSum_pos (fun _ => hθ_max) (fun _ => hγ_f) hγ_IR
  have hγ_unif_pos : 0 < γ_unif := inv_pos.mpr hsum_unif_pos
  have hsum_le : ∀ L : ι,
      invGapSum K (C L).θ (C L).γ_fluct (C L).γ_K ≤
        invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR := fun L =>
    invGapSum_mono
      (fun j => ((C L).step j).θ_pos) (hθ_le L)
      (fun _ => hγ_f) (hγf_ge L)
      hγ_IR (hγIR_ge L)
  have hgap_ge : ∀ L : ι, γ_unif ≤ (C L).gap0 := fun L => by
    have hL_pos : 0 < invGapSum K (C L).θ (C L).γ_fluct (C L).γ_K :=
      (finite_k_rg_inverse_gap_bound K (C L)).1
    exact inv_anti₀ hL_pos (hsum_le L)
  refine ⟨hγ_unif_pos, hgap_ge, fun L f hDir => ?_⟩
  have hL := (finite_k_rg_inverse_gap_bound K (C L)).2.2.1 f
  have hinv_eq : 1 / γ_unif = invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR := by
    simp only [γ_unif, one_div, inv_inv]
  rw [hinv_eq]
  exact hL.trans (mul_le_mul_of_nonneg_right (hsum_le L) hDir)

theorem finite_k_no_theta_lt_4_wall.{u, v} {ι : Type v} (K : ℕ)
    (C : ι → FiniteKRGChain.{u} K) {γ_f γ_IR : ℝ}
    (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR)
    (hθ_le : ∀ (L : ι) (j : Fin K), (C L).θ j ≤ 100)
    (hγf_ge : ∀ (L : ι) (j : Fin K), γ_f ≤ (C L).γ_fluct j)
    (hγIR_ge : ∀ L : ι, γ_IR ≤ (C L).γ_K) :
    let γ_unif : ℝ := (invGapSum K (fun _ => (100 : ℝ)) (fun _ => γ_f) γ_IR)⁻¹
    0 < γ_unif ∧ ∀ L : ι, γ_unif ≤ (C L).gap0 := by
  have h := finite_k_rg_volume_uniform_gap K C (θ_max := 100) (by norm_num) hγ_f hγ_IR
    hθ_le hγf_ge hγIR_ge
  exact ⟨h.1, h.2.1⟩

theorem rg_gap_explicit_K1.{u} (C : FiniteKRGChain.{u} 1) :
    invGapSum 1 C.θ C.γ_fluct C.γ_K = C.θ 0 / C.γ_K + 1 / C.γ_fluct 0 ∧
    C.gap0 = (C.θ 0 / C.γ_K + 1 / C.γ_fluct 0)⁻¹ ∧
    0 < C.gap0 ∧
    (∀ f : (C.scale 0).Obs,
      (C.scale 0).Var f ≤ (C.θ 0 / C.γ_K + 1 / C.γ_fluct 0) * (C.scale 0).Dir f) := by
  have heq : invGapSum 1 C.θ C.γ_fluct C.γ_K = C.θ 0 / C.γ_K + 1 / C.γ_fluct 0 := by
    rw [invGapSum_succ, invGapSum_zero]
    ring
  have hmain := finite_k_rg_inverse_gap_bound 1 C
  refine ⟨heq, by rw [FiniteKRGChain.gap0, heq], hmain.2.1, fun f => ?_⟩
  rw [← heq]
  exact hmain.2.2.1 f

theorem rg_gap_explicit_K2.{u} (C : FiniteKRGChain.{u} 2) :
    invGapSum 2 C.θ C.γ_fluct C.γ_K =
      (C.θ 0 * C.θ 1) / C.γ_K + C.θ 0 / C.γ_fluct 1 + 1 / C.γ_fluct 0 ∧
    C.gap0 = ((C.θ 0 * C.θ 1) / C.γ_K + C.θ 0 / C.γ_fluct 1 + 1 / C.γ_fluct 0)⁻¹ ∧
    0 < C.gap0 ∧
    (∀ f : (C.scale 0).Obs,
      (C.scale 0).Var f ≤
        ((C.θ 0 * C.θ 1) / C.γ_K + C.θ 0 / C.γ_fluct 1 + 1 / C.γ_fluct 0) *
          (C.scale 0).Dir f) := by
  have heq : invGapSum 2 C.θ C.γ_fluct C.γ_K =
      (C.θ 0 * C.θ 1) / C.γ_K + C.θ 0 / C.γ_fluct 1 + 1 / C.γ_fluct 0 := by
    rw [invGapSum_succ, invGapSum_succ, invGapSum_zero]
    change C.θ 0 * (C.θ 1 * (1 / C.γ_K) + 1 / C.γ_fluct 1) + 1 / C.γ_fluct 0 = _
    ring
  have hmain := finite_k_rg_inverse_gap_bound 2 C
  refine ⟨heq, by rw [FiniteKRGChain.gap0, heq], hmain.2.1, fun f => ?_⟩
  rw [← heq]
  exact hmain.2.2.1 f

lemma invGapSum_const (K : ℕ) (θ γ_f γ_IR : ℝ) :
    invGapSum K (fun _ => θ) (fun _ => γ_f) γ_IR =
      θ ^ K / γ_IR + (∑ m ∈ Finset.range K, θ ^ m) / γ_f := by
  induction K with
  | zero =>
    rw [invGapSum_zero]
    simp
  | succ K ih =>
    rw [invGapSum_succ, ih, Finset.sum_range_succ']
    have hmul : θ * ∑ m ∈ Finset.range K, θ ^ m = ∑ m ∈ Finset.range K, θ ^ (m + 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [pow_succ']
    rw [← hmul, pow_zero, pow_succ']
    ring

theorem rg_gap_uniform_geom (K : ℕ) (θ γ_f γ_IR : ℝ) :
    (θ ≠ 1 →
      (invGapSum K (fun _ => θ) (fun _ => γ_f) γ_IR)⁻¹ =
        (θ ^ K / γ_IR + ((θ ^ K - 1) / (θ - 1)) / γ_f)⁻¹) ∧
    (θ = 1 →
      (invGapSum K (fun _ => θ) (fun _ => γ_f) γ_IR)⁻¹ =
        (1 / γ_IR + (K : ℝ) / γ_f)⁻¹) := by
  constructor
  · intro hne
    rw [invGapSum_const, geom_sum_eq hne K]
  · intro h1
    subst h1
    rw [invGapSum_const]
    simp

end TwoScaleRG

section IRPerturbationBasin

theorem rg_endpoint_perturbed_kp_of_slack
    {V Γ : Type*} [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U : Finset Γ) (w₀ w_pert : Γ → ℂ)
    (τ : V → SU2Separation.VertType) {c4 c3 c2 a_kp ρ_max ε_nl : ℝ}
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2)
    (ha : 0 < a_kp) (hρ_pos : 0 < ρ_max) (hρ_lt : ρ_max < 1)
    (hε : 0 ≤ ε_nl) (hprod : (1 + ε_nl) * ρ_max ≤ 1)
    (hne : ∀ γ ∈ U, (supp γ).Nonempty)
    (hpert : ∀ γ ∈ U, ‖w_pert γ‖ ≤ (1 + ε_nl) * ‖w₀ γ‖)
    (hcontract : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w₀ γ‖ * Real.exp (∑ y ∈ supp γ, (SU2Separation.typedCredit c4 c3 c2 (τ y) + a_kp)) ≤
        ρ_max * (Real.exp (SU2Separation.typedCredit c4 c3 c2 (τ x)) - 1)) :
    let cV : V → ℝ := fun x => SU2Separation.typedCredit c4 c3 c2 (τ x)
    let w_a : Γ → ℂ := fun γ => ((Real.exp (a_kp * ((supp γ).card : ℝ)) : ℝ) : ℂ) * w_pert γ
    KPCond supp U w_a cV ∧
    KPCond supp U w_pert cV ∧
    (∀ Λ ⊆ U, polymerZ (overlap supp) w_a Λ ≠ 0 ∧ polymerZ (overlap supp) w_pert Λ ≠ 0) ∧
    (∀ Λ ⊆ U, ∀ A : Finset V,
      ‖polymerZ (overlap supp) w_a (avoid supp Λ A) / polymerZ (overlap supp) w_a Λ‖ ≤
        Real.exp (∑ y ∈ A, cV y)) ∧
    (∀ (x : V) (R : ℕ),
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
        ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y) ≤
        (Real.exp (cV x) - 1) * Real.exp (-(a_kp * (R : ℝ)))) ∧
    (0 < ρ_max⁻¹ - 1 ∧ ε_nl ≤ ρ_max⁻¹ - 1) := by
  intro cV w_a
  have hKP_a : KPCond supp U w_a cV :=
    SU2Separation.typed_credit_slack_stability supp U w₀ w_pert τ
      hc4 hc3 hc2 ha hε hprod hne hpert hcontract
  have hKP_pert : KPCond supp U w_pert cV := by
    refine hKP_a.mono_weight fun γ _ => ?_
    dsimp only [w_a]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hge1 : (1 : ℝ) ≤ Real.exp (a_kp * ((supp γ).card : ℝ)) :=
      Real.one_le_exp (mul_nonneg ha.le (Nat.cast_nonneg _))
    exact le_mul_of_one_le_left (norm_nonneg _) hge1
  have hdecay : ∀ (x : V) (R : ℕ),
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
        ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y) ≤
        (Real.exp (cV x) - 1) * Real.exp (-(a_kp * (R : ℝ))) := by
    intro x R
    have hmul :
        Real.exp (a_kp * (R : ℝ)) *
          ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
            ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y) ≤
        Real.exp (cV x) - 1 := by
      rw [Finset.mul_sum]
      calc ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
              Real.exp (a_kp * (R : ℝ)) * (‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y))
          ≤ ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
              ‖w_a γ‖ * Real.exp (∑ y ∈ supp γ, cV y) := by
            refine Finset.sum_le_sum fun γ hγ => ?_
            have hR : (R : ℝ) ≤ ((supp γ).card : ℝ) :=
              Nat.cast_le.mpr (Finset.mem_filter.mp hγ).2.2
            have hexp : Real.exp (a_kp * (R : ℝ)) ≤
                Real.exp (a_kp * ((supp γ).card : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR ha.le)
            dsimp only [w_a]
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc]
            exact mul_le_mul_of_nonneg_right hexp (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
        _ ≤ ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
              ‖w_a γ‖ * Real.exp (∑ y ∈ supp γ, cV y) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_
              (fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
            intro γ hγ
            rcases Finset.mem_filter.mp hγ with ⟨hγU, hx, _⟩
            exact Finset.mem_filter.mpr ⟨hγU, hx⟩
        _ ≤ Real.exp (cV x) - 1 := hKP_a.2.2 x
    have hcancel : Real.exp (-(a_kp * (R : ℝ))) * Real.exp (a_kp * (R : ℝ)) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
            ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y)
        = (Real.exp (-(a_kp * (R : ℝ))) * Real.exp (a_kp * (R : ℝ))) *
            ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
              ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y) := by rw [hcancel, one_mul]
      _ = (Real.exp (a_kp * (R : ℝ)) *
            ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card),
              ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y)) *
            Real.exp (-(a_kp * (R : ℝ))) := by ring
      _ ≤ (Real.exp (cV x) - 1) * Real.exp (-(a_kp * (R : ℝ))) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
  have hslack_pos : 0 < ρ_max⁻¹ - 1 := by
    have h1 : 1 < ρ_max⁻¹ := one_lt_inv₀ hρ_pos |>.mpr hρ_lt
    linarith
  have hε_le : ε_nl ≤ ρ_max⁻¹ - 1 := by
    have h1 : 1 + ε_nl ≤ ρ_max⁻¹ := by
      rw [← one_div]
      exact (le_div_iff₀ hρ_pos).mpr hprod
    linarith
  exact ⟨hKP_a, hKP_pert,
    fun Λ hΛ => ⟨kp_ne_zero hKP_a hΛ, kp_ne_zero hKP_pert hΛ⟩,
    fun Λ hΛ A => kp_avoid_ratio_le hKP_a hΛ A,
    hdecay, ⟨hslack_pos, hε_le⟩⟩

theorem rg_endpoint_wrapping_exp_decay
    {V Γ : Type*} [Fintype V] [DecidableEq V] [DecidableEq Γ]
    (supp : Γ → Finset V) (U Λ₀ Λ : Finset Γ) (w₀ w_pert : Γ → ℂ)
    (τ : V → SU2Separation.VertType) {c4 c3 c2 a_kp ρ_max ε_nl : ℝ} {R : ℕ}
    (hc4 : 0 ≤ c4) (hc3 : 0 ≤ c3) (hc2 : 0 ≤ c2)
    (ha : 0 < a_kp) (hρ_pos : 0 < ρ_max) (hρ_lt : ρ_max < 1)
    (hε : 0 ≤ ε_nl) (hprod : (1 + ε_nl) * ρ_max ≤ 1)
    (hne : ∀ γ ∈ U, (supp γ).Nonempty)
    (hpert : ∀ γ ∈ U, ‖w_pert γ‖ ≤ (1 + ε_nl) * ‖w₀ γ‖)
    (hcontract : ∀ x : V,
      ∑ γ ∈ U.filter (fun γ => x ∈ supp γ),
        ‖w₀ γ‖ * Real.exp (∑ y ∈ supp γ, (SU2Separation.typedCredit c4 c3 c2 (τ y) + a_kp)) ≤
        ρ_max * (Real.exp (SU2Separation.typedCredit c4 c3 c2 (τ x)) - 1))
    (hsub : Λ₀ ⊆ Λ) (hΛ : Λ ⊆ U)
    (hlarge : ∀ γ ∈ Λ \ Λ₀, R ≤ (supp γ).card)
    (hsmall : ∀ γ ∈ Λ \ Λ₀,
      ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, SU2Separation.typedCredit c4 c3 c2 (τ y)) ≤ 1 / 2) :
    ‖kpLog supp w_pert Λ - kpLog supp w_pert Λ₀‖ ≤
      2 * (∑ x : V, (Real.exp (SU2Separation.typedCredit c4 c3 c2 (τ x)) - 1)) *
        Real.exp (-(a_kp * (R : ℝ))) := by
  let cV : V → ℝ := fun x => SU2Separation.typedCredit c4 c3 c2 (τ x)
  let f : Γ → ℝ := fun γ => ‖w_pert γ‖ * Real.exp (∑ y ∈ supp γ, cV y)
  have hf_nn : ∀ γ : Γ, 0 ≤ f γ := fun γ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have hres := rg_endpoint_perturbed_kp_of_slack supp U w₀ w_pert τ
    hc4 hc3 hc2 ha hρ_pos hρ_lt hε hprod hne hpert hcontract
  have hKP_pert : KPCond supp U w_pert cV := hres.2.1
  have hdecay := hres.2.2.2.2.1
  have hlog := kpLog_sub_subset_le hKP_pert hsub hΛ hsmall
  have hsum_le :
      ∑ γ ∈ Λ \ Λ₀, f γ ≤
        (∑ x : V, (Real.exp (cV x) - 1)) * Real.exp (-(a_kp * (R : ℝ))) := by
    calc ∑ γ ∈ Λ \ Λ₀, f γ
        ≤ ∑ γ ∈ Λ \ Λ₀, ∑ x : V, if x ∈ supp γ then f γ else 0 := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          have hγU : γ ∈ U := hΛ (Finset.sdiff_subset hγ)
          have hcard1 : (1 : ℝ) ≤ ((supp γ).card : ℝ) :=
            Nat.one_le_cast.mpr (Finset.card_pos.mpr (hne γ hγU))
          have hsum_ind : (∑ x : V, if x ∈ supp γ then f γ else 0) =
              ((supp γ).card : ℝ) * f γ := by
            rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
          rw [hsum_ind]
          exact le_mul_of_one_le_left (hf_nn γ) hcard1
      _ = ∑ x : V, ∑ γ ∈ Λ \ Λ₀, if x ∈ supp γ then f γ else 0 := Finset.sum_comm
      _ = ∑ x : V, ∑ γ ∈ (Λ \ Λ₀).filter (fun γ => x ∈ supp γ), f γ := by
          refine Finset.sum_congr rfl fun x _ => (Finset.sum_filter _ _).symm
      _ ≤ ∑ x : V, ∑ γ ∈ U.filter (fun γ => x ∈ supp γ ∧ R ≤ (supp γ).card), f γ := by
          refine Finset.sum_le_sum fun x _ => ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun γ _ _ => hf_nn γ)
          intro γ hγ
          rcases Finset.mem_filter.mp hγ with ⟨hγdiff, hx⟩
          exact Finset.mem_filter.mpr ⟨hΛ (Finset.sdiff_subset hγdiff), hx, hlarge γ hγdiff⟩
      _ ≤ ∑ x : V, (Real.exp (cV x) - 1) * Real.exp (-(a_kp * (R : ℝ))) :=
          Finset.sum_le_sum fun x _ => hdecay x R
      _ = (∑ x : V, (Real.exp (cV x) - 1)) * Real.exp (-(a_kp * (R : ℝ))) :=
          (Finset.sum_mul _ _ _).symm
  calc ‖kpLog supp w_pert Λ - kpLog supp w_pert Λ₀‖
      ≤ 2 * ∑ γ ∈ Λ \ Λ₀, f γ := hlog
    _ ≤ 2 * ((∑ x : V, (Real.exp (cV x) - 1)) * Real.exp (-(a_kp * (R : ℝ)))) :=
        mul_le_mul_of_nonneg_left hsum_le (by norm_num)
    _ = 2 * (∑ x : V, (Real.exp (cV x) - 1)) * Real.exp (-(a_kp * (R : ℝ))) := by ring

theorem ir_basin_slack_certificates :
    ((1 + (3 / 1000 : ℚ)) * (997 / 1000 : ℚ) ≤ 1) ∧
    ((1 + (81 / 1000 : ℚ)) * (925 / 1000 : ℚ) ≤ 1) ∧
    ((1 + (102 / 100 : ℚ)) * (494 / 1000 : ℚ) ≤ 1) ∧
    ((120 : ℚ) * (82 / 10000 : ℚ) < (102 / 100 : ℚ)) ∧
    ((1 + (318 / 100 : ℚ)) * (239 / 1000 : ℚ) ≤ 1) := by
  norm_num

theorem ir_basin_slack_admissible_real :
    (∀ ρ ε : ℝ, 0 ≤ ρ → ρ ≤ 997 / 1000 → 0 ≤ ε → ε ≤ 3 / 1000 → (1 + ε) * ρ ≤ 1) ∧
    (∀ ρ ε : ℝ, 0 ≤ ρ → ρ ≤ 925 / 1000 → 0 ≤ ε → ε ≤ 81 / 1000 → (1 + ε) * ρ ≤ 1) ∧
    (∀ ρ ε : ℝ, 0 ≤ ρ → ρ ≤ 494 / 1000 → 0 ≤ ε → ε ≤ 102 / 100 → (1 + ε) * ρ ≤ 1) ∧
    (∀ ρ ε : ℝ, 0 ≤ ρ → ρ ≤ 239 / 1000 → 0 ≤ ε → ε ≤ 318 / 100 → (1 + ε) * ρ ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro ρ ε hρ0 hρ hε0 hε <;> nlinarith

end IRPerturbationBasin

section Gate1CoulombSeparation

theorem u1_coulomb_non_entry
    (γ_0 : ℕ → ℝ) (C : ℝ)
    (hcoulomb : ∀ L : ℕ, 1 ≤ L → γ_0 L ≤ C / (L : ℝ) ^ 2)
    (K : ℕ) {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ¬ ∃ (θ γ_fluct : Fin K → ℝ) (γ_K : ℝ),
        (∀ j : Fin K, 0 < θ j ∧ θ j ≤ θ_max) ∧
        (∀ j : Fin K, γ_f ≤ γ_fluct j) ∧
        γ_IR ≤ γ_K ∧
        (invGapSum K θ γ_fluct γ_K)⁻¹ ≤ γ_0 L := by
  let γ_unif : ℝ := (invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR)⁻¹
  have hsum_unif_pos : 0 < invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR :=
    invGapSum_pos (fun _ => hθ_max) (fun _ => hγ_f) hγ_IR
  have hγ_unif_pos : 0 < γ_unif := inv_pos.mpr hsum_unif_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (max C 0 / γ_unif)
  let L₀ : ℕ := max N 1
  refine ⟨L₀, le_max_right N 1, fun L hL => ?_⟩
  rintro ⟨θ, γ_fluct, γ_K, hθ, hγf, hγK, hgap⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right N 1) hL
  have hL_ge_N : (N : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_trans (le_max_left N 1) hL)
  have hL_ge1 : (1 : ℝ) ≤ (L : ℝ) := Nat.one_le_cast.mpr hL1
  have hL_pos : (0 : ℝ) < (L : ℝ) := by linarith
  have hL_sq_ge : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hC_div_lt : C / (L : ℝ) ^ 2 < γ_unif := by
    have h1 : C / γ_unif ≤ max C 0 / γ_unif :=
      div_le_div_of_nonneg_right (le_max_left C 0) hγ_unif_pos.le
    have h2 : C / γ_unif < (L : ℝ) ^ 2 := lt_of_le_of_lt h1 (lt_of_lt_of_le hN (hL_ge_N.trans hL_sq_ge))
    have h3 : C < γ_unif * (L : ℝ) ^ 2 := by
      have := (div_lt_iff₀ hγ_unif_pos).mp h2
      linarith
    exact (div_lt_iff₀ (pow_pos hL_pos 2)).mpr (by linarith)
  have hsum_pos : 0 < invGapSum K θ γ_fluct γ_K :=
    invGapSum_pos (fun j => (hθ j).1) (fun j => lt_of_lt_of_le hγ_f (hγf j))
      (lt_of_lt_of_le hγ_IR hγK)
  have hsum_le :
      invGapSum K θ γ_fluct γ_K ≤ invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR :=
    invGapSum_mono (fun j => (hθ j).1) (fun j => (hθ j).2)
      (fun _ => hγ_f) hγf hγ_IR hγK
  have hγ_unif_le : γ_unif ≤ (invGapSum K θ γ_fluct γ_K)⁻¹ :=
    inv_anti₀ hsum_pos hsum_le
  have hupper := hcoulomb L hL1
  linarith

theorem u1_coulomb_chain_non_entry.{u}
    (S : ℕ → ObservableSpace.{u}) (C : ℝ)
    (hcoulomb : ∀ L : ℕ, 1 ≤ L →
      ∃ f : (S L).Obs, 0 < (S L).Var f ∧
        (S L).Dir f ≤ (C / (L : ℝ) ^ 2) * (S L).Var f)
    (K : ℕ) {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ¬ ∃ (chain : FiniteKRGChain.{u} K),
        chain.scale 0 = S L ∧
        (∀ j : Fin K, chain.θ j ≤ θ_max) ∧
        (∀ j : Fin K, γ_f ≤ chain.γ_fluct j) ∧
        γ_IR ≤ chain.γ_K := by
  have hgap := u1_coulomb_non_entry (fun L => C / (L : ℝ) ^ 2) C
    (fun _ _ => le_rfl) K hθ_max hγ_f hγ_IR
  rcases hgap with ⟨L₀, hL₀1, hno⟩
  refine ⟨L₀, hL₀1, fun L hL => ?_⟩
  rintro ⟨chain, h0, hθ, hγf, hγK⟩
  have hL1 : 1 ≤ L := le_trans hL₀1 hL
  rcases hcoulomb L hL1 with ⟨f, hVar_pos, hDir_le⟩
  have hchain_bd := finite_k_rg_inverse_gap_bound K chain
  have hpoinc : (S L).Var f ≤ (1 / chain.gap0) * (S L).Dir f :=
    poincare_of_obsSpace_eq h0 hchain_bd.2.2.2 f
  have hgap_pos : 0 < chain.gap0 := hchain_bd.2.1
  have hmul : chain.gap0 * (S L).Var f ≤ (S L).Dir f := by
    have h1 := mul_le_mul_of_nonneg_left hpoinc hgap_pos.le
    have hcancel : chain.gap0 * ((1 / chain.gap0) * (S L).Dir f) = (S L).Dir f := by
      field_simp [hgap_pos.ne']
    linarith
  have hgap_le_coulomb : chain.gap0 ≤ C / (L : ℝ) ^ 2 := by
    have h1 : chain.gap0 * (S L).Var f ≤ (C / (L : ℝ) ^ 2) * (S L).Var f :=
      hmul.trans hDir_le
    exact le_of_mul_le_mul_right h1 hVar_pos
  exact hno L hL ⟨chain.θ, chain.γ_fluct, chain.γ_K,
    fun j => ⟨(chain.step j).θ_pos, hθ j⟩, hγf, hγK, hgap_le_coulomb⟩

theorem no_coulomb_decay_of_uniform_finite_k_rg
    (γ_0 : ℕ → ℝ) (K : ℕ)
    (θ γ_fluct : ℕ → Fin K → ℝ) (γ_K : ℕ → ℝ)
    {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR)
    (hθ : ∀ L : ℕ, 1 ≤ L → ∀ j : Fin K, 0 < θ L j ∧ θ L j ≤ θ_max)
    (hγf : ∀ L : ℕ, 1 ≤ L → ∀ j : Fin K, γ_f ≤ γ_fluct L j)
    (hγK : ∀ L : ℕ, 1 ≤ L → γ_IR ≤ γ_K L)
    (hgap : ∀ L : ℕ, 1 ≤ L → (invGapSum K (θ L) (γ_fluct L) (γ_K L))⁻¹ ≤ γ_0 L) :
    ¬ ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → γ_0 L ≤ C / (L : ℝ) ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨L₀, hL₀1, hno⟩ := u1_coulomb_non_entry γ_0 C hC K hθ_max hγ_f hγ_IR
  exact hno L₀ le_rfl ⟨θ L₀, γ_fluct L₀, γ_K L₀, hθ L₀ hL₀1, hγf L₀ hL₀1, hγK L₀ hL₀1, hgap L₀ hL₀1⟩

theorem no_coulomb_modes_of_uniform_finite_k_rg.{u}
    (K : ℕ) (chain : ℕ → FiniteKRGChain.{u} K)
    {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR)
    (hθ : ∀ L : ℕ, 1 ≤ L → ∀ j : Fin K, (chain L).θ j ≤ θ_max)
    (hγf : ∀ L : ℕ, 1 ≤ L → ∀ j : Fin K, γ_f ≤ (chain L).γ_fluct j)
    (hγK : ∀ L : ℕ, 1 ≤ L → γ_IR ≤ (chain L).γ_K) :
    ¬ ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
      ∃ f : ((chain L).scale 0).Obs,
        0 < ((chain L).scale 0).Var f ∧
        ((chain L).scale 0).Dir f ≤ (C / (L : ℝ) ^ 2) * ((chain L).scale 0).Var f := by
  rintro ⟨C, hC⟩
  obtain ⟨L₀, hL₀1, hno⟩ :=
    u1_coulomb_chain_non_entry (fun L => (chain L).scale 0) C hC K hθ_max hγ_f hγ_IR
  exact hno L₀ le_rfl ⟨chain L₀, rfl, hθ L₀ hL₀1, hγf L₀ hL₀1, hγK L₀ hL₀1⟩

end Gate1CoulombSeparation

section TransferGapBridge

def hilbertObsSpace.{u} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (Ω : H) (lam₀ : ℝ) : ObservableSpace.{u} where
  Obs := H
  Var := fun f => inner ℝ f f - (inner ℝ f Ω) ^ 2
  Dir := fun f => inner ℝ f (f - lam₀⁻¹ • T f)

theorem rayleigh_contraction_of_poincare.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (Ω : H) {γ_0 : ℝ} (hγ : 0 < γ_0)
    (hpoinc : ∀ f : H, inner ℝ f Ω = 0 →
      inner ℝ f f ≤ (1 / γ_0) * inner ℝ f (f - T f)) :
    ∀ f : H, inner ℝ f Ω = 0 →
      inner ℝ f (T f) ≤ (1 - γ_0) * inner ℝ f f := by
  intro f hf
  have h1 := hpoinc f hf
  rw [inner_sub_right] at h1
  have h2 := mul_le_mul_of_nonneg_left h1 hγ.le
  have hcancel : γ_0 * ((1 / γ_0) * (inner ℝ f f - inner ℝ f (T f))) =
      inner ℝ f f - inner ℝ f (T f) := by
    field_simp [hγ.ne']
  linarith

theorem transfer_gap_of_finite_k_rg.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (Ω : H)
    (hΩ : ‖Ω‖ = 1) (heig : T Ω = Ω)
    (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {K : ℕ} (C : FiniteKRGChain.{u} K)
    (h0 : C.scale 0 = hilbertObsSpace T Ω 1) :
    0 < C.gap0 ∧
    (∀ f : H, inner ℝ f Ω = 0 → inner ℝ f (T f) ≤ (1 - C.gap0) * inner ℝ f f) ∧
    (∀ a_time : ℝ, 0 < a_time →
      TransferGap T Ω 1 a_time (C.gap0 / a_time)) := by
  have hmain := finite_k_rg_inverse_gap_bound K C
  have hγ_pos : 0 < C.gap0 := hmain.2.1
  have hpoinc_all : ∀ f : H,
      inner ℝ f f - (inner ℝ f Ω) ^ 2 ≤ (1 / C.gap0) * inner ℝ f (f - (1 : ℝ)⁻¹ • T f) :=
    poincare_of_obsSpace_eq h0 hmain.2.2.2
  have hrayleigh : ∀ f : H, inner ℝ f Ω = 0 →
      inner ℝ f (T f) ≤ (1 - C.gap0) * inner ℝ f f := by
    refine rayleigh_contraction_of_poincare T Ω hγ_pos fun f hf => ?_
    have h := hpoinc_all f
    simp only [hf, inv_one, one_smul, sq, mul_zero, sub_zero] at h
    exact h
  refine ⟨hγ_pos, hrayleigh, fun a_time ha => ?_⟩
  refine TransferGap.of_quadratic one_pos ha (div_pos hγ_pos ha) hΩ
    (by simpa using heig) hsymm hnn fun f hf => ?_
  have h1 := hrayleigh f hf
  rw [real_inner_self_eq_norm_sq] at h1
  have hexp : 1 - C.gap0 ≤ Real.exp (-a_time * (C.gap0 / a_time)) := by
    have hcancel : -a_time * (C.gap0 / a_time) = -C.gap0 := by
      field_simp [ha.ne']
    rw [hcancel]
    linarith [Real.add_one_le_exp (-C.gap0)]
  calc inner ℝ f (T f)
      ≤ (1 - C.gap0) * ‖f‖ ^ 2 := h1
    _ ≤ Real.exp (-a_time * (C.gap0 / a_time)) * ‖f‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
    _ = 1 * Real.exp (-a_time * (C.gap0 / a_time)) * ‖f‖ ^ 2 := by ring

theorem transfer_gap_of_finite_k_rg_scaled.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (Ω : H) {lam₀ : ℝ}
    (hlam : 0 < lam₀) (hΩ : ‖Ω‖ = 1) (heig : T Ω = lam₀ • Ω)
    (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {K : ℕ} (C : FiniteKRGChain.{u} K)
    (h0 : C.scale 0 = hilbertObsSpace T Ω lam₀) :
    0 < C.gap0 ∧
    (∀ f : H, inner ℝ f Ω = 0 → inner ℝ f (T f) ≤ lam₀ * (1 - C.gap0) * ‖f‖ ^ 2) ∧
    (∀ a_time : ℝ, 0 < a_time →
      TransferGap T Ω lam₀ a_time (C.gap0 / a_time)) ∧
    (C.gap0 < 1 → ∀ a_time : ℝ, 0 < a_time →
      TransferGap T Ω lam₀ a_time (-Real.log (1 - C.gap0) / a_time)) := by
  have hmain := finite_k_rg_inverse_gap_bound K C
  have hγ_pos : 0 < C.gap0 := hmain.2.1
  have hpoinc_all : ∀ f : H,
      inner ℝ f f - (inner ℝ f Ω) ^ 2 ≤ (1 / C.gap0) * inner ℝ f (f - lam₀⁻¹ • T f) :=
    poincare_of_obsSpace_eq h0 hmain.2.2.2
  have hrayleigh_norm : ∀ f : H, inner ℝ f Ω = 0 →
      inner ℝ f ((lam₀⁻¹ • T) f) ≤ (1 - C.gap0) * inner ℝ f f := by
    refine rayleigh_contraction_of_poincare (lam₀⁻¹ • T) Ω hγ_pos fun f hf => ?_
    have h := hpoinc_all f
    simp only [hf, sq, mul_zero, sub_zero] at h
    exact h
  have hrayleigh : ∀ f : H, inner ℝ f Ω = 0 →
      inner ℝ f (T f) ≤ lam₀ * (1 - C.gap0) * ‖f‖ ^ 2 := by
    intro f hf
    have h1 : inner ℝ f (lam₀⁻¹ • T f) ≤ (1 - C.gap0) * inner ℝ f f := hrayleigh_norm f hf
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
    have hcancel : lam₀ * (lam₀⁻¹ * inner ℝ f (T f)) = inner ℝ f (T f) := by
      field_simp [hlam.ne']
    linarith
  refine ⟨hγ_pos, hrayleigh, ?_, ?_⟩
  · intro a_time ha
    refine TransferGap.of_quadratic hlam ha (div_pos hγ_pos ha) hΩ heig hsymm hnn fun f hf => ?_
    have h1 := hrayleigh f hf
    have hexp : 1 - C.gap0 ≤ Real.exp (-a_time * (C.gap0 / a_time)) := by
      have hcancel : -a_time * (C.gap0 / a_time) = -C.gap0 := by field_simp [ha.ne']
      rw [hcancel]
      linarith [Real.add_one_le_exp (-C.gap0)]
    have hmul : lam₀ * (1 - C.gap0) * ‖f‖ ^ 2 ≤
        lam₀ * Real.exp (-a_time * (C.gap0 / a_time)) * ‖f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hlam.le) (sq_nonneg _)
    exact h1.trans hmul
  · intro hlt1 a_time ha
    have h1sub_pos : 0 < 1 - C.gap0 := by linarith
    have h1sub_lt1 : 1 - C.gap0 < 1 := by linarith
    have hlog_neg : Real.log (1 - C.gap0) < 0 := Real.log_neg h1sub_pos h1sub_lt1
    have hm_pos : 0 < -Real.log (1 - C.gap0) / a_time := div_pos (neg_pos.mpr hlog_neg) ha
    refine TransferGap.of_quadratic hlam ha hm_pos hΩ heig hsymm hnn fun f hf => ?_
    have h1 := hrayleigh f hf
    have hexp_eq : Real.exp (-a_time * (-Real.log (1 - C.gap0) / a_time)) = 1 - C.gap0 := by
      have hcancel : -a_time * (-Real.log (1 - C.gap0) / a_time) = Real.log (1 - C.gap0) := by
        field_simp [ha.ne']
      rw [hcancel, Real.exp_log h1sub_pos]
    rw [hexp_eq]
    exact h1

theorem volume_uniform_transfer_gap_of_finite_k_rg.{u, v} {ι : Type v}
    (H : ι → Type u)
    [∀ L, NormedAddCommGroup (H L)] [∀ L, InnerProductSpace ℝ (H L)]
    (T : ∀ L, H L →L[ℝ] H L) (Ω : ∀ L, H L) (lam₀ : ι → ℝ)
    (hlam : ∀ L, 0 < lam₀ L)
    (hΩ : ∀ L, ‖Ω L‖ = 1)
    (heig : ∀ L, T L (Ω L) = lam₀ L • Ω L)
    (hsymm : ∀ L (x y : H L), inner ℝ (T L x) y = inner ℝ x (T L y))
    (hnn : ∀ L (x : H L), 0 ≤ inner ℝ x (T L x))
    (K : ℕ) (C : ι → FiniteKRGChain.{u} K)
    (h0 : ∀ L, (C L).scale 0 = hilbertObsSpace (T L) (Ω L) (lam₀ L))
    {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR)
    (hθ_le : ∀ (L : ι) (j : Fin K), (C L).θ j ≤ θ_max)
    (hγf_ge : ∀ (L : ι) (j : Fin K), γ_f ≤ (C L).γ_fluct j)
    (hγIR_ge : ∀ L : ι, γ_IR ≤ (C L).γ_K) :
    let γ_unif : ℝ := (invGapSum K (fun _ => θ_max) (fun _ => γ_f) γ_IR)⁻¹
    0 < γ_unif ∧
    (∀ (L : ι) (f : H L), inner ℝ f (Ω L) = 0 →
      inner ℝ f (T L f) ≤ lam₀ L * (1 - γ_unif) * ‖f‖ ^ 2) ∧
    (∀ (L : ι) (a_time : ℝ), 0 < a_time →
      TransferGap (T L) (Ω L) (lam₀ L) a_time (γ_unif / a_time)) := by
  intro γ_unif
  have hunif := finite_k_rg_volume_uniform_gap K C hθ_max hγ_f hγ_IR hθ_le hγf_ge hγIR_ge
  have hγ_pos : 0 < γ_unif := hunif.1
  have hrayleigh : ∀ (L : ι) (f : H L), inner ℝ f (Ω L) = 0 →
      inner ℝ f (T L f) ≤ lam₀ L * (1 - γ_unif) * ‖f‖ ^ 2 := by
    intro L f hf
    have hL := transfer_gap_of_finite_k_rg_scaled (T L) (Ω L) (hlam L) (hΩ L) (heig L)
      (hsymm L) (hnn L) (C L) (h0 L)
    have h1 := hL.2.1 f hf
    have hge : γ_unif ≤ (C L).gap0 := hunif.2.1 L
    have h2 : lam₀ L * (1 - (C L).gap0) * ‖f‖ ^ 2 ≤ lam₀ L * (1 - γ_unif) * ‖f‖ ^ 2 := by
      have hsub : 1 - (C L).gap0 ≤ 1 - γ_unif := by linarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (hlam L).le) (sq_nonneg _)
    exact h1.trans h2
  refine ⟨hγ_pos, hrayleigh, fun L a_time ha => ?_⟩
  refine TransferGap.of_quadratic (hlam L) ha (div_pos hγ_pos ha) (hΩ L) (heig L)
    (hsymm L) (hnn L) fun f hf => ?_
  have h1 := hrayleigh L f hf
  have hexp : 1 - γ_unif ≤ Real.exp (-a_time * (γ_unif / a_time)) := by
    have hcancel : -a_time * (γ_unif / a_time) = -γ_unif := by field_simp [ha.ne']
    rw [hcancel]
    linarith [Real.add_one_le_exp (-γ_unif)]
  have hmul : lam₀ L * (1 - γ_unif) * ‖f‖ ^ 2 ≤
      lam₀ L * Real.exp (-a_time * (γ_unif / a_time)) * ‖f‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp (hlam L).le) (sq_nonneg _)
  exact h1.trans hmul

end TransferGapBridge

end Results.YMFrontierPush.FiniteKRG
