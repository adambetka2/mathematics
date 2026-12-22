module

public import MassGap.ScaleAnomaly.QuantumGreenKuboUV
public import MassGap.ScaleAnomaly.ContinuumLogTwo
public import MassGap.ScaleAnomaly.SymmetricDualThomson

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open scoped BigOperators RealInnerProductSpace
open Set Filter Topology Real Finset MeasureTheory
open Gromov.Quantum.Thermal
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.ClayTrack YMMassGap.Compensation
open YMMassGap.RotationShear YMMassGap.ScaleAnomaly.ContinuumLog2Wiring

namespace YMMassGap.ScaleAnomaly

section SubmersionLaplacianGraph

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

def subGraphCVal (src dst : E → V) (G : V → V → ℝ) (x : V) (e : E) : ℝ :=
  G x (dst e) - G x (src e)

def subGraphCs (src dst : E → V) (G : V → V → ℝ) (e e₀ : E) : ℝ :=
  subGraphCVal src dst G (src e) e₀

def subGraphCt (src dst : E → V) (G : V → V → ℝ) (e e₀ : E) : ℝ :=
  subGraphCVal src dst G (dst e) e₀

def subGraphDelta (e e₀ : E) : ℝ :=
  if e = e₀ then 1 else 0

def subGraphDiagII (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ) (e : E) : ℝ :=
  -(C_A / 6) * ∑ e₀ : E,
    (subGraphCs src dst G e e₀ ^ 2 -
      4 * subGraphCs src dst G e e₀ * (subGraphDelta e e₀ - subGraphCt src dst G e e₀) +
      (subGraphDelta e e₀ - subGraphCt src dst G e e₀) ^ 2)

def subGraphM1 (src dst : E → V) (G : V → V → ℝ) (e e' : E) : ℝ :=
  ∑ e₀ : E, (subGraphDelta e e₀ - subGraphCt src dst G e e₀) *
    (subGraphDelta e' e₀ - subGraphCs src dst G e' e₀ - subGraphCt src dst G e' e₀)

def subGraphM2 (src dst : E → V) (G : V → V → ℝ) (e e' : E) : ℝ :=
  ∑ e₀ : E, (subGraphDelta e e₀ + subGraphCs src dst G e e₀) *
    (subGraphDelta e' e₀ - subGraphCs src dst G e' e₀ - subGraphCt src dst G e' e₀)

def subGraphAI (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ) (e e' : E) : ℝ :=
  -(C_A / 2) * (subGraphCs src dst G e e' * subGraphM1 src dst G e e' +
    subGraphCt src dst G e e' * subGraphM2 src dst G e e')

def subGraphATot (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ) (e e' : E) : ℝ :=
  (if e = e' then subGraphDiagII src dst C_A G e else 0) + subGraphAI src dst C_A G e e'

def subGraphDSym (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ) (e : E) : ℝ :=
  -(C_A / 6) * (1 + 2 * (G (src e) (src e) + G (dst e) (dst e) + G (src e) (dst e)))

private lemma sum_subGraphDelta_mul (e : E) (f : E → ℝ) :
    ∑ e₀ : E, subGraphDelta e e₀ * f e₀ = f e := by
  unfold subGraphDelta
  simp

private lemma sum_mul_subGraphDelta (e : E) (f : E → ℝ) :
    ∑ e₀ : E, f e₀ * subGraphDelta e e₀ = f e := by
  unfold subGraphDelta
  simp

private lemma sum_subGraphDelta_sq (e : E) :
    ∑ e₀ : E, subGraphDelta e e₀ ^ 2 = 1 := by
  unfold subGraphDelta
  simp

private lemma sum_subGraphDelta_mul_delta (e e' : E) :
    ∑ e₀ : E, subGraphDelta e e₀ * subGraphDelta e' e₀ = subGraphDelta e e' := by
  rw [sum_subGraphDelta_mul]
  unfold subGraphDelta
  by_cases h : e = e'
  · subst h; simp
  · have h' : e' ≠ e := Ne.symm h
    simp [h, h']

omit [Fintype V] [DecidableEq V] in

theorem submersion_laplacian_universal_graph_identity
    (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ)
    (hG_sym : ∀ x y : V, G x y = G y x)
    (hCC : ∀ x y : V, ∑ e₀ : E, subGraphCVal src dst G x e₀ * subGraphCVal src dst G y e₀ = G x y)
    (e e' : E) :
    subGraphATot src dst C_A G e e' =
      (if e = e' then subGraphDSym src dst C_A G e else 0) +
      (C_A / 2) * (G (src e) (src e') ^ 2 - G (src e) (dst e') ^ 2 -
        G (dst e) (src e') ^ 2 + G (dst e) (dst e') ^ 2) := by
  set s := src e
  set t := dst e
  set s' := src e'
  set t' := dst e'
  set a := G s s'
  set b := G s t'
  set c := G t s'
  set d := G t t'

  have hdiag : subGraphDiagII src dst C_A G e =
      -(C_A / 6) * (1 + 5 * G s s - G t t + 2 * G s t) := by
    unfold subGraphDiagII
    congr 1
    have hpt : ∀ e₀ : E,
        subGraphCs src dst G e e₀ ^ 2 -
          4 * subGraphCs src dst G e e₀ * (subGraphDelta e e₀ - subGraphCt src dst G e e₀) +
          (subGraphDelta e e₀ - subGraphCt src dst G e e₀) ^ 2 =
        (subGraphCs src dst G e e₀ * subGraphCs src dst G e e₀ +
          subGraphCt src dst G e e₀ * subGraphCt src dst G e e₀ +
          4 * (subGraphCs src dst G e e₀ * subGraphCt src dst G e e₀) +
          subGraphDelta e e₀ ^ 2) -
        (4 * (subGraphDelta e e₀ * subGraphCs src dst G e e₀) +
          2 * (subGraphDelta e e₀ * subGraphCt src dst G e e₀)) := fun e₀ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_subGraphDelta_sq, sum_subGraphDelta_mul, sum_subGraphDelta_mul]
    have hss : ∑ e₀ : E, subGraphCs src dst G e e₀ * subGraphCs src dst G e e₀ = G s s := hCC s s
    have htt : ∑ e₀ : E, subGraphCt src dst G e e₀ * subGraphCt src dst G e e₀ = G t t := hCC t t
    have hst : ∑ e₀ : E, subGraphCs src dst G e e₀ * subGraphCt src dst G e e₀ = G s t := hCC s t
    rw [hss, htt, hst]
    have hCse : subGraphCs src dst G e e = G s t - G s s := rfl
    have hCte : subGraphCt src dst G e e = G t t - G s t := by
      unfold subGraphCt subGraphCVal; rw [hG_sym t s]
    rw [hCse, hCte]; ring

  have hCs_e'e : subGraphCs src dst G e' e = c - a := by
    unfold subGraphCs subGraphCVal; rw [hG_sym s' t, hG_sym s' s]
  have hCt_e'e : subGraphCt src dst G e' e = d - b := by
    unfold subGraphCt subGraphCVal; rw [hG_sym t' t, hG_sym t' s]
  have hCs_ee' : subGraphCs src dst G e e' = b - a := rfl
  have hCt_ee' : subGraphCt src dst G e e' = d - c := rfl
  have hM1 : subGraphM1 src dst G e e' = subGraphDelta e e' + a + b + c - d := by
    unfold subGraphM1
    have hpt : ∀ e₀ : E,
        (subGraphDelta e e₀ - subGraphCt src dst G e e₀) *
          (subGraphDelta e' e₀ - subGraphCs src dst G e' e₀ - subGraphCt src dst G e' e₀) =
        (subGraphDelta e e₀ * subGraphDelta e' e₀ +
          subGraphCt src dst G e e₀ * subGraphCs src dst G e' e₀ +
          subGraphCt src dst G e e₀ * subGraphCt src dst G e' e₀) -
        (subGraphDelta e e₀ * subGraphCs src dst G e' e₀ +
          subGraphDelta e e₀ * subGraphCt src dst G e' e₀ +
          subGraphCt src dst G e e₀ * subGraphDelta e' e₀) := fun e₀ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_subGraphDelta_mul_delta, sum_subGraphDelta_mul, sum_subGraphDelta_mul,
      sum_mul_subGraphDelta]
    have htc : ∑ e₀ : E, subGraphCt src dst G e e₀ * subGraphCs src dst G e' e₀ = c := hCC t s'
    have htd : ∑ e₀ : E, subGraphCt src dst G e e₀ * subGraphCt src dst G e' e₀ = d := hCC t t'
    rw [htc, htd, hCs_e'e, hCt_e'e, hCt_ee']; ring
  have hM2 : subGraphM2 src dst G e e' = subGraphDelta e e' - a + b - c - d := by
    unfold subGraphM2
    have hpt : ∀ e₀ : E,
        (subGraphDelta e e₀ + subGraphCs src dst G e e₀) *
          (subGraphDelta e' e₀ - subGraphCs src dst G e' e₀ - subGraphCt src dst G e' e₀) =
        (subGraphDelta e e₀ * subGraphDelta e' e₀ +
          subGraphCs src dst G e e₀ * subGraphDelta e' e₀) -
        (subGraphDelta e e₀ * subGraphCs src dst G e' e₀ +
          subGraphDelta e e₀ * subGraphCt src dst G e' e₀ +
          subGraphCs src dst G e e₀ * subGraphCs src dst G e' e₀ +
          subGraphCs src dst G e e₀ * subGraphCt src dst G e' e₀) := fun e₀ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_subGraphDelta_mul_delta, sum_subGraphDelta_mul, sum_subGraphDelta_mul,
      sum_mul_subGraphDelta]
    have hsa : ∑ e₀ : E, subGraphCs src dst G e e₀ * subGraphCs src dst G e' e₀ = a := hCC s s'
    have hsb : ∑ e₀ : E, subGraphCs src dst G e e₀ * subGraphCt src dst G e' e₀ = b := hCC s t'
    rw [hsa, hsb, hCs_e'e, hCt_e'e, hCs_ee']; ring

  unfold subGraphATot subGraphAI subGraphDSym
  rw [hdiag, hM1, hM2, hCs_ee', hCt_ee']
  by_cases he : e = e'
  · subst he
    have hdel : subGraphDelta e e = 1 := by unfold subGraphDelta; simp
    have hbc : c = b := hG_sym t s
    simp only [↓reduceIte, hdel]
    dsimp only [a, b, c, d, s, t, s', t'] at hbc ⊢
    rw [hbc]; ring
  · have hdel : subGraphDelta e e' = 0 := by unfold subGraphDelta; simp [he]
    simp only [he, ↓reduceIte, hdel]
    dsimp only [a, b, c, d, s, t, s', t']
    ring

def IsHorizontal (src dst : E → V) (u : E → ℝ) : Prop :=
  ∀ x : V, ∑ e : E, ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then (1 : ℝ) else 0)) * u e = 0

def IsPinnedHorizontal (src dst : E → V) (G : V → V → ℝ) (u : E → ℝ) : Prop :=
  ∀ x : V, (∀ y : V, G x y = 0) ∨
    ∑ e : E, ((if src e = x then (1 : ℝ) else 0) - (if dst e = x then (1 : ℝ) else 0)) * u e = 0

omit [Fintype V] [DecidableEq E] in
lemma isPinnedHorizontal_of_isHorizontal {src dst : E → V} {G : V → V → ℝ} {u : E → ℝ}
    (hu : IsHorizontal src dst u) : IsPinnedHorizontal src dst G u :=
  fun x => Or.inr (hu x)

theorem submersion_laplacian_horizontal_quadratic_form
    (src dst : E → V) (C_A : ℝ) (G : V → V → ℝ)
    (hG_sym : ∀ x y : V, G x y = G y x)
    (hCC : ∀ x y : V, ∑ e₀ : E, subGraphCVal src dst G x e₀ * subGraphCVal src dst G y e₀ = G x y)
    (w u : E → ℝ)
    (hhor : IsPinnedHorizontal src dst G w ∨ IsPinnedHorizontal src dst G u) :
    ∑ e : E, ∑ e' : E, w e * subGraphATot src dst C_A G e e' * u e' =
      ∑ e : E, subGraphDSym src dst C_A G e * w e * u e := by
  let D0 : V → E → ℝ := fun x e =>
    (if src e = x then (1 : ℝ) else 0) - (if dst e = x then (1 : ℝ) else 0)
  have hkernel : ∀ e e' : E,
      G (src e) (src e') ^ 2 - G (src e) (dst e') ^ 2 -
        G (dst e) (src e') ^ 2 + G (dst e) (dst e') ^ 2 =
      ∑ x : V, ∑ y : V, D0 x e * G x y ^ 2 * D0 y e' := by
    intro e e'
    have hinner : ∀ x : V, ∑ y : V, D0 x e * G x y ^ 2 * D0 y e' =
        D0 x e * (G x (src e') ^ 2 - G x (dst e') ^ 2) := fun x => by
      have hpt : ∀ y : V, D0 x e * G x y ^ 2 * D0 y e' =
          (if src e' = y then D0 x e * G x y ^ 2 else 0) -
          (if dst e' = y then D0 x e * G x y ^ 2 else 0) := fun y => by
        dsimp only [D0]; split_ifs <;> ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hinner]
    have hpt2 : ∀ x : V, D0 x e * (G x (src e') ^ 2 - G x (dst e') ^ 2) =
        (if src e = x then G x (src e') ^ 2 - G x (dst e') ^ 2 else 0) -
        (if dst e = x then G x (src e') ^ 2 - G x (dst e') ^ 2 else 0) := fun x => by
      dsimp only [D0]; split_ifs <;> ring
    simp_rw [hpt2, Finset.sum_sub_distrib]
    simp
    ring
  have hbilin_zero :
      ∑ e : E, ∑ e' : E, w e *
        (G (src e) (src e') ^ 2 - G (src e) (dst e') ^ 2 -
          G (dst e) (src e') ^ 2 + G (dst e) (dst e') ^ 2) * u e' = 0 := by
    simp_rw [hkernel]
    have hre :
        (∑ e : E, ∑ e' : E, w e * (∑ x : V, ∑ y : V, D0 x e * G x y ^ 2 * D0 y e') * u e') =
        ∑ x : V, ∑ y : V, (∑ e : E, D0 x e * w e) * G x y ^ 2 * (∑ e' : E, D0 y e' * u e') := by
      have h1 : ∀ e e' : E,
          w e * (∑ x : V, ∑ y : V, D0 x e * G x y ^ 2 * D0 y e') * u e' =
          ∑ x : V, ∑ y : V, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e') := fun e e' => by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [h1]
      trans (∑ x : V, ∑ e : E, ∑ e' : E, ∑ y : V, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e'))
      · calc ∑ e : E, ∑ e' : E, ∑ x : V, ∑ y : V, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e')
            = ∑ e : E, ∑ x : V, ∑ e' : E, ∑ y : V, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e') :=
              Finset.sum_congr rfl fun e _ => Finset.sum_comm
          _ = ∑ x : V, ∑ e : E, ∑ e' : E, ∑ y : V, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e') :=
              Finset.sum_comm
      refine Finset.sum_congr rfl fun x _ => ?_
      trans (∑ y : V, ∑ e : E, ∑ e' : E, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e'))
      · calc ∑ e : E, ∑ e' : E, ∑ y : V, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e')
            = ∑ e : E, ∑ y : V, ∑ e' : E, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e') :=
              Finset.sum_congr rfl fun e _ => Finset.sum_comm
          _ = ∑ y : V, ∑ e : E, ∑ e' : E, (D0 x e * w e) * G x y ^ 2 * (D0 y e' * u e') :=
              Finset.sum_comm
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum]
    rw [hre]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    rcases hhor with hw | hu
    · rcases hw x with hGx | hdiv
      · rw [hGx y]; ring
      · have hdiv' : ∑ e : E, D0 x e * w e = 0 := hdiv
        rw [hdiv']; ring
    · rcases hu y with hGy | hdiv
      · rw [hG_sym x y, hGy x]; ring
      · have hdiv' : ∑ e' : E, D0 y e' * u e' = 0 := hdiv
        rw [hdiv']; ring
  have hsplit :
      (∑ e : E, ∑ e' : E, w e * subGraphATot src dst C_A G e e' * u e') =
      (∑ e : E, ∑ e' : E, w e * (if e = e' then subGraphDSym src dst C_A G e else 0) * u e') +
      (C_A / 2) * (∑ e : E, ∑ e' : E, w e *
        (G (src e) (src e') ^ 2 - G (src e) (dst e') ^ 2 -
          G (dst e) (src e') ^ 2 + G (dst e) (dst e') ^ 2) * u e') := by
    have hpt : ∀ e e' : E,
        w e * subGraphATot src dst C_A G e e' * u e' =
        w e * (if e = e' then subGraphDSym src dst C_A G e else 0) * u e' +
        (C_A / 2) * (w e *
          (G (src e) (src e') ^ 2 - G (src e) (dst e') ^ 2 -
            G (dst e) (src e') ^ 2 + G (dst e) (dst e') ^ 2) * u e') := fun e e' => by
      rw [submersion_laplacian_universal_graph_identity src dst C_A G hG_sym hCC e e']; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hsplit, hbilin_zero, mul_zero, add_zero]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hpt : ∀ e' : E,
      w e * (if e = e' then subGraphDSym src dst C_A G e else 0) * u e' =
      if e = e' then subGraphDSym src dst C_A G e * w e * u e' else 0 := fun e' => by
    split_ifs <;> ring
  simp_rw [hpt]
  simp

omit [Fintype V] [DecidableEq V] in

theorem submersion_laplacian_m_matrix_and_u1
    (src dst : E → V) (G : V → V → ℝ)
    (hG_nn : ∀ x y : V, 0 ≤ G x y) :
    (∀ C_A : ℝ, 0 ≤ C_A → ∀ e : E, subGraphDSym src dst C_A G e ≤ -(C_A / 6)) ∧
    ((∀ e e' : E, subGraphATot src dst 0 G e e' = 0) ∧
      (∀ e : E, subGraphDSym src dst 0 G e = 0)) ∧
    (∀ e : E, subGraphDSym src dst 8 G e ≤ -(4 / 3 : ℝ) ∧
      ((0 < G (src e) (src e) ∨ 0 < G (dst e) (dst e)) →
        subGraphDSym src dst 8 G e < -(4 / 3 : ℝ))) ∧
    (∀ N : ℕ, ∀ e : E, subGraphDSym src dst (4 * (N : ℝ)) G e ≤ -(2 * (N : ℝ)) / 3) := by
  have hgen : ∀ C_A : ℝ, 0 ≤ C_A → ∀ e : E, subGraphDSym src dst C_A G e ≤ -(C_A / 6) := by
    intro C_A hCA e
    unfold subGraphDSym
    have hsum : 0 ≤ G (src e) (src e) + G (dst e) (dst e) + G (src e) (dst e) :=
      add_nonneg (add_nonneg (hG_nn _ _) (hG_nn _ _)) (hG_nn _ _)
    nlinarith
  refine ⟨hgen, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro e e'
    unfold subGraphATot subGraphDiagII subGraphAI
    simp
  · intro e
    unfold subGraphDSym
    simp
  · intro e
    refine ⟨by simpa [show -(8 / 6 : ℝ) = -(4 / 3 : ℝ) by norm_num] using hgen 8 (by norm_num) e,
      fun hpos => ?_⟩
    unfold subGraphDSym
    have h1 := hG_nn (src e) (src e)
    have h2 := hG_nn (dst e) (dst e)
    have h3 := hG_nn (src e) (dst e)
    rcases hpos with hs | ht <;> linarith
  · intro N e
    have h1 := hgen (4 * (N : ℝ)) (by positivity) e
    have hrew : -((4 * (N : ℝ)) / 6) = -(2 * (N : ℝ)) / 3 := by ring
    linarith

end SubmersionLaplacianGraph

section DualThomsonSecondOrderAF

theorem dual_thomson_second_order_strict_below_four
    {c₁ C₂ C_r c_γ β E_W E_r γ_fluct : ℝ}
    (hc₁ : 0 < c₁) (_hC₂ : 0 ≤ C₂) (hCr : 0 ≤ C_r) (hcγ : 0 < c_γ)
    (hβ : max (4 * C₂ / c₁) (max (1024 * C_r / (c_γ * c₁ ^ 2)) (c₁ / 2)) ≤ β)
    (_hEW_nn : 0 ≤ E_W) (hEW_le : E_W ≤ 4 - c₁ / β + C₂ / β ^ 2)
    (_hEr_nn : 0 ≤ E_r) (hEr_le : E_r ≤ C_r / β ^ 2)
    (hgam_ge : c_γ * β ≤ γ_fluct) :
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ 4 - (c₁ / 2) / β ∧
    (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4 := by
  have hβ1 : 4 * C₂ / c₁ ≤ β := (le_max_left _ _).trans hβ
  have hβ2 : 1024 * C_r / (c_γ * c₁ ^ 2) ≤ β :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hβ
  have hβ3 : c₁ / 2 ≤ β := ((le_max_right _ _).trans (le_max_right _ _)).trans hβ
  have hβ_pos : 0 < β := lt_of_lt_of_le (by positivity) hβ3
  have hC₂_bound : C₂ / β ^ 2 ≤ (c₁ / 4) / β := by
    rw [div_le_div_iff₀ (sq_pos_of_pos hβ_pos) hβ_pos]
    have hmul : 4 * C₂ ≤ β * c₁ := (div_le_iff₀ hc₁).mp hβ1
    nlinarith [sq_nonneg β]
  have hEW_tight : E_W ≤ 4 - (3 * c₁ / 4) / β := by
    have hrew : 4 - c₁ / β + (c₁ / 4) / β = 4 - (3 * c₁ / 4) / β := by ring
    linarith
  have hx_le4 : (3 * c₁ / 4) / β ≤ 4 := by
    rw [div_le_iff₀ hβ_pos]; linarith
  have hsqrt_EW : Real.sqrt E_W ≤ 2 - (3 * c₁ / 16) / β := by
    calc Real.sqrt E_W
        ≤ Real.sqrt (4 - (3 * c₁ / 4) / β) := Real.sqrt_le_sqrt hEW_tight
      _ ≤ 2 - ((3 * c₁ / 4) / β) / 4 := sqrt_four_sub_le hx_le4
      _ = 2 - (3 * c₁ / 16) / β := by ring
  have hgam_pos : 0 < γ_fluct := lt_of_lt_of_le (mul_pos hcγ hβ_pos) hgam_ge
  have hratio_le : E_r / γ_fluct ≤ ((c₁ / 32) / β) ^ 2 := by
    have h1 : E_r / γ_fluct ≤ (C_r / β ^ 2) / (c_γ * β) :=
      div_le_div₀ (by positivity) hEr_le (mul_pos hcγ hβ_pos) hgam_ge
    have h2 : (C_r / β ^ 2) / (c_γ * β) = C_r / (c_γ * β ^ 3) := by
      field_simp [hβ_pos.ne', hcγ.ne']
    have h3 : C_r / (c_γ * β ^ 3) ≤ ((c₁ / 32) / β) ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (sq_pos_of_pos hβ_pos)]
      have hmul : 1024 * C_r ≤ β * (c_γ * c₁ ^ 2) := (div_le_iff₀ (by positivity)).mp hβ2
      have hrew1 : C_r * β ^ 2 = (1 / 1024 : ℝ) * (1024 * C_r) * β ^ 2 := by ring
      have hrew2 : (c₁ / 32) ^ 2 * (c_γ * β ^ 3) = (1 / 1024 : ℝ) * (β * (c_γ * c₁ ^ 2)) * β ^ 2 := by ring
      rw [hrew1, hrew2]
      nlinarith [sq_pos_of_pos hβ_pos]
    linarith
  have hsqrt_Er : Real.sqrt (E_r / γ_fluct) ≤ (c₁ / 32) / β := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hratio_le
  have hsum_nn : 0 ≤ Real.sqrt E_W + Real.sqrt (E_r / γ_fluct) := by positivity
  have hsum_le : Real.sqrt E_W + Real.sqrt (E_r / γ_fluct) ≤ 2 - (5 * c₁ / 32) / β := by
    have hrew : (2 - (3 * c₁ / 16) / β) + (c₁ / 32) / β = 2 - (5 * c₁ / 32) / β := by ring
    linarith
  have hsq : (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ (2 - (5 * c₁ / 32) / β) ^ 2 :=
    pow_le_pow_left₀ hsum_nn hsum_le 2
  have hquad_le : (2 - (5 * c₁ / 32) / β) ^ 2 ≤ 4 - (c₁ / 2) / β := by
    have hdiff : (4 - (c₁ / 2) / β) - (2 - (5 * c₁ / 32) / β) ^ 2 =
        c₁ * (128 * β - 25 * c₁) / (1024 * β ^ 2) := by
      field_simp [hβ_pos.ne']; ring
    have hnum : 0 ≤ c₁ * (128 * β - 25 * c₁) / (1024 * β ^ 2) :=
      div_nonneg (mul_nonneg hc₁.le (by linarith)) (by positivity)
    linarith
  have hle : (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 ≤ 4 - (c₁ / 2) / β :=
    hsq.trans hquad_le
  have hlt : (Real.sqrt E_W + Real.sqrt (E_r / γ_fluct)) ^ 2 < 4 := by
    have hpos : 0 < (c₁ / 2) / β := by positivity
    linarith
  exact ⟨hle, hlt⟩

lemma su2_af_step_exact :
    2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2 =
      44 * Real.log 2 / (12 * Real.pi ^ 2) ∧
    4 * (2 * 4 * afBetaSlope YMMassGap.ContinuumTarget.Assembly.su2Gauge * Real.log 2) =
      44 * Real.log 2 / (3 * Real.pi ^ 2) := by
  unfold afBetaSlope
  have hca : YMMassGap.ContinuumTarget.Assembly.su2Gauge.ca = 2 := rfl
  rw [hca]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  constructor <;> field_simp [hpi] <;> ring

end DualThomsonSecondOrderAF

section SingleBoxRGBareRPBridge

section SingleBoxCompanionEndpoints

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

theorem single_box_rg_to_rigid (A : Torus.Action G) (K : ℕ) {t_c : ℕ} (ht_c : 3 ≤ t_c)
    (Z_eff : ℕ → ℕ → ℕ → ℕ → ℝ)
    (hmatch1 : Z_eff (4 * t_c) (4 * t_c) (4 * t_c) t_c =
      Torus.table A ν (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (2 ^ K * t_c))
    (hmatch2 : Z_eff (4 * t_c) (4 * t_c) (4 * t_c) (2 * t_c) =
      Torus.table A ν (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (2 * (2 ^ K * t_c)))
    (hPsi_eff : 2 * Z_eff (4 * t_c) (4 * t_c) (4 * t_c) t_c -
        Z_eff (4 * t_c) (4 * t_c) (4 * t_c) (2 * t_c) ≤ 1 / 10) :
    Torus.Rigid A ν := by
  have ht_phys : 3 ≤ 2 ^ K * t_c := ht_c.trans (Nat.le_mul_of_pos_left t_c (by positivity))
  exact rigid_of_4corner_tenth A ht_phys (by rwa [← hmatch1, ← hmatch2])

theorem single_box_rg_to_shift_pass {L : ℕ} (hl : 0 < L) (D : ℕ → ℕ) (b : Shift.Run G)
    (hrun : ∃ᶠ p in atTop, ∃ᶠ N in atTop,
      ∃ (K t_c : ℕ) (Z_eff : ℕ → ℕ → ℕ → ℕ → ℝ),
        3 ≤ t_c ∧ 11 ≤ 2 ^ K * t_c ∧ 192 * (2 ^ K * t_c) ≤ L * D N ∧
        3 * (L * D N) ≤ b.t p N ∧ 2 * (b.t p N : ℝ) = b.R p * D N ∧
        Z_eff (4 * t_c) (4 * t_c) (4 * t_c) t_c =
          Torus.table (b.action p N) ν (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (2 ^ K * t_c) ∧
        Z_eff (4 * t_c) (4 * t_c) (4 * t_c) (2 * t_c) =
          Torus.table (b.action p N) ν (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (4 * (2 ^ K * t_c)) (2 * (2 ^ K * t_c)) ∧
        2 * Z_eff (4 * t_c) (4 * t_c) (4 * t_c) t_c -
          Z_eff (4 * t_c) (4 * t_c) (4 * t_c) (2 * t_c) ≤ 1 / 10) :
    Shift.Pass b.R (b.cost ν) (Real.log (1900 / 96) / (2 * L)) := by
  refine shift_pass_of_4corner_tenth (ν := ν) hl D b
    (hrun.mono fun p hp => hp.mono fun N hN => ?_)
  rcases hN with ⟨K, t_c, Z_eff, _, h11, hle_LD, hn_LD, he, hm1, hm2, hPsi⟩
  exact ⟨2 ^ K * t_c, h11, hle_LD, hn_LD, he, by rwa [← hm1, ← hm2]⟩

end SingleBoxCompanionEndpoints

section SingleBoxFinalEndpoint

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGauge_sb (g : ContinuumTarget.Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace_sb (g : ContinuumTarget.Gauge) : BorelSpace g.G := ⟨rfl⟩

end SingleBoxFinalEndpoint

end SingleBoxRGBareRPBridge

end YMMassGap.ScaleAnomaly
