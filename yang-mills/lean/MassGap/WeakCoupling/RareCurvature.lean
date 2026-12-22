module

public import MassGap.WeakCoupling.ExplicitCorrector

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma twist_square (v : Direction L T → ℝ) :
    ∑ i : Direction L T, ∑ j : Direction L T, (twist v i j / 2) ^ 2 = 2 * ∑ i, v i ^ 2 := by
  rw [Fintype.sum_prod_type (f := fun i : Direction L T => ∑ j : Direction L T, (twist v i j / 2) ^ 2),
    Fintype.sum_prod_type (f := fun i : Direction L T => v i ^ 2), Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  have h : ∀ a : Fin 3, ∑ j : Direction L T, (twist v (e, a) j / 2) ^ 2 =
      ∑ b : Fin 3, (∑ c : Fin 3, su2Eps a b c * v (e, c)) ^ 2 := by
    intro a
    rw [Fintype.sum_prod_type (f := fun j : Direction L T => (twist v (e, a) j / 2) ^ 2),
      Finset.sum_eq_single e]
    · refine Finset.sum_congr rfl fun b _ => ?_
      unfold twist
      simp only [↓reduceIte]
      ring
    · intro e' _ hne
      refine Finset.sum_eq_zero fun b _ => ?_
      unfold twist
      simp [Ne.symm hne]
    · intro h; exact (h (Finset.mem_univ e)).elim
  simp_rw [h]
  simp only [Fin.sum_univ_three, su2Eps]
  norm_num
  ring

def keptCurvature (A : SmoothAction L T) (c δ : ℝ) (U : Config4 L T) (v : Direction L T → ℝ) : ℝ :=
  A.curvature c U v - 2 * δ * ∑ i, v i ^ 2 - δ / (1 - δ) * ∑ i, ∑ j,
    ((pull (fun i j k => A.slope c i j k U) v i j + pull (fun i j k => A.slope c i j k U) v j i) / 2) ^ 2

lemma square_split {δ : ℝ} (h1 : δ < 1) (D : Direction L T → Direction L T → ℝ)
    (v : Direction L T → ℝ) (b : Direction L T → Direction L T → ℝ)
    (comm : ∀ i j, D i j - D j i = twist v i j) :
    δ * ∑ i, ∑ j, D i j ^ 2 - 2 * δ * ∑ i, v i ^ 2 - δ / (1 - δ) * ∑ i, ∑ j, b i j ^ 2 ≤
      ∑ i, ∑ j, ((D j i + D i j) / 2 + b i j) ^ 2 := by
  have hd : 0 < 1 - δ := by linarith
  have cross : ∑ i, ∑ j, D i j ^ 2 = ∑ i, ∑ j, ((D j i + D i j) / 2) ^ 2 +
      ∑ i, ∑ j, (twist v i j / 2) ^ 2 := by
    have flip : ∑ i, ∑ j, D i j ^ 2 = ∑ i, ∑ j, D j i ^ 2 := Finset.sum_comm
    have : 2 * ∑ i, ∑ j, D i j ^ 2 = 2 * (∑ i, ∑ j, ((D j i + D i j) / 2) ^ 2 +
        ∑ i, ∑ j, (twist v i j / 2) ^ 2) := by
      calc _ = ∑ i, ∑ j, D i j ^ 2 + ∑ i, ∑ j, D j i ^ 2 := by rw [← flip]; ring
        _ = _ := by
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← comm i j]; ring
    linarith
  rw [twist_square] at cross
  have point : ∀ i j, δ * ((D j i + D i j) / 2) ^ 2 - δ / (1 - δ) * b i j ^ 2 ≤
      ((D j i + D i j) / 2 + b i j) ^ 2 := by
    intro i j
    obtain ⟨x, hx⟩ : ∃ x, x = (D j i + D i j) / 2 := ⟨_, rfl⟩
    rw [← hx]
    have e : (x + b i j) ^ 2 - (δ * x ^ 2 - δ / (1 - δ) * b i j ^ 2) =
        ((1 - δ) * x + b i j) ^ 2 / (1 - δ) := by field_simp; ring
    have : 0 ≤ ((1 - δ) * x + b i j) ^ 2 / (1 - δ) := by positivity
    linarith
  calc _ = ∑ i, ∑ j, (δ * ((D j i + D i j) / 2) ^ 2 - δ / (1 - δ) * b i j ^ 2) := by
        simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [cross]; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => point i j

theorem rare_curvature_energy (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {m ρ σ δ : ℝ} (h1 : δ < 1) (P : Potential A F m)
    {N : Direction L T → Config4 L T → ℝ} (cN : ∀ j, Continuous (N j))
    (curved : ∀ U v, ρ * ∑ i, v i ^ 2 - ∑ j, N j U * v j ^ 2 ≤ keptCurvature A c δ U v)
    (control : ∀ (j : Direction L T) (f : Config4 L T → ℝ) (Df : Direction L T → Config4 L T → ℝ),
      (∀ i, HasLinkLeftDeriv i.1 i.2 f (Df i)) →
      ∫ U, N j U * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
        δ * ∫ U, (∑ i, Df i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T +
          σ * ∫ U, f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T) :
    (ρ - σ) * ∫ U, (∑ e, ∑ a, P.D1 (e, a) U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (∑ e, ∑ a, (-P.D2 (e, a) (e, a) U + A.D1 (e, a) U * P.D1 (e, a) U)) ^ 2 *
        Real.exp (-A.S U) ∂configHaar4 L T := by
  have cw : Continuous fun U => Real.exp (-A.S U) :=
    Real.continuous_exp.comp (A.h1 (default, 0)).1.neg
  have cv : ∀ i, Continuous (P.D1 i) := fun i => (P.h1 i).2.1
  have cD : ∀ i j, Continuous (P.D2 i j) := fun i j => (P.h2 i j).2.1
  have ident := noise_cancelled_identity (S := A.S) (XS := fun e a => A.D1 (e, a))
    (XXS := fun e a e' b => A.D2 (e, a) (e', b))
    (fun e a => A.h1 (e, a)) (fun e a e' b => A.h2 (e', b) (e, a))
    (fun e a e' b U => by
      have h := A.comm (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (u := P.u) (Xu := fun e a => P.D1 (e, a)) (XXu := fun e a e' b => P.D2 (e, a) (e', b))
    (XXXu := fun e a e' b e'' d => P.D3 (e, a) (e', b) (e'', d))
    (fun e a => P.h1 (e, a)) (fun e a e' b => P.h2 (e', b) (e, a))
    (fun e a e' b e'' d => P.h3 (e'', d) (e', b) (e, a))
    (fun e a e' b U => by
      have h := P.comm (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (fun e a e' b e'' d U => by
      have h := P.comm2 (e'', d) (e', b) (e, a) U
      dsimp only at h ⊢
      exact h)
    (M := fun i j k => A.slope c i j k) (DM := fun i j k => A.spread c i j k)
    (A.slope_deriv c) (A.slope_symm c)
  rw [ident]
  obtain ⟨g, hg⟩ : ∃ g : Config4 L T → ℝ, g = fun U => ∑ i, P.D1 i U ^ 2 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : Config4 L T → ℝ, n = fun U => ∑ j, N j U * P.D1 j U ^ 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Config4 L T → ℝ, d = fun U => ∑ j, ∑ i, P.D2 i j U ^ 2 := ⟨_, rfl⟩
  have cg : Continuous g := by rw [hg]; exact continuous_finsetSum _ fun i _ => (cv i).pow 2
  have cn : Continuous n := by
    rw [hn]; exact continuous_finsetSum _ fun j _ => (cN j).mul ((cv j).pow 2)
  have cd : Continuous d := by
    rw [hd]; exact continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun i _ => (cD i j).pow 2
  have ig : Integrable (fun U => g U * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous (cg.mul cw)
  have iN : Integrable (fun U => n U * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous (cn.mul cw)
  have id1 : Integrable (fun U => d U * Real.exp (-A.S U)) (configHaar4 L T) :=
    integrable_of_continuous (cd.mul cw)
  have rare : ∫ U, n U * Real.exp (-A.S U) ∂configHaar4 L T ≤
      δ * ∫ U, d U * Real.exp (-A.S U) ∂configHaar4 L T +
        σ * ∫ U, g U * Real.exp (-A.S U) ∂configHaar4 L T := by
    rw [hn, hd, hg]
    simp_rw [Finset.sum_mul (s := (Finset.univ : Finset (Direction L T)))]
    rw [integral_sum_continuous (fun (j : Direction L T) U =>
        N j U * P.D1 j U ^ 2 * Real.exp (-A.S U)) fun j => ((cN j).mul ((cv j).pow 2)).mul cw,
      integral_sum_continuous (fun (j : Direction L T) U =>
        ∑ i, P.D2 i j U ^ 2 * Real.exp (-A.S U)) fun j =>
          continuous_finsetSum _ fun i _ => ((cD i j).pow 2).mul cw,
      integral_sum_continuous (fun (j : Direction L T) U =>
        P.D1 j U ^ 2 * Real.exp (-A.S U)) fun j => ((cv j).pow 2).mul cw,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h := control j (P.D1 j) (fun i => P.D2 i j) fun i => P.h2 i j
    simp_rw [Finset.sum_mul] at h
    exact h
  have point : ∀ U, ρ * (g U * Real.exp (-A.S U)) - n U * Real.exp (-A.S U) +
      δ * (d U * Real.exp (-A.S U)) ≤
      (correctedCurvature
          (fun i j => (A.D2 j i U + A.D2 i j U) / 2) (fun i => A.D1 i U)
          (fun i j k => A.slope c i j k U) (fun i j k => A.spread c i j k U) (fun i => P.D1 i U) +
        ∑ i : Direction L T, ∑ j : Direction L T,
          ((P.D2 j i U + P.D2 i j U) / 2 +
            (pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) i j +
              pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) j i) / 2) ^ 2) *
          Real.exp (-A.S U) := by
    intro U
    have h2 := curved U fun i => P.D1 i U
    have h3 := square_split h1 (fun i j => P.D2 i j U) (fun i => P.D1 i U)
      (fun i j => (pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) i j +
        pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) j i) / 2)
      fun i j => by
        have h := P.comm i j U
        rw [h]
        unfold twist
        by_cases e : i.1 = j.1
        · simp [e]
        · simp [e]
    have h4 : d U = ∑ i, ∑ j, P.D2 i j U ^ 2 := by rw [hd]; exact Finset.sum_comm
    have h5 : ρ * g U - n U + δ * d U ≤ correctedCurvature
          (fun i j => (A.D2 j i U + A.D2 i j U) / 2) (fun i => A.D1 i U)
          (fun i j k => A.slope c i j k U) (fun i j k => A.spread c i j k U) (fun i => P.D1 i U) +
        ∑ i : Direction L T, ∑ j : Direction L T,
          ((P.D2 j i U + P.D2 i j U) / 2 +
            (pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) i j +
              pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) j i) / 2) ^ 2 := by
      rw [h4, hg, hn]
      unfold keptCurvature SmoothAction.curvature SmoothAction.bend at h2
      dsimp only at h2 h3 ⊢
      linarith
    calc _ = (ρ * g U - n U + δ * d U) * Real.exp (-A.S U) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
  have left : Integrable (fun U => ρ * (g U * Real.exp (-A.S U)) - n U * Real.exp (-A.S U) +
      δ * (d U * Real.exp (-A.S U))) (configHaar4 L T) :=
    ((ig.const_mul ρ).sub iN).add (id1.const_mul δ)
  have right : Integrable (fun U => (correctedCurvature
          (fun i j => (A.D2 j i U + A.D2 i j U) / 2) (fun i => A.D1 i U)
          (fun i j k => A.slope c i j k U) (fun i j k => A.spread c i j k U) (fun i => P.D1 i U) +
        ∑ i : Direction L T, ∑ j : Direction L T,
          ((P.D2 j i U + P.D2 i j U) / 2 +
            (pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) i j +
              pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) j i) / 2) ^ 2) *
          Real.exp (-A.S U)) (configHaar4 L T) := by
    have cp : ∀ i j : Direction L T, Continuous fun U =>
        pull (fun i j k => A.slope c i j k U) (fun i => P.D1 i U) i j := fun i j =>
      continuous_finsetSum _ fun k _ => (A.slope_deriv c i j k).1.mul (cv k)
    refine integrable_of_continuous (((continuous_corrected
      (fun i j => ((A.h2 j i).2.1.add (A.h2 i j).2.1).div_const 2) (fun i => (A.h1 i).2.1)
      (fun i j k => (A.slope_deriv c i j k).1) (fun i j k => (A.slope_deriv c i j k).2.1) cv).add ?_).mul cw)
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (((((cD j i).add (cD i j)).div_const 2).add (((cp i j).add (cp j i)).div_const 2)).pow 2)
  have total := integral_mono left right point
  have value : ∫ U, (ρ * (g U * Real.exp (-A.S U)) - n U * Real.exp (-A.S U) +
      δ * (d U * Real.exp (-A.S U))) ∂configHaar4 L T =
      ρ * ∫ U, g U * Real.exp (-A.S U) ∂configHaar4 L T -
        ∫ U, n U * Real.exp (-A.S U) ∂configHaar4 L T +
          δ * ∫ U, d U * Real.exp (-A.S U) ∂configHaar4 L T := by
    have j1 : Integrable (fun U => ρ * (g U * Real.exp (-A.S U)) - n U * Real.exp (-A.S U))
      (configHaar4 L T) := (ig.const_mul ρ).sub iN
    rw [integral_add j1 (id1.const_mul δ), integral_sub (ig.const_mul ρ) iN, integral_const_mul,
      integral_const_mul]
  have flat : ∀ U, ∑ e, ∑ a, P.D1 (e, a) U ^ 2 = g U := fun U => by
    rw [hg]; exact (Fintype.sum_prod_type (f := fun i : Direction L T => P.D1 i U ^ 2)).symm
  simp_rw [flat]
  have bound : (ρ - σ) * ∫ U, g U * Real.exp (-A.S U) ∂configHaar4 L T ≤
      ∫ U, (ρ * (g U * Real.exp (-A.S U)) - n U * Real.exp (-A.S U) +
        δ * (d U * Real.exp (-A.S U))) ∂configHaar4 L T := by
    rw [value]; linarith
  exact bound.trans total

theorem rare_curvature_gap (A : SmoothAction L T) (c : ℝ) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a))
    {m ρ σ δ : ℝ} (h1 : δ < 1) (hσ : σ < ρ) (P : Potential A F m)
    {N : Direction L T → Config4 L T → ℝ} (cN : ∀ j, Continuous (N j))
    (curved : ∀ U v, ρ * ∑ i, v i ^ 2 - ∑ j, N j U * v j ^ 2 ≤ keptCurvature A c δ U v)
    (control : ∀ (j : Direction L T) (f : Config4 L T → ℝ) (Df : Direction L T → Config4 L T → ℝ),
      (∀ i, HasLinkLeftDeriv i.1 i.2 f (Df i)) →
      ∫ U, N j U * f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
        δ * ∫ U, (∑ i, Df i U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T +
          σ * ∫ U, f U ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T) :
    ∫ U, (F U - m) ^ 2 * Real.exp (-A.S U) ∂configHaar4 L T ≤
      (1 / (ρ - σ)) * ∫ U, (∑ e, ∑ a, XF e a U ^ 2) * Real.exp (-A.S U) ∂configHaar4 L T :=
  gap_of_energy (S := A.S) (XS := fun e a => A.D1 (e, a)) (u := P.u)
    (Xu := fun e a => P.D1 (e, a)) (XXu := fun e a e' b => P.D2 (e, a) (e', b))
    (fun e a => A.h1 (e, a)) (fun e a => P.h1 (e, a)) (fun e a e' b => P.h2 (e', b) (e, a))
    hF (sub_pos.mpr hσ) P.solves (rare_curvature_energy A c h1 P cN curved control)

end YMMassGap.WeakCoupling
