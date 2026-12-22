module

public import MassGap.Lattice.Wilson4D
public import MassGap.ThermalBridge.Wilson
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators Classical
open MeasureTheory Set Real Topology Filter
open YMMassGap

namespace YMMassGap.MasterAssembly.SU2SchwingerDyson

def qdot (u v : Fin 4 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2 + u 3 * v 3

def qnormSq (v : Fin 4 → ℝ) : ℝ := qdot v v

theorem qdot_comm (u v : Fin 4 → ℝ) : qdot u v = qdot v u := by
  unfold qdot; ring

theorem qdot_add_right (u v w : Fin 4 → ℝ) :
    qdot u (fun k => v k + w k) = qdot u v + qdot u w := by
  unfold qdot; ring

theorem qdot_sum_right {ι : Type*} (s : Finset ι) (u : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    qdot u (fun k => ∑ i ∈ s, f i k) = ∑ i ∈ s, qdot u (f i) := by
  unfold qdot
  simp only [Finset.mul_sum, Finset.sum_add_distrib]

theorem qdot_su2_eq_inner (g h : SU2) : qdot g.1 h.1 = SU2.inner g h := rfl

theorem qdot_su2_eq_normTrace_mul_inv (g h : SU2) :
    qdot g.1 h.1 = SU2.normTrace (g * h⁻¹) :=
  (SU2.normTrace_mul_inv g h).symm

theorem qnormSq_su2 (g : SU2) : qnormSq g.1 = 1 := by
  have hg := g.2
  unfold qnormSq qdot
  rw [show g.1 0 * g.1 0 + g.1 1 * g.1 1 + g.1 2 * g.1 2 + g.1 3 * g.1 3 =
    g.1 0 ^ 2 + g.1 1 ^ 2 + g.1 2 ^ 2 + g.1 3 ^ 2 by ring]
  exact hg

theorem qnormSq_nonneg (v : Fin 4 → ℝ) : 0 ≤ qnormSq v := by
  unfold qnormSq qdot
  nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]

theorem qdot_sq_le (u v : Fin 4 → ℝ) : (qdot u v) ^ 2 ≤ qnormSq u * qnormSq v := by
  have hlag : qnormSq u * qnormSq v - (qdot u v) ^ 2 =
      (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by
    unfold qnormSq qdot; ring
  have hnn : 0 ≤ (u 0 * v 1 - u 1 * v 0) ^ 2 + (u 0 * v 2 - u 2 * v 0) ^ 2 +
      (u 0 * v 3 - u 3 * v 0) ^ 2 + (u 1 * v 2 - u 2 * v 1) ^ 2 +
      (u 1 * v 3 - u 3 * v 1) ^ 2 + (u 2 * v 3 - u 3 * v 2) ^ 2 := by positivity
  linarith

def imagUnit (i : Fin 3) : SU2 :=
  ⟨fun k => match i, k with
    | 0, 1 => 1
    | 1, 2 => 1
    | 2, 3 => 1
    | _, _ => 0, by fin_cases i <;> norm_num⟩

def rotPath (i : Fin 3) (t : ℝ) : SU2 :=
  ⟨fun k => if k = 0 then Real.cos t else if k = i.succ then Real.sin t else 0, by
    fin_cases i <;> simp [Real.cos_sq_add_sin_sq]⟩

theorem rotPath_mul_coord (i : Fin 3) (t : ℝ) (u : SU2) (k : Fin 4) :
    (rotPath i t * u).1 k =
      Real.cos t * u.1 k + Real.sin t * (imagUnit i * u).1 k := by
  change SU2.qmul (rotPath i t).1 u.1 k =
    Real.cos t * u.1 k + Real.sin t * SU2.qmul (imagUnit i).1 u.1 k
  fin_cases i <;> fin_cases k <;> simp [SU2.qmul, rotPath, imagUnit] <;> ring

theorem imagUnit_mul_imagUnit_coord (i : Fin 3) (u : SU2) (k : Fin 4) :
    (imagUnit i * (imagUnit i * u)).1 k = -(u.1 k) := by
  change SU2.qmul (imagUnit i).1 (SU2.qmul (imagUnit i).1 u.1) k = -(u.1 k)
  fin_cases i <;> fin_cases k <;> simp [SU2.qmul, imagUnit]

theorem qdot_rotPath_mul (i : Fin 3) (t : ℝ) (u : SU2) (v : Fin 4 → ℝ) :
    qdot (rotPath i t * u).1 v =
      Real.cos t * qdot u.1 v + Real.sin t * qdot (imagUnit i * u).1 v := by
  unfold qdot
  simp_rw [rotPath_mul_coord]
  ring

theorem qdot_imagUnit_rotPath_mul (i : Fin 3) (t : ℝ) (u : SU2) (v : Fin 4 → ℝ) :
    qdot (imagUnit i * (rotPath i t * u)).1 v =
      Real.cos t * qdot (imagUnit i * u).1 v - Real.sin t * qdot u.1 v := by
  have hcomm : imagUnit i * (rotPath i t * u) = rotPath i t * (imagUnit i * u) := by
    apply Subtype.ext; funext k
    change SU2.qmul (imagUnit i).1 (SU2.qmul (rotPath i t).1 u.1) k =
      SU2.qmul (rotPath i t).1 (SU2.qmul (imagUnit i).1 u.1) k
    fin_cases i <;> fin_cases k <;> simp [SU2.qmul, rotPath, imagUnit] <;> ring
  rw [hcomm, qdot_rotPath_mul]
  have hneg : qdot (imagUnit i * (imagUnit i * u)).1 v = -(qdot u.1 v) := by
    unfold qdot
    simp_rw [imagUnit_mul_imagUnit_coord]
    ring
  rw [hneg]
  ring

theorem su2_parseval (u : SU2) (v : Fin 4 → ℝ) :
    (qdot u.1 v) ^ 2 + ∑ i : Fin 3, (qdot (imagUnit i * u).1 v) ^ 2 = qnormSq v := by
  have hu := u.2
  have h0 : ∀ k, (imagUnit 0 * u).1 k = SU2.qmul (imagUnit 0).1 u.1 k := fun _ => rfl
  have h1 : ∀ k, (imagUnit 1 * u).1 k = SU2.qmul (imagUnit 1).1 u.1 k := fun _ => rfl
  have h2 : ∀ k, (imagUnit 2 * u).1 k = SU2.qmul (imagUnit 2).1 u.1 k := fun _ => rfl
  rw [Fin.sum_univ_three]
  simp only [qdot, qnormSq, h0, h1, h2]
  simp only [SU2.qmul, imagUnit]
  linear_combination (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) * hu

theorem continuous_qdot_su2 (v : Fin 4 → ℝ) : Continuous (fun u : SU2 => qdot u.1 v) := by
  unfold qdot
  exact ((((continuous_su2_coord 0).mul continuous_const).add
    ((continuous_su2_coord 1).mul continuous_const)).add
    ((continuous_su2_coord 2).mul continuous_const)).add
    ((continuous_su2_coord 3).mul continuous_const)

private theorem hasDerivAt_rot_integrand (β A B R : ℝ) :
    HasDerivAt
      (fun t : ℝ => (Real.cos t * B - Real.sin t * A) *
        Real.exp (β * (R + (Real.cos t * A + Real.sin t * B))))
      ((-A + β * B ^ 2) * Real.exp (β * (R + A))) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => Real.cos t * B - Real.sin t * A) (-A) 0 := by
    have hc := (Real.hasDerivAt_cos 0).mul_const B
    have hs := (Real.hasDerivAt_sin 0).mul_const A
    convert hc.sub hs using 1
    simp
  have h2 : HasDerivAt
      (fun t : ℝ => β * (R + (Real.cos t * A + Real.sin t * B))) (β * B) 0 := by
    have hc := (Real.hasDerivAt_cos 0).mul_const A
    have hs := (Real.hasDerivAt_sin 0).mul_const B
    have ha := (hc.add hs).const_add R
    convert ha.const_mul β using 1
    simp
  have he := h2.exp
  have hm := h1.mul he
  convert hm using 1
  simp
  ring

theorem su2_single_link_schwinger_dyson (β : ℝ) (v : Fin 4 → ℝ) :
    β * (∫ u : SU2, (qnormSq v - (qdot u.1 v) ^ 2) * Real.exp (β * qdot u.1 v) ∂su2Haar) =
      3 * (∫ u : SU2, qdot u.1 v * Real.exp (β * qdot u.1 v) ∂su2Haar) := by
  have hdir : ∀ i : Fin 3,
      β * (∫ u : SU2, (qdot (imagUnit i * u).1 v) ^ 2 * Real.exp (β * qdot u.1 v) ∂su2Haar) =
        ∫ u : SU2, qdot u.1 v * Real.exp (β * qdot u.1 v) ∂su2Haar := by
    intro i
    let A : SU2 → ℝ := fun u => qdot u.1 v
    let B : SU2 → ℝ := fun u => qdot (imagUnit i * u).1 v
    let F : ℝ → SU2 → ℝ := fun t u =>
      (Real.cos t * B u - Real.sin t * A u) *
        Real.exp (β * (Real.cos t * A u + Real.sin t * B u))
    let F' : ℝ → SU2 → ℝ := fun t u =>
      ((-Real.sin t * B u - Real.cos t * A u) +
        (Real.cos t * B u - Real.sin t * A u) *
          (β * (-Real.sin t * A u + Real.cos t * B u))) *
        Real.exp (β * (Real.cos t * A u + Real.sin t * B u))
    have hA_cont : Continuous A := continuous_qdot_su2 v
    have hB_cont : Continuous B :=
      (continuous_qdot_su2 v).comp (continuous_const.mul continuous_id)
    have hAB_bound : ∀ u : SU2, |A u| ≤ Real.sqrt (qnormSq v) ∧ |B u| ≤ Real.sqrt (qnormSq v) := by
      intro u
      have hsqA : (A u) ^ 2 ≤ qnormSq v := by
        simpa [A, qnormSq_su2] using qdot_sq_le u.1 v
      have hsqB : (B u) ^ 2 ≤ qnormSq v := by
        simpa [B, qnormSq_su2] using qdot_sq_le (imagUnit i * u).1 v
      exact ⟨(Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rwa [sq_abs]),
        (Real.le_sqrt (abs_nonneg _) (qnormSq_nonneg v)).mpr (by rwa [sq_abs])⟩
    let M : ℝ := Real.sqrt (qnormSq v)
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    have hF_const : ∀ t : ℝ, ∫ u : SU2, F t u ∂su2Haar = ∫ u : SU2, F 0 u ∂su2Haar := by
      intro t
      have hpt : (fun u : SU2 => F t u) =
          fun u : SU2 => F 0 (rotPath i t * u) := by
        funext u
        simp only [F, A, B, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, sub_zero, add_zero]
        rw [qdot_imagUnit_rotPath_mul, qdot_rotPath_mul]
      rw [hpt]
      exact integral_su2Haar_mul_left (rotPath i t) (F 0)
    have hderiv_zero : HasDerivAt (fun t : ℝ => ∫ u : SU2, F t u ∂su2Haar) 0 0 := by
      have heq : (fun t : ℝ => ∫ u : SU2, F t u ∂su2Haar) = fun _ => ∫ u : SU2, F 0 u ∂su2Haar :=
        funext hF_const
      rw [heq]
      exact hasDerivAt_const 0 _
    let C : ℝ := (2 * M + (2 * M) * (|β| * (2 * M))) * Real.exp (|β| * (2 * M))
    have hderiv_int :
        HasDerivAt (fun t : ℝ => ∫ u : SU2, F t u ∂su2Haar) (∫ u : SU2, F' 0 u ∂su2Haar) 0 := by
      have hcF : ∀ t : ℝ, Continuous (F t) := fun t =>
        ((continuous_const.mul hB_cont).sub (continuous_const.mul hA_cont)).mul
          ((continuous_const.mul
            ((continuous_const.mul hA_cont).add (continuous_const.mul hB_cont))).rexp)
      have hcF'0 : Continuous (F' 0) := by
        dsimp only [F']
        exact (((continuous_const.mul hB_cont).sub (continuous_const.mul hA_cont)).add
          (((continuous_const.mul hB_cont).sub (continuous_const.mul hA_cont)).mul
            (continuous_const.mul
              ((continuous_const.mul hA_cont).add (continuous_const.mul hB_cont))))).mul
          ((continuous_const.mul
            ((continuous_const.mul hA_cont).add (continuous_const.mul hB_cont))).rexp)
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := su2Haar) (F := F) (F' := F') (bound := fun _ => C)
        (Metric.ball_mem_nhds (0 : ℝ) one_pos)
        (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
        ((hcF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hcF'0.aestronglyMeasurable
        (Eventually.of_forall fun u t _ => by
          obtain ⟨hAu, hBu⟩ := hAB_bound u
          have hlin1 : |Real.cos t * A u + Real.sin t * B u| ≤ 2 * M := by
            calc
              |Real.cos t * A u + Real.sin t * B u|
                  ≤ |Real.cos t * A u| + |Real.sin t * B u| := abs_add_le _ _
              _ = |Real.cos t| * |A u| + |Real.sin t| * |B u| := by rw [abs_mul, abs_mul]
              _ ≤ 1 * M + 1 * M := add_le_add
                    (mul_le_mul (Real.abs_cos_le_one t) hAu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_sin_le_one t) hBu (abs_nonneg _) zero_le_one)
              _ = 2 * M := by ring
          have hlin2 : |Real.cos t * B u - Real.sin t * A u| ≤ 2 * M := by
            calc
              |Real.cos t * B u - Real.sin t * A u|
                  ≤ |Real.cos t * B u| + |Real.sin t * A u| := abs_sub _ _
              _ = |Real.cos t| * |B u| + |Real.sin t| * |A u| := by rw [abs_mul, abs_mul]
              _ ≤ 1 * M + 1 * M := add_le_add
                    (mul_le_mul (Real.abs_cos_le_one t) hBu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_sin_le_one t) hAu (abs_nonneg _) zero_le_one)
              _ = 2 * M := by ring
          have hlin3 : |-Real.sin t * B u - Real.cos t * A u| ≤ 2 * M := by
            calc
              |-Real.sin t * B u - Real.cos t * A u|
                  ≤ |-Real.sin t * B u| + |Real.cos t * A u| := abs_sub _ _
              _ = |Real.sin t| * |B u| + |Real.cos t| * |A u| := by
                    rw [abs_mul, abs_neg, abs_mul]
              _ ≤ 1 * M + 1 * M := add_le_add
                    (mul_le_mul (Real.abs_sin_le_one t) hBu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_cos_le_one t) hAu (abs_nonneg _) zero_le_one)
              _ = 2 * M := by ring
          have hlin4 : |-Real.sin t * A u + Real.cos t * B u| ≤ 2 * M := by
            calc
              |-Real.sin t * A u + Real.cos t * B u|
                  ≤ |-Real.sin t * A u| + |Real.cos t * B u| := abs_add_le _ _
              _ = |Real.sin t| * |A u| + |Real.cos t| * |B u| := by
                    rw [abs_mul, abs_neg, abs_mul]
              _ ≤ 1 * M + 1 * M := add_le_add
                    (mul_le_mul (Real.abs_sin_le_one t) hAu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_cos_le_one t) hBu (abs_nonneg _) zero_le_one)
              _ = 2 * M := by ring
          have hexp_le : Real.exp (β * (Real.cos t * A u + Real.sin t * B u)) ≤
              Real.exp (|β| * (2 * M)) := by
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left hlin1 (abs_nonneg β)
          dsimp only [F', C]
          rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          calc
            |(-Real.sin t * B u - Real.cos t * A u) +
                (Real.cos t * B u - Real.sin t * A u) *
                  (β * (-Real.sin t * A u + Real.cos t * B u))|
                ≤ |-Real.sin t * B u - Real.cos t * A u| +
                  |(Real.cos t * B u - Real.sin t * A u) *
                    (β * (-Real.sin t * A u + Real.cos t * B u))| := abs_add_le _ _
            _ = |-Real.sin t * B u - Real.cos t * A u| +
                  |Real.cos t * B u - Real.sin t * A u| *
                    (|β| * |-Real.sin t * A u + Real.cos t * B u|) := by
                  rw [abs_mul, abs_mul]
            _ ≤ 2 * M + (2 * M) * (|β| * (2 * M)) := by
                  refine add_le_add hlin3 ?_
                  exact mul_le_mul hlin2
                    (mul_le_mul_of_nonneg_left hlin4 (abs_nonneg β))
                    (by positivity) (by positivity))
        (integrable_const C)
        (Eventually.of_forall fun u t _ => by
          have d1 : HasDerivAt (fun s : ℝ => Real.cos s * B u - Real.sin s * A u)
              (-Real.sin t * B u - Real.cos t * A u) t :=
            ((Real.hasDerivAt_cos t).mul_const (B u)).sub ((Real.hasDerivAt_sin t).mul_const (A u))
          have d2 : HasDerivAt (fun s : ℝ => β * (Real.cos s * A u + Real.sin s * B u))
              (β * (-Real.sin t * A u + Real.cos t * B u)) t :=
            (((Real.hasDerivAt_cos t).mul_const (A u)).add
              ((Real.hasDerivAt_sin t).mul_const (B u))).const_mul β
          have dm := d1.mul d2.exp
          convert dm using 1
          dsimp only [F']
          ring)
      exact h.2
    have hzero : ∫ u : SU2, F' 0 u ∂su2Haar = 0 := hderiv_int.unique hderiv_zero
    have hF'0 : (fun u : SU2 => F' 0 u) =
        fun u : SU2 => β * ((B u) ^ 2 * Real.exp (β * A u)) - A u * Real.exp (β * A u) := by
      funext u
      simp only [F', Real.cos_zero, Real.sin_zero]
      ring
    have int1 : Integrable (fun u : SU2 => (B u) ^ 2 * Real.exp (β * A u)) su2Haar :=
      ((hB_cont.pow 2).mul (continuous_const.mul hA_cont).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have int2 : Integrable (fun u : SU2 => A u * Real.exp (β * A u)) su2Haar :=
      (hA_cont.mul (continuous_const.mul hA_cont).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hF'0, integral_sub (int1.const_mul β) int2, integral_const_mul] at hzero
    linarith
  have hsum :
      β * (∫ u : SU2, (∑ i : Fin 3, (qdot (imagUnit i * u).1 v) ^ 2) *
          Real.exp (β * qdot u.1 v) ∂su2Haar) =
        3 * (∫ u : SU2, qdot u.1 v * Real.exp (β * qdot u.1 v) ∂su2Haar) := by
    have hA_cont : Continuous (fun u : SU2 => qdot u.1 v) := continuous_qdot_su2 v
    have hint : ∀ i : Fin 3,
        Integrable (fun u : SU2 => (qdot (imagUnit i * u).1 v) ^ 2 * Real.exp (β * qdot u.1 v))
          su2Haar := fun i =>
      ((((continuous_qdot_su2 v).comp (continuous_const.mul continuous_id)).pow 2).mul
        (continuous_const.mul hA_cont).rexp).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hpt : (fun u : SU2 => (∑ i : Fin 3, (qdot (imagUnit i * u).1 v) ^ 2) *
          Real.exp (β * qdot u.1 v)) =
        fun u : SU2 => ∑ i : Fin 3, (qdot (imagUnit i * u).1 v) ^ 2 *
          Real.exp (β * qdot u.1 v) := by
      funext u; rw [Finset.sum_mul]
    rw [hpt, integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
    have h3 : (∑ i : Fin 3, β * ∫ u : SU2, (qdot (imagUnit i * u).1 v) ^ 2 *
          Real.exp (β * qdot u.1 v) ∂su2Haar) =
        ∑ _i : Fin 3, ∫ u : SU2, qdot u.1 v * Real.exp (β * qdot u.1 v) ∂su2Haar :=
      Finset.sum_congr rfl fun i _ => hdir i
    rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hparseval : (fun u : SU2 => (qnormSq v - (qdot u.1 v) ^ 2) * Real.exp (β * qdot u.1 v)) =
      fun u : SU2 => (∑ i : Fin 3, (qdot (imagUnit i * u).1 v) ^ 2) *
        Real.exp (β * qdot u.1 v) := by
    funext u
    congr 1
    linarith [su2_parseval u v]
  rw [hparseval]
  exact hsum

theorem u1_single_link_schwinger_dyson (β r : ℝ) :
    β * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r ^ 2 - (r * Real.cos θ) ^ 2) * Real.exp (β * (r * Real.cos θ))) =
      1 * (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (r * Real.cos θ) * Real.exp (β * (r * Real.cos θ))) := by
  let F : ℝ → ℝ := fun θ => (r * Real.sin θ) * Real.exp (β * (r * Real.cos θ))
  let F' : ℝ → ℝ := fun θ =>
    ((r * Real.cos θ) - β * (r * Real.sin θ) ^ 2) * Real.exp (β * (r * Real.cos θ))
  have hderiv : ∀ θ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt F (F' θ) θ := fun θ _ => by
    have d1 : HasDerivAt (fun x => r * Real.sin x) (r * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul r
    have d2 : HasDerivAt (fun x => β * (r * Real.cos x)) (β * (r * (-Real.sin θ))) θ :=
      ((Real.hasDerivAt_cos θ).const_mul r).const_mul β
    convert d1.mul d2.exp using 1
    dsimp only [F']
    ring
  have hint : IntervalIntegrable F' volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      (((continuous_const.mul Real.continuous_cos).sub
        (continuous_const.mul ((continuous_const.mul Real.continuous_sin).pow 2))).mul
        ((continuous_const.mul (continuous_const.mul Real.continuous_cos)).rexp)) _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), F' θ = 0 := by
    rw [hftc]
    simp [F, Real.sin_zero, Real.sin_two_mul]
  have hint1 : IntervalIntegrable
      (fun θ => (r * Real.cos θ) * Real.exp (β * (r * Real.cos θ))) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      ((continuous_const.mul Real.continuous_cos).mul
        ((continuous_const.mul (continuous_const.mul Real.continuous_cos)).rexp)) _ _
  have hint2 : IntervalIntegrable
      (fun θ => (r * Real.sin θ) ^ 2 * Real.exp (β * (r * Real.cos θ))) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable
      (((continuous_const.mul Real.continuous_sin).pow 2).mul
        ((continuous_const.mul (continuous_const.mul Real.continuous_cos)).rexp)) _ _
  have hsplit : F' = fun θ =>
      (r * Real.cos θ) * Real.exp (β * (r * Real.cos θ)) -
        β * ((r * Real.sin θ) ^ 2 * Real.exp (β * (r * Real.cos θ))) := by
    funext θ; dsimp only [F']; ring
  rw [hsplit, intervalIntegral.integral_sub hint1 (hint2.const_mul β),
    intervalIntegral.integral_const_mul] at hzero
  have hsin_eq : (fun θ => (r ^ 2 - (r * Real.cos θ) ^ 2) * Real.exp (β * (r * Real.cos θ))) =
      fun θ => (r * Real.sin θ) ^ 2 * Real.exp (β * (r * Real.cos θ)) := by
    funext θ
    congr 1
    have hsc := Real.sin_sq_add_cos_sq θ
    nlinarith
  rw [hsin_eq, one_mul]
  linarith

section Lattice4DSD

variable {L T : ℕ} [NeZero L] [NeZero T]

def singleLinkMul (e₀ : Link4 L T) (h : SU2) (U : Config4 L T) : Config4 L T :=
  fun e => if e = e₀ then h * U e else U e

def singleLinkMulEquiv (e₀ : Link4 L T) (h : SU2) : Config4 L T ≃ᵐ Config4 L T :=
  piMulEquiv (fun e => if e = e₀ then h else 1) (fun _ => 1)

omit [NeZero L] [NeZero T] in
theorem singleLinkMulEquiv_apply (e₀ : Link4 L T) (h : SU2) (U : Config4 L T) :
    singleLinkMulEquiv e₀ h U = singleLinkMul e₀ h U := by
  funext e
  by_cases h0 : e = e₀ <;> simp [singleLinkMulEquiv, singleLinkMul, piMulEquiv, h0]

omit [NeZero L] [NeZero T] in
theorem measurePreserving_singleLinkMulEquiv (e₀ : Link4 L T) (h : SU2) :
    MeasurePreserving (singleLinkMulEquiv e₀ h) (configHaar4 L T) (configHaar4 L T) :=
  measurePreserving_piHaar_mul (fun e => if e = e₀ then h else 1) (fun _ => 1)

def fwdStaple4 (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : SU2 :=
  U (x, ν) * U (stepSite4 x ν, μ) * (U (stepSite4 x μ, ν))⁻¹

def bwdStaple4 (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : SU2 :=
  (U (backSite4 x ν, ν))⁻¹ * U (backSite4 x ν, μ) * U (stepSite4 (backSite4 x ν) μ, ν)

def stapleSum4 (U : Config4 L T) (e : Link4 L T) : Fin 4 → ℝ :=
  fun k => ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
    ((fwdStaple4 U e.1 e.2 ν).1 k + (bwdStaple4 U e.1 e.2 ν).1 k)

def linkPlaqSum4 (U : Config4 L T) (e : Link4 L T) : ℝ :=
  qdot (U e).1 (stapleSum4 U e)

theorem continuous_fwdStaple4 (x : Site4 L T) (μ ν : Fin 4) :
    Continuous (fun U : Config4 L T => fwdStaple4 U x μ ν) := by
  unfold fwdStaple4
  exact ((continuous_apply (x, ν)).mul (continuous_apply (stepSite4 x ν, μ))).mul
    (continuous_apply (stepSite4 x μ, ν)).inv

theorem continuous_bwdStaple4 (x : Site4 L T) (μ ν : Fin 4) :
    Continuous (fun U : Config4 L T => bwdStaple4 U x μ ν) := by
  unfold bwdStaple4
  exact ((continuous_apply (backSite4 x ν, ν)).inv.mul
    (continuous_apply (backSite4 x ν, μ))).mul
    (continuous_apply (stepSite4 (backSite4 x ν) μ, ν))

theorem continuous_stapleSum4_coord (e : Link4 L T) (k : Fin 4) :
    Continuous (fun U : Config4 L T => stapleSum4 U e k) := by
  unfold stapleSum4
  refine continuous_finsetSum _ fun ν _ => ?_
  exact ((continuous_su2_coord k).comp (continuous_fwdStaple4 e.1 e.2 ν)).add
    ((continuous_su2_coord k).comp (continuous_bwdStaple4 e.1 e.2 ν))

theorem continuous_qdot_stapleSum4 (e : Link4 L T) (c : SU2) :
    Continuous (fun U : Config4 L T => qdot (c * U e).1 (stapleSum4 U e)) := by
  unfold qdot
  have hc : ∀ k : Fin 4, Continuous (fun U : Config4 L T => (c * U e).1 k) := fun k =>
    (continuous_su2_coord k).comp (continuous_const.mul (continuous_apply e))
  exact ((((hc 0).mul (continuous_stapleSum4_coord e 0)).add
    ((hc 1).mul (continuous_stapleSum4_coord e 1))).add
    ((hc 2).mul (continuous_stapleSum4_coord e 2))).add
    ((hc 3).mul (continuous_stapleSum4_coord e 3))

theorem continuous_linkPlaqSum4 (e : Link4 L T) :
    Continuous (fun U : Config4 L T => linkPlaqSum4 U e) := by
  have heq : (fun U : Config4 L T => linkPlaqSum4 U e) =
      fun U : Config4 L T => qdot ((1 : SU2) * U e).1 (stapleSum4 U e) := by
    funext U; simp [linkPlaqSum4]
  rw [heq]
  exact continuous_qdot_stapleSum4 e 1

theorem continuous_qnormSq_stapleSum4 (e : Link4 L T) :
    Continuous (fun U : Config4 L T => qnormSq (stapleSum4 U e)) := by
  unfold qnormSq qdot
  have hc := continuous_stapleSum4_coord (L := L) (T := T) e
  exact ((((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add
    ((hc 2).mul (hc 2))).add ((hc 3).mul (hc 3))

theorem qnormSq_stapleSum4_le (U : Config4 L T) (e : Link4 L T) :
    qnormSq (stapleSum4 U e) ≤ 36 := by
  have hsq3 : ∀ a b c : ℝ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
    nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (c - a)]
  have hcard_μ : ∀ μ : Fin 4, (Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ)).card = 3 := by
    intro μ; fin_cases μ <;> decide
  have hcard : (Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)).card = 3 := hcard_μ e.2
  have hcs3_μ : ∀ (μ : Fin 4) (f : Fin 4 → ℝ),
      (∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ), f ν) ^ 2 ≤
        3 * ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ), (f ν) ^ 2 := by
    intro μ f
    fin_cases μ
    · have fs : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (0 : Fin 4)) = {1, 2, 3} := by decide
      rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, fs]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      nlinarith [hsq3 (f 1) (f 2) (f 3)]
    · have fs : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (1 : Fin 4)) = {0, 2, 3} := by decide
      rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, fs]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      nlinarith [hsq3 (f 0) (f 2) (f 3)]
    · have fs : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (2 : Fin 4)) = {0, 1, 3} := by decide
      rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, fs]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      nlinarith [hsq3 (f 0) (f 1) (f 3)]
    · have fs : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, fs]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      nlinarith [hsq3 (f 0) (f 1) (f 2)]
  let S := Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2)
  have hcoord : ∀ k : Fin 4,
      (stapleSum4 U e k) ^ 2 ≤
        6 * ∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 k ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 k ^ 2) := by
    intro k
    have hcs1 := hcs3_μ e.2 (fun ν => (fwdStaple4 U e.1 e.2 ν).1 k + (bwdStaple4 U e.1 e.2 ν).1 k)
    have h2 : ∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 k + (bwdStaple4 U e.1 e.2 ν).1 k) ^ 2 ≤
        ∑ ν ∈ S, 2 * ((fwdStaple4 U e.1 e.2 ν).1 k ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 k ^ 2) := by
      refine Finset.sum_le_sum fun ν _ => ?_
      nlinarith [sq_nonneg ((fwdStaple4 U e.1 e.2 ν).1 k - (bwdStaple4 U e.1 e.2 ν).1 k)]
    rw [← Finset.mul_sum] at h2
    unfold stapleSum4
    change (∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 k + (bwdStaple4 U e.1 e.2 ν).1 k)) ^ 2 ≤ _
    linarith
  have htot :
      qnormSq (stapleSum4 U e) =
        (stapleSum4 U e 0) ^ 2 + (stapleSum4 U e 1) ^ 2 +
        (stapleSum4 U e 2) ^ 2 + (stapleSum4 U e 3) ^ 2 := by
    unfold qnormSq qdot; ring
  rw [htot]
  have hsum_le :
      (stapleSum4 U e 0) ^ 2 + (stapleSum4 U e 1) ^ 2 +
        (stapleSum4 U e 2) ^ 2 + (stapleSum4 U e 3) ^ 2 ≤
      6 * ∑ ν ∈ S,
        (((fwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
          (fwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 3 ^ 2) +
         ((bwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
          (bwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 3 ^ 2)) := by
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have h3 := hcoord 3
    have hcomb :
        (∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 0 ^ 2)) +
        (∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 1 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 1 ^ 2)) +
        (∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 2 ^ 2)) +
        (∑ ν ∈ S, ((fwdStaple4 U e.1 e.2 ν).1 3 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 3 ^ 2)) =
        ∑ ν ∈ S,
          (((fwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
            (fwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 3 ^ 2) +
           ((bwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
            (bwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 3 ^ 2)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by ring
    linarith
  have hunit :
      (∑ ν ∈ S,
        (((fwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
          (fwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 3 ^ 2) +
         ((bwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
          (bwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 3 ^ 2))) = 6 := by
    have hterm : ∀ ν ∈ S,
        (((fwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
          (fwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (fwdStaple4 U e.1 e.2 ν).1 3 ^ 2) +
         ((bwdStaple4 U e.1 e.2 ν).1 0 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 1 ^ 2 +
          (bwdStaple4 U e.1 e.2 ν).1 2 ^ 2 + (bwdStaple4 U e.1 e.2 ν).1 3 ^ 2)) = (2 : ℝ) := by
      intro ν _
      rw [(fwdStaple4 U e.1 e.2 ν).2, (bwdStaple4 U e.1 e.2 ν).2]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  linarith

theorem qdot_fwdStaple4 (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    qdot (U (x, μ)).1 (fwdStaple4 U x μ ν).1 = SU2.normTrace (plaquetteHol4 U x μ ν) := by
  rw [qdot_su2_eq_normTrace_mul_inv]
  unfold fwdStaple4 plaquetteHol4
  congr 1
  group

theorem qdot_bwdStaple4 (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    qdot (U (x, μ)).1 (bwdStaple4 U x μ ν).1 =
      SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν) := by
  rw [qdot_su2_eq_normTrace_mul_inv]
  unfold bwdStaple4 plaquetteHol4
  rw [stepSite4_backSite4 x ν, ← SU2.normTrace_inv]
  have h1 :
      (U (x, μ) * ((U (backSite4 x ν, ν))⁻¹ * U (backSite4 x ν, μ) *
        U (stepSite4 (backSite4 x ν) μ, ν))⁻¹)⁻¹ =
      (U (backSite4 x ν, ν))⁻¹ * (U (backSite4 x ν, μ) *
        U (stepSite4 (backSite4 x ν) μ, ν) * (U (x, μ))⁻¹) := by group
  rw [h1, SU2.normTrace_mul_comm]

theorem sum_linkPlaqSum4_eq_four_mul_action (U : Config4 L T) :
    ∑ e : Link4 L T, linkPlaqSum4 U e = 4 * wilsonAction4 1 U := by
  have hlink : ∀ e : Link4 L T,
      linkPlaqSum4 U e =
        ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
          (SU2.normTrace (plaquetteHol4 U e.1 e.2 ν) +
            SU2.normTrace (plaquetteHol4 U (backSite4 e.1 ν) e.2 ν)) := by
    intro e
    unfold linkPlaqSum4 stapleSum4
    rw [qdot_sum_right]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [qdot_add_right, qdot_fwdStaple4, qdot_bwdStaple4]
  simp_rw [hlink]
  rw [Fintype.sum_prod_type]
  have hswap :
      (∑ x : Site4 L T, ∑ μ : Fin 4,
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
            (SU2.normTrace (plaquetteHol4 U x μ ν) +
              SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν))) =
      ∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
        ∑ x : Site4 L T,
          (SU2.normTrace (plaquetteHol4 U x μ ν) +
            SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [hswap]
  have hback_eq : ∀ μ ν : Fin 4,
      (∑ x : Site4 L T, SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν)) =
        ∑ x : Site4 L T, SU2.normTrace (plaquetteHol4 U x μ ν) := by
    intro μ ν
    let eν : Site4 L T ≃ Site4 L T :=
      { toFun := fun x => backSite4 x ν
        invFun := fun x => stepSite4 x ν
        left_inv := fun x => stepSite4_backSite4 x ν
        right_inv := fun x => backSite4_stepSite4 x ν }
    exact eν.sum_comp (fun y => SU2.normTrace (plaquetteHol4 U y μ ν))
  have hdouble :
      (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          ∑ x : Site4 L T,
            (SU2.normTrace (plaquetteHol4 U x μ ν) +
              SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν))) =
      2 * ∑ x : Site4 L T, ∑ μ : Fin 4,
          ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
            SU2.normTrace (plaquetteHol4 U x μ ν) := by
    have hinner : ∀ μ ν : Fin 4,
        (∑ x : Site4 L T,
          (SU2.normTrace (plaquetteHol4 U x μ ν) +
            SU2.normTrace (plaquetteHol4 U (backSite4 x ν) μ ν))) =
        2 * ∑ x : Site4 L T, SU2.normTrace (plaquetteHol4 U x μ ν) := by
      intro μ ν
      rw [Finset.sum_add_distrib, hback_eq μ ν]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [hdouble]
  unfold wilsonAction4
  rw [one_mul, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsym : ∀ μ ν : Fin 4,
      SU2.normTrace (plaquetteHol4 U x ν μ) = SU2.normTrace (plaquetteHol4 U x μ ν) := by
    intro μ ν
    unfold plaquetteHol4
    rw [← SU2.normTrace_inv]
    congr 1
    group
  have hexpand :
      (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
        SU2.normTrace (plaquetteHol4 U x μ ν)) =
      2 * ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
    have hL :
        (∑ μ : Fin 4, ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ),
          SU2.normTrace (plaquetteHol4 U x μ ν)) =
        (SU2.normTrace (plaquetteHol4 U x 0 1) + SU2.normTrace (plaquetteHol4 U x 0 2) +
          SU2.normTrace (plaquetteHol4 U x 0 3)) +
        (SU2.normTrace (plaquetteHol4 U x 1 0) + SU2.normTrace (plaquetteHol4 U x 1 2) +
          SU2.normTrace (plaquetteHol4 U x 1 3)) +
        (SU2.normTrace (plaquetteHol4 U x 2 0) + SU2.normTrace (plaquetteHol4 U x 2 1) +
          SU2.normTrace (plaquetteHol4 U x 2 3)) +
        (SU2.normTrace (plaquetteHol4 U x 3 0) + SU2.normTrace (plaquetteHol4 U x 3 1) +
          SU2.normTrace (plaquetteHol4 U x 3 2)) := by
      rw [Fin.sum_univ_four]
      have f0 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 0) = {1, 2, 3} := by decide
      have f1 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 1) = {0, 2, 3} := by decide
      have f2 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 2) = {0, 1, 3} := by decide
      have f3 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ 3) = {0, 1, 2} := by decide
      rw [f0, f1, f2, f3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Fin.reduceEq, or_self, not_false_eq_true]
      ring
    have hR :
        (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)) =
        SU2.normTrace (plaquetteHol4 U x 0 1) + SU2.normTrace (plaquetteHol4 U x 0 2) +
        SU2.normTrace (plaquetteHol4 U x 0 3) + SU2.normTrace (plaquetteHol4 U x 1 2) +
        SU2.normTrace (plaquetteHol4 U x 1 3) + SU2.normTrace (plaquetteHol4 U x 2 3) := by
      have hp : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hp]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true]
      ring
    rw [hL, hR, hsym 0 1, hsym 0 2, hsym 0 3, hsym 1 2, hsym 1 3, hsym 2 3]
    ring
  rw [hexpand]
  ring

theorem stapleSum4_singleLinkMul (hL : 2 ≤ L) (hT : 2 ≤ T)
    (e₀ : Link4 L T) (h : SU2) (U : Config4 L T) :
    stapleSum4 (singleLinkMul e₀ h U) e₀ = stapleSum4 U e₀ := by
  funext k
  unfold stapleSum4
  refine Finset.sum_congr rfl fun ν hν => ?_
  have hne : ν ≠ e₀.2 := (Finset.mem_filter.mp hν).2
  have hfwd : fwdStaple4 (singleLinkMul e₀ h U) e₀.1 e₀.2 ν = fwdStaple4 U e₀.1 e₀.2 ν := by
    unfold fwdStaple4 singleLinkMul
    have h1 : (e₀.1, ν) ≠ e₀ := fun heq => hne (congrArg Prod.snd heq)
    have h2 : (stepSite4 e₀.1 ν, e₀.2) ≠ e₀ := fun heq =>
      stepSite4_ne_self hL hT e₀.1 ν (congrArg Prod.fst heq)
    have h3 : (stepSite4 e₀.1 e₀.2, ν) ≠ e₀ := fun heq => hne (congrArg Prod.snd heq)
    simp only [h1, h2, h3, ↓reduceIte]
  have hbwd : bwdStaple4 (singleLinkMul e₀ h U) e₀.1 e₀.2 ν = bwdStaple4 U e₀.1 e₀.2 ν := by
    unfold bwdStaple4 singleLinkMul
    have h1 : (backSite4 e₀.1 ν, ν) ≠ e₀ := fun heq => hne (congrArg Prod.snd heq)
    have h2 : (backSite4 e₀.1 ν, e₀.2) ≠ e₀ := fun heq => by
      have hf : backSite4 e₀.1 ν = e₀.1 := congrArg Prod.fst heq
      have hs := congrArg (fun y => stepSite4 y ν) hf
      rw [stepSite4_backSite4] at hs
      exact stepSite4_ne_self hL hT e₀.1 ν hs.symm
    have h3 : (stepSite4 (backSite4 e₀.1 ν) e₀.2, ν) ≠ e₀ := fun heq => hne (congrArg Prod.snd heq)
    simp only [h1, h2, h3, ↓reduceIte]
  rw [hfwd, hbwd]

theorem wilsonAction4_singleLinkMul (hL : 2 ≤ L) (hT : 2 ≤ T)
    (e₀ : Link4 L T) (h : SU2) (U : Config4 L T) :
    wilsonAction4 1 (singleLinkMul e₀ h U) =
      wilsonAction4 1 U - linkPlaqSum4 U e₀ + qdot (h * U e₀).1 (stapleSum4 U e₀) := by
  have hdiff :
      wilsonAction4 1 (singleLinkMul e₀ h U) - wilsonAction4 1 U =
        qdot (h * U e₀).1 (stapleSum4 U e₀) - linkPlaqSum4 U e₀ := by
    unfold wilsonAction4
    rw [one_mul, one_mul, ← Finset.sum_sub_distrib]
    have hinner : ∀ x : Site4 L T,
        (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 (singleLinkMul e₀ h U) x p.1 p.2)) -
        (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)) =
        ∑ p ∈ plaqPairs4,
          (SU2.normTrace (plaquetteHol4 (singleLinkMul e₀ h U) x p.1 p.2) -
            SU2.normTrace (plaquetteHol4 U x p.1 p.2)) := fun _ =>
      (Finset.sum_sub_distrib _ _).symm
    simp_rw [hinner]
    rw [Finset.sum_comm]

    have hpair : ∀ p ∈ plaqPairs4,
        (∑ x : Site4 L T,
          (SU2.normTrace (plaquetteHol4 (singleLinkMul e₀ h U) x p.1 p.2) -
            SU2.normTrace (plaquetteHol4 U x p.1 p.2))) =
        (if p.1 = e₀.2 then
            (qdot (h * U e₀).1 (fwdStaple4 U e₀.1 e₀.2 p.2).1 -
              qdot (U e₀).1 (fwdStaple4 U e₀.1 e₀.2 p.2).1) +
            (qdot (h * U e₀).1 (bwdStaple4 U e₀.1 e₀.2 p.2).1 -
              qdot (U e₀).1 (bwdStaple4 U e₀.1 e₀.2 p.2).1)
          else if p.2 = e₀.2 then
            (qdot (h * U e₀).1 (fwdStaple4 U e₀.1 e₀.2 p.1).1 -
              qdot (U e₀).1 (fwdStaple4 U e₀.1 e₀.2 p.1).1) +
            (qdot (h * U e₀).1 (bwdStaple4 U e₀.1 e₀.2 p.1).1 -
              qdot (U e₀).1 (bwdStaple4 U e₀.1 e₀.2 p.1).1)
          else 0) := by
      intro p hp
      rcases p with ⟨μ, ν⟩
      have hlt : μ < ν := (Finset.mem_filter.mp hp).2
      have hne_μν : μ ≠ ν := ne_of_lt hlt
      rcases e₀ with ⟨x₀, μ₀⟩
      dsimp only
      by_cases h1 : μ = μ₀
      · subst h1
        simp only [↓reduceIte]
        have hstep_ne : backSite4 x₀ ν ≠ x₀ := fun heq => by
          have hs := congrArg (fun y => stepSite4 y ν) heq
          rw [stepSite4_backSite4] at hs
          exact stepSite4_ne_self hL hT x₀ ν hs.symm
        have hzero : ∀ x : Site4 L T, x ≠ x₀ → x ≠ backSite4 x₀ ν →
            SU2.normTrace (plaquetteHol4 (singleLinkMul (x₀, μ) h U) x μ ν) -
              SU2.normTrace (plaquetteHol4 U x μ ν) = 0 := by
          intro x hx1 hx2
          unfold plaquetteHol4 singleLinkMul
          have l1 : (x, μ) ≠ (x₀, μ) := fun heq => hx1 (congrArg Prod.fst heq)
          have l2 : (stepSite4 x μ, ν) ≠ (x₀, μ) := fun heq => hne_μν (congrArg Prod.snd heq).symm
          have l3 : (stepSite4 x ν, μ) ≠ (x₀, μ) := fun heq => by
            have hf := congrArg Prod.fst heq
            have hb := congrArg (fun y => backSite4 y ν) hf
            rw [backSite4_stepSite4] at hb
            exact hx2 hb
          have l4 : (x, ν) ≠ (x₀, μ) := fun heq => hne_μν (congrArg Prod.snd heq).symm
          simp only [l1, l2, l3, l4, ↓reduceIte, sub_self]
        rw [Finset.sum_eq_add x₀ (backSite4 x₀ ν) hstep_ne.symm
          (fun x _ hx => hzero x hx.1 hx.2) (fun h => absurd (Finset.mem_univ _) h)
          (fun h => absurd (Finset.mem_univ _) h)]
        have hfwd_eval :
            SU2.normTrace (plaquetteHol4 (singleLinkMul (x₀, μ) h U) x₀ μ ν) =
              qdot (h * U (x₀, μ)).1 (fwdStaple4 U x₀ μ ν).1 := by
          rw [qdot_su2_eq_normTrace_mul_inv]
          unfold plaquetteHol4 fwdStaple4 singleLinkMul
          have l2 : (stepSite4 x₀ μ, ν) ≠ (x₀, μ) := fun heq => hne_μν (congrArg Prod.snd heq).symm
          have l3 : (stepSite4 x₀ ν, μ) ≠ (x₀, μ) := fun heq =>
            stepSite4_ne_self hL hT x₀ ν (congrArg Prod.fst heq)
          have l4 : (x₀, ν) ≠ (x₀, μ) := fun heq => hne_μν (congrArg Prod.snd heq).symm
          simp only [l2, l3, l4, ↓reduceIte]
          congr 1; group
        have hbwd_eval :
            SU2.normTrace (plaquetteHol4 (singleLinkMul (x₀, μ) h U) (backSite4 x₀ ν) μ ν) =
              qdot (h * U (x₀, μ)).1 (bwdStaple4 U x₀ μ ν).1 := by
          rw [qdot_su2_eq_normTrace_mul_inv]
          unfold plaquetteHol4 bwdStaple4 singleLinkMul
          rw [stepSite4_backSite4 x₀ ν]
          have l1 : (backSite4 x₀ ν, μ) ≠ (x₀, μ) := fun heq => hstep_ne (congrArg Prod.fst heq)
          have l2 : (stepSite4 (backSite4 x₀ ν) μ, ν) ≠ (x₀, μ) :=
            fun heq => hne_μν (congrArg Prod.snd heq).symm
          have l4 : (backSite4 x₀ ν, ν) ≠ (x₀, μ) := fun heq => hne_μν (congrArg Prod.snd heq).symm
          simp only [l1, l2, l4, ↓reduceIte]
          rw [← SU2.normTrace_inv]
          have hg :
              ((U (backSite4 x₀ ν, μ) * U (stepSite4 (backSite4 x₀ ν) μ, ν) *
                (h * U (x₀, μ))⁻¹ * (U (backSite4 x₀ ν, ν))⁻¹)⁻¹) =
              U (backSite4 x₀ ν, ν) * ((h * U (x₀, μ)) *
                (U (stepSite4 (backSite4 x₀ ν) μ, ν))⁻¹ * (U (backSite4 x₀ ν, μ))⁻¹) := by group
          rw [hg, SU2.normTrace_mul_comm]
          congr 1; group
        rw [hfwd_eval, hbwd_eval, qdot_fwdStaple4, qdot_bwdStaple4]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : ν = μ₀
        · subst h2
          simp only [↓reduceIte]
          have hstep_ne : backSite4 x₀ μ ≠ x₀ := fun heq => by
            have hs := congrArg (fun y => stepSite4 y μ) heq
            rw [stepSite4_backSite4] at hs
            exact stepSite4_ne_self hL hT x₀ μ hs.symm
          have hzero : ∀ x : Site4 L T, x ≠ x₀ → x ≠ backSite4 x₀ μ →
              SU2.normTrace (plaquetteHol4 (singleLinkMul (x₀, ν) h U) x μ ν) -
                SU2.normTrace (plaquetteHol4 U x μ ν) = 0 := by
            intro x hx1 hx2
            unfold plaquetteHol4 singleLinkMul
            have l1 : (x, μ) ≠ (x₀, ν) := fun heq => hne_μν (congrArg Prod.snd heq)
            have l2 : (stepSite4 x μ, ν) ≠ (x₀, ν) := fun heq => by
              have hf := congrArg Prod.fst heq
              have hb := congrArg (fun y => backSite4 y μ) hf
              rw [backSite4_stepSite4] at hb
              exact hx2 hb
            have l3 : (stepSite4 x ν, μ) ≠ (x₀, ν) := fun heq => hne_μν (congrArg Prod.snd heq)
            have l4 : (x, ν) ≠ (x₀, ν) := fun heq => hx1 (congrArg Prod.fst heq)
            simp only [l1, l2, l3, l4, ↓reduceIte, sub_self]
          rw [Finset.sum_eq_add x₀ (backSite4 x₀ μ) hstep_ne.symm
            (fun x _ hx => hzero x hx.1 hx.2) (fun h => absurd (Finset.mem_univ _) h)
            (fun h => absurd (Finset.mem_univ _) h)]
          have hfwd_eval :
              SU2.normTrace (plaquetteHol4 (singleLinkMul (x₀, ν) h U) x₀ μ ν) =
                qdot (h * U (x₀, ν)).1 (fwdStaple4 U x₀ ν μ).1 := by
            rw [qdot_su2_eq_normTrace_mul_inv]
            unfold plaquetteHol4 fwdStaple4 singleLinkMul
            have l1 : (x₀, μ) ≠ (x₀, ν) := fun heq => hne_μν (congrArg Prod.snd heq)
            have l2 : (stepSite4 x₀ μ, ν) ≠ (x₀, ν) := fun heq =>
              stepSite4_ne_self hL hT x₀ μ (congrArg Prod.fst heq)
            have l3 : (stepSite4 x₀ ν, μ) ≠ (x₀, ν) := fun heq => hne_μν (congrArg Prod.snd heq)
            simp only [l1, l2, l3, ↓reduceIte]
            rw [← SU2.normTrace_inv]
            congr 1; group
          have hbwd_eval :
              SU2.normTrace (plaquetteHol4 (singleLinkMul (x₀, ν) h U) (backSite4 x₀ μ) μ ν) =
                qdot (h * U (x₀, ν)).1 (bwdStaple4 U x₀ ν μ).1 := by
            rw [qdot_su2_eq_normTrace_mul_inv]
            unfold plaquetteHol4 bwdStaple4 singleLinkMul
            rw [stepSite4_backSite4 x₀ μ]
            have l1 : (backSite4 x₀ μ, μ) ≠ (x₀, ν) := fun heq => hne_μν (congrArg Prod.snd heq)
            have l3 : (stepSite4 (backSite4 x₀ μ) ν, μ) ≠ (x₀, ν) :=
              fun heq => hne_μν (congrArg Prod.snd heq)
            have l4 : (backSite4 x₀ μ, ν) ≠ (x₀, ν) := fun heq => hstep_ne (congrArg Prod.fst heq)
            simp only [l1, l3, l4, ↓reduceIte]
            have hg :
                U (backSite4 x₀ μ, μ) * (h * U (x₀, ν)) *
                  (U (stepSite4 (backSite4 x₀ μ) ν, μ))⁻¹ * (U (backSite4 x₀ μ, ν))⁻¹ =
                U (backSite4 x₀ μ, μ) *
                  ((h * U (x₀, ν)) * (U (stepSite4 (backSite4 x₀ μ) ν, μ))⁻¹ *
                    (U (backSite4 x₀ μ, ν))⁻¹) := by group
            rw [hg, SU2.normTrace_mul_comm]
            congr 1; group
          have hfwd0 : SU2.normTrace (plaquetteHol4 U x₀ μ ν) =
              qdot (U (x₀, ν)).1 (fwdStaple4 U x₀ ν μ).1 := by
            rw [qdot_fwdStaple4]
            unfold plaquetteHol4
            rw [← SU2.normTrace_inv]
            congr 1; group
          have hbwd0 : SU2.normTrace (plaquetteHol4 U (backSite4 x₀ μ) μ ν) =
              qdot (U (x₀, ν)).1 (bwdStaple4 U x₀ ν μ).1 := by
            rw [qdot_bwdStaple4]
            unfold plaquetteHol4
            rw [← SU2.normTrace_inv]
            congr 1; group
          rw [hfwd_eval, hbwd_eval, hfwd0, hbwd0]
        · simp only [h2, ↓reduceIte]
          refine Finset.sum_eq_zero fun x _ => ?_
          unfold plaquetteHol4 singleLinkMul
          have l1 : (x, μ) ≠ (x₀, μ₀) := fun heq => h1 (congrArg Prod.snd heq)
          have l2 : (stepSite4 x μ, ν) ≠ (x₀, μ₀) := fun heq => h2 (congrArg Prod.snd heq)
          have l3 : (stepSite4 x ν, μ) ≠ (x₀, μ₀) := fun heq => h1 (congrArg Prod.snd heq)
          have l4 : (x, ν) ≠ (x₀, μ₀) := fun heq => h2 (congrArg Prod.snd heq)
          simp only [l1, l2, l3, l4, ↓reduceIte, sub_self]
    rw [Finset.sum_congr rfl hpair]
    have hp : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
    rw [hp]
    unfold linkPlaqSum4 stapleSum4
    rw [qdot_sum_right, qdot_sum_right, ← Finset.sum_sub_distrib]
    simp_rw [qdot_add_right]
    rcases e₀ with ⟨x₀, μ₀⟩
    dsimp only
    fin_cases μ₀
    · have f0 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (0 : Fin 4)) = {1, 2, 3} := by decide
      rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl, f0]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true,
        ↓reduceIte]
      ring
    · have f1 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (1 : Fin 4)) = {0, 2, 3} := by decide
      rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl, f1]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true,
        ↓reduceIte]
      ring
    · have f2 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (2 : Fin 4)) = {0, 1, 3} := by decide
      rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl, f2]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true,
        ↓reduceIte]
      ring
    · have f3 : Finset.univ.filter (fun ν : Fin 4 => ν ≠ (3 : Fin 4)) = {0, 1, 2} := by decide
      rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl, f3]
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        Prod.mk.injEq, Fin.reduceEq, and_false, false_and, or_self, not_false_eq_true,
        ↓reduceIte]
      ring
  linarith

theorem su2_4d_link_schwinger_dyson (hL : 2 ≤ L) (hT : 2 ≤ T) (β : ℝ) (e₀ : Link4 L T) :
    β * wilsonExpect4 L T β (fun U => qnormSq (stapleSum4 U e₀) - (linkPlaqSum4 U e₀) ^ 2) =
      3 * wilsonExpect4 L T β (fun U => linkPlaqSum4 U e₀) := by
  unfold wilsonExpect4
  rw [mul_left_comm β, mul_left_comm (3 : ℝ)]
  congr 1
  have hwt : ∀ U : Config4 L T, wilsonWeight4 β U = Real.exp (β * wilsonAction4 1 U) := fun U => by
    simp only [wilsonWeight4, wilsonAction4, one_mul]
  simp_rw [hwt]
  have hdir : ∀ i : Fin 3,
      β * (∫ U : Config4 L T, (qdot (imagUnit i * U e₀).1 (stapleSum4 U e₀)) ^ 2 *
          Real.exp (β * wilsonAction4 1 U) ∂configHaar4 L T) =
        ∫ U : Config4 L T, linkPlaqSum4 U e₀ *
          Real.exp (β * wilsonAction4 1 U) ∂configHaar4 L T := by
    intro i
    let A : Config4 L T → ℝ := fun U => linkPlaqSum4 U e₀
    let B : Config4 L T → ℝ := fun U => qdot (imagUnit i * U e₀).1 (stapleSum4 U e₀)
    let R : Config4 L T → ℝ := fun U => wilsonAction4 1 U - A U
    let F : ℝ → Config4 L T → ℝ := fun t U =>
      (Real.cos t * B U - Real.sin t * A U) *
        Real.exp (β * (R U + (Real.cos t * A U + Real.sin t * B U)))
    let F' : ℝ → Config4 L T → ℝ := fun t U =>
      ((-Real.sin t * B U - Real.cos t * A U) +
        (Real.cos t * B U - Real.sin t * A U) *
          (β * (-Real.sin t * A U + Real.cos t * B U))) *
        Real.exp (β * (R U + (Real.cos t * A U + Real.sin t * B U)))
    have hA_cont : Continuous A := continuous_linkPlaqSum4 e₀
    have hB_cont : Continuous B := continuous_qdot_stapleSum4 e₀ (imagUnit i)
    have hR_cont : Continuous R := (continuous_wilsonAction4 1).sub hA_cont
    have hAB_le : ∀ U : Config4 L T, |A U| ≤ 6 ∧ |B U| ≤ 6 := fun U => by
      have hv : qnormSq (stapleSum4 U e₀) ≤ 36 := qnormSq_stapleSum4_le U e₀
      have hA2 : (A U) ^ 2 ≤ 36 := by
        calc
          (A U) ^ 2 ≤ qnormSq (U e₀).1 * qnormSq (stapleSum4 U e₀) := qdot_sq_le _ _
          _ = qnormSq (stapleSum4 U e₀) := by rw [qnormSq_su2, one_mul]
          _ ≤ 36 := hv
      have hB2 : (B U) ^ 2 ≤ 36 := by
        calc
          (B U) ^ 2 ≤ qnormSq (imagUnit i * U e₀).1 * qnormSq (stapleSum4 U e₀) := qdot_sq_le _ _
          _ = qnormSq (stapleSum4 U e₀) := by rw [qnormSq_su2, one_mul]
          _ ≤ 36 := hv
      exact ⟨abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
    have hS_le : ∀ U : Config4 L T, |wilsonAction4 1 U| ≤ 6 * (Fintype.card (Site4 L T) : ℝ) := by
      intro U
      unfold wilsonAction4
      rw [one_mul]
      calc
        |∑ x : Site4 L T, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)|
            ≤ ∑ x : Site4 L T, |∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : Site4 L T, ∑ p ∈ plaqPairs4, |SU2.normTrace (plaquetteHol4 U x p.1 p.2)| :=
              Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x : Site4 L T, ∑ _p ∈ plaqPairs4, (1 : ℝ) :=
              Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ => SU2.abs_normTrace_le_one _
        _ = 6 * (Fintype.card (Site4 L T) : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const,
                show plaqPairs4.card = 6 by decide, nsmul_eq_mul]
              ring
    let M_R : ℝ := 6 * (Fintype.card (Site4 L T) : ℝ) + 6
    have hR_le : ∀ U : Config4 L T, |R U| ≤ M_R := fun U => by
      dsimp only [R, M_R]
      calc
        |wilsonAction4 1 U - A U| ≤ |wilsonAction4 1 U| + |A U| := abs_sub _ _
        _ ≤ 6 * (Fintype.card (Site4 L T) : ℝ) + 6 := add_le_add (hS_le U) (hAB_le U).1
    have hF_const : ∀ t : ℝ,
        ∫ U : Config4 L T, F t U ∂configHaar4 L T =
          ∫ U : Config4 L T, F 0 U ∂configHaar4 L T := by
      intro t
      have hpt : (fun U : Config4 L T => F t U) =
          fun U : Config4 L T => F 0 (singleLinkMulEquiv e₀ (rotPath i t) U) := by
        funext U
        rw [singleLinkMulEquiv_apply]
        have hF0 : ∀ W : Config4 L T,
            F 0 W = B W * Real.exp (β * wilsonAction4 1 W) := fun W => by
          dsimp only [F, R]
          rw [Real.cos_zero, Real.sin_zero]
          ring_nf
        rw [hF0]
        dsimp only [F, A, B, R]
        rw [stapleSum4_singleLinkMul hL hT e₀ (rotPath i t) U]
        have hlink : (singleLinkMul e₀ (rotPath i t) U) e₀ = rotPath i t * U e₀ := by
          simp [singleLinkMul]
        rw [hlink, qdot_imagUnit_rotPath_mul, wilsonAction4_singleLinkMul hL hT e₀ (rotPath i t) U,
          qdot_rotPath_mul]
        rfl
      rw [hpt]
      exact (measurePreserving_singleLinkMulEquiv e₀ (rotPath i t)).integral_comp' (F 0)
    have hderiv_zero :
        HasDerivAt (fun t : ℝ => ∫ U : Config4 L T, F t U ∂configHaar4 L T) 0 0 := by
      have heq : (fun t : ℝ => ∫ U : Config4 L T, F t U ∂configHaar4 L T) =
          fun _ => ∫ U : Config4 L T, F 0 U ∂configHaar4 L T := funext hF_const
      rw [heq]
      exact hasDerivAt_const 0 _
    let C : ℝ := (12 + 12 * (|β| * 12)) * Real.exp (|β| * (M_R + 12))
    have hcF : ∀ t : ℝ, Continuous (F t) := fun t =>
      ((continuous_const.mul hB_cont).sub (continuous_const.mul hA_cont)).mul
        ((continuous_const.mul
          (hR_cont.add ((continuous_const.mul hA_cont).add (continuous_const.mul hB_cont)))).rexp)
    have hcF'0 : Continuous (F' 0) := by
      dsimp only [F']
      exact (((continuous_const.mul hB_cont).sub (continuous_const.mul hA_cont)).add
        (((continuous_const.mul hB_cont).sub (continuous_const.mul hA_cont)).mul
          (continuous_const.mul
            ((continuous_const.mul hA_cont).add (continuous_const.mul hB_cont))))).mul
        ((continuous_const.mul
          (hR_cont.add ((continuous_const.mul hA_cont).add (continuous_const.mul hB_cont)))).rexp)
    have hderiv_int :
        HasDerivAt (fun t : ℝ => ∫ U : Config4 L T, F t U ∂configHaar4 L T)
          (∫ U : Config4 L T, F' 0 U ∂configHaar4 L T) 0 := by
      have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (μ := configHaar4 L T) (F := F) (F' := F') (bound := fun _ => C)
        (Metric.ball_mem_nhds (0 : ℝ) one_pos)
        (Eventually.of_forall fun t => (hcF t).aestronglyMeasurable)
        ((hcF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        hcF'0.aestronglyMeasurable
        (Eventually.of_forall fun U t _ => by
          obtain ⟨hAu, hBu⟩ := hAB_le U
          have hlin1 : |Real.cos t * A U + Real.sin t * B U| ≤ 12 := by
            calc
              |Real.cos t * A U + Real.sin t * B U|
                  ≤ |Real.cos t * A U| + |Real.sin t * B U| := abs_add_le _ _
              _ = |Real.cos t| * |A U| + |Real.sin t| * |B U| := by rw [abs_mul, abs_mul]
              _ ≤ 1 * 6 + 1 * 6 := add_le_add
                    (mul_le_mul (Real.abs_cos_le_one t) hAu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_sin_le_one t) hBu (abs_nonneg _) zero_le_one)
              _ = 12 := by norm_num
          have hlin2 : |Real.cos t * B U - Real.sin t * A U| ≤ 12 := by
            calc
              |Real.cos t * B U - Real.sin t * A U|
                  ≤ |Real.cos t * B U| + |Real.sin t * A U| := abs_sub _ _
              _ = |Real.cos t| * |B U| + |Real.sin t| * |A U| := by rw [abs_mul, abs_mul]
              _ ≤ 1 * 6 + 1 * 6 := add_le_add
                    (mul_le_mul (Real.abs_cos_le_one t) hBu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_sin_le_one t) hAu (abs_nonneg _) zero_le_one)
              _ = 12 := by norm_num
          have hlin3 : |-Real.sin t * B U - Real.cos t * A U| ≤ 12 := by
            calc
              |-Real.sin t * B U - Real.cos t * A U|
                  ≤ |-Real.sin t * B U| + |Real.cos t * A U| := abs_sub _ _
              _ = |Real.sin t| * |B U| + |Real.cos t| * |A U| := by
                    rw [abs_mul, abs_neg, abs_mul]
              _ ≤ 1 * 6 + 1 * 6 := add_le_add
                    (mul_le_mul (Real.abs_sin_le_one t) hBu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_cos_le_one t) hAu (abs_nonneg _) zero_le_one)
              _ = 12 := by norm_num
          have hlin4 : |-Real.sin t * A U + Real.cos t * B U| ≤ 12 := by
            calc
              |-Real.sin t * A U + Real.cos t * B U|
                  ≤ |-Real.sin t * A U| + |Real.cos t * B U| := abs_add_le _ _
              _ = |Real.sin t| * |A U| + |Real.cos t| * |B U| := by
                    rw [abs_mul, abs_neg, abs_mul]
              _ ≤ 1 * 6 + 1 * 6 := add_le_add
                    (mul_le_mul (Real.abs_sin_le_one t) hAu (abs_nonneg _) zero_le_one)
                    (mul_le_mul (Real.abs_cos_le_one t) hBu (abs_nonneg _) zero_le_one)
              _ = 12 := by norm_num
          have harg : |R U + (Real.cos t * A U + Real.sin t * B U)| ≤ M_R + 12 :=
            (abs_add_le _ _).trans (add_le_add (hR_le U) hlin1)
          have hexp_le : Real.exp (β * (R U + (Real.cos t * A U + Real.sin t * B U))) ≤
              Real.exp (|β| * (M_R + 12)) := by
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left harg (abs_nonneg β)
          dsimp only [F', C]
          rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
          refine mul_le_mul ?_ hexp_le (Real.exp_pos _).le (by positivity)
          calc
            |(-Real.sin t * B U - Real.cos t * A U) +
                (Real.cos t * B U - Real.sin t * A U) *
                  (β * (-Real.sin t * A U + Real.cos t * B U))|
                ≤ |-Real.sin t * B U - Real.cos t * A U| +
                  |(Real.cos t * B U - Real.sin t * A U) *
                    (β * (-Real.sin t * A U + Real.cos t * B U))| := abs_add_le _ _
            _ = |-Real.sin t * B U - Real.cos t * A U| +
                  |Real.cos t * B U - Real.sin t * A U| *
                    (|β| * |-Real.sin t * A U + Real.cos t * B U|) := by
                  rw [abs_mul, abs_mul]
            _ ≤ 12 + 12 * (|β| * 12) := by
                  refine add_le_add hlin3 ?_
                  exact mul_le_mul hlin2
                    (mul_le_mul_of_nonneg_left hlin4 (abs_nonneg β))
                    (by positivity) (by positivity))
        (integrable_const C)
        (Eventually.of_forall fun U t _ => by
          have d1 : HasDerivAt (fun s : ℝ => Real.cos s * B U - Real.sin s * A U)
              (-Real.sin t * B U - Real.cos t * A U) t :=
            ((Real.hasDerivAt_cos t).mul_const (B U)).sub ((Real.hasDerivAt_sin t).mul_const (A U))
          have d2 : HasDerivAt
              (fun s : ℝ => β * (R U + (Real.cos s * A U + Real.sin s * B U)))
              (β * (-Real.sin t * A U + Real.cos t * B U)) t :=
            ((((Real.hasDerivAt_cos t).mul_const (A U)).add
              ((Real.hasDerivAt_sin t).mul_const (B U))).const_add (R U)).const_mul β
          have dm := d1.mul d2.exp
          convert dm using 1
          dsimp only [F']
          ring)
      exact h.2
    have hzero : ∫ U : Config4 L T, F' 0 U ∂configHaar4 L T = 0 := hderiv_int.unique hderiv_zero
    have hF'0 : (fun U : Config4 L T => F' 0 U) =
        fun U : Config4 L T =>
          β * ((B U) ^ 2 * Real.exp (β * wilsonAction4 1 U)) -
            A U * Real.exp (β * wilsonAction4 1 U) := by
      funext U
      simp only [F', R, Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero, sub_add_cancel]
      ring
    have hwt_cont : Continuous (fun U : Config4 L T => Real.exp (β * wilsonAction4 1 U)) :=
      (continuous_const.mul (continuous_wilsonAction4 1)).rexp
    have int1 : Integrable (fun U : Config4 L T => (B U) ^ 2 * Real.exp (β * wilsonAction4 1 U))
        (configHaar4 L T) :=
      ((hB_cont.pow 2).mul hwt_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have int2 : Integrable (fun U : Config4 L T => A U * Real.exp (β * wilsonAction4 1 U))
        (configHaar4 L T) :=
      (hA_cont.mul hwt_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hF'0, integral_sub (int1.const_mul β) int2, integral_const_mul] at hzero
    linarith
  have hwt_cont : Continuous (fun U : Config4 L T => Real.exp (β * wilsonAction4 1 U)) :=
    (continuous_const.mul (continuous_wilsonAction4 1)).rexp
  have hint : ∀ i : Fin 3,
      Integrable (fun U : Config4 L T =>
        (qdot (imagUnit i * U e₀).1 (stapleSum4 U e₀)) ^ 2 * Real.exp (β * wilsonAction4 1 U))
        (configHaar4 L T) := fun i =>
    (((continuous_qdot_stapleSum4 e₀ (imagUnit i)).pow 2).mul hwt_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hparseval :
      (fun U : Config4 L T =>
        (qnormSq (stapleSum4 U e₀) - (linkPlaqSum4 U e₀) ^ 2) *
          Real.exp (β * wilsonAction4 1 U)) =
      fun U : Config4 L T =>
        ∑ i : Fin 3, (qdot (imagUnit i * U e₀).1 (stapleSum4 U e₀)) ^ 2 *
          Real.exp (β * wilsonAction4 1 U) := by
    funext U
    rw [← Finset.sum_mul]
    congr 1
    unfold linkPlaqSum4
    linarith [su2_parseval (U e₀) (stapleSum4 U e₀)]
  rw [hparseval, integral_finsetSum _ (fun i _ => hint i), Finset.mul_sum]
  have h3 :
      (∑ i : Fin 3, β * ∫ U : Config4 L T,
        (qdot (imagUnit i * U e₀).1 (stapleSum4 U e₀)) ^ 2 *
          Real.exp (β * wilsonAction4 1 U) ∂configHaar4 L T) =
      ∑ _i : Fin 3, ∫ U : Config4 L T,
        linkPlaqSum4 U e₀ * Real.exp (β * wilsonAction4 1 U) ∂configHaar4 L T :=
    Finset.sum_congr rfl fun i _ => hdir i
  rw [h3, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

end Lattice4DSD

def meanTransverseFluct4 (n : ℕ) (β : ℝ) : ℝ :=
  if h : NeZero n then
    let _ := h
    wilsonExpect4 n n β (fun U =>
      (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) / (4 * (n : ℝ) ^ 4))
  else 0

theorem su2_4d_mean_eq_transverse {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    18 * ThermalBridge.Wilson.mean n β = β * meanTransverseFluct4 n β := by
  have hnz : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hZpos : 0 < wilsonPartition4 n n β := wilsonPartition4_pos n n β
  simp only [ThermalBridge.Wilson.mean, meanTransverseFluct4, dite_eq_left hnz]
  have hwt_cont : Continuous (fun U : Config4 n n => wilsonWeight4 β U) := by
    have heq : wilsonWeight4 (L := n) (T := n) β = fun U => Real.exp (β * wilsonAction4 1 U) := by
      funext U; simp [wilsonWeight4, wilsonAction4]
    rw [heq]
    exact (continuous_const.mul (continuous_wilsonAction4 1)).rexp
  have hsum_sd :
      β * wilsonExpect4 n n β (fun U =>
          ∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) =
        3 * wilsonExpect4 n n β (fun U => ∑ e : Link4 n n, linkPlaqSum4 U e) := by
    unfold wilsonExpect4
    have hL :
        (∫ U : Config4 n n,
            (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) *
              wilsonWeight4 β U ∂configHaar4 n n) =
        ∑ e : Link4 n n, ∫ U : Config4 n n,
          (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2) *
            wilsonWeight4 β U ∂configHaar4 n n := by
      simp_rw [Finset.sum_mul]
      refine integral_finsetSum _ fun e _ => ?_
      exact (((continuous_qnormSq_stapleSum4 e).sub ((continuous_linkPlaqSum4 e).pow 2)).mul
        hwt_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hR :
        (∫ U : Config4 n n,
            (∑ e : Link4 n n, linkPlaqSum4 U e) * wilsonWeight4 β U ∂configHaar4 n n) =
        ∑ e : Link4 n n, ∫ U : Config4 n n,
          linkPlaqSum4 U e * wilsonWeight4 β U ∂configHaar4 n n := by
      simp_rw [Finset.sum_mul]
      refine integral_finsetSum _ fun e _ => ?_
      exact ((continuous_linkPlaqSum4 e).mul hwt_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [hL, hR, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    exact su2_4d_link_schwinger_dyson hn hn β e
  have hdiv_L :
      wilsonExpect4 n n β (fun U =>
          (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) /
            (4 * (n : ℝ) ^ 4)) =
        wilsonExpect4 n n β (fun U =>
          ∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) /
            (4 * (n : ℝ) ^ 4) := by
    unfold wilsonExpect4
    have hpt :
        (fun U : Config4 n n =>
          (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) /
            (4 * (n : ℝ) ^ 4) * wilsonWeight4 β U) =
        fun U : Config4 n n =>
          (4 * (n : ℝ) ^ 4)⁻¹ *
            ((∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) *
              wilsonWeight4 β U) := by
      funext U; ring
    rw [hpt, integral_const_mul]
    field_simp [hZpos.ne', hn_pos.ne']
  have hfour :
      wilsonExpect4 n n β (fun U => ∑ e : Link4 n n, linkPlaqSum4 U e) =
        4 * wilsonExpect4 n n β (wilsonAction4 1) := by
    unfold wilsonExpect4
    simp_rw [sum_linkPlaqSum4_eq_four_mul_action, mul_assoc]
    rw [integral_const_mul]
    ring
  rw [hdiv_L, ← mul_div_assoc β, hsum_sd, hfour]
  field_simp [hn_pos.ne']
  ring

theorem su2_4d_mean_le_quadratic {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    ThermalBridge.Wilson.mean n β ≤ 2 * β * (1 - (ThermalBridge.Wilson.mean n β) ^ 2) := by
  have hnz : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hZpos : 0 < wilsonPartition4 n n β := wilsonPartition4_pos n n β
  have hsd := su2_4d_mean_eq_transverse hn β
  have hfluct_le :
      meanTransverseFluct4 n β ≤ 36 - 36 * (ThermalBridge.Wilson.mean n β) ^ 2 := by
    simp only [meanTransverseFluct4, ThermalBridge.Wilson.mean, dite_eq_left hnz]
    let m : ℝ := wilsonExpect4 n n β (wilsonAction4 1) / (6 * (n : ℝ) ^ 4)
    have hcard_link : (Fintype.card (Link4 n n) : ℝ) = 4 * (n : ℝ) ^ 4 := by
      simp only [Link4, Site4, Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have hpt : ∀ U : Config4 n n,
        (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) /
            (4 * (n : ℝ) ^ 4) ≤
          36 + 36 * m ^ 2 - (12 * m / (4 * (n : ℝ) ^ 4)) * (4 * wilsonAction4 1 U) := by
      intro U
      have h1 : ∀ e : Link4 n n,
          qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2 ≤
            36 + 36 * m ^ 2 - 12 * m * linkPlaqSum4 U e := by
        intro e
        have hv := qnormSq_stapleSum4_le U e
        have hsq : 0 ≤ (linkPlaqSum4 U e - 6 * m) ^ 2 := sq_nonneg _
        nlinarith
      have hsum :
          (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) ≤
            ∑ e : Link4 n n, (36 + 36 * m ^ 2 - 12 * m * linkPlaqSum4 U e) :=
        Finset.sum_le_sum fun e _ => h1 e
      have hrhs_sum :
          (∑ e : Link4 n n, (36 + 36 * m ^ 2 - 12 * m * linkPlaqSum4 U e)) =
            4 * (n : ℝ) ^ 4 * (36 + 36 * m ^ 2) - 12 * m * (4 * wilsonAction4 1 U) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          ← Finset.mul_sum, hcard_link, sum_linkPlaqSum4_eq_four_mul_action]
      rw [hrhs_sum] at hsum
      have hpos4 : (0 : ℝ) < 4 * (n : ℝ) ^ 4 := by positivity
      rw [div_le_iff₀ hpos4]
      have hlin : (36 + 36 * m ^ 2 - 12 * m / (4 * (n : ℝ) ^ 4) * (4 * wilsonAction4 1 U)) *
          (4 * (n : ℝ) ^ 4) =
          4 * (n : ℝ) ^ 4 * (36 + 36 * m ^ 2) - 12 * m * (4 * wilsonAction4 1 U) := by
        field_simp [hpos4.ne']
      linarith
    have hwt_cont : Continuous (fun U : Config4 n n => wilsonWeight4 β U) := by
      have heq : wilsonWeight4 (L := n) (T := n) β = fun U => Real.exp (β * wilsonAction4 1 U) := by
        funext U; simp [wilsonWeight4, wilsonAction4]
      rw [heq]
      exact (continuous_const.mul (continuous_wilsonAction4 1)).rexp
    have hwt_int : Integrable (wilsonWeight4 (L := n) (T := n) β) (configHaar4 n n) :=
      hwt_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hact_int : Integrable (fun U : Config4 n n => wilsonAction4 1 U * wilsonWeight4 β U)
        (configHaar4 n n) :=
      ((continuous_wilsonAction4 1).mul hwt_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlhs_int : Integrable
        (fun U : Config4 n n =>
          (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) /
            (4 * (n : ℝ) ^ 4) * wilsonWeight4 β U) (configHaar4 n n) := by
      refine (((continuous_finsetSum _ fun e _ =>
        (continuous_qnormSq_stapleSum4 e).sub ((continuous_linkPlaqSum4 e).pow 2)).div_const _).mul
        hwt_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hrhs_int : Integrable
        (fun U : Config4 n n =>
          (36 + 36 * m ^ 2 - (12 * m / (4 * (n : ℝ) ^ 4)) * (4 * wilsonAction4 1 U)) *
            wilsonWeight4 β U) (configHaar4 n n) :=
      (((continuous_const.sub (continuous_const.mul
        (continuous_const.mul (continuous_wilsonAction4 1))))).mul
        hwt_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_le :
        (∫ U : Config4 n n,
            (∑ e : Link4 n n, (qnormSq (stapleSum4 U e) - (linkPlaqSum4 U e) ^ 2)) /
              (4 * (n : ℝ) ^ 4) * wilsonWeight4 β U ∂configHaar4 n n) ≤
        ∫ U : Config4 n n,
            (36 + 36 * m ^ 2 - (12 * m / (4 * (n : ℝ) ^ 4)) * (4 * wilsonAction4 1 U)) *
              wilsonWeight4 β U ∂configHaar4 n n := by
      refine integral_mono hlhs_int hrhs_int fun U => ?_
      exact mul_le_mul_of_nonneg_right (hpt U) (Real.exp_pos _).le
    have hrhs_eval :
        (∫ U : Config4 n n,
            (36 + 36 * m ^ 2 - (12 * m / (4 * (n : ℝ) ^ 4)) * (4 * wilsonAction4 1 U)) *
              wilsonWeight4 β U ∂configHaar4 n n) =
        wilsonPartition4 n n β * (36 - 36 * m ^ 2) := by
      have hsplit :
          (fun U : Config4 n n =>
            (36 + 36 * m ^ 2 - (12 * m / (4 * (n : ℝ) ^ 4)) * (4 * wilsonAction4 1 U)) *
              wilsonWeight4 β U) =
          fun U : Config4 n n =>
            (36 + 36 * m ^ 2) * wilsonWeight4 β U -
              (12 * m / (n : ℝ) ^ 4) * (wilsonAction4 1 U * wilsonWeight4 β U) := by
        funext U
        field_simp [hn_pos.ne']
      rw [hsplit, integral_sub (hwt_int.const_mul _) (hact_int.const_mul _),
        integral_const_mul, integral_const_mul]
      have hact_eq :
          (∫ U : Config4 n n, wilsonAction4 1 U * wilsonWeight4 β U ∂configHaar4 n n) =
            (6 * (n : ℝ) ^ 4 * m) * wilsonPartition4 n n β := by
        dsimp only [m, wilsonExpect4]
        field_simp [hZpos.ne', hn_pos.ne']
      rw [hact_eq]
      change (36 + 36 * m ^ 2) * wilsonPartition4 n n β -
        12 * m / (n : ℝ) ^ 4 * (6 * (n : ℝ) ^ 4 * m * wilsonPartition4 n n β) = _
      field_simp [hn_pos.ne']
      ring
    unfold wilsonExpect4
    rw [inv_mul_le_iff₀ hZpos]
    exact hint_le.trans_eq hrhs_eval
  have hmul : β * meanTransverseFluct4 n β ≤
      β * (36 - 36 * (ThermalBridge.Wilson.mean n β) ^ 2) :=
    mul_le_mul_of_nonneg_left hfluct_le hβ
  linarith

theorem su2_4d_mean_le_one {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ThermalBridge.Wilson.mean n β ≤ 1 := by
  have hnz : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hZpos : 0 < wilsonPartition4 n n β := wilsonPartition4_pos n n β
  simp only [ThermalBridge.Wilson.mean, dite_eq_left hnz]
  rw [div_le_one (by positivity)]
  unfold wilsonExpect4
  rw [inv_mul_le_iff₀ hZpos]
  have hwt_cont : Continuous (fun U : Config4 n n => wilsonWeight4 β U) := by
    have heq : wilsonWeight4 (L := n) (T := n) β = fun U => Real.exp (β * wilsonAction4 1 U) := by
      funext U; simp [wilsonWeight4, wilsonAction4]
    rw [heq]
    exact (continuous_const.mul (continuous_wilsonAction4 1)).rexp
  have hact_le : ∀ U : Config4 n n, wilsonAction4 1 U ≤ 6 * (n : ℝ) ^ 4 := fun U => by
    unfold wilsonAction4
    rw [one_mul]
    calc
      ∑ x : Site4 n n, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)
          ≤ ∑ _x : Site4 n n, ∑ _p ∈ plaqPairs4, (1 : ℝ) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun p _ =>
              (le_abs_self _).trans (SU2.abs_normTrace_le_one _)
      _ = 6 * (n : ℝ) ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_const,
              show plaqPairs4.card = 6 by decide, nsmul_eq_mul]
            simp only [Site4, Fintype.card_prod, Fintype.card_fin]
            push_cast
            ring
  have hcomm : wilsonPartition4 n n β * (6 * (n : ℝ) ^ 4) =
      (6 * (n : ℝ) ^ 4) * wilsonPartition4 n n β := mul_comm _ _
  rw [hcomm]
  change (∫ U : Config4 n n, wilsonAction4 1 U * wilsonWeight4 β U ∂configHaar4 n n) ≤
    6 * (n : ℝ) ^ 4 * ∫ U : Config4 n n, wilsonWeight4 β U ∂configHaar4 n n
  rw [← integral_const_mul]
  refine integral_mono
    (((continuous_wilsonAction4 1).mul hwt_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_const.mul hwt_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) fun U => ?_
  exact mul_le_mul_of_nonneg_right (hact_le U) (Real.exp_pos _).le

theorem su2_4d_plaquette_nonfreezing {n : ℕ} (hn : 2 ≤ n) {β : ℝ} (hβ : 0 ≤ β) :
    1 / (4 * β + 1) ≤ 1 - ThermalBridge.Wilson.mean n β := by
  have hle1 := su2_4d_mean_le_one hn β
  have hquad := su2_4d_mean_le_quadratic hn hβ
  have hpos : (0 : ℝ) < 4 * β + 1 := by linarith
  rw [div_le_iff₀ hpos]
  by_cases hm : 0 ≤ ThermalBridge.Wilson.mean n β
  · have h1m : 0 ≤ 1 - ThermalBridge.Wilson.mean n β := by linarith
    have h2 : 1 - (ThermalBridge.Wilson.mean n β) ^ 2 ≤ 2 * (1 - ThermalBridge.Wilson.mean n β) := by
      nlinarith
    have h3 : ThermalBridge.Wilson.mean n β ≤ 4 * β * (1 - ThermalBridge.Wilson.mean n β) := by
      nlinarith
    nlinarith
  · nlinarith

theorem su2_4d_response_eq_transverse_diff {n : ℕ} (hn : 2 ≤ n) (β : ℝ) :
    ThermalBridge.Wilson.response n β =
      27 * β * (n : ℝ) ^ 4 * (meanTransverseFluct4 n β - meanTransverseFluct4 (3 * n) β) := by
  have h1 := su2_4d_mean_eq_transverse hn β
  have h3 := su2_4d_mean_eq_transverse (show 2 ≤ 3 * n by omega) β
  have hsub : 18 * (ThermalBridge.Wilson.mean n β - ThermalBridge.Wilson.mean (3 * n) β) =
      β * (meanTransverseFluct4 n β - meanTransverseFluct4 (3 * n) β) := by linarith
  unfold ThermalBridge.Wilson.response
  calc
    486 * (n : ℝ) ^ 4 * (ThermalBridge.Wilson.mean n β - ThermalBridge.Wilson.mean (3 * n) β)
        = 27 * (n : ℝ) ^ 4 * (18 * (ThermalBridge.Wilson.mean n β - ThermalBridge.Wilson.mean (3 * n) β)) := by
          ring
    _ = 27 * (n : ℝ) ^ 4 * (β * (meanTransverseFluct4 n β - meanTransverseFluct4 (3 * n) β)) := by
          rw [hsub]
    _ = 27 * β * (n : ℝ) ^ 4 * (meanTransverseFluct4 n β - meanTransverseFluct4 (3 * n) β) := by
          ring

end YMMassGap.MasterAssembly.SU2SchwingerDyson
