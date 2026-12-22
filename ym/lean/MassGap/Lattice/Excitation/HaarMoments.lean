module

public import MassGap.Lattice.Excitation.Defs

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MeasureTheory

namespace YMMassGap.Excitation

lemma su2_mul_val (a b : SU2) (i : Fin 4) : (a * b).1 i = SU2.qmul a.1 b.1 i := rfl

lemma su2_inv_val (a : SU2) (i : Fin 4) : (a⁻¹).1 i = SU2.qconj a.1 i := rfl

def su2I : SU2 := ⟨![0, 1, 0, 0], by norm_num⟩

def su2J : SU2 := ⟨![0, 0, 1, 0], by norm_num⟩

def su2K : SU2 := ⟨![0, 0, 0, 1], by norm_num⟩

def su2Cycle : SU2 := ⟨![1 / 2, 1 / 2, 1 / 2, 1 / 2], by norm_num⟩

def su2Diag01 : SU2 :=
  ⟨![(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0], by
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      inv_pow, hsq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    norm_num⟩

lemma su2I_mul_coords (g : SU2) :
    (su2I * g).1 0 = -g.1 1 ∧ (su2I * g).1 1 = g.1 0 ∧
    (su2I * g).1 2 = -g.1 3 ∧ (su2I * g).1 3 = g.1 2 := by
  simp [su2_mul_val, SU2.qmul, su2I]

lemma su2J_mul_coords (g : SU2) :
    (su2J * g).1 0 = -g.1 2 ∧ (su2J * g).1 1 = g.1 3 ∧
    (su2J * g).1 2 = g.1 0 ∧ (su2J * g).1 3 = -g.1 1 := by
  simp [su2_mul_val, SU2.qmul, su2J]

lemma su2K_mul_coords (g : SU2) :
    (su2K * g).1 0 = -g.1 3 ∧ (su2K * g).1 1 = -g.1 2 ∧
    (su2K * g).1 2 = g.1 1 ∧ (su2K * g).1 3 = g.1 0 := by
  simp [su2_mul_val, SU2.qmul, su2K]

lemma su2I_conj_coords (g : SU2) :
    (su2I * g * su2I⁻¹).1 0 = g.1 0 ∧ (su2I * g * su2I⁻¹).1 1 = g.1 1 ∧
    (su2I * g * su2I⁻¹).1 2 = -g.1 2 ∧ (su2I * g * su2I⁻¹).1 3 = -g.1 3 := by
  simp [su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2I]

lemma su2J_conj_coords (g : SU2) :
    (su2J * g * su2J⁻¹).1 0 = g.1 0 ∧ (su2J * g * su2J⁻¹).1 1 = -g.1 1 ∧
    (su2J * g * su2J⁻¹).1 2 = g.1 2 ∧ (su2J * g * su2J⁻¹).1 3 = -g.1 3 := by
  simp [su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2J]

lemma su2Cycle_conj_coords (g : SU2) :
    (su2Cycle * g * su2Cycle⁻¹).1 0 = g.1 0 ∧ (su2Cycle * g * su2Cycle⁻¹).1 1 = g.1 3 ∧
    (su2Cycle * g * su2Cycle⁻¹).1 2 = g.1 1 ∧ (su2Cycle * g * su2Cycle⁻¹).1 3 = g.1 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp only [su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj, su2Cycle,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)

lemma su2Diag01_mul_zero (g : SU2) :
    (su2Diag01 * g).1 0 = (g.1 0 - g.1 1) / Real.sqrt 2 := by
  simp only [su2_mul_val, SU2.qmul, su2Diag01, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

lemma integral_su2Haar_conj (a : SU2) (f : SU2 → ℝ) :
    ∫ g : SU2, f (a * g * a⁻¹) ∂su2Haar = ∫ g : SU2, f g ∂su2Haar := by
  have h1 := integral_su2Haar_mul_right a⁻¹ (fun h => f (a * h))
  have h2 := integral_su2Haar_mul_left a f
  simpa only [mul_assoc] using h1.trans h2

lemma su2Coord_measurable (i : Fin 4) : Measurable (fun g : SU2 => g.1 i) :=
  ((continuous_apply i).comp continuous_subtypeVal).measurable

lemma su2Coord_integrable_pow (i : Fin 4) (k : ℕ) :
    Integrable (fun g : SU2 => (g.1 i) ^ k) su2Haar :=
  Integrable.of_bound ((su2Coord_measurable i).pow_const k).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (SU2.abs_coord_le_one g i))

lemma su2Coord_integrable_mul_pow (i j : Fin 4) (a b : ℕ) :
    Integrable (fun g : SU2 => (g.1 i) ^ a * (g.1 j) ^ b) su2Haar :=
  Integrable.of_bound
    (((su2Coord_measurable i).pow_const a).mul ((su2Coord_measurable j).pow_const b)).aestronglyMeasurable
    1 (Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      have h1 : |g.1 i| ^ a ≤ 1 := pow_le_one₀ (abs_nonneg _) (SU2.abs_coord_le_one g i)
      have h2 : |g.1 j| ^ b ≤ 1 := pow_le_one₀ (abs_nonneg _) (SU2.abs_coord_le_one g j)
      nlinarith [pow_nonneg (abs_nonneg (g.1 i)) a, pow_nonneg (abs_nonneg (g.1 j)) b])

lemma su2Coord_integrable_mul (i j : Fin 4) :
    Integrable (fun g : SU2 => g.1 i * g.1 j) su2Haar := by
  simpa only [pow_one] using su2Coord_integrable_mul_pow i j 1 1

theorem integral_su2Haar_coord_sq (i : Fin 4) :
    ∫ g : SU2, (g.1 i) ^ 2 ∂su2Haar = 1 / 4 := by
  have h01 : ∫ g : SU2, (g.1 1) ^ 2 ∂su2Haar = ∫ g : SU2, (g.1 0) ^ 2 ∂su2Haar := by
    have h := integral_su2Haar_mul_left su2I (fun g => (g.1 0) ^ 2)
    have hfun : (fun g : SU2 => ((su2I * g).1 0) ^ 2) = fun g => (g.1 1) ^ 2 := by
      funext g; rw [(su2I_mul_coords g).1]; ring
    rwa [hfun] at h
  have h02 : ∫ g : SU2, (g.1 2) ^ 2 ∂su2Haar = ∫ g : SU2, (g.1 0) ^ 2 ∂su2Haar := by
    have h := integral_su2Haar_mul_left su2J (fun g => (g.1 0) ^ 2)
    have hfun : (fun g : SU2 => ((su2J * g).1 0) ^ 2) = fun g => (g.1 2) ^ 2 := by
      funext g; rw [(su2J_mul_coords g).1]; ring
    rwa [hfun] at h
  have h03 : ∫ g : SU2, (g.1 3) ^ 2 ∂su2Haar = ∫ g : SU2, (g.1 0) ^ 2 ∂su2Haar := by
    have h := integral_su2Haar_mul_left su2K (fun g => (g.1 0) ^ 2)
    have hfun : (fun g : SU2 => ((su2K * g).1 0) ^ 2) = fun g => (g.1 3) ^ 2 := by
      funext g; rw [(su2K_mul_coords g).1]; ring
    rwa [hfun] at h
  have hsum : (∫ g : SU2, (g.1 0) ^ 2 ∂su2Haar) + (∫ g : SU2, (g.1 1) ^ 2 ∂su2Haar) +
      (∫ g : SU2, (g.1 2) ^ 2 ∂su2Haar) + (∫ g : SU2, (g.1 3) ^ 2 ∂su2Haar) = 1 := by
    have ha01 := integral_add (su2Coord_integrable_pow 0 2) (su2Coord_integrable_pow 1 2)
    have ha012 := integral_add
      (show Integrable (fun g : SU2 => (g.1 0) ^ 2 + (g.1 1) ^ 2) su2Haar from
        (su2Coord_integrable_pow 0 2).add (su2Coord_integrable_pow 1 2))
      (su2Coord_integrable_pow 2 2)
    have ha0123 := integral_add
      (show Integrable (fun g : SU2 => (g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2) su2Haar from
        ((su2Coord_integrable_pow 0 2).add (su2Coord_integrable_pow 1 2)).add
          (su2Coord_integrable_pow 2 2))
      (su2Coord_integrable_pow 3 2)
    have h1 : (fun g : SU2 => (g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2 + (g.1 3) ^ 2) =
        fun _ => (1 : ℝ) := by funext g; exact g.2
    have htot : ∫ g : SU2, ((g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2 + (g.1 3) ^ 2) ∂su2Haar = 1 := by
      rw [h1]; simp [integral_const]
    linarith
  have h0 : ∫ g : SU2, (g.1 0) ^ 2 ∂su2Haar = 1 / 4 := by linarith
  fin_cases i
  · exact h0
  · exact h01.trans h0
  · exact h02.trans h0
  · exact h03.trans h0

theorem integral_su2Haar_normTrace_sq :
    ∫ g : SU2, (SU2.normTrace g) ^ 2 ∂su2Haar = 1 / 4 :=
  integral_su2Haar_coord_sq 0

theorem integral_su2Haar_coord_mul_ne {i j : Fin 4} (hij : i ≠ j) :
    ∫ g : SU2, g.1 i * g.1 j ∂su2Haar = 0 := by
  have hneg : ∀ (a b : Fin 4) (u : SU2),
      (∀ g : SU2, (u * g * u⁻¹).1 a * (u * g * u⁻¹).1 b = -(g.1 a * g.1 b)) →
      ∫ g : SU2, g.1 a * g.1 b ∂su2Haar = 0 := fun a b u ha => by
    have h := integral_su2Haar_conj u (fun g => g.1 a * g.1 b)
    have hf : (fun g : SU2 => (u * g * u⁻¹).1 a * (u * g * u⁻¹).1 b) =
        fun g => -(g.1 a * g.1 b) := funext ha
    rw [hf, integral_neg] at h
    linarith
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · exact hneg 0 1 su2J fun g => by rw [(su2J_conj_coords g).1, (su2J_conj_coords g).2.1]; ring
  · exact hneg 0 2 su2I fun g => by rw [(su2I_conj_coords g).1, (su2I_conj_coords g).2.2.1]; ring
  · exact hneg 0 3 su2I fun g => by rw [(su2I_conj_coords g).1, (su2I_conj_coords g).2.2.2]; ring
  · exact hneg 1 0 su2J fun g => by rw [(su2J_conj_coords g).1, (su2J_conj_coords g).2.1]; ring
  · exact absurd rfl hij
  · exact hneg 1 2 su2I fun g => by rw [(su2I_conj_coords g).2.1, (su2I_conj_coords g).2.2.1]; ring
  · exact hneg 1 3 su2I fun g => by rw [(su2I_conj_coords g).2.1, (su2I_conj_coords g).2.2.2]; ring
  · exact hneg 2 0 su2I fun g => by rw [(su2I_conj_coords g).1, (su2I_conj_coords g).2.2.1]; ring
  · exact hneg 2 1 su2I fun g => by rw [(su2I_conj_coords g).2.1, (su2I_conj_coords g).2.2.1]; ring
  · exact absurd rfl hij
  · exact hneg 2 3 su2J fun g => by rw [(su2J_conj_coords g).2.2.1, (su2J_conj_coords g).2.2.2]; ring
  · exact hneg 3 0 su2I fun g => by rw [(su2I_conj_coords g).1, (su2I_conj_coords g).2.2.2]; ring
  · exact hneg 3 1 su2I fun g => by rw [(su2I_conj_coords g).2.1, (su2I_conj_coords g).2.2.2]; ring
  · exact hneg 3 2 su2J fun g => by rw [(su2J_conj_coords g).2.2.1, (su2J_conj_coords g).2.2.2]; ring
  · exact absurd rfl hij

theorem integral_su2Haar_normTrace_cube :
    ∫ g : SU2, (SU2.normTrace g) ^ 3 ∂su2Haar = 0 := by
  have h := integral_su2Haar_mul_left SU2.negOne (fun g => (SU2.normTrace g) ^ 3)
  have hfun : (fun g : SU2 => (SU2.normTrace (SU2.negOne * g)) ^ 3) =
      fun g => -((SU2.normTrace g) ^ 3) := by
    funext g; rw [SU2.normTrace_negOne_mul]; ring
  rw [hfun, integral_neg] at h
  linarith

private lemma integral_add_fun {f g : SU2 → ℝ} (hf : Integrable f su2Haar)
    (hg : Integrable g su2Haar) :
    ∫ x, (f x + g x) ∂su2Haar = (∫ x, f x ∂su2Haar) + (∫ x, g x ∂su2Haar) :=
  integral_add hf hg

private lemma su2Haar_integral_sum {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → SU2 → ℝ) (hf : ∀ i ∈ s, Integrable (f i) su2Haar) :
    ∫ x, (∑ i ∈ s, f i x) ∂su2Haar = ∑ i ∈ s, ∫ x, f i x ∂su2Haar := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    have hf_a : Integrable (f a) su2Haar := hf a (Finset.mem_insert_self a t)
    have hf_t : ∀ i ∈ t, Integrable (f i) su2Haar := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum_int : Integrable (fun x => ∑ i ∈ t, f i x) su2Haar := by
      clear ih hf hf_a ha
      induction t using Finset.induction_on with
      | empty => simp
      | insert b u hb ihu =>
        have h1 : (fun x => ∑ i ∈ insert b u, f i x) = fun x => f b x + ∑ i ∈ u, f i x := by
          funext x; exact Finset.sum_insert hb
        rw [h1]
        exact (hf_t b (Finset.mem_insert_self b u)).add
          (ihu fun i hi => hf_t i (Finset.mem_insert_of_mem hi))
    have h1 : (fun x => ∑ i ∈ insert a t, f i x) = fun x => f a x + ∑ i ∈ t, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1, integral_add_fun hf_a hsum_int, ih hf_t, Finset.sum_insert ha]

private lemma sum_fin10_expand (g : Fin 10 → ℝ) :
    ∑ k : Fin 10, g k = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.isValue, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, add_zero]
  change g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 + (g 7 + (g 8 + g 9)))))))) = _
  ring

theorem integral_su2Haar_normTrace_pow_four :
    ∫ g : SU2, (SU2.normTrace g) ^ 4 ∂su2Haar = 1 / 8 := by
  let I4 := ∫ g : SU2, (g.1 0) ^ 4 ∂su2Haar
  let I22 := ∫ g : SU2, (g.1 0) ^ 2 * (g.1 1) ^ 2 ∂su2Haar
  have h4_1 : ∫ g : SU2, (g.1 1) ^ 4 ∂su2Haar = I4 := by
    have h := integral_su2Haar_mul_left su2I (fun g => (g.1 0) ^ 4)
    have hf : (fun g : SU2 => ((su2I * g).1 0) ^ 4) = fun g => (g.1 1) ^ 4 := by
      funext g; rw [(su2I_mul_coords g).1]; ring
    rwa [hf] at h
  have h4_2 : ∫ g : SU2, (g.1 2) ^ 4 ∂su2Haar = I4 := by
    have h := integral_su2Haar_mul_left su2J (fun g => (g.1 0) ^ 4)
    have hf : (fun g : SU2 => ((su2J * g).1 0) ^ 4) = fun g => (g.1 2) ^ 4 := by
      funext g; rw [(su2J_mul_coords g).1]; ring
    rwa [hf] at h
  have h4_3 : ∫ g : SU2, (g.1 3) ^ 4 ∂su2Haar = I4 := by
    have h := integral_su2Haar_mul_left su2K (fun g => (g.1 0) ^ 4)
    have hf : (fun g : SU2 => ((su2K * g).1 0) ^ 4) = fun g => (g.1 3) ^ 4 := by
      funext g; rw [(su2K_mul_coords g).1]; ring
    rwa [hf] at h
  have h22_03 : ∫ g : SU2, (g.1 0) ^ 2 * (g.1 3) ^ 2 ∂su2Haar = I22 := by
    have h := integral_su2Haar_conj su2Cycle (fun g => (g.1 0) ^ 2 * (g.1 1) ^ 2)
    have hf : (fun g : SU2 => ((su2Cycle * g * su2Cycle⁻¹).1 0) ^ 2 *
        ((su2Cycle * g * su2Cycle⁻¹).1 1) ^ 2) = fun g => (g.1 0) ^ 2 * (g.1 3) ^ 2 := by
      funext g; rw [(su2Cycle_conj_coords g).1, (su2Cycle_conj_coords g).2.1]
    rwa [hf] at h
  have h22_02 : ∫ g : SU2, (g.1 0) ^ 2 * (g.1 2) ^ 2 ∂su2Haar = I22 := by
    have h := integral_su2Haar_conj su2Cycle (fun g => (g.1 0) ^ 2 * (g.1 3) ^ 2)
    have hf : (fun g : SU2 => ((su2Cycle * g * su2Cycle⁻¹).1 0) ^ 2 *
        ((su2Cycle * g * su2Cycle⁻¹).1 3) ^ 2) = fun g => (g.1 0) ^ 2 * (g.1 2) ^ 2 := by
      funext g; rw [(su2Cycle_conj_coords g).1, (su2Cycle_conj_coords g).2.2.2]
    rw [hf] at h; exact h.trans h22_03
  have h22_13 : ∫ g : SU2, (g.1 1) ^ 2 * (g.1 3) ^ 2 ∂su2Haar = I22 := by
    have h := integral_su2Haar_mul_left su2I (fun g => (g.1 0) ^ 2 * (g.1 2) ^ 2)
    have hf : (fun g : SU2 => ((su2I * g).1 0) ^ 2 * ((su2I * g).1 2) ^ 2) =
        fun g => (g.1 1) ^ 2 * (g.1 3) ^ 2 := by
      funext g; rw [(su2I_mul_coords g).1, (su2I_mul_coords g).2.2.1]; ring
    rw [hf] at h; exact h.trans h22_02
  have h22_23 : ∫ g : SU2, (g.1 2) ^ 2 * (g.1 3) ^ 2 ∂su2Haar = I22 := by
    have h := integral_su2Haar_mul_left su2J (fun g => (g.1 0) ^ 2 * (g.1 1) ^ 2)
    have hf : (fun g : SU2 => ((su2J * g).1 0) ^ 2 * ((su2J * g).1 1) ^ 2) =
        fun g => (g.1 2) ^ 2 * (g.1 3) ^ 2 := by
      funext g; rw [(su2J_mul_coords g).1, (su2J_mul_coords g).2.1]; ring
    rwa [hf] at h
  have h22_12 : ∫ g : SU2, (g.1 1) ^ 2 * (g.1 2) ^ 2 ∂su2Haar = I22 := by
    have h := integral_su2Haar_conj su2Cycle (fun g => (g.1 2) ^ 2 * (g.1 3) ^ 2)
    have hf : (fun g : SU2 => ((su2Cycle * g * su2Cycle⁻¹).1 2) ^ 2 *
        ((su2Cycle * g * su2Cycle⁻¹).1 3) ^ 2) = fun g => (g.1 1) ^ 2 * (g.1 2) ^ 2 := by
      funext g; rw [(su2Cycle_conj_coords g).2.2.1, (su2Cycle_conj_coords g).2.2.2]
    rw [hf] at h; exact h.trans h22_23
  have h31 : ∫ g : SU2, (g.1 0) ^ 3 * (g.1 1) ^ 1 ∂su2Haar = 0 := by
    have h := integral_su2Haar_conj su2J (fun g => (g.1 0) ^ 3 * (g.1 1) ^ 1)
    have hf : (fun g : SU2 => ((su2J * g * su2J⁻¹).1 0) ^ 3 * ((su2J * g * su2J⁻¹).1 1) ^ 1) =
        fun g => -((g.1 0) ^ 3 * (g.1 1) ^ 1) := by
      funext g; rw [(su2J_conj_coords g).1, (su2J_conj_coords g).2.1]; ring
    rw [hf, integral_neg] at h; linarith
  have h13 : ∫ g : SU2, (g.1 0) ^ 1 * (g.1 1) ^ 3 ∂su2Haar = 0 := by
    have h := integral_su2Haar_conj su2J (fun g => (g.1 0) ^ 1 * (g.1 1) ^ 3)
    have hf : (fun g : SU2 => ((su2J * g * su2J⁻¹).1 0) ^ 1 * ((su2J * g * su2J⁻¹).1 1) ^ 3) =
        fun g => -((g.1 0) ^ 1 * (g.1 1) ^ 3) := by
      funext g; rw [(su2J_conj_coords g).1, (su2J_conj_coords g).2.1]; ring
    rw [hf, integral_neg] at h; linarith
  have hrel : I4 = 3 * I22 := by
    have h := integral_su2Haar_mul_left su2Diag01 (fun g => (g.1 0) ^ 4)
    have hsq2 : Real.sqrt 2 ^ 4 = 4 := by
      have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      calc Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 := by ring
        _ = 4 := by rw [h2]; norm_num
    have hf : (fun g : SU2 => ((su2Diag01 * g).1 0) ^ 4) =
        fun g => (1 / 4 : ℝ) * ((((g.1 0) ^ 4 + (-4) * ((g.1 0) ^ 3 * (g.1 1) ^ 1)) +
          6 * ((g.1 0) ^ 2 * (g.1 1) ^ 2)) + (-4) * ((g.1 0) ^ 1 * (g.1 1) ^ 3) + (g.1 1) ^ 4) := by
      funext g
      rw [su2Diag01_mul_zero, div_pow, hsq2]
      ring
    rw [hf, integral_const_mul] at h
    have hi0 := su2Coord_integrable_pow 0 4
    have hi1 : Integrable (fun g : SU2 => (-4 : ℝ) * ((g.1 0) ^ 3 * (g.1 1) ^ 1)) su2Haar :=
      (su2Coord_integrable_mul_pow 0 1 3 1).const_mul _
    have hi2 : Integrable (fun g : SU2 => (6 : ℝ) * ((g.1 0) ^ 2 * (g.1 1) ^ 2)) su2Haar :=
      (su2Coord_integrable_mul_pow 0 1 2 2).const_mul _
    have hi3 : Integrable (fun g : SU2 => (-4 : ℝ) * ((g.1 0) ^ 1 * (g.1 1) ^ 3)) su2Haar :=
      (su2Coord_integrable_mul_pow 0 1 1 3).const_mul _
    have hi4 := su2Coord_integrable_pow 1 4
    have hs1 : Integrable (fun g : SU2 => (g.1 0) ^ 4 + (-4) * ((g.1 0) ^ 3 * (g.1 1) ^ 1)) su2Haar :=
      hi0.add hi1
    have hs2 : Integrable (fun g : SU2 => ((g.1 0) ^ 4 + (-4) * ((g.1 0) ^ 3 * (g.1 1) ^ 1)) +
        6 * ((g.1 0) ^ 2 * (g.1 1) ^ 2)) su2Haar := hs1.add hi2
    have hs3 : Integrable (fun g : SU2 => (((g.1 0) ^ 4 + (-4) * ((g.1 0) ^ 3 * (g.1 1) ^ 1)) +
        6 * ((g.1 0) ^ 2 * (g.1 1) ^ 2)) + (-4) * ((g.1 0) ^ 1 * (g.1 1) ^ 3)) su2Haar := hs2.add hi3
    rw [integral_add_fun hs3 hi4, integral_add_fun hs2 hi3, integral_add_fun hs1 hi2,
      integral_add_fun hi0 hi1, integral_const_mul, integral_const_mul, integral_const_mul] at h
    rw [h31, h13, h4_1] at h
    change (1 / 4 : ℝ) * (I4 + -4 * 0 + 6 * I22 + -4 * 0 + I4) = I4 at h
    linarith
  have htot : 4 * I4 + 12 * I22 = 1 := by
    let F : Fin 10 → SU2 → ℝ
      | 0, g => (g.1 0) ^ 4
      | 1, g => (g.1 1) ^ 4
      | 2, g => (g.1 2) ^ 4
      | 3, g => (g.1 3) ^ 4
      | 4, g => 2 * ((g.1 0) ^ 2 * (g.1 1) ^ 2)
      | 5, g => 2 * ((g.1 0) ^ 2 * (g.1 2) ^ 2)
      | 6, g => 2 * ((g.1 0) ^ 2 * (g.1 3) ^ 2)
      | 7, g => 2 * ((g.1 1) ^ 2 * (g.1 2) ^ 2)
      | 8, g => 2 * ((g.1 1) ^ 2 * (g.1 3) ^ 2)
      | 9, g => 2 * ((g.1 2) ^ 2 * (g.1 3) ^ 2)
    have hF_int : ∀ k : Fin 10, Integrable (F k) su2Haar := fun k => by
      fin_cases k
      · exact su2Coord_integrable_pow 0 4
      · exact su2Coord_integrable_pow 1 4
      · exact su2Coord_integrable_pow 2 4
      · exact su2Coord_integrable_pow 3 4
      · exact (su2Coord_integrable_mul_pow 0 1 2 2).const_mul 2
      · exact (su2Coord_integrable_mul_pow 0 2 2 2).const_mul 2
      · exact (su2Coord_integrable_mul_pow 0 3 2 2).const_mul 2
      · exact (su2Coord_integrable_mul_pow 1 2 2 2).const_mul 2
      · exact (su2Coord_integrable_mul_pow 1 3 2 2).const_mul 2
      · exact (su2Coord_integrable_mul_pow 2 3 2 2).const_mul 2
    have hsum1 : ∀ g : SU2, (∑ k : Fin 10, F k g) = 1 := fun g => by
      rw [sum_fin10_expand]
      dsimp only [F]
      have hg := g.2
      have hsq : ((g.1 0) ^ 2 + (g.1 1) ^ 2 + (g.1 2) ^ 2 + (g.1 3) ^ 2) ^ 2 = 1 := by
        rw [hg]; norm_num
      linarith
    have hint_sum := su2Haar_integral_sum Finset.univ F (fun k _ => hF_int k)
    have hlhs : ∫ g : SU2, (∑ k : Fin 10, F k g) ∂su2Haar = 1 := by
      simp_rw [hsum1]; simp [integral_const]
    rw [hlhs, sum_fin10_expand] at hint_sum
    dsimp only [F] at hint_sum
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      h4_1, h4_2, h4_3, h22_02, h22_03, h22_12, h22_13, h22_23] at hint_sum
    change 1 = I4 + I4 + I4 + I4 + 2 * I22 + 2 * I22 + 2 * I22 + 2 * I22 + 2 * I22 + 2 * I22 at hint_sum
    linarith
  change I4 = 1 / 8
  linarith

theorem integral_su2Haar_normTrace_mul_mul (A B : SU2) :
    ∫ g : SU2, SU2.normTrace (A * g) * SU2.normTrace (g⁻¹ * B) ∂su2Haar =
      (1 / 4 : ℝ) * SU2.normTrace (A * B) := by
  have hshift := integral_su2Haar_mul_left A⁻¹
    (fun g => SU2.normTrace (A * g) * SU2.normTrace (g⁻¹ * B))
  rw [← hshift]
  let C : SU2 := A * B
  let T : Fin 4 → SU2 → ℝ
    | 0, g => C.1 0 * (g.1 0) ^ 2
    | 1, g => C.1 1 * (g.1 0 * g.1 1)
    | 2, g => C.1 2 * (g.1 0 * g.1 2)
    | 3, g => C.1 3 * (g.1 0 * g.1 3)
  have hT_int : ∀ k : Fin 4, Integrable (T k) su2Haar := fun k => by
    fin_cases k
    · exact (su2Coord_integrable_pow 0 2).const_mul _
    · exact (su2Coord_integrable_mul 0 1).const_mul _
    · exact (su2Coord_integrable_mul 0 2).const_mul _
    · exact (su2Coord_integrable_mul 0 3).const_mul _
  have hsimp : (fun g : SU2 => SU2.normTrace (A * (A⁻¹ * g)) * SU2.normTrace ((A⁻¹ * g)⁻¹ * B)) =
      fun g => ∑ k : Fin 4, T k g := by
    funext g
    have h1 : A * (A⁻¹ * g) = g := by group
    have h2 : (A⁻¹ * g)⁻¹ * B = g⁻¹ * C := by dsimp only [C]; group
    rw [h1, h2, SU2.normTrace_mul_comm g⁻¹ C, SU2.normTrace_mul_inv C g]
    simp only [Fin.sum_univ_four, T, SU2.normTrace, SU2.inner]
    ring
  rw [hsimp, su2Haar_integral_sum Finset.univ T (fun k _ => hT_int k)]
  simp only [Fin.sum_univ_four, T, integral_const_mul,
    integral_su2Haar_coord_sq 0,
    integral_su2Haar_coord_mul_ne (by decide : (0 : Fin 4) ≠ 1),
    integral_su2Haar_coord_mul_ne (by decide : (0 : Fin 4) ≠ 2),
    integral_su2Haar_coord_mul_ne (by decide : (0 : Fin 4) ≠ 3)]
  dsimp only [C, SU2.normTrace]
  ring

theorem integral_su2Haar_normTrace_conj_mul (X Y : SU2) :
    ∫ v : SU2, SU2.normTrace (X * v * Y * v⁻¹) ∂su2Haar =
      SU2.normTrace X * SU2.normTrace Y := by
  let T : Fin 10 → SU2 → ℝ
    | 0, _ => X.1 0 * Y.1 0
    | 1, v => (-X.1 1 * Y.1 1) * ((v.1 0) ^ 2 + (v.1 1) ^ 2 - (v.1 2) ^ 2 - (v.1 3) ^ 2)
    | 2, v => (-X.1 2 * Y.1 2) * ((v.1 0) ^ 2 - (v.1 1) ^ 2 + (v.1 2) ^ 2 - (v.1 3) ^ 2)
    | 3, v => (-X.1 3 * Y.1 3) * ((v.1 0) ^ 2 - (v.1 1) ^ 2 - (v.1 2) ^ 2 + (v.1 3) ^ 2)
    | 4, v => (2 * (-X.1 1 * Y.1 2 - X.1 2 * Y.1 1)) * (v.1 1 * v.1 2)
    | 5, v => (2 * (X.1 1 * Y.1 2 - X.1 2 * Y.1 1)) * (v.1 0 * v.1 3)
    | 6, v => (2 * (-X.1 1 * Y.1 3 - X.1 3 * Y.1 1)) * (v.1 1 * v.1 3)
    | 7, v => (2 * (X.1 3 * Y.1 1 - X.1 1 * Y.1 3)) * (v.1 0 * v.1 2)
    | 8, v => (2 * (-X.1 2 * Y.1 3 - X.1 3 * Y.1 2)) * (v.1 2 * v.1 3)
    | 9, v => (2 * (X.1 2 * Y.1 3 - X.1 3 * Y.1 2)) * (v.1 0 * v.1 1)
  have hT_int : ∀ k : Fin 10, Integrable (T k) su2Haar := fun k => by
    have p0 := su2Coord_integrable_pow 0 2
    have p1 := su2Coord_integrable_pow 1 2
    have p2 := su2Coord_integrable_pow 2 2
    have p3 := su2Coord_integrable_pow 3 2
    fin_cases k
    · exact integrable_const _
    · exact (((p0.add p1).sub p2).sub p3).const_mul _
    · exact (((p0.sub p1).add p2).sub p3).const_mul _
    · exact (((p0.sub p1).sub p2).add p3).const_mul _
    · exact (su2Coord_integrable_mul 1 2).const_mul _
    · exact (su2Coord_integrable_mul 0 3).const_mul _
    · exact (su2Coord_integrable_mul 1 3).const_mul _
    · exact (su2Coord_integrable_mul 0 2).const_mul _
    · exact (su2Coord_integrable_mul 2 3).const_mul _
    · exact (su2Coord_integrable_mul 0 1).const_mul _
  have hexp : (fun v : SU2 => SU2.normTrace (X * v * Y * v⁻¹)) = fun v => ∑ k : Fin 10, T k v := by
    funext v
    rw [sum_fin10_expand]
    have hv := v.2
    dsimp only [T, SU2.normTrace]
    simp only [su2_mul_val, su2_inv_val, SU2.qmul, SU2.qconj]
    linear_combination (X.1 0 * Y.1 0) * hv
  have hz_diag : ∀ (s0 s1 s2 s3 : ℝ), s0 + s1 + s2 + s3 = 0 →
      ∫ v : SU2, (s0 * (v.1 0) ^ 2 + s1 * (v.1 1) ^ 2 + s2 * (v.1 2) ^ 2 + s3 * (v.1 3) ^ 2)
        ∂su2Haar = 0 := fun s0 s1 s2 s3 hs => by
    let D : Fin 4 → SU2 → ℝ
      | 0, v => s0 * (v.1 0) ^ 2
      | 1, v => s1 * (v.1 1) ^ 2
      | 2, v => s2 * (v.1 2) ^ 2
      | 3, v => s3 * (v.1 3) ^ 2
    have hD : (fun v : SU2 => s0 * (v.1 0) ^ 2 + s1 * (v.1 1) ^ 2 + s2 * (v.1 2) ^ 2 + s3 * (v.1 3) ^ 2) =
        fun v => ∑ k : Fin 4, D k v := by
      funext v; simp only [Fin.sum_univ_four, D]
    rw [hD, su2Haar_integral_sum Finset.univ D fun k _ => by
      fin_cases k <;> exact (su2Coord_integrable_pow _ 2).const_mul _]
    simp only [Fin.sum_univ_four, D, integral_const_mul,
      integral_su2Haar_coord_sq 0, integral_su2Haar_coord_sq 1,
      integral_su2Haar_coord_sq 2, integral_su2Haar_coord_sq 3]
    linarith
  have hd1 : ∫ v : SU2, ((v.1 0) ^ 2 + (v.1 1) ^ 2 - (v.1 2) ^ 2 - (v.1 3) ^ 2) ∂su2Haar = 0 := by
    have h := hz_diag 1 1 (-1) (-1) (by norm_num)
    convert h using 2; funext v; ring
  have hd2 : ∫ v : SU2, ((v.1 0) ^ 2 - (v.1 1) ^ 2 + (v.1 2) ^ 2 - (v.1 3) ^ 2) ∂su2Haar = 0 := by
    have h := hz_diag 1 (-1) 1 (-1) (by norm_num)
    convert h using 2; funext v; ring
  have hd3 : ∫ v : SU2, ((v.1 0) ^ 2 - (v.1 1) ^ 2 - (v.1 2) ^ 2 + (v.1 3) ^ 2) ∂su2Haar = 0 := by
    have h := hz_diag 1 (-1) (-1) 1 (by norm_num)
    convert h using 2; funext v; ring
  rw [hexp, su2Haar_integral_sum Finset.univ T (fun k _ => hT_int k), sum_fin10_expand]
  dsimp only [T]
  rw [integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    hd1, hd2, hd3,
    integral_su2Haar_coord_mul_ne (by decide : (1 : Fin 4) ≠ 2),
    integral_su2Haar_coord_mul_ne (by decide : (0 : Fin 4) ≠ 3),
    integral_su2Haar_coord_mul_ne (by decide : (1 : Fin 4) ≠ 3),
    integral_su2Haar_coord_mul_ne (by decide : (0 : Fin 4) ≠ 2),
    integral_su2Haar_coord_mul_ne (by decide : (2 : Fin 4) ≠ 3),
    integral_su2Haar_coord_mul_ne (by decide : (0 : Fin 4) ≠ 1)]
  simp [SU2.normTrace]

theorem integral_piHaar_single_link {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) (F : (E → SU2) → ℝ) (hFm : Measurable F) {M : ℝ} (hFb : ∀ W, |F W| ≤ M) :
    ∫ W : E → SU2, F W ∂piHaar E =
      ∫ W : E → SU2, (∫ u : SU2, F (Function.update W e u) ∂su2Haar) ∂piHaar E := by
  have hL := (measurePreserving_piUpdateEquiv e).symm.integral_comp' (g := F)
  have hintL : Integrable (fun p : ({ e' // e' ≠ e } → SU2) × SU2 => F ((piUpdateEquiv e).symm p))
      ((piHaar { e' // e' ≠ e }).prod su2Haar) :=
    Integrable.of_bound (hFm.comp (piUpdateEquiv e).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hFb _)
  rw [← hL, integral_prod _ hintL]
  let G : (E → SU2) → ℝ := fun W => ∫ u : SU2, F (Function.update W e u) ∂su2Haar
  have hGm : Measurable G :=
    ((hFm.comp (measurable_update_prod e)).stronglyMeasurable.integral_prod_right'
      (ν := su2Haar)).measurable
  have hGb : ∀ W, |G W| ≤ M := fun W => by
    dsimp only [G]
    calc
      |∫ u : SU2, F (Function.update W e u) ∂su2Haar|
          ≤ ∫ u : SU2, |F (Function.update W e u)| ∂su2Haar := abs_integral_le_integral_abs
      _ ≤ ∫ _u : SU2, M ∂su2Haar := by
            refine integral_mono ?_ (integrable_const M) fun u => hFb _
            have hupd : Measurable (fun u : SU2 => Function.update W e u) :=
              (measurable_update_prod e).comp (measurable_const.prodMk measurable_id)
            exact Integrable.of_bound
              (continuous_abs.measurable.comp (hFm.comp hupd)).aestronglyMeasurable M
              (Filter.Eventually.of_forall fun u => by rw [Real.norm_eq_abs, abs_abs]; exact hFb _)
      _ = M := by simp [integral_const]
  have hR := (measurePreserving_piUpdateEquiv e).symm.integral_comp' (g := G)
  have hintR : Integrable (fun p : ({ e' // e' ≠ e } → SU2) × SU2 => G ((piUpdateEquiv e).symm p))
      ((piHaar { e' // e' ≠ e }).prod su2Haar) :=
    Integrable.of_bound (hGm.comp (piUpdateEquiv e).symm.measurable).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hGb _)
  rw [← hR, integral_prod _ hintR]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Urest => ?_)
  have hconst : ∀ w : SU2, G ((piUpdateEquiv e).symm (Urest, w)) =
      ∫ u : SU2, F ((piUpdateEquiv e).symm (Urest, u)) ∂su2Haar := fun w => by
    dsimp only [G]
    simp_rw [piUpdateEquiv_symm_update]
  simp_rw [hconst]
  simp [integral_const]

theorem integral_piHaar_eq_zero_of_negOne_flip {E : Type*} [Fintype E] [DecidableEq E]
    (e : E) {F : (E → SU2) → ℝ}
    (hflip : ∀ W : E → SU2, F (Function.update W e (SU2.negOne * W e)) = -F W) :
    ∫ W : E → SU2, F W ∂piHaar E = 0 := by
  let a : E → SU2 := fun e' => if e' = e then SU2.negOne else 1
  have hmp := measurePreserving_piHaar_mul a (fun _ => 1)
  have hcomp := hmp.integral_comp' (g := F)
  have heq : ∀ W : E → SU2, piMulEquiv a (fun _ => 1) W =
      Function.update W e (SU2.negOne * W e) := fun W => by
    funext e'
    dsimp only [piMulEquiv, a]
    by_cases h : e' = e
    · subst h; simp [Function.update]
    · simp [Function.update, h]
  simp_rw [heq, hflip, integral_neg] at hcomp
  linarith

def cubePlaqSet (K : ℕ) : Finset (CubeSite K × (Fin 4 × Fin 4)) :=
  Finset.univ.filter fun q => q.2 ∈ plaqPairs4 ∧ isCubePlaq K (cubeToZ4 K q.1) q.2

def cubePlaqVal (K : ℕ) (q : CubeSite K × (Fin 4 × Fin 4)) (W : CubeLink K → SU2) : ℝ :=
  SU2.normTrace (plaquetteHolZ4 (extendCubeConfig K W) (cubeToZ4 K q.1) q.2.1 q.2.2)

lemma measurable_cubePlaqVal (K : ℕ) (q : CubeSite K × (Fin 4 × Fin 4)) :
    Measurable (cubePlaqVal K q) :=
  (SU2.continuous_normTrace.measurable.comp
    (measurable_plaquetteHolZ4 (cubeToZ4 K q.1) q.2.1 q.2.2)).comp (measurable_extendCubeConfig K)

lemma abs_cubePlaqVal_le_one (K : ℕ) (q : CubeSite K × (Fin 4 × Fin 4)) (W : CubeLink K → SU2) :
    |cubePlaqVal K q W| ≤ 1 :=
  SU2.abs_normTrace_le_one _

lemma wilsonCubeAction_eq_mul_sum (K : ℕ) (β : ℝ) (W : CubeLink K → SU2) :
    wilsonCubeAction K β W = β * ∑ q ∈ cubePlaqSet K, cubePlaqVal K q W := by
  unfold wilsonCubeAction cubePlaqSet cubePlaqVal
  conv_rhs => rw [Finset.mul_sum, Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hfilt : (Finset.univ.filter fun p : Fin 4 × Fin 4 => p ∈ plaqPairs4) = plaqPairs4 := by
    ext p; simp
  conv_lhs => rw [← hfilt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hp : p ∈ plaqPairs4 <;> by_cases hc : isCubePlaq K (cubeToZ4 K c) p <;> simp [hp, hc]

def plaqLinksZ4 (z : SiteZ4) (μ ν : Fin 4) : Finset LinkZ4 :=
  {(z, μ), (stepSiteZ4 z μ, ν), (stepSiteZ4 z ν, μ), (z, ν)}

lemma stepSiteZ4_ne_self (z : SiteZ4) (μ : Fin 4) : stepSiteZ4 z μ ≠ z := by
  intro h
  rcases z with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> simp [stepSiteZ4] at h

lemma mem_plaqPairs4_iff (p : Fin 4 × Fin 4) : p ∈ plaqPairs4 ↔ p.1 < p.2 := by
  simp [plaqPairs4]

lemma plaqLinksZ4_card (z : SiteZ4) {μ ν : Fin 4} (h : μ < ν) :
    (plaqLinksZ4 z μ ν).card = 4 := by
  have hne : μ ≠ ν := ne_of_lt h
  unfold plaqLinksZ4
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [stepSiteZ4_ne_self, hne]
  · simp [hne.symm, stepSiteZ4_ne_self]
  · simp [hne, (stepSiteZ4_ne_self z ν).symm]

private lemma stepSiteZ4_eq_iff (z₁ z₂ : SiteZ4) {μ ν : Fin 4} :
    stepSiteZ4 z₁ μ = stepSiteZ4 z₂ ν →
      (μ = ν → z₁ = z₂) ∧ (μ ≠ ν → z₁ ≠ z₂) := by
  rcases z₁ with ⟨a0, a1, a2, a3⟩
  rcases z₂ with ⟨b0, b1, b2, b3⟩
  intro h
  fin_cases μ <;> fin_cases ν <;> simp only [stepSiteZ4, Prod.mk.injEq] at h <;>
    refine ⟨fun heq => ?_, fun hne hz => ?_⟩
  all_goals first
    | (simp only [Prod.mk.injEq]; exact ⟨by omega, by omega, by omega, by omega⟩)
    | (exact absurd heq (by decide))
    | (exact absurd rfl hne)
    | (simp only [Prod.mk.injEq] at hz; omega)

private lemma stepSiteZ4_ne_step_other {z₁ z₂ : SiteZ4} {μ ν : Fin 4} (hne : μ ≠ ν)
    (h1 : z₁ = z₂ ∨ z₁ = stepSiteZ4 z₂ ν ∨ stepSiteZ4 z₁ ν = z₂)
    (h2 : z₁ = z₂ ∨ z₁ = stepSiteZ4 z₂ μ ∨ stepSiteZ4 z₁ μ = z₂) : z₁ = z₂ := by
  rcases h1 with rfl | h1 | h1
  · rfl
  · rcases h2 with rfl | h2 | h2
    · rfl
    · exfalso
      have hEq : stepSiteZ4 z₂ ν = stepSiteZ4 z₂ μ := h1.symm.trans h2
      exact (stepSiteZ4_eq_iff z₂ z₂ hEq).2 hne.symm rfl
    · exfalso
      rcases z₂ with ⟨b0, b1, b2, b3⟩
      rw [h1] at h2
      fin_cases μ <;> fin_cases ν <;>
        (first | exact absurd rfl hne | (simp only [stepSiteZ4, Prod.mk.injEq] at h2; omega))
  · rcases h2 with rfl | h2 | h2
    · rfl
    · exfalso
      rcases z₂ with ⟨b0, b1, b2, b3⟩
      rw [h2] at h1
      fin_cases μ <;> fin_cases ν <;>
        (first | exact absurd rfl hne | (simp only [stepSiteZ4, Prod.mk.injEq] at h1; omega))
    · exfalso
      have hEq : stepSiteZ4 z₁ ν = stepSiteZ4 z₁ μ := h1.trans h2.symm
      exact (stepSiteZ4_eq_iff z₁ z₁ hEq).2 hne.symm rfl

private lemma stepSiteZ4_dir_unique {z₁ z₂ : SiteZ4} {α β : Fin 4}
    (h : stepSiteZ4 z₁ α = stepSiteZ4 z₂ β) (hz : z₁ = z₂) : α = β := by
  subst hz
  by_contra hne
  exact (stepSiteZ4_eq_iff z₁ z₁ h).2 hne rfl

private lemma site_of_same_dir_pair {z₁ z₂ : SiteZ4} {α β : Fin 4}
    (hpair : ({z₁, stepSiteZ4 z₁ α} : Finset SiteZ4) = {z₂, stepSiteZ4 z₂ β}) :
    z₁ = z₂ ∧ α = β := by
  have hz1 : z₁ ∈ ({z₂, stepSiteZ4 z₂ β} : Finset SiteZ4) := by
    rw [← hpair]; simp
  have hz1' : stepSiteZ4 z₁ α ∈ ({z₂, stepSiteZ4 z₂ β} : Finset SiteZ4) := by
    rw [← hpair]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz1'
  rcases hz1 with rfl | h1
  · rcases hz1' with h2 | h2
    · exact absurd h2 (stepSiteZ4_ne_self z₁ α)
    · exact ⟨rfl, stepSiteZ4_dir_unique h2 rfl⟩
  · exfalso
    rcases hz1' with h2 | h2
    · rcases z₂ with ⟨b0, b1, b2, b3⟩
      rw [h1] at h2
      fin_cases α <;> fin_cases β <;> simp only [stepSiteZ4, Prod.mk.injEq] at h2 <;> omega
    · rw [h1] at h2
      exact stepSiteZ4_ne_self (stepSiteZ4 z₂ β) α h2

theorem plaqLinksZ4_inter_card_le_one {z₁ z₂ : SiteZ4} {p₁ p₂ : Fin 4 × Fin 4}
    (hp₁ : p₁ ∈ plaqPairs4) (hp₂ : p₂ ∈ plaqPairs4)
    (hne : (z₁, p₁) ≠ (z₂, p₂)) :
    (plaqLinksZ4 z₁ p₁.1 p₁.2 ∩ plaqLinksZ4 z₂ p₂.1 p₂.2).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_inter] at he₁ he₂
  by_contra hene
  apply hne
  rcases p₁ with ⟨μ₁, ν₁⟩
  rcases p₂ with ⟨μ₂, ν₂⟩
  rw [mem_plaqPairs4_iff] at hp₁ hp₂
  have h1ne : μ₁ ≠ ν₁ := ne_of_lt hp₁
  have h2ne : μ₂ ≠ ν₂ := ne_of_lt hp₂
  have hmem_dir : ∀ {z : SiteZ4} {μ ν : Fin 4} {e : LinkZ4},
      e ∈ plaqLinksZ4 z μ ν → e.2 = μ ∨ e.2 = ν := fun he => by
    simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hdir_sites : ∀ {z : SiteZ4} {μ ν : Fin 4} {e : LinkZ4}, μ ≠ ν →
      e ∈ plaqLinksZ4 z μ ν →
        (e.2 = μ → e.1 = z ∨ e.1 = stepSiteZ4 z ν) ∧
        (e.2 = ν → e.1 = z ∨ e.1 = stepSiteZ4 z μ) := fun hmn he => by
    simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => Or.inl rfl, fun h => absurd h hmn⟩
    · exact ⟨fun h => absurd h hmn.symm, fun _ => Or.inr rfl⟩
    · exact ⟨fun _ => Or.inr rfl, fun h => absurd h hmn⟩
    · exact ⟨fun h => absurd h hmn.symm, fun _ => Or.inl rfl⟩
  by_cases hd : e₁.2 = e₂.2
  · have h1_pair : ∀ {z : SiteZ4} {μ ν : Fin 4}, μ ≠ ν →
        e₁ ∈ plaqLinksZ4 z μ ν → e₂ ∈ plaqLinksZ4 z μ ν →
        (e₁.2 = μ → ({e₁.1, e₂.1} : Finset SiteZ4) = {z, stepSiteZ4 z ν}) ∧
        (e₁.2 = ν → ({e₁.1, e₂.1} : Finset SiteZ4) = {z, stepSiteZ4 z μ}) := fun hmn h1 h2 => by
      have hs1 := hdir_sites hmn h1
      have hs2 := hdir_sites hmn h2
      have hne_site : e₁.1 ≠ e₂.1 := fun hs => hene (Prod.ext hs hd)
      refine ⟨fun hm => ?_, fun hn => ?_⟩
      · rcases hs1.1 hm with ha | ha <;> rcases hs2.1 (hd.symm.trans hm) with hb | hb
        · exact absurd (ha.trans hb.symm) hne_site
        · rw [ha, hb]
        · rw [ha, hb, Finset.pair_comm]
        · exact absurd (ha.trans hb.symm) hne_site
      · rcases hs1.2 hn with ha | ha <;> rcases hs2.2 (hd.symm.trans hn) with hb | hb
        · exact absurd (ha.trans hb.symm) hne_site
        · rw [ha, hb]
        · rw [ha, hb, Finset.pair_comm]
        · exact absurd (ha.trans hb.symm) hne_site
    have hp1' := h1_pair h1ne he₁.1 he₂.1
    have hp2' := h1_pair h2ne he₁.2 he₂.2
    rcases hmem_dir he₁.1 with hm1 | hn1 <;> rcases hmem_dir he₁.2 with hm2 | hn2
    · have ⟨hz, hν⟩ := site_of_same_dir_pair ((hp1'.1 hm1).symm.trans (hp2'.1 hm2))
      have hμ : μ₁ = μ₂ := hm1.symm.trans hm2
      rw [hz, hμ, hν]
    · have ⟨hz, hνμ⟩ := site_of_same_dir_pair ((hp1'.1 hm1).symm.trans (hp2'.2 hn2))
      have hμν : μ₁ = ν₂ := hm1.symm.trans hn2
      exfalso; dsimp only at hp₁ hp₂; rw [hμν, hνμ] at hp₁; exact lt_asymm hp₁ hp₂
    · have ⟨hz, hμν⟩ := site_of_same_dir_pair ((hp1'.2 hn1).symm.trans (hp2'.1 hm2))
      have hνμ : ν₁ = μ₂ := hn1.symm.trans hm2
      exfalso; dsimp only at hp₁ hp₂; rw [hμν, hνμ] at hp₁; exact lt_asymm hp₁ hp₂
    · have ⟨hz, hμ⟩ := site_of_same_dir_pair ((hp1'.2 hn1).symm.trans (hp2'.2 hn2))
      have hν : ν₁ = ν₂ := hn1.symm.trans hn2
      rw [hz, hμ, hν]
  · have hset1 : (e₁.2 = μ₁ ∧ e₂.2 = ν₁) ∨ (e₁.2 = ν₁ ∧ e₂.2 = μ₁) := by
      rcases hmem_dir he₁.1 with h1 | h1 <;> rcases hmem_dir he₂.1 with h2 | h2
      · exact absurd (h1.trans h2.symm) hd
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hd
    have hset2 : (e₁.2 = μ₂ ∧ e₂.2 = ν₂) ∨ (e₁.2 = ν₂ ∧ e₂.2 = μ₂) := by
      rcases hmem_dir he₁.2 with h1 | h1 <;> rcases hmem_dir he₂.2 with h2 | h2
      · exact absurd (h1.trans h2.symm) hd
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h1, h2⟩
      · exact absurd (h1.trans h2.symm) hd
    have hp_eq : μ₁ = μ₂ ∧ ν₁ = ν₂ := by
      dsimp only at hp₁ hp₂
      rcases hset1 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hset2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
      · exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩
      · exfalso; rw [a1.symm.trans b1, a2.symm.trans b2] at hp₁; exact lt_asymm hp₁ hp₂
      · exfalso; rw [a1.symm.trans b1, a2.symm.trans b2] at hp₁; exact lt_asymm hp₁ hp₂
      · exact ⟨a2.symm.trans b2, a1.symm.trans b1⟩
    rcases hp_eq with ⟨rfl, rfl⟩
    have hpair_rel : ∀ {e : LinkZ4} (h1 : e ∈ plaqLinksZ4 z₁ μ₁ ν₁) (h2 : e ∈ plaqLinksZ4 z₂ μ₁ ν₁),
        (e.2 = μ₁ → z₁ = z₂ ∨ z₁ = stepSiteZ4 z₂ ν₁ ∨ stepSiteZ4 z₁ ν₁ = z₂) ∧
        (e.2 = ν₁ → z₁ = z₂ ∨ z₁ = stepSiteZ4 z₂ μ₁ ∨ stepSiteZ4 z₁ μ₁ = z₂) := fun h1 h2 => by
      have s1 := hdir_sites h1ne h1
      have s2 := hdir_sites h1ne h2
      refine ⟨fun hm => ?_, fun hn => ?_⟩
      · rcases s1.1 hm with a | a <;> rcases s2.1 hm with b | b
        · exact Or.inl (a.symm.trans b)
        · exact Or.inr (Or.inl (a.symm.trans b))
        · exact Or.inr (Or.inr (a.symm.trans b))
        · exact Or.inl ((stepSiteZ4_eq_iff z₁ z₂ (a.symm.trans b)).1 rfl)
      · rcases s1.2 hn with a | a <;> rcases s2.2 hn with b | b
        · exact Or.inl (a.symm.trans b)
        · exact Or.inr (Or.inl (a.symm.trans b))
        · exact Or.inr (Or.inr (a.symm.trans b))
        · exact Or.inl ((stepSiteZ4_eq_iff z₁ z₂ (a.symm.trans b)).1 rfl)
    have hr1 := hpair_rel he₁.1 he₁.2
    have hr2 := hpair_rel he₂.1 he₂.2
    rcases hset1 with ⟨hm, hn⟩ | ⟨hn, hm⟩
    · have hz := stepSiteZ4_ne_step_other h1ne (hr1.1 hm) (hr2.2 hn)
      rw [hz]
    · have hz := stepSiteZ4_ne_step_other h1ne (hr2.1 hm) (hr1.2 hn)
      rw [hz]

lemma siteZ4Norm_le_of_mem_plaqLinksZ4 {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) {e : LinkZ4}
    (he : e ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2) :
    siteZ4Norm e.1 ≤ K := by
  have hcp : isCubePlaq K (cubeToZ4 K q.1) q.2 := (Finset.mem_filter.mp hq).2.2
  simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact hcp.1
  · exact hcp.2.1
  · exact hcp.2.2
  · exact hcp.1

lemma cubePlaqVal_update_negOne {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) (e : CubeLink K) (W : CubeLink K → SU2) :
    cubePlaqVal K q (Function.update W e (SU2.negOne * W e)) =
      if (cubeToZ4 K e.1, e.2) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 then
        -cubePlaqVal K q W
      else cubePlaqVal K q W := by
  have hp : q.2.1 < q.2.2 := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
  have hne_dir : q.2.1 ≠ q.2.2 := ne_of_lt hp
  let ez : LinkZ4 := (cubeToZ4 K e.1, e.2)
  have hupd_ext : ∀ l : LinkZ4,
      extendCubeConfig K (Function.update W e (SU2.negOne * W e)) l =
        if l = ez then SU2.negOne * extendCubeConfig K W l else extendCubeConfig K W l := fun l => by
    by_cases hl : l = ez
    · subst hl
      have hnorm := siteZ4Norm_cubeToZ4_le K e.1
      simp only [extendCubeConfig, ez, hnorm, ↓reduceDIte, z4ToCube_cubeToZ4, Function.update_self,
        ↓reduceIte]
    · simp only [hl, ↓reduceIte]
      by_cases hn : siteZ4Norm l.1 ≤ K
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
        have hne_c : (z4ToCube K l.1 hn, l.2) ≠ e := by
          intro heq
          apply hl
          have h1 : z4ToCube K l.1 hn = e.1 := congrArg Prod.fst heq
          have h2 : l.2 = e.2 := by simpa using congrArg Prod.snd heq
          exact Prod.ext (by rw [← cubeToZ4_z4ToCube K l.1 hn, h1]) h2
        simp [Function.update, hne_c]
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
  let z := cubeToZ4 K q.1
  let μ := q.2.1
  let ν := q.2.2
  let l1 : LinkZ4 := (z, μ)
  let l2 : LinkZ4 := (stepSiteZ4 z μ, ν)
  let l3 : LinkZ4 := (stepSiteZ4 z ν, μ)
  let l4 : LinkZ4 := (z, ν)
  have h12 : l1 ≠ l2 := fun h => hne_dir (by simpa [l1, l2] using congrArg Prod.snd h)
  have h13 : l1 ≠ l3 := fun h =>
    (stepSiteZ4_ne_self z ν).symm (by simpa [l1, l3] using congrArg Prod.fst h)
  have h14 : l1 ≠ l4 := fun h => hne_dir (by simpa [l1, l4] using congrArg Prod.snd h)
  have h23 : l2 ≠ l3 := fun h => hne_dir.symm (by simpa [l2, l3] using congrArg Prod.snd h)
  have h24 : l2 ≠ l4 := fun h =>
    stepSiteZ4_ne_self z μ (by simpa [l2, l4] using congrArg Prod.fst h)
  have h34 : l3 ≠ l4 := fun h => hne_dir (by simpa [l3, l4] using congrArg Prod.snd h)
  let hU := extendCubeConfig K W
  change SU2.normTrace
      (extendCubeConfig K (Function.update W e (SU2.negOne * W e)) l1 *
       extendCubeConfig K (Function.update W e (SU2.negOne * W e)) l2 *
       (extendCubeConfig K (Function.update W e (SU2.negOne * W e)) l3)⁻¹ *
       (extendCubeConfig K (Function.update W e (SU2.negOne * W e)) l4)⁻¹) =
    if ez ∈ ({l1, l2, l3, l4} : Finset LinkZ4) then
      -SU2.normTrace (hU l1 * hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹)
    else SU2.normTrace (hU l1 * hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹)
  rw [hupd_ext l1, hupd_ext l2, hupd_ext l3, hupd_ext l4]
  by_cases h1 : l1 = ez
  · have h2 : l2 ≠ ez := by rw [← h1]; exact h12.symm
    have h3 : l3 ≠ ez := by rw [← h1]; exact h13.symm
    have h4 : l4 ≠ ez := by rw [← h1]; exact h14.symm
    have hmem : ez ∈ ({l1, l2, l3, l4} : Finset LinkZ4) := by simp [h1]
    simp only [hmem, ↓reduceIte]; simp only [h1, h2, h3, h4, ↓reduceIte]
    have hassoc : SU2.negOne * hU ez * hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹ =
        SU2.negOne * (hU ez * hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹) := by group
    change SU2.normTrace (SU2.negOne * hU ez * hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹) = _
    rw [hassoc, SU2.normTrace_negOne_mul]
  · by_cases h2 : l2 = ez
    · have h3 : l3 ≠ ez := by rw [← h2]; exact h23.symm
      have h4 : l4 ≠ ez := by rw [← h2]; exact h24.symm
      have hmem : ez ∈ ({l1, l2, l3, l4} : Finset LinkZ4) := by simp [h2]
      simp only [hmem, ↓reduceIte]; simp only [h1, h2, h3, h4, ↓reduceIte]
      have hassoc : hU l1 * (SU2.negOne * hU ez) * (hU l3)⁻¹ * (hU l4)⁻¹ =
          SU2.negOne * (hU l1 * hU ez * (hU l3)⁻¹ * (hU l4)⁻¹) := by
        rw [← mul_assoc (hU l1), ← SU2.negOne_mul_comm (hU l1)]; group
      change SU2.normTrace (hU l1 * (SU2.negOne * hU ez) * (hU l3)⁻¹ * (hU l4)⁻¹) = _
      rw [hassoc, SU2.normTrace_negOne_mul]
    · by_cases h3 : l3 = ez
      · have h4 : l4 ≠ ez := by rw [← h3]; exact h34.symm
        have hmem : ez ∈ ({l1, l2, l3, l4} : Finset LinkZ4) := by simp [h3]
        simp only [hmem, ↓reduceIte]; simp only [h1, h2, h3, h4, ↓reduceIte]
        have hinv : (SU2.negOne * hU ez)⁻¹ = (hU ez)⁻¹ * SU2.negOne := by
          rw [mul_inv_rev, SU2.negOne_inv]
        change SU2.normTrace (hU l1 * hU l2 * (SU2.negOne * hU ez)⁻¹ * (hU l4)⁻¹) = _
        rw [hinv]
        have hassoc : hU l1 * hU l2 * ((hU ez)⁻¹ * SU2.negOne) * (hU l4)⁻¹ =
            SU2.negOne * (hU l1 * hU l2 * (hU ez)⁻¹ * (hU l4)⁻¹) := by
          rw [← mul_assoc (hU l1 * hU l2), ← SU2.negOne_mul_comm (hU l1 * hU l2 * (hU ez)⁻¹)]
          group
        rw [hassoc, SU2.normTrace_negOne_mul]
      · by_cases h4 : l4 = ez
        · have hmem : ez ∈ ({l1, l2, l3, l4} : Finset LinkZ4) := by simp [h4]
          simp only [hmem, ↓reduceIte]; simp only [h1, h2, h3, h4, ↓reduceIte]
          have hinv : (SU2.negOne * hU ez)⁻¹ = (hU ez)⁻¹ * SU2.negOne := by
            rw [mul_inv_rev, SU2.negOne_inv]
          change SU2.normTrace (hU l1 * hU l2 * (hU l3)⁻¹ * (SU2.negOne * hU ez)⁻¹) = _
          rw [hinv]
          have hassoc : hU l1 * hU l2 * (hU l3)⁻¹ * ((hU ez)⁻¹ * SU2.negOne) =
              SU2.negOne * (hU l1 * hU l2 * (hU l3)⁻¹ * (hU ez)⁻¹) := by
            rw [← mul_assoc (hU l1 * hU l2 * (hU l3)⁻¹),
              ← SU2.negOne_mul_comm (hU l1 * hU l2 * (hU l3)⁻¹ * (hU ez)⁻¹)]
          rw [hassoc, SU2.normTrace_negOne_mul]
        · have hmem : ez ∉ ({l1, l2, l3, l4} : Finset LinkZ4) := by
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4⟩
          simp only [hmem, ↓reduceIte]; simp only [h1, h2, h3, h4, ↓reduceIte]; rfl

lemma integral_su2Haar_cubePlaqVal_pow {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) {e : CubeLink K}
    (he : (cubeToZ4 K e.1, e.2) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2)
    (W : CubeLink K → SU2) (f : ℝ → ℝ) :
    ∫ u : SU2, f (cubePlaqVal K q (Function.update W e u)) ∂su2Haar =
      ∫ g : SU2, f (SU2.normTrace g) ∂su2Haar := by
  have hp : q.2.1 < q.2.2 := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
  have hne_dir : q.2.1 ≠ q.2.2 := ne_of_lt hp
  let ez : LinkZ4 := (cubeToZ4 K e.1, e.2)
  have hupd_ext : ∀ (u : SU2) (l : LinkZ4),
      extendCubeConfig K (Function.update W e u) l =
        if l = ez then u else extendCubeConfig K W l := fun u l => by
    by_cases hl : l = ez
    · subst hl
      have hnorm := siteZ4Norm_cubeToZ4_le K e.1
      simp only [extendCubeConfig, ez, hnorm, ↓reduceDIte, z4ToCube_cubeToZ4, Function.update_self,
        ↓reduceIte]
    · simp only [hl, ↓reduceIte]
      by_cases hn : siteZ4Norm l.1 ≤ K
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
        have hne_c : (z4ToCube K l.1 hn, l.2) ≠ e := by
          intro heq; apply hl
          have h1 : z4ToCube K l.1 hn = e.1 := congrArg Prod.fst heq
          have h2 : l.2 = e.2 := by simpa using congrArg Prod.snd heq
          exact Prod.ext (by rw [← cubeToZ4_z4ToCube K l.1 hn, h1]) h2
        simp [Function.update, hne_c]
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
  let z := cubeToZ4 K q.1
  let μ := q.2.1
  let ν := q.2.2
  let l1 : LinkZ4 := (z, μ)
  let l2 : LinkZ4 := (stepSiteZ4 z μ, ν)
  let l3 : LinkZ4 := (stepSiteZ4 z ν, μ)
  let l4 : LinkZ4 := (z, ν)
  have h12 : l1 ≠ l2 := fun h => hne_dir (by simpa [l1, l2] using congrArg Prod.snd h)
  have h13 : l1 ≠ l3 := fun h =>
    (stepSiteZ4_ne_self z ν).symm (by simpa [l1, l3] using congrArg Prod.fst h)
  have h14 : l1 ≠ l4 := fun h => hne_dir (by simpa [l1, l4] using congrArg Prod.snd h)
  have h23 : l2 ≠ l3 := fun h => hne_dir.symm (by simpa [l2, l3] using congrArg Prod.snd h)
  have h24 : l2 ≠ l4 := fun h =>
    stepSiteZ4_ne_self z μ (by simpa [l2, l4] using congrArg Prod.fst h)
  have h34 : l3 ≠ l4 := fun h => hne_dir (by simpa [l3, l4] using congrArg Prod.snd h)
  let ez : LinkZ4 := (cubeToZ4 K e.1, e.2)
  let hU := extendCubeConfig K W
  simp only [plaqLinksZ4, Finset.mem_insert, Finset.mem_singleton] at he
  change ∫ u : SU2, f (SU2.normTrace
      (extendCubeConfig K (Function.update W e u) l1 *
       extendCubeConfig K (Function.update W e u) l2 *
       (extendCubeConfig K (Function.update W e u) l3)⁻¹ *
       (extendCubeConfig K (Function.update W e u) l4)⁻¹)) ∂su2Haar = _
  simp_rw [hupd_ext]
  rcases he with h1 | h2 | h3 | h4
  · have h1' : l1 = ez := h1.symm
    have h2' : l2 ≠ ez := by rw [← h1']; exact h12.symm
    have h3' : l3 ≠ ez := by rw [← h1']; exact h13.symm
    have h4' : l4 ≠ ez := by rw [← h1']; exact h14.symm
    have hf : (fun u : SU2 => f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹))) =
        fun u => f (SU2.normTrace (u * (hU l2 * (hU l3)⁻¹ * (hU l4)⁻¹))) := by
      funext u; simp only [h1', h2', h3', h4', ↓reduceIte]; congr 2; group
    change ∫ u : SU2, f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹)) ∂su2Haar = _
    rw [hf]
    exact integral_su2Haar_mul_right _ (fun g => f (SU2.normTrace g))
  · have h2' : l2 = ez := h2.symm
    have h1' : l1 ≠ ez := by rw [← h2']; exact h12
    have h3' : l3 ≠ ez := by rw [← h2']; exact h23.symm
    have h4' : l4 ≠ ez := by rw [← h2']; exact h24.symm
    have hf : (fun u : SU2 => f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹))) =
        fun u => f (SU2.normTrace (hU l1 * (u * ((hU l3)⁻¹ * (hU l4)⁻¹)))) := by
      funext u; simp only [h1', h2', h3', h4', ↓reduceIte]; congr 2; group
    change ∫ u : SU2, f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹)) ∂su2Haar = _
    rw [hf, integral_su2Haar_mul_right ((hU l3)⁻¹ * (hU l4)⁻¹)
        (fun g => f (SU2.normTrace (hU l1 * g))),
      integral_su2Haar_mul_left (hU l1) (fun g => f (SU2.normTrace g))]
  · have h3' : l3 = ez := h3.symm
    have h1' : l1 ≠ ez := by rw [← h3']; exact h13
    have h2' : l2 ≠ ez := by rw [← h3']; exact h23
    have h4' : l4 ≠ ez := by rw [← h3']; exact h34.symm
    have hf : (fun u : SU2 => f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹))) =
        fun u => f (SU2.normTrace ((hU l1 * hU l2) * (u⁻¹ * (hU l4)⁻¹))) := by
      funext u; simp only [h1', h2', h3', h4', ↓reduceIte]; congr 2; group
    change ∫ u : SU2, f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹)) ∂su2Haar = _
    rw [hf,
      integral_su2Haar_inv (fun u => f (SU2.normTrace ((hU l1 * hU l2) * (u * (hU l4)⁻¹)))),
      integral_su2Haar_mul_right (hU l4)⁻¹ (fun g => f (SU2.normTrace ((hU l1 * hU l2) * g))),
      integral_su2Haar_mul_left (hU l1 * hU l2) (fun g => f (SU2.normTrace g))]
  · have h4' : l4 = ez := h4.symm
    have h1' : l1 ≠ ez := by rw [← h4']; exact h14
    have h2' : l2 ≠ ez := by rw [← h4']; exact h24
    have h3' : l3 ≠ ez := by rw [← h4']; exact h34
    have hf : (fun u : SU2 => f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹))) =
        fun u => f (SU2.normTrace ((hU l1 * hU l2 * (hU l3)⁻¹) * u⁻¹)) := by
      funext u; simp only [h1', h2', h3', h4', ↓reduceIte]
    change ∫ u : SU2, f (SU2.normTrace
        ((if l1 = ez then u else hU l1) * (if l2 = ez then u else hU l2) *
         (if l3 = ez then u else hU l3)⁻¹ * (if l4 = ez then u else hU l4)⁻¹)) ∂su2Haar = _
    rw [hf,
      integral_su2Haar_inv (fun u => f (SU2.normTrace ((hU l1 * hU l2 * (hU l3)⁻¹) * u))),
      integral_su2Haar_mul_left _ (fun g => f (SU2.normTrace g))]

lemma cubePlaqVal_update_indep {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    {e : CubeLink K}
    (he : (cubeToZ4 K e.1, e.2) ∉ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2)
    (W : CubeLink K → SU2) (u : SU2) :
    cubePlaqVal K q (Function.update W e u) = cubePlaqVal K q W := by
  have hupd_ext : ∀ l ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2,
      extendCubeConfig K (Function.update W e u) l = extendCubeConfig K W l := fun l hl => by
    have hne : l ≠ (cubeToZ4 K e.1, e.2) := fun h => he (h ▸ hl)
    by_cases hn : siteZ4Norm l.1 ≤ K
    · simp only [extendCubeConfig, hn, ↓reduceDIte]
      have hne_c : (z4ToCube K l.1 hn, l.2) ≠ e := by
        intro heq; apply hne
        have h1 : z4ToCube K l.1 hn = e.1 := congrArg Prod.fst heq
        have h2 : l.2 = e.2 := by simpa using congrArg Prod.snd heq
        exact Prod.ext (by rw [← cubeToZ4_z4ToCube K l.1 hn, h1]) h2
      simp [Function.update, hne_c]
    · simp only [extendCubeConfig, hn, ↓reduceDIte]
  unfold cubePlaqVal plaquetteHolZ4
  rw [hupd_ext _ (by simp [plaqLinksZ4]), hupd_ext _ (by simp [plaqLinksZ4]),
    hupd_ext _ (by simp [plaqLinksZ4]), hupd_ext _ (by simp [plaqLinksZ4])]

lemma integral_cubePlaqVal_sq {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2, (cubePlaqVal K q W) ^ 2 ∂piHaar (CubeLink K) = 1 / 4 := by
  have he_mem : (cubeToZ4 K q.1, q.2.1) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 := by
    simp [plaqLinksZ4]
  let e : CubeLink K := (q.1, q.2.1)
  rw [integral_piHaar_single_link e (fun W => (cubePlaqVal K q W) ^ 2)
    ((measurable_cubePlaqVal K q).pow_const 2) (M := 1)
    fun W => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q W)]
  have hinner : ∀ W : CubeLink K → SU2,
      ∫ u : SU2, (cubePlaqVal K q (Function.update W e u)) ^ 2 ∂su2Haar = 1 / 4 := fun W => by
    rw [integral_su2Haar_cubePlaqVal_pow hq he_mem W (fun x => x ^ 2),
      integral_su2Haar_normTrace_sq]
  simp_rw [hinner]
  simp [integral_const]

lemma integral_cubePlaqVal_pow_four {K : ℕ} {q : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) :
    ∫ W : CubeLink K → SU2, (cubePlaqVal K q W) ^ 4 ∂piHaar (CubeLink K) = 1 / 8 := by
  have he_mem : (cubeToZ4 K q.1, q.2.1) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 := by
    simp [plaqLinksZ4]
  let e : CubeLink K := (q.1, q.2.1)
  rw [integral_piHaar_single_link e (fun W => (cubePlaqVal K q W) ^ 4)
    ((measurable_cubePlaqVal K q).pow_const 4) (M := 1)
    fun W => by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q W)]
  have hinner : ∀ W : CubeLink K → SU2,
      ∫ u : SU2, (cubePlaqVal K q (Function.update W e u)) ^ 4 ∂su2Haar = 1 / 8 := fun W => by
    rw [integral_su2Haar_cubePlaqVal_pow hq he_mem W (fun x => x ^ 4),
      integral_su2Haar_normTrace_pow_four]
  simp_rw [hinner]
  simp [integral_const]

lemma exists_free_link_of_ne_two {K : ℕ} {q q₁ q₂ : CubeSite K × (Fin 4 × Fin 4)}
    (hq : q ∈ cubePlaqSet K) (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K)
    (hne₁ : q ≠ q₁) (hne₂ : q ≠ q₂) :
    ∃ e : CubeLink K,
      (cubeToZ4 K e.1, e.2) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 ∧
      (cubeToZ4 K e.1, e.2) ∉ plaqLinksZ4 (cubeToZ4 K q₁.1) q₁.2.1 q₁.2.2 ∧
      (cubeToZ4 K e.1, e.2) ∉ plaqLinksZ4 (cubeToZ4 K q₂.1) q₂.2.1 q₂.2.2 := by
  have hp : q.2 ∈ plaqPairs4 := (Finset.mem_filter.mp hq).2.1
  have hp₁ : q₁.2 ∈ plaqPairs4 := (Finset.mem_filter.mp hq₁).2.1
  have hp₂ : q₂.2 ∈ plaqPairs4 := (Finset.mem_filter.mp hq₂).2.1
  have hne₁' : (cubeToZ4 K q.1, q.2) ≠ (cubeToZ4 K q₁.1, q₁.2) := fun h =>
    hne₁ (Prod.ext (cubeToZ4_injective K (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h))
  have hne₂' : (cubeToZ4 K q.1, q.2) ≠ (cubeToZ4 K q₂.1, q₂.2) := fun h =>
    hne₂ (Prod.ext (cubeToZ4_injective K (congrArg Prod.fst h)) (by simpa using congrArg Prod.snd h))
  let S := plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2
  let S₁ := plaqLinksZ4 (cubeToZ4 K q₁.1) q₁.2.1 q₁.2.2
  let S₂ := plaqLinksZ4 (cubeToZ4 K q₂.1) q₂.2.1 q₂.2.2
  have hcardS : S.card = 4 := plaqLinksZ4_card _ ((mem_plaqPairs4_iff _).mp hp)
  have hcard1 : (S ∩ S₁).card ≤ 1 := plaqLinksZ4_inter_card_le_one hp hp₁ hne₁'
  have hcard2 : (S ∩ S₂).card ≤ 1 := plaqLinksZ4_inter_card_le_one hp hp₂ hne₂'
  have hne_diff : (S \ (S₁ ∪ S₂)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    have hsub : S ⊆ (S ∩ S₁) ∪ (S ∩ S₂) := fun x hx => by
      have hnot : x ∉ S \ (S₁ ∪ S₂) := by simp [hemp]
      rw [Finset.mem_sdiff, not_and_or, not_not] at hnot
      rcases hnot with h | h
      · exact absurd hx h
      · rw [Finset.mem_union] at h
        rcases h with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, h⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, h⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  obtain ⟨l, hl⟩ := hne_diff
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hl
  have hnorm : siteZ4Norm l.1 ≤ K := siteZ4Norm_le_of_mem_plaqLinksZ4 hq hl.1
  refine ⟨(z4ToCube K l.1 hnorm, l.2), ?_, ?_, ?_⟩ <;>
    simpa [cubeToZ4_z4ToCube K l.1 hnorm] using
      (by first | exact hl.1 | exact hl.2.1 | exact hl.2.2)

lemma integral_cubePlaqVal_sq_mul_sq {K : ℕ} {q₁ q₂ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K) (hne : q₁ ≠ q₂) :
    ∫ W : CubeLink K → SU2, (cubePlaqVal K q₁ W) ^ 2 * (cubePlaqVal K q₂ W) ^ 2
      ∂piHaar (CubeLink K) = 1 / 16 := by
  obtain ⟨e, he₂, he₁, _⟩ := exists_free_link_of_ne_two hq₂ hq₁ hq₁ hne.symm hne.symm
  rw [integral_piHaar_single_link e
    (fun W => (cubePlaqVal K q₁ W) ^ 2 * (cubePlaqVal K q₂ W) ^ 2)
    (((measurable_cubePlaqVal K q₁).pow_const 2).mul ((measurable_cubePlaqVal K q₂).pow_const 2))
    (M := 1) fun W => by
      rw [abs_mul, abs_pow, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W) (n := 2)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W) (n := 2)
      nlinarith [sq_nonneg |cubePlaqVal K q₁ W|, sq_nonneg |cubePlaqVal K q₂ W|]]
  have hinner : ∀ W : CubeLink K → SU2,
      ∫ u : SU2, (cubePlaqVal K q₁ (Function.update W e u)) ^ 2 *
          (cubePlaqVal K q₂ (Function.update W e u)) ^ 2 ∂su2Haar =
        (1 / 4 : ℝ) * (cubePlaqVal K q₁ W) ^ 2 := fun W => by
    simp_rw [cubePlaqVal_update_indep he₁ W]
    rw [integral_const_mul, integral_su2Haar_cubePlaqVal_pow hq₂ he₂ W (fun x => x ^ 2),
      integral_su2Haar_normTrace_sq]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_cubePlaqVal_sq hq₁]
  norm_num

lemma integral_cubePlaqVal_pow_four_mul_sq {K : ℕ} {q₁ q₂ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K) (hne : q₁ ≠ q₂) :
    ∫ W : CubeLink K → SU2, (cubePlaqVal K q₁ W) ^ 4 * (cubePlaqVal K q₂ W) ^ 2
      ∂piHaar (CubeLink K) = 1 / 32 := by
  obtain ⟨e, he₂, he₁, _⟩ := exists_free_link_of_ne_two hq₂ hq₁ hq₁ hne.symm hne.symm
  rw [integral_piHaar_single_link e
    (fun W => (cubePlaqVal K q₁ W) ^ 4 * (cubePlaqVal K q₂ W) ^ 2)
    (((measurable_cubePlaqVal K q₁).pow_const 4).mul ((measurable_cubePlaqVal K q₂).pow_const 2))
    (M := 1) fun W => by
      rw [abs_mul, abs_pow, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W) (n := 4)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W) (n := 2)
      nlinarith [pow_nonneg (abs_nonneg (cubePlaqVal K q₁ W)) 4, sq_nonneg |cubePlaqVal K q₂ W|]]
  have hinner : ∀ W : CubeLink K → SU2,
      ∫ u : SU2, (cubePlaqVal K q₁ (Function.update W e u)) ^ 4 *
          (cubePlaqVal K q₂ (Function.update W e u)) ^ 2 ∂su2Haar =
        (1 / 4 : ℝ) * (cubePlaqVal K q₁ W) ^ 4 := fun W => by
    simp_rw [cubePlaqVal_update_indep he₁ W]
    rw [integral_const_mul, integral_su2Haar_cubePlaqVal_pow hq₂ he₂ W (fun x => x ^ 2),
      integral_su2Haar_normTrace_sq]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_cubePlaqVal_pow_four hq₁]
  norm_num

lemma integral_cubePlaqVal_sq_sq_sq {K : ℕ} {q₁ q₂ q₃ : CubeSite K × (Fin 4 × Fin 4)}
    (hq₁ : q₁ ∈ cubePlaqSet K) (hq₂ : q₂ ∈ cubePlaqSet K) (hq₃ : q₃ ∈ cubePlaqSet K)
    (h12 : q₁ ≠ q₂) (h13 : q₁ ≠ q₃) (h23 : q₂ ≠ q₃) :
    ∫ W : CubeLink K → SU2, (cubePlaqVal K q₁ W) ^ 2 * (cubePlaqVal K q₂ W) ^ 2 *
        (cubePlaqVal K q₃ W) ^ 2 ∂piHaar (CubeLink K) = 1 / 64 := by
  obtain ⟨e, he₃, he₁, he₂⟩ := exists_free_link_of_ne_two hq₃ hq₁ hq₂ h13.symm h23.symm
  rw [integral_piHaar_single_link e
    (fun W => (cubePlaqVal K q₁ W) ^ 2 * (cubePlaqVal K q₂ W) ^ 2 * (cubePlaqVal K q₃ W) ^ 2)
    ((((measurable_cubePlaqVal K q₁).pow_const 2).mul ((measurable_cubePlaqVal K q₂).pow_const 2)).mul
      ((measurable_cubePlaqVal K q₃).pow_const 2))
    (M := 1) fun W => by
      rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_pow]
      have h1 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₁ W) (n := 2)
      have h2 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₂ W) (n := 2)
      have h3 := pow_le_one₀ (abs_nonneg _) (abs_cubePlaqVal_le_one K q₃ W) (n := 2)
      have h12' : |cubePlaqVal K q₁ W| ^ 2 * |cubePlaqVal K q₂ W| ^ 2 ≤ 1 := by
        nlinarith [sq_nonneg |cubePlaqVal K q₁ W|, sq_nonneg |cubePlaqVal K q₂ W|]
      nlinarith [mul_nonneg (sq_nonneg |cubePlaqVal K q₁ W|) (sq_nonneg |cubePlaqVal K q₂ W|),
        sq_nonneg |cubePlaqVal K q₃ W|]]
  have hinner : ∀ W : CubeLink K → SU2,
      ∫ u : SU2, (cubePlaqVal K q₁ (Function.update W e u)) ^ 2 *
          (cubePlaqVal K q₂ (Function.update W e u)) ^ 2 *
          (cubePlaqVal K q₃ (Function.update W e u)) ^ 2 ∂su2Haar =
        (1 / 4 : ℝ) * ((cubePlaqVal K q₁ W) ^ 2 * (cubePlaqVal K q₂ W) ^ 2) := fun W => by
    simp_rw [cubePlaqVal_update_indep he₁ W, cubePlaqVal_update_indep he₂ W]
    rw [integral_const_mul, integral_su2Haar_cubePlaqVal_pow hq₃ he₃ W (fun x => x ^ 2),
      integral_su2Haar_normTrace_sq]
    ring
  simp_rw [hinner]
  rw [integral_const_mul, integral_cubePlaqVal_sq_mul_sq hq₁ hq₂ h12]
  norm_num

def mkCubePlaq (K : ℕ) (z : SiteZ4) (hz : siteZ4Norm z ≤ K) (p : Fin 4 × Fin 4) :
    CubeSite K × (Fin 4 × Fin 4) :=
  (z4ToCube K z hz, p)

def unitPlaq0 (K : ℕ) (_hK : 1 ≤ K) : CubeSite K × (Fin 4 × Fin 4) :=
  mkCubePlaq K (0, 0, 0, 0) (by simp [siteZ4Norm]) (0, 1)

def unitPlaq1 (K : ℕ) (hK : 1 ≤ K) : CubeSite K × (Fin 4 × Fin 4) :=
  mkCubePlaq K (0, 0, 0, 1) (by simp [siteZ4Norm]; omega) (0, 1)

def unitSide1 (K : ℕ) (_hK : 1 ≤ K) : CubeSite K × (Fin 4 × Fin 4) :=
  mkCubePlaq K (0, 0, 0, 0) (by simp [siteZ4Norm]) (0, 3)

def unitSide2 (K : ℕ) (hK : 1 ≤ K) : CubeSite K × (Fin 4 × Fin 4) :=
  mkCubePlaq K (1, 0, 0, 0) (by simp [siteZ4Norm]; omega) (1, 3)

def unitSide3 (K : ℕ) (hK : 1 ≤ K) : CubeSite K × (Fin 4 × Fin 4) :=
  mkCubePlaq K (0, 1, 0, 0) (by simp [siteZ4Norm]; omega) (0, 3)

def unitSide4 (K : ℕ) (_hK : 1 ≤ K) : CubeSite K × (Fin 4 × Fin 4) :=
  mkCubePlaq K (0, 0, 0, 0) (by simp [siteZ4Norm]) (1, 3)

lemma unitPlaq0_mem {K : ℕ} (hK : 1 ≤ K) : unitPlaq0 K hK ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by simp [siteZ4Norm], by simp [stepSiteZ4, siteZ4Norm]; omega,
    by simp [stepSiteZ4, siteZ4Norm]; omega⟩

lemma unitPlaq1_mem {K : ℕ} (hK : 1 ≤ K) : unitPlaq1 K hK ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by simp [siteZ4Norm]; omega, by simp [stepSiteZ4, siteZ4Norm]; omega,
    by simp [stepSiteZ4, siteZ4Norm]; omega⟩

lemma unitSide1_mem {K : ℕ} (hK : 1 ≤ K) : unitSide1 K hK ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, unitSide1, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by simp [siteZ4Norm], by simp [stepSiteZ4, siteZ4Norm]; omega,
    by simp [stepSiteZ4, siteZ4Norm]; omega⟩

lemma unitSide2_mem {K : ℕ} (hK : 1 ≤ K) : unitSide2 K hK ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, unitSide2, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by simp [siteZ4Norm]; omega, by simp [stepSiteZ4, siteZ4Norm]; omega,
    by simp [stepSiteZ4, siteZ4Norm]; omega⟩

lemma unitSide3_mem {K : ℕ} (hK : 1 ≤ K) : unitSide3 K hK ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, unitSide3, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by simp [siteZ4Norm]; omega, by simp [stepSiteZ4, siteZ4Norm]; omega,
    by simp [stepSiteZ4, siteZ4Norm]; omega⟩

lemma unitSide4_mem {K : ℕ} (hK : 1 ≤ K) : unitSide4 K hK ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by simp [siteZ4Norm], by simp [stepSiteZ4, siteZ4Norm]; omega,
    by simp [stepSiteZ4, siteZ4Norm]; omega⟩

lemma cubePlaqVal_unitPlaq0 {K : ℕ} (hK : 1 ≤ K) (W : CubeLink K → SU2) :
    cubePlaqVal K (unitPlaq0 K hK) W = spatialPlaqObs (extendCubeConfig K W) := by
  unfold cubePlaqVal unitPlaq0 mkCubePlaq spatialPlaqObs originZ4
  simp only [cubeToZ4_z4ToCube]

lemma cubePlaqVal_unitPlaq1 {K : ℕ} (hK : 1 ≤ K) (W : CubeLink K → SU2) :
    cubePlaqVal K (unitPlaq1 K hK) W = spatialPlaqObsShift1 (extendCubeConfig K W) := by
  rw [spatialPlaqObsShift1_eq]
  unfold cubePlaqVal unitPlaq1 mkCubePlaq timeOneOriginZ4
  simp only [cubeToZ4_z4ToCube]

lemma unitPlaq0_ne_unitPlaq1 {K : ℕ} (hK : 1 ≤ K) : unitPlaq0 K hK ≠ unitPlaq1 K hK := by
  intro h
  have h1 := congrArg (fun q => cubeToZ4 K q.1) h
  simp only [unitPlaq0, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube] at h1
  simp at h1

theorem eq_unitSide_of_inter_plaq0_plaq1 {K : ℕ} (hK : 1 ≤ K)
    {q : CubeSite K × (Fin 4 × Fin 4)} (hq : q ∈ cubePlaqSet K)
    {e₀ e₁ : LinkZ4}
    (he₀ : e₀ ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2)
    (he₀P : e₀ ∈ plaqLinksZ4 (0, 0, 0, 0) 0 1)
    (he₁ : e₁ ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2)
    (he₁P : e₁ ∈ plaqLinksZ4 (0, 0, 0, 1) 0 1) :
    q = unitSide1 K hK ∨ q = unitSide2 K hK ∨ q = unitSide3 K hK ∨ q = unitSide4 K hK := by
  have hp : q.2.1 < q.2.2 := by
    simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff] at hq
    exact hq.1
  have hz_eq : ∀ (z : SiteZ4) (hz : siteZ4Norm z ≤ K) (p : Fin 4 × Fin 4),
      cubeToZ4 K q.1 = z → q.2 = p → q = mkCubePlaq K z hz p := fun z hz p h1 h2 => by
    rcases q with ⟨c, pq⟩
    dsimp only at h1 h2
    subst h2
    apply Prod.ext
    · exact cubeToZ4_injective K (h1.trans (cubeToZ4_z4ToCube K z hz).symm)
    · rfl
  rcases hq_c : cubeToZ4 K q.1 with ⟨a0, a1, a2, a3⟩
  rcases hq_p : q.2 with ⟨μ, ν⟩
  rw [hq_c, hq_p] at he₀ he₁
  rw [hq_p] at hp
  simp only [plaqLinksZ4, stepSiteZ4, Finset.mem_insert, Finset.mem_singleton] at he₀ he₀P he₁ he₁P
  have hmk : ∀ (x0 x1 x2 x3 : ℤ) (h0 : a0 = x0) (h1 : a1 = x1) (h2 : a2 = x2) (h3 : a3 = x3),
      cubeToZ4 K q.1 = (x0, x1, x2, x3) := fun x0 x1 x2 x3 h0 h1 h2 h3 => by
    rw [hq_c, h0, h1, h2, h3]
  fin_cases μ <;> fin_cases ν <;> simp at hp <;>
    rcases he₀ with h0L | h0L | h0L | h0L <;>
    rcases he₀P with h0R | h0R | h0R | h0R <;>
    rcases he₁ with h1L | h1L | h1L | h1L <;>
    rcases he₁P with h1R | h1R | h1R | h1R <;>
    (have hA := h0L.symm.trans h0R; have hB := h1L.symm.trans h1R;
     simp only [Prod.mk.injEq] at hA hB;
     first
       | (rcases hA with ⟨_, hd⟩; exact absurd hd (by decide))
       | (rcases hB with ⟨_, hd⟩; exact absurd hd (by decide))
       | (rcases hA with ⟨⟨_, _, _, _⟩, _⟩; rcases hB with ⟨⟨_, _, _, _⟩, _⟩; omega)
       | (rcases hA with ⟨⟨ha0, ha1, ha2, ha3⟩, _⟩; rcases hB with ⟨⟨hb0, hb1, hb2, hb3⟩, _⟩;
          first
            | (left; exact hz_eq (0, 0, 0, 0) _ (0, 3) (hmk 0 0 0 0 (by omega) (by omega) (by omega) (by omega)) hq_p)
            | (right; left; exact hz_eq (1, 0, 0, 0) _ (1, 3) (hmk 1 0 0 0 (by omega) (by omega) (by omega) (by omega)) hq_p)
            | (right; right; left; exact hz_eq (0, 1, 0, 0) _ (0, 3) (hmk 0 1 0 0 (by omega) (by omega) (by omega) (by omega)) hq_p)
            | (right; right; right; exact hz_eq (0, 0, 0, 0) _ (1, 3) (hmk 0 0 0 0 (by omega) (by omega) (by omega) (by omega)) hq_p)))

theorem integral_unitCube_six_plaqs {K : ℕ} (hK : 1 ≤ K) :
    ∫ W : CubeLink K → SU2,
      cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
      cubePlaqVal K (unitSide1 K hK) W * cubePlaqVal K (unitSide2 K hK) W *
      cubePlaqVal K (unitSide3 K hK) W * cubePlaqVal K (unitSide4 K hK) W
      ∂piHaar (CubeLink K) = 1 / 1024 := by
  let z00 : SiteZ4 := (0, 0, 0, 0)
  let z10 : SiteZ4 := (1, 0, 0, 0)
  let z11 : SiteZ4 := (1, 1, 0, 0)
  let z01 : SiteZ4 := (0, 1, 0, 0)
  have hz00 : siteZ4Norm z00 ≤ K := by simp [z00, siteZ4Norm]
  have hz10 : siteZ4Norm z10 ≤ K := by simp [z10, siteZ4Norm]; omega
  have hz11 : siteZ4Norm z11 ≤ K := by simp [z11, siteZ4Norm]; omega
  have hz01 : siteZ4Norm z01 ≤ K := by simp [z01, siteZ4Norm]; omega
  let v1 : CubeLink K := (z4ToCube K z00 hz00, 3)
  let v2 : CubeLink K := (z4ToCube K z10 hz10, 3)
  let v3 : CubeLink K := (z4ToCube K z11 hz11, 3)
  let v4 : CubeLink K := (z4ToCube K z01 hz01, 3)
  let a1 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W ((0, 0, 0, 0), 0)
  let a2 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W ((1, 0, 0, 0), 1)
  let a3 (W : CubeLink K → SU2) : SU2 := (extendCubeConfig K W ((0, 1, 0, 0), 0))⁻¹
  let a4 (W : CubeLink K → SU2) : SU2 := (extendCubeConfig K W ((0, 0, 0, 0), 1))⁻¹
  let b1 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W ((0, 0, 0, 1), 0)
  let b2 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W ((1, 0, 0, 1), 1)
  let b3 (W : CubeLink K → SU2) : SU2 := (extendCubeConfig K W ((0, 1, 0, 1), 0))⁻¹
  let b4 (W : CubeLink K → SU2) : SU2 := (extendCubeConfig K W ((0, 0, 0, 1), 1))⁻¹
  let Uv1 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W (z00, 3)
  let Uv2 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W (z10, 3)
  let Uv3 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W (z11, 3)
  let Uv4 (W : CubeLink K → SU2) : SU2 := extendCubeConfig K W (z01, 3)
  have hS1 : ∀ W, cubePlaqVal K (unitSide1 K hK) W =
      SU2.normTrace (a1 W * Uv2 W * (b1 W)⁻¹ * (Uv1 W)⁻¹) := fun W => by
    unfold cubePlaqVal unitSide1 mkCubePlaq plaquetteHolZ4 a1 b1 Uv1 Uv2 z00 z10
    simp [cubeToZ4_z4ToCube, stepSiteZ4]
  have hS2 : ∀ W, cubePlaqVal K (unitSide2 K hK) W =
      SU2.normTrace (a2 W * Uv3 W * (b2 W)⁻¹ * (Uv2 W)⁻¹) := fun W => by
    unfold cubePlaqVal unitSide2 mkCubePlaq plaquetteHolZ4 a2 b2 Uv2 Uv3 z10 z11
    simp [cubeToZ4_z4ToCube, stepSiteZ4]
  have hS3 : ∀ W, cubePlaqVal K (unitSide3 K hK) W =
      SU2.normTrace (a3 W * Uv4 W * (b3 W)⁻¹ * (Uv3 W)⁻¹) := fun W => by
    unfold cubePlaqVal unitSide3 mkCubePlaq plaquetteHolZ4 a3 b3 Uv3 Uv4 z11 z01
    simp only [cubeToZ4_z4ToCube, stepSiteZ4, zero_add]
    rw [← SU2.normTrace_inv]
    have hinv : (extendCubeConfig K W ((0, 1, 0, 0), 0) * extendCubeConfig K W ((1, 1, 0, 0), 3) *
        (extendCubeConfig K W ((0, 1, 0, 1), 0))⁻¹ * (extendCubeConfig K W ((0, 1, 0, 0), 3))⁻¹)⁻¹ =
        (extendCubeConfig K W ((0, 1, 0, 0), 3) * extendCubeConfig K W ((0, 1, 0, 1), 0) *
          (extendCubeConfig K W ((1, 1, 0, 0), 3))⁻¹) *
          (extendCubeConfig K W ((0, 1, 0, 0), 0))⁻¹ := by group
    rw [hinv, SU2.normTrace_mul_comm]
    congr 1; group
  have hS4 : ∀ W, cubePlaqVal K (unitSide4 K hK) W =
      SU2.normTrace (a4 W * Uv1 W * (b4 W)⁻¹ * (Uv4 W)⁻¹) := fun W => by
    unfold cubePlaqVal unitSide4 mkCubePlaq plaquetteHolZ4 a4 b4 Uv4 Uv1 z01 z00
    simp only [cubeToZ4_z4ToCube, stepSiteZ4, zero_add]
    rw [← SU2.normTrace_inv]
    have hinv : (extendCubeConfig K W ((0, 0, 0, 0), 1) * extendCubeConfig K W ((0, 1, 0, 0), 3) *
        (extendCubeConfig K W ((0, 0, 0, 1), 1))⁻¹ * (extendCubeConfig K W ((0, 0, 0, 0), 3))⁻¹)⁻¹ =
        (extendCubeConfig K W ((0, 0, 0, 0), 3) * extendCubeConfig K W ((0, 0, 0, 1), 1) *
          (extendCubeConfig K W ((0, 1, 0, 0), 3))⁻¹) *
          (extendCubeConfig K W ((0, 0, 0, 0), 1))⁻¹ := by group
    rw [hinv, SU2.normTrace_mul_comm]
    congr 1; group
  have hP0_eq : ∀ W, cubePlaqVal K (unitPlaq0 K hK) W =
      SU2.normTrace (a1 W * a2 W * a3 W * a4 W) := fun W => by
    unfold cubePlaqVal unitPlaq0 mkCubePlaq plaquetteHolZ4 a1 a2 a3 a4
    simp [cubeToZ4_z4ToCube, stepSiteZ4]
  have hP1_eq : ∀ W, cubePlaqVal K (unitPlaq1 K hK) W =
      SU2.normTrace (b1 W * b2 W * b3 W * b4 W) := fun W => by
    unfold cubePlaqVal unitPlaq1 mkCubePlaq plaquetteHolZ4 b1 b2 b3 b4
    simp [cubeToZ4_z4ToCube, stepSiteZ4]
  have hmul1 : ∀ {x y : ℝ}, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → x * y ≤ 1 := fun hx hx1 hy hy1 => by
    nlinarith
  have hupd_eq : ∀ (z : SiteZ4) (hz : siteZ4Norm z ≤ K) (W : CubeLink K → SU2) (u : SU2) (l : LinkZ4),
      extendCubeConfig K (Function.update W (z4ToCube K z hz, (3 : Fin 4)) u) l =
        if l = (z, 3) then u else extendCubeConfig K W l := fun z hz W u l => by
    by_cases hl : l = (z, 3)
    · subst hl; simp [extendCubeConfig, hz]
    · simp only [hl, ↓reduceIte]
      by_cases hn : siteZ4Norm l.1 ≤ K
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
        have hne : (z4ToCube K l.1 hn, l.2) ≠ (z4ToCube K z hz, 3) := fun heq => by
          apply hl
          have h1 : z4ToCube K l.1 hn = z4ToCube K z hz := congrArg Prod.fst heq
          have h2 : l.2 = 3 := by simpa using congrArg Prod.snd heq
          exact Prod.ext (by rw [← cubeToZ4_z4ToCube K l.1 hn, h1, cubeToZ4_z4ToCube K z hz]) h2
        simp [Function.update, hne]
      · simp only [extendCubeConfig, hn, ↓reduceDIte]
  have hm_link : ∀ l : LinkZ4, Measurable (fun W : CubeLink K → SU2 => extendCubeConfig K W l) :=
    fun l => (measurable_pi_apply l).comp (measurable_extendCubeConfig K)
  have hm_inv : Measurable (fun g : SU2 => g⁻¹) := (continuous_inv (G := SU2)).measurable
  have hm_a1 : Measurable a1 := hm_link _
  have hm_a2 : Measurable a2 := hm_link _
  have hm_a3 : Measurable a3 := hm_inv.comp (hm_link _)
  have hm_a4 : Measurable a4 := hm_inv.comp (hm_link _)
  have hm_b1 : Measurable b1 := hm_link _
  have hm_b2 : Measurable b2 := hm_link _
  have hm_b3 : Measurable b3 := hm_inv.comp (hm_link _)
  have hm_b4 : Measurable b4 := hm_inv.comp (hm_link _)
  have hm_v1 : Measurable Uv1 := hm_link _
  have hm_v3 : Measurable Uv3 := hm_link _
  have hm_v4 : Measurable Uv4 := hm_link _
  have hm_P0 : Measurable (cubePlaqVal K (unitPlaq0 K hK)) := measurable_cubePlaqVal K _
  have hm_P1 : Measurable (cubePlaqVal K (unitPlaq1 K hK)) := measurable_cubePlaqVal K _

  let F1 : (CubeLink K → SU2) → ℝ := fun W =>
    cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
    SU2.normTrace ((a1 W * a2 W) * Uv3 W * (b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹) *
    cubePlaqVal K (unitSide3 K hK) W * cubePlaqVal K (unitSide4 K hK) W
  have hstep1 : (∫ W : CubeLink K → SU2,
        cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubePlaqVal K (unitSide1 K hK) W * cubePlaqVal K (unitSide2 K hK) W *
        cubePlaqVal K (unitSide3 K hK) W * cubePlaqVal K (unitSide4 K hK) W ∂piHaar (CubeLink K)) =
      (1 / 4 : ℝ) * ∫ W : CubeLink K → SU2, F1 W ∂piHaar (CubeLink K) := by
    rw [integral_piHaar_single_link v2
      (fun W => cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
        cubePlaqVal K (unitSide1 K hK) W * cubePlaqVal K (unitSide2 K hK) W *
        cubePlaqVal K (unitSide3 K hK) W * cubePlaqVal K (unitSide4 K hK) W)
      (((((hm_P0.mul hm_P1).mul (measurable_cubePlaqVal K _)).mul
        (measurable_cubePlaqVal K _)).mul (measurable_cubePlaqVal K _)).mul
        (measurable_cubePlaqVal K _))
      (M := 1) fun W => by
        have hle := fun q => abs_cubePlaqVal_le_one K q W
        simp only [abs_mul]
        have h12 := hmul1 (abs_nonneg _) (hle (unitPlaq0 K hK)) (abs_nonneg _) (hle (unitPlaq1 K hK))
        have h123 := hmul1 (by positivity) h12 (abs_nonneg _) (hle (unitSide1 K hK))
        have h1234 := hmul1 (by positivity) h123 (abs_nonneg _) (hle (unitSide2 K hK))
        have h12345 := hmul1 (by positivity) h1234 (abs_nonneg _) (hle (unitSide3 K hK))
        exact hmul1 (by positivity) h12345 (abs_nonneg _) (hle (unitSide4 K hK))]
    have hinner : ∀ W : CubeLink K → SU2,
        ∫ u : SU2,
          cubePlaqVal K (unitPlaq0 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitPlaq1 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide1 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide2 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide3 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide4 K hK) (Function.update W v2 u) ∂su2Haar =
        (1 / 4 : ℝ) * F1 W := fun W => by
      have hv2_not0 : (cubeToZ4 K v2.1, v2.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) 0 1 := by
        simp [v2, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z10]
      have hv2_not1 : (cubeToZ4 K v2.1, v2.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq1 K hK).1) 0 1 := by
        simp [v2, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z10]
      have hv2_notS3 : (cubeToZ4 K v2.1, v2.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitSide3 K hK).1) 0 3 := by
        simp [v2, unitSide3, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z10]
      have hv2_notS4 : (cubeToZ4 K v2.1, v2.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitSide4 K hK).1) 1 3 := by
        simp [v2, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z10]
      have hre : ∀ u : SU2,
          cubePlaqVal K (unitPlaq0 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitPlaq1 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide1 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide2 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide3 K hK) (Function.update W v2 u) *
          cubePlaqVal K (unitSide4 K hK) (Function.update W v2 u) =
          (cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
            cubePlaqVal K (unitSide3 K hK) W * cubePlaqVal K (unitSide4 K hK) W) *
          (SU2.normTrace (((b1 W)⁻¹ * (Uv1 W)⁻¹ * a1 W) * u) *
            SU2.normTrace (u⁻¹ * (a2 W * Uv3 W * (b2 W)⁻¹))) := fun u => by
        rw [cubePlaqVal_update_indep hv2_not0 W u, cubePlaqVal_update_indep hv2_not1 W u,
          cubePlaqVal_update_indep hv2_notS3 W u, cubePlaqVal_update_indep hv2_notS4 W u,
          hS1, hS2]
        have ha1' : a1 (Function.update W v2 u) = a1 W := by dsimp only [a1, v2]; rw [hupd_eq z10 hz10]; simp [z10]
        have hb1' : b1 (Function.update W v2 u) = b1 W := by dsimp only [b1, v2]; rw [hupd_eq z10 hz10]; simp [z10]
        have hv1' : Uv1 (Function.update W v2 u) = Uv1 W := by dsimp only [Uv1, v2]; rw [hupd_eq z10 hz10]; simp [z00, z10]
        have hv2' : Uv2 (Function.update W v2 u) = u := by dsimp only [Uv2, v2]; rw [hupd_eq z10 hz10]; simp
        have ha2' : a2 (Function.update W v2 u) = a2 W := by dsimp only [a2, v2]; rw [hupd_eq z10 hz10]; simp [z10]
        have hb2' : b2 (Function.update W v2 u) = b2 W := by dsimp only [b2, v2]; rw [hupd_eq z10 hz10]; simp [z10]
        have hv3' : Uv3 (Function.update W v2 u) = Uv3 W := by dsimp only [Uv3, v2]; rw [hupd_eq z10 hz10]; simp [z10, z11]
        rw [ha1', hb1', hv1', hv2', ha2', hb2', hv3']
        have hc1 : SU2.normTrace (a1 W * u * (b1 W)⁻¹ * (Uv1 W)⁻¹) =
            SU2.normTrace (((b1 W)⁻¹ * (Uv1 W)⁻¹ * a1 W) * u) := by
          rw [show a1 W * u * (b1 W)⁻¹ * (Uv1 W)⁻¹ = (a1 W * u) * ((b1 W)⁻¹ * (Uv1 W)⁻¹) by group,
            SU2.normTrace_mul_comm]
          congr 1; group
        have hc2 : SU2.normTrace (a2 W * Uv3 W * (b2 W)⁻¹ * u⁻¹) =
            SU2.normTrace (u⁻¹ * (a2 W * Uv3 W * (b2 W)⁻¹)) :=
          SU2.normTrace_mul_comm _ u⁻¹
        rw [hc1, hc2]; ring
      simp_rw [hre]
      rw [integral_const_mul, integral_su2Haar_normTrace_mul_mul]
      have hcyc : SU2.normTrace (((b1 W)⁻¹ * (Uv1 W)⁻¹ * a1 W) * (a2 W * Uv3 W * (b2 W)⁻¹)) =
          SU2.normTrace ((a1 W * a2 W) * Uv3 W * (b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹) := by
        rw [show ((b1 W)⁻¹ * (Uv1 W)⁻¹ * a1 W) * (a2 W * Uv3 W * (b2 W)⁻¹) =
              ((b1 W)⁻¹ * (Uv1 W)⁻¹) * (a1 W * a2 W * Uv3 W * (b2 W)⁻¹) by group,
          SU2.normTrace_mul_comm]
        congr 1; group
      rw [hcyc]; dsimp only [F1]; ring
    simp_rw [hinner]
    rw [integral_const_mul]

  let F2 : (CubeLink K → SU2) → ℝ := fun W =>
    cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
    SU2.normTrace ((a1 W * a2 W * a3 W) * Uv4 W * (b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹) *
    cubePlaqVal K (unitSide4 K hK) W
  have hstep2 : (∫ W : CubeLink K → SU2, F1 W ∂piHaar (CubeLink K)) =
      (1 / 4 : ℝ) * ∫ W : CubeLink K → SU2, F2 W ∂piHaar (CubeLink K) := by
    have hm_mid1 : Measurable (fun W => SU2.normTrace ((a1 W * a2 W) * Uv3 W * (b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹)) :=
      SU2.continuous_normTrace.measurable.comp
        ((((hm_a1.mul hm_a2).mul hm_v3).mul (hm_inv.comp (hm_b1.mul hm_b2))).mul (hm_inv.comp hm_v1))
    rw [integral_piHaar_single_link v3 F1
      ((((hm_P0.mul hm_P1).mul hm_mid1).mul (measurable_cubePlaqVal K _)).mul
        (measurable_cubePlaqVal K _))
      (M := 1) fun W => by
        dsimp only [F1]
        simp only [abs_mul]
        have h12 := hmul1 (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W)
          (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
        have h123 := hmul1 (by positivity) h12 (abs_nonneg _)
          (SU2.abs_normTrace_le_one ((a1 W * a2 W) * Uv3 W * (b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹))
        have h1234 := hmul1 (by positivity) h123 (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitSide3 K hK) W)
        exact hmul1 (by positivity) h1234 (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitSide4 K hK) W)]
    have hinner : ∀ W : CubeLink K → SU2,
        ∫ u : SU2, F1 (Function.update W v3 u) ∂su2Haar = (1 / 4 : ℝ) * F2 W := fun W => by
      have hv3_not0 : (cubeToZ4 K v3.1, v3.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) 0 1 := by
        simp [v3, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z11]
      have hv3_not1 : (cubeToZ4 K v3.1, v3.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq1 K hK).1) 0 1 := by
        simp [v3, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z11]
      have hv3_notS4 : (cubeToZ4 K v3.1, v3.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitSide4 K hK).1) 1 3 := by
        simp [v3, unitSide4, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z11]
      have hre : ∀ u : SU2, F1 (Function.update W v3 u) =
          (cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
            cubePlaqVal K (unitSide4 K hK) W) *
          (SU2.normTrace (((b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W)) * u) *
            SU2.normTrace (u⁻¹ * (a3 W * Uv4 W * (b3 W)⁻¹))) := fun u => by
        dsimp only [F1]
        rw [cubePlaqVal_update_indep hv3_not0 W u, cubePlaqVal_update_indep hv3_not1 W u,
          cubePlaqVal_update_indep hv3_notS4 W u, hS3]
        have ha1' : a1 (Function.update W v3 u) = a1 W := by dsimp only [a1, v3]; rw [hupd_eq z11 hz11]; simp [z11]
        have ha2' : a2 (Function.update W v3 u) = a2 W := by dsimp only [a2, v3]; rw [hupd_eq z11 hz11]; simp [z11]
        have ha3' : a3 (Function.update W v3 u) = a3 W := by dsimp only [a3, v3]; rw [hupd_eq z11 hz11]; simp [z11]
        have hb1' : b1 (Function.update W v3 u) = b1 W := by dsimp only [b1, v3]; rw [hupd_eq z11 hz11]; simp [z11]
        have hb2' : b2 (Function.update W v3 u) = b2 W := by dsimp only [b2, v3]; rw [hupd_eq z11 hz11]; simp [z11]
        have hb3' : b3 (Function.update W v3 u) = b3 W := by dsimp only [b3, v3]; rw [hupd_eq z11 hz11]; simp [z11]
        have hv1' : Uv1 (Function.update W v3 u) = Uv1 W := by dsimp only [Uv1, v3]; rw [hupd_eq z11 hz11]; simp [z00, z11]
        have hv3' : Uv3 (Function.update W v3 u) = u := by dsimp only [Uv3, v3]; rw [hupd_eq z11 hz11]; simp
        have hv4' : Uv4 (Function.update W v3 u) = Uv4 W := by dsimp only [Uv4, v3]; rw [hupd_eq z11 hz11]; simp [z01, z11]
        rw [ha1', ha2', ha3', hb1', hb2', hb3', hv1', hv3', hv4']
        have hc1 : SU2.normTrace ((a1 W * a2 W) * u * (b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹) =
            SU2.normTrace (((b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W)) * u) := by
          rw [show (a1 W * a2 W) * u * (b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹ =
                ((a1 W * a2 W) * u) * ((b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹) by group,
            SU2.normTrace_mul_comm]
          congr 1; group
        have hc2 : SU2.normTrace (a3 W * Uv4 W * (b3 W)⁻¹ * u⁻¹) =
            SU2.normTrace (u⁻¹ * (a3 W * Uv4 W * (b3 W)⁻¹)) :=
          SU2.normTrace_mul_comm _ u⁻¹
        rw [hc1, hc2]; ring
      simp_rw [hre]
      rw [integral_const_mul, integral_su2Haar_normTrace_mul_mul]
      have hcyc : SU2.normTrace (((b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W)) *
            (a3 W * Uv4 W * (b3 W)⁻¹)) =
          SU2.normTrace ((a1 W * a2 W * a3 W) * Uv4 W * (b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹) := by
        rw [show ((b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W)) * (a3 W * Uv4 W * (b3 W)⁻¹) =
              ((b1 W * b2 W)⁻¹ * (Uv1 W)⁻¹) * (a1 W * a2 W * a3 W * Uv4 W * (b3 W)⁻¹) by group,
          SU2.normTrace_mul_comm]
        congr 1; group
      rw [hcyc]; dsimp only [F2]; ring
    simp_rw [hinner]
    rw [integral_const_mul]

  let F3 : (CubeLink K → SU2) → ℝ := fun W =>
    cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W *
    SU2.normTrace ((a1 W * a2 W * a3 W * a4 W) * Uv1 W * (b1 W * b2 W * b3 W * b4 W)⁻¹ * (Uv1 W)⁻¹)
  have hstep3 : (∫ W : CubeLink K → SU2, F2 W ∂piHaar (CubeLink K)) =
      (1 / 4 : ℝ) * ∫ W : CubeLink K → SU2, F3 W ∂piHaar (CubeLink K) := by
    have hm_mid2 : Measurable (fun W =>
        SU2.normTrace ((a1 W * a2 W * a3 W) * Uv4 W * (b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹)) :=
      SU2.continuous_normTrace.measurable.comp
        (((((hm_a1.mul hm_a2).mul hm_a3).mul hm_v4).mul
          (hm_inv.comp ((hm_b1.mul hm_b2).mul hm_b3))).mul (hm_inv.comp hm_v1))
    rw [integral_piHaar_single_link v4 F2
      (((hm_P0.mul hm_P1).mul hm_mid2).mul (measurable_cubePlaqVal K _))
      (M := 1) fun W => by
        dsimp only [F2]
        simp only [abs_mul]
        have h12 := hmul1 (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W)
          (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
        have h123 := hmul1 (by positivity) h12 (abs_nonneg _)
          (SU2.abs_normTrace_le_one ((a1 W * a2 W * a3 W) * Uv4 W * (b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹))
        exact hmul1 (by positivity) h123 (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitSide4 K hK) W)]
    have hinner : ∀ W : CubeLink K → SU2,
        ∫ u : SU2, F2 (Function.update W v4 u) ∂su2Haar = (1 / 4 : ℝ) * F3 W := fun W => by
      have hv4_not0 : (cubeToZ4 K v4.1, v4.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) 0 1 := by
        simp [v4, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z01]
      have hv4_not1 : (cubeToZ4 K v4.1, v4.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq1 K hK).1) 0 1 := by
        simp [v4, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z01]
      have hre : ∀ u : SU2, F2 (Function.update W v4 u) =
          (cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W) *
          (SU2.normTrace (((b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W * a3 W)) * u) *
            SU2.normTrace (u⁻¹ * (a4 W * Uv1 W * (b4 W)⁻¹))) := fun u => by
        dsimp only [F2]
        rw [cubePlaqVal_update_indep hv4_not0 W u, cubePlaqVal_update_indep hv4_not1 W u, hS4]
        have ha1' : a1 (Function.update W v4 u) = a1 W := by dsimp only [a1, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have ha2' : a2 (Function.update W v4 u) = a2 W := by dsimp only [a2, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have ha3' : a3 (Function.update W v4 u) = a3 W := by dsimp only [a3, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have ha4' : a4 (Function.update W v4 u) = a4 W := by dsimp only [a4, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have hb1' : b1 (Function.update W v4 u) = b1 W := by dsimp only [b1, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have hb2' : b2 (Function.update W v4 u) = b2 W := by dsimp only [b2, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have hb3' : b3 (Function.update W v4 u) = b3 W := by dsimp only [b3, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have hb4' : b4 (Function.update W v4 u) = b4 W := by dsimp only [b4, v4]; rw [hupd_eq z01 hz01]; simp [z01]
        have hv1' : Uv1 (Function.update W v4 u) = Uv1 W := by dsimp only [Uv1, v4]; rw [hupd_eq z01 hz01]; simp [z00, z01]
        have hv4' : Uv4 (Function.update W v4 u) = u := by dsimp only [Uv4, v4]; rw [hupd_eq z01 hz01]; simp
        rw [ha1', ha2', ha3', ha4', hb1', hb2', hb3', hb4', hv1', hv4']
        have hc1 : SU2.normTrace ((a1 W * a2 W * a3 W) * u * (b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹) =
            SU2.normTrace (((b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W * a3 W)) * u) := by
          rw [show (a1 W * a2 W * a3 W) * u * (b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹ =
                ((a1 W * a2 W * a3 W) * u) * ((b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹) by group,
            SU2.normTrace_mul_comm]
          congr 1; group
        have hc2 : SU2.normTrace (a4 W * Uv1 W * (b4 W)⁻¹ * u⁻¹) =
            SU2.normTrace (u⁻¹ * (a4 W * Uv1 W * (b4 W)⁻¹)) :=
          SU2.normTrace_mul_comm _ u⁻¹
        rw [hc1, hc2]; ring
      simp_rw [hre]
      rw [integral_const_mul, integral_su2Haar_normTrace_mul_mul]
      have hcyc : SU2.normTrace (((b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W * a3 W)) *
            (a4 W * Uv1 W * (b4 W)⁻¹)) =
          SU2.normTrace ((a1 W * a2 W * a3 W * a4 W) * Uv1 W *
            (b1 W * b2 W * b3 W * b4 W)⁻¹ * (Uv1 W)⁻¹) := by
        rw [show ((b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹ * (a1 W * a2 W * a3 W)) *
              (a4 W * Uv1 W * (b4 W)⁻¹) =
              ((b1 W * b2 W * b3 W)⁻¹ * (Uv1 W)⁻¹) *
                (a1 W * a2 W * a3 W * a4 W * Uv1 W * (b4 W)⁻¹) by group,
          SU2.normTrace_mul_comm]
        congr 1; group
      rw [hcyc]; dsimp only [F3]; ring
    simp_rw [hinner]
    rw [integral_const_mul]

  have hstep4 : (∫ W : CubeLink K → SU2, F3 W ∂piHaar (CubeLink K)) =
      ∫ W : CubeLink K → SU2, (cubePlaqVal K (unitPlaq0 K hK) W) ^ 2 *
        (cubePlaqVal K (unitPlaq1 K hK) W) ^ 2 ∂piHaar (CubeLink K) := by
    have hm_mid3 : Measurable (fun W =>
        SU2.normTrace ((a1 W * a2 W * a3 W * a4 W) * Uv1 W *
          (b1 W * b2 W * b3 W * b4 W)⁻¹ * (Uv1 W)⁻¹)) :=
      SU2.continuous_normTrace.measurable.comp
        ((((((hm_a1.mul hm_a2).mul hm_a3).mul hm_a4).mul hm_v1).mul
          (hm_inv.comp (((hm_b1.mul hm_b2).mul hm_b3).mul hm_b4))).mul (hm_inv.comp hm_v1))
    rw [integral_piHaar_single_link v1 F3 ((hm_P0.mul hm_P1).mul hm_mid3) (M := 1) fun W => by
      dsimp only [F3]; simp only [abs_mul]
      have h12 := hmul1 (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq0 K hK) W)
        (abs_nonneg _) (abs_cubePlaqVal_le_one K (unitPlaq1 K hK) W)
      exact hmul1 (by positivity) h12 (abs_nonneg _) (SU2.abs_normTrace_le_one _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
    have hv1_not0 : (cubeToZ4 K v1.1, v1.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq0 K hK).1) 0 1 := by
      simp [v1, unitPlaq0, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z00]
    have hv1_not1 : (cubeToZ4 K v1.1, v1.2) ∉ plaqLinksZ4 (cubeToZ4 K (unitPlaq1 K hK).1) 0 1 := by
      simp [v1, unitPlaq1, mkCubePlaq, cubeToZ4_z4ToCube, plaqLinksZ4, stepSiteZ4, z00]
    have hre : ∀ u : SU2, F3 (Function.update W v1 u) =
        (cubePlaqVal K (unitPlaq0 K hK) W * cubePlaqVal K (unitPlaq1 K hK) W) *
        SU2.normTrace ((a1 W * a2 W * a3 W * a4 W) * u *
          (b1 W * b2 W * b3 W * b4 W)⁻¹ * u⁻¹) := fun u => by
      dsimp only [F3]
      rw [cubePlaqVal_update_indep hv1_not0 W u, cubePlaqVal_update_indep hv1_not1 W u]
      have ha1' : a1 (Function.update W v1 u) = a1 W := by dsimp only [a1, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have ha2' : a2 (Function.update W v1 u) = a2 W := by dsimp only [a2, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have ha3' : a3 (Function.update W v1 u) = a3 W := by dsimp only [a3, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have ha4' : a4 (Function.update W v1 u) = a4 W := by dsimp only [a4, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have hb1' : b1 (Function.update W v1 u) = b1 W := by dsimp only [b1, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have hb2' : b2 (Function.update W v1 u) = b2 W := by dsimp only [b2, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have hb3' : b3 (Function.update W v1 u) = b3 W := by dsimp only [b3, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have hb4' : b4 (Function.update W v1 u) = b4 W := by dsimp only [b4, v1]; rw [hupd_eq z00 hz00]; simp [z00]
      have hv1' : Uv1 (Function.update W v1 u) = u := by dsimp only [Uv1, v1]; rw [hupd_eq z00 hz00]; simp
      rw [ha1', ha2', ha3', ha4', hb1', hb2', hb3', hb4', hv1']
    simp_rw [hre]
    rw [integral_const_mul, integral_su2Haar_normTrace_conj_mul, SU2.normTrace_inv,
      ← hP0_eq W, ← hP1_eq W]
    ring
  rw [hstep1, hstep2, hstep3, hstep4,
    integral_cubePlaqVal_sq_mul_sq (unitPlaq0_mem hK) (unitPlaq1_mem hK) (unitPlaq0_ne_unitPlaq1 hK)]
  norm_num

end YMMassGap.Excitation
end
