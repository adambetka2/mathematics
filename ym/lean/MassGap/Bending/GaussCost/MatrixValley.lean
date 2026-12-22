module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators Topology NNReal
open Filter Set Real MeasureTheory ProbabilityTheory

namespace YMMassGap.Bending.GaussCost.MatrixValley

abbrev Conf9 := Fin 9 → ℝ

def idx9 (i a : Fin 3) : Fin 9 := ⟨3 * i.val + a.val, by omega⟩

def vec3 (X : Conf9) (i : Fin 3) : Fin 3 → ℝ := fun a => X (idx9 i a)

def dot3 (u v : Fin 3 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2
def normSq3 (u : Fin 3 → ℝ) : ℝ := dot3 u u
def norm3 (u : Fin 3 → ℝ) : ℝ := Real.sqrt (normSq3 u)

def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

def transVec (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => if norm3 u = 0 then 0 else norm3 u * v a - (dot3 u v / norm3 u) * u a

def pderivN {n : ℕ} (k : Fin n) (f : (Fin n → ℝ) → ℝ) (X : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update X k t)) (X k)

abbrev pderiv9 (k : Fin 9) (f : Conf9 → ℝ) (X : Conf9) : ℝ := pderivN k f X

def sVal (Y : Conf9) : ℝ := normSq3 (vec3 Y 0) + normSq3 (vec3 Y 1) + normSq3 (vec3 Y 2)

def WVal (Y : Conf9) : ℝ :=
  normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) +
  normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) +
  normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))

def idx9Equiv : Fin 3 × Fin 3 ≃ Fin 9 :=
  { toFun := fun p => idx9 p.1 p.2
    invFun := fun k => (⟨k.val / 3, by omega⟩, ⟨k.val % 3, by omega⟩)
    left_inv := fun ⟨i, a⟩ => by ext <;> dsimp [idx9] <;> omega
    right_inv := fun k => by ext; dsimp [idx9]; omega }

private lemma sum_fin9_eq_sum_idx9 (f : Fin 9 → ℝ) :
    ∑ k : Fin 9, f k = ∑ i : Fin 3, ∑ a : Fin 3, f (idx9 i a) := by
  rw [← Equiv.sum_comp idx9Equiv, Fintype.sum_prod_type]
  rfl

lemma normSq3_nonneg (u : Fin 3 → ℝ) : 0 ≤ normSq3 u := by
  unfold normSq3 dot3
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

lemma norm3_sq (u : Fin 3 → ℝ) : (norm3 u) ^ 2 = normSq3 u :=
  Real.sq_sqrt (normSq3_nonneg u)

lemma norm3_eq_zero_iff (u : Fin 3 → ℝ) : norm3 u = 0 ↔ u 0 = 0 ∧ u 1 = 0 ∧ u 2 = 0 := by
  constructor
  · intro h
    have hsq : normSq3 u = 0 := by
      have := congrArg (· ^ 2) h
      rw [norm3_sq] at this; simpa using this
    unfold normSq3 dot3 at hsq
    have h0 : u 0 ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h1 : u 1 ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have h2 : u 2 ^ 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    exact ⟨sq_eq_zero_iff.mp h0, sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
  · rintro ⟨h0, h1, h2⟩
    unfold norm3 normSq3 dot3
    simp [h0, h1, h2]

lemma normSq3_cross3_eq (u v : Fin 3 → ℝ) :
    normSq3 (cross3 u v) = normSq3 u * normSq3 v - (dot3 u v) ^ 2 := by
  unfold normSq3 dot3 cross3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

theorem transVec_normSq (u v : Fin 3 → ℝ) :
    normSq3 (transVec u v) = normSq3 (cross3 u v) := by
  by_cases h0 : norm3 u = 0
  · obtain ⟨hu0, hu1, hu2⟩ := (norm3_eq_zero_iff u).mp h0
    simp [transVec, h0, normSq3, dot3, cross3, hu0, hu1, hu2]
  · have hr2 : norm3 u ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [norm3_sq]; unfold normSq3 dot3; ring
    unfold normSq3 dot3 transVec cross3
    simp only [h0, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hne : norm3 u ≠ 0 := h0
    field_simp
    rw [hr2]
    unfold dot3
    ring

private lemma transVec_diag_deriv (u v : Fin 3 → ℝ) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => transVec u (Function.update v a t) a)
      (if norm3 u = 0 then 0 else norm3 u - (u a) ^ 2 / norm3 u) (v a) := by
  by_cases h0 : norm3 u = 0
  · simp only [transVec, h0, ↓reduceIte]
    exact hasDerivAt_const (v a) 0
  · simp only [transVec, h0, ↓reduceIte]
    have hup : ∀ t : ℝ, Function.update v a t a = t := fun t => Function.update_self a t v
    have hdot : HasDerivAt (fun t : ℝ => dot3 u (Function.update v a t)) (u a) (v a) := by
      fin_cases a
      · have hfun : (fun t : ℝ => dot3 u (Function.update v 0 t)) =
            fun t => u 0 * t + u 1 * v 1 + u 2 * v 2 := by
          funext t; simp [dot3]
        change HasDerivAt (fun t : ℝ => dot3 u (Function.update v 0 t)) (u 0) (v 0)
        rw [hfun]
        convert (((hasDerivAt_id' (v 0)).const_mul (u 0)).add_const (u 1 * v 1)).add_const (u 2 * v 2) using 1
        ring
      · have hfun : (fun t : ℝ => dot3 u (Function.update v 1 t)) =
            fun t => u 0 * v 0 + u 1 * t + u 2 * v 2 := by
          funext t; simp [dot3]
        change HasDerivAt (fun t : ℝ => dot3 u (Function.update v 1 t)) (u 1) (v 1)
        rw [hfun]
        convert ((hasDerivAt_const (v 1) (u 0 * v 0)).fun_add ((hasDerivAt_id' (v 1)).const_mul (u 1))).add_const (u 2 * v 2) using 1
        ring
      · have hfun : (fun t : ℝ => dot3 u (Function.update v 2 t)) =
            fun t => u 0 * v 0 + u 1 * v 1 + u 2 * t := by
          funext t; simp [dot3]
        change HasDerivAt (fun t : ℝ => dot3 u (Function.update v 2 t)) (u 2) (v 2)
        rw [hfun]
        convert (hasDerivAt_const (v 2) (u 0 * v 0 + u 1 * v 1)).fun_add ((hasDerivAt_id' (v 2)).const_mul (u 2)) using 1
        ring
    simp_rw [hup]
    have h1 : HasDerivAt (fun t : ℝ => norm3 u * t) (norm3 u) (v a) := by
      simpa using (hasDerivAt_id' (v a)).const_mul (norm3 u)
    have h2 : HasDerivAt (fun t : ℝ => (dot3 u (Function.update v a t) / norm3 u) * u a)
        ((u a / norm3 u) * u a) (v a) :=
      (hdot.div_const (norm3 u)).mul_const (u a)
    convert h1.fun_sub h2 using 1
    ring

theorem transVec_div_eq (u v : Fin 3 → ℝ) :
    ∑ a : Fin 3, deriv (fun t : ℝ => transVec u (Function.update v a t) a) (v a) = 2 * norm3 u := by
  have hd : ∀ a : Fin 3, deriv (fun t : ℝ => transVec u (Function.update v a t) a) (v a) =
      if norm3 u = 0 then 0 else norm3 u - (u a) ^ 2 / norm3 u :=
    fun a => (transVec_diag_deriv u v a).deriv
  simp_rw [hd]
  by_cases h0 : norm3 u = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte, Fin.sum_univ_three]
    have hr2 : norm3 u ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
      rw [norm3_sq]; unfold normSq3 dot3; ring
    field_simp
    nlinarith [hr2]

private lemma vec3_update_ne {X : Conf9} {i j a : Fin 3} (hij : i ≠ j) (t : ℝ) :
    vec3 (Function.update X (idx9 j a) t) i = vec3 X i := by
  funext b
  unfold vec3 idx9
  apply Function.update_of_ne
  intro h
  have hval := congrArg Fin.val h
  dsimp at hval
  exact hij (Fin.ext (by omega))

private lemma vec3_update_self (X : Conf9) (j a : Fin 3) (t : ℝ) :
    vec3 (Function.update X (idx9 j a) t) j = Function.update (vec3 X j) a t := by
  funext b
  by_cases hba : b = a
  · subst hba; simp [vec3]
  · simp only [vec3, Function.update_of_ne hba]
    apply Function.update_of_ne
    intro h
    have hval := congrArg Fin.val h
    unfold idx9 at hval; dsimp at hval
    exact hba (Fin.ext (by omega))

theorem matrix_sos_pointwise (ψ : Conf9 → ℝ) (X : Conf9)
    (hdiff : ∀ k : Fin 9, DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update X k t)) (X k)) :
    (1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2 =
      (∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
          norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) +
      (1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
          (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2) -
      (Real.sqrt 2 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
          pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X) := by
  have hpair : ∀ i j : Fin 3, i ≠ j →
      ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2 -
      Real.sqrt 2 * ∑ a : Fin 3,
          pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X =
      (∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        2 * normSq3 (cross3 (vec3 X i) (vec3 X j)) * (ψ X) ^ 2 -
        2 * Real.sqrt 2 * norm3 (vec3 X i) * (ψ X) ^ 2 := fun i j hij => by
    have hprod_deriv : ∀ a : Fin 3,
        pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X =
        deriv (fun t : ℝ => transVec (vec3 X i) (Function.update (vec3 X j) a t) a) (vec3 X j a) * (ψ X) ^ 2 +
        transVec (vec3 X i) (vec3 X j) a * (2 * ψ X * pderiv9 (idx9 j a) ψ X) := fun a => by
      unfold pderiv9 pderivN
      have hfun : (fun t : ℝ => transVec (vec3 (Function.update X (idx9 j a) t) i)
            (vec3 (Function.update X (idx9 j a) t) j) a * (ψ (Function.update X (idx9 j a) t)) ^ 2) =
          (fun t : ℝ => transVec (vec3 X i) (Function.update (vec3 X j) a t) a *
            (ψ (Function.update X (idx9 j a) t)) ^ 2) := by
        funext t; rw [vec3_update_ne hij, vec3_update_self]
      rw [hfun]
      have hd1 := transVec_diag_deriv (vec3 X i) (vec3 X j) a
      have hd2 : HasDerivAt (fun t : ℝ => (ψ (Function.update X (idx9 j a) t)) ^ 2)
          (2 * ψ X * deriv (fun t : ℝ => ψ (Function.update X (idx9 j a) t)) (X (idx9 j a)))
          (X (idx9 j a)) := by
        have hψ := (hdiff (idx9 j a)).hasDerivAt
        have hsq := hψ.pow 2
        have hself : Function.update X (idx9 j a) (X (idx9 j a)) = X := Function.update_eq_self _ _
        convert hsq using 1
        simp only [hself, Nat.cast_ofNat]; ring
      have hx_eq : vec3 X j a = X (idx9 j a) := rfl
      rw [← hx_eq] at hd2 ⊢
      have hmul := hd1.fun_mul hd2
      rw [hmul.deriv, hd1.deriv]
      have hself1 : Function.update (vec3 X j) a (vec3 X j a) = vec3 X j := Function.update_eq_self _ _
      have hself2 : Function.update X (idx9 j a) (vec3 X j a) = X := Function.update_eq_self _ _
      rw [hself1, hself2]
    simp_rw [hprod_deriv]
    have hdiv := transVec_div_eq (vec3 X i) (vec3 X j)
    have hnorm := transVec_normSq (vec3 X i) (vec3 X j)
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp only [Fin.sum_univ_three] at hdiv ⊢
    rw [← hnorm]
    unfold normSq3 dot3
    calc (pderiv9 (idx9 j 0) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) 0 * ψ X) ^ 2 +
          (pderiv9 (idx9 j 1) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) 1 * ψ X) ^ 2 +
          (pderiv9 (idx9 j 2) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) 2 * ψ X) ^ 2 -
          Real.sqrt 2 *
            (deriv (fun t => transVec (vec3 X i) (Function.update (vec3 X j) 0 t) 0) (vec3 X j 0) * ψ X ^ 2 +
              transVec (vec3 X i) (vec3 X j) 0 * (2 * ψ X * pderiv9 (idx9 j 0) ψ X) +
              (deriv (fun t => transVec (vec3 X i) (Function.update (vec3 X j) 1 t) 1) (vec3 X j 1) * ψ X ^ 2 +
                transVec (vec3 X i) (vec3 X j) 1 * (2 * ψ X * pderiv9 (idx9 j 1) ψ X)) +
              (deriv (fun t => transVec (vec3 X i) (Function.update (vec3 X j) 2 t) 2) (vec3 X j 2) * ψ X ^ 2 +
                transVec (vec3 X i) (vec3 X j) 2 * (2 * ψ X * pderiv9 (idx9 j 2) ψ X)))
        = pderiv9 (idx9 j 0) ψ X ^ 2 + pderiv9 (idx9 j 1) ψ X ^ 2 + pderiv9 (idx9 j 2) ψ X ^ 2 +
          Real.sqrt 2 ^ 2 *
            (transVec (vec3 X i) (vec3 X j) 0 * transVec (vec3 X i) (vec3 X j) 0 +
             transVec (vec3 X i) (vec3 X j) 1 * transVec (vec3 X i) (vec3 X j) 1 +
             transVec (vec3 X i) (vec3 X j) 2 * transVec (vec3 X i) (vec3 X j) 2) * ψ X ^ 2 -
          Real.sqrt 2 *
            (deriv (fun t => transVec (vec3 X i) (Function.update (vec3 X j) 0 t) 0) (vec3 X j 0) +
             deriv (fun t => transVec (vec3 X i) (Function.update (vec3 X j) 1 t) 1) (vec3 X j 1) +
             deriv (fun t => transVec (vec3 X i) (Function.update (vec3 X j) 2 t) 2) (vec3 X j 2)) * ψ X ^ 2 := by ring
      _ = pderiv9 (idx9 j 0) ψ X ^ 2 + pderiv9 (idx9 j 1) ψ X ^ 2 + pderiv9 (idx9 j 2) ψ X ^ 2 +
          2 * (transVec (vec3 X i) (vec3 X j) 0 * transVec (vec3 X i) (vec3 X j) 0 +
               transVec (vec3 X i) (vec3 X j) 1 * transVec (vec3 X i) (vec3 X j) 1 +
               transVec (vec3 X i) (vec3 X j) 2 * transVec (vec3 X i) (vec3 X j) 2) * ψ X ^ 2 -
          2 * Real.sqrt 2 * norm3 (vec3 X i) * ψ X ^ 2 := by rw [hsq2, hdiv]; ring
  have hcross_symm : ∀ u v : Fin 3 → ℝ, normSq3 (cross3 u v) = normSq3 (cross3 v u) := fun u v => by
    unfold normSq3 dot3 cross3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsum_er : ∀ i : Fin 3,
      (∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2) -
      Real.sqrt 2 * (∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X) =
      ∑ j ∈ Finset.univ.erase i,
        ((∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
          2 * normSq3 (cross3 (vec3 X i) (vec3 X j)) * (ψ X) ^ 2 -
          2 * Real.sqrt 2 * norm3 (vec3 X i) * (ψ X) ^ 2) := fun i => by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj => hpair i j (Finset.ne_of_mem_erase hj).symm
  have htot :
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2) -
      Real.sqrt 2 * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X) =
      2 * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        4 * WVal X * (ψ X) ^ 2 -
        4 * Real.sqrt 2 * (∑ i : Fin 3, norm3 (vec3 X i)) * (ψ X) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp_rw [hsum_er]
    have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
    have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
    have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
    simp only [Fin.sum_univ_three, h0, h1, h2,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    unfold WVal
    rw [hcross_symm (vec3 X 1) (vec3 X 0), hcross_symm (vec3 X 2) (vec3 X 0),
      hcross_symm (vec3 X 2) (vec3 X 1)]
    ring
  have hsq2_div : ∀ r : ℝ, r / Real.sqrt 2 = Real.sqrt 2 / 2 * r := fun r => by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [div_eq_iff hpos.ne']
    calc r = r * 2 / 2 := by ring
      _ = r * (Real.sqrt 2 ^ 2) / 2 := by rw [h2]
      _ = Real.sqrt 2 / 2 * r * Real.sqrt 2 := by ring
  have hsum_r : ∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
      norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2) =
      (1 / 4 : ℝ) * (∑ i : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
      (Real.sqrt 2 / 2) * (∑ i : Fin 3, norm3 (vec3 X i)) * (ψ X) ^ 2 := by
    simp_rw [hsq2_div]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hsum_r]
  linarith [htot]

def leb9 : Measure Conf9 := Measure.pi (fun _ : Fin 9 => (volume : Measure ℝ))

private lemma piFinSuccAbove_symm_apply_self {n : ℕ} (k : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (t, y) k = t := by
  change Fin.insertNth (α := fun _ : Fin (n + 1) => ℝ) k t y k = t
  exact Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => ℝ) k t y

private lemma piFinSuccAbove_symm_update {n : ℕ} (k : Fin (n + 1)) (t s : ℝ) (y : Fin n → ℝ) :
    Function.update ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (t, y)) k s =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm (s, y) := by
  funext j
  by_cases hjk : j = k
  · subst hjk
    rw [Function.update_self, piFinSuccAbove_symm_apply_self]
  · rw [Function.update_of_ne hjk]
    rcases Fin.exists_succAbove_eq hjk with ⟨m, rfl⟩
    change k.insertNth (α := fun _ => ℝ) t y (k.succAbove m) =
      k.insertNth (α := fun _ => ℝ) s y (k.succAbove m)
    rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]

theorem integral_pderiv9_eq_zero (k : Fin 9) (F : Conf9 → ℝ)
    (hdiff : ∀ X : Conf9, DifferentiableAt ℝ (fun t : ℝ => F (Function.update X k t)) (X k))
    (hF : Integrable F leb9) (hdF : Integrable (pderiv9 k F) leb9) :
    ∫ X, pderiv9 k F X ∂leb9 = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 9 => ℝ) k
  let leb8 : Measure (Fin 8 → ℝ) := Measure.pi (fun _ : Fin 8 => (volume : Measure ℝ))
  have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod leb8) leb9 :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 9 => (volume : Measure ℝ)) k).symm
  let G : ℝ × (Fin 8 → ℝ) → ℝ := fun p => F (e.symm p)
  let dG : ℝ × (Fin 8 → ℝ) → ℝ := fun p => pderiv9 k F (e.symm p)
  have hG_int : Integrable G ((volume : Measure ℝ).prod leb8) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hdG_int : Integrable dG ((volume : Measure ℝ).prod leb8) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hdF
  have hrew : ∫ X, pderiv9 k F X ∂leb9 = ∫ y : Fin 8 → ℝ, (∫ t : ℝ, dG (t, y)) ∂leb8 := by
    rw [← hmp.integral_comp e.symm.measurableEmbedding (pderiv9 k F)]
    exact integral_prod_symm dG hdG_int
  rw [hrew]
  have hae1 : ∀ᵐ y ∂leb8, Integrable (fun t : ℝ => G (t, y)) volume :=
    ((integrable_prod_iff' hG_int.aestronglyMeasurable).mp hG_int).1
  have hae2 : ∀ᵐ y ∂leb8, Integrable (fun t : ℝ => dG (t, y)) volume :=
    ((integrable_prod_iff' hdG_int.aestronglyMeasurable).mp hdG_int).1
  have hae_zero : ∀ᵐ y ∂leb8, (∫ t : ℝ, dG (t, y)) = 0 := by
    filter_upwards [hae1, hae2] with y hyG hydG
    refine integral_eq_zero_of_hasDerivAt_of_integrable (f := fun t => G (t, y))
      (f' := fun t => dG (t, y)) (fun t => ?_) hydG hyG
    have h1 : HasDerivAt (fun s : ℝ => F (Function.update (e.symm (t, y)) k s))
        (dG (t, y)) (e.symm (t, y) k) := (hdiff (e.symm (t, y))).hasDerivAt
    have hk : e.symm (t, y) k = t := piFinSuccAbove_symm_apply_self k t y
    have hup : (fun s : ℝ => F (Function.update (e.symm (t, y)) k s)) = fun s => G (s, y) := by
      funext s; exact congrArg F (piFinSuccAbove_symm_update k t s y)
    rw [hk, hup] at h1
    exact h1
  rw [integral_congr_ae hae_zero, integral_zero]

theorem matrix_sos_integral_and_lower_bound (ψ : Conf9 → ℝ)
    (hdiff : ∀ X k, DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update X k t)) (X k))
    (hcomp : Integrable (fun X => ∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
        norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) leb9)
    (hsos : Integrable (fun X => (1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2)) leb9)
    (hflux : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i, ∀ a : Fin 3,
        Integrable (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) leb9)
    (hdflux : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i, ∀ a : Fin 3,
        Integrable (pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2)) leb9) :
    (∫ X, ((1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2) ∂leb9 =
      ∫ X, (∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
          norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) ∂leb9 +
      ∫ X, ((1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
          (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2)) ∂leb9) ∧
    (∫ X, (∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
          norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) ∂leb9 ≤
      ∫ X, ((1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
          (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2) ∂leb9) := by
  have hdiv_zero : ∀ i : Fin 3, ∀ j ∈ Finset.univ.erase i, ∀ a : Fin 3,
      ∫ X, pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X ∂leb9 = 0 := by
    intro i j hj a
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    refine integral_pderiv9_eq_zero (idx9 j a) _ (fun X => ?_) (hflux i j hj a) (hdflux i j hj a)
    have hfun : (fun t : ℝ => transVec (vec3 (Function.update X (idx9 j a) t) i)
          (vec3 (Function.update X (idx9 j a) t) j) a * (ψ (Function.update X (idx9 j a) t)) ^ 2) =
        (fun t : ℝ => transVec (vec3 X i) (Function.update (vec3 X j) a t) a *
          (ψ (Function.update X (idx9 j a) t)) ^ 2) := by
      funext t; rw [vec3_update_ne hij, vec3_update_self]
    rw [hfun]
    have hd1 := (transVec_diag_deriv (vec3 X i) (vec3 X j) a).differentiableAt
    have hd2 := (hdiff X (idx9 j a)).pow 2
    exact hd1.mul hd2
  have hdiv_sum_int : Integrable (fun X => (Real.sqrt 2 / 8 : ℝ) *
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X)) leb9 := by
    refine Integrable.const_mul ?_ _
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j hj =>
      integrable_finsetSum _ fun a _ => hdflux i j hj a
  have hdiv_tot_zero : ∫ X, ((Real.sqrt 2 / 8 : ℝ) *
      (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X)) ∂leb9 = 0 := by
    rw [integral_const_mul, integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j hj => integrable_finsetSum _ fun a _ => hdflux i j hj a]
    have h0 : ∑ i : Fin 3, ∫ X, (∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
        pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X) ∂leb9 = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [integral_finsetSum _ fun j hj => integrable_finsetSum _ fun a _ => hdflux i j hj a]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [integral_finsetSum _ fun a _ => hdflux i j hj a]
      exact Finset.sum_eq_zero fun a _ => hdiv_zero i j hj a
    rw [h0, mul_zero]
  have hid : ∫ X, ((1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2) ∂leb9 =
      ∫ X, (∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
          norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) ∂leb9 +
      ∫ X, ((1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
          (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2)) ∂leb9 := by
    have hpt : (fun X => (1 / 2 : ℝ) * (∑ j : Fin 3, ∑ a : Fin 3, (pderiv9 (idx9 j a) ψ X) ^ 2) +
          (1 / 2 : ℝ) * WVal X * (ψ X) ^ 2) =
        fun X => ((∑ i : Fin 3, ((1 / 4 : ℝ) * (∑ a : Fin 3, (pderiv9 (idx9 i a) ψ X) ^ 2) +
            norm3 (vec3 X i) / Real.sqrt 2 * (ψ X) ^ 2)) +
          (1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
            (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2)) -
          (Real.sqrt 2 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
            pderiv9 (idx9 j a) (fun Y => transVec (vec3 Y i) (vec3 Y j) a * (ψ Y) ^ 2) X) :=
      funext fun X => matrix_sos_pointwise ψ X (hdiff X)
    rw [hpt, integral_sub (hcomp.fun_add hsos) hdiv_sum_int, integral_add hcomp hsos, hdiv_tot_zero, sub_zero]
  refine ⟨hid, ?_⟩
  have hsos_nn : 0 ≤ ∫ X, ((1 / 8 : ℝ) * (∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, ∑ a : Fin 3,
      (pderiv9 (idx9 j a) ψ X + Real.sqrt 2 * transVec (vec3 X i) (vec3 X j) a * ψ X) ^ 2)) ∂leb9 :=
    integral_nonneg fun X => mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  linarith

def superPhi (r : ℝ) : ℝ := 2 / r - (2 / 3 : ℝ) * r / (1 + r / 5)

lemma superPhi_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt superPhi (-2 / r ^ 2 - (2 / 3 : ℝ) / (1 + r / 5) ^ 2) r := by
  have hden : 1 + r / 5 ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 2 / t) (-2 / r ^ 2) r := by
    convert (hasDerivAt_inv hr.ne').const_mul 2 using 1
    · funext t; rw [div_eq_mul_inv]
    · ring
  have h2 : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t / (1 + t / 5))
      ((2 / 3 : ℝ) / (1 + r / 5) ^ 2) r := by
    have hnum : HasDerivAt (fun t : ℝ => (2 / 3 : ℝ) * t) (2 / 3 : ℝ) r := by
      simpa using (hasDerivAt_id r).const_mul (2 / 3 : ℝ)
    have hden' : HasDerivAt (fun t : ℝ => 1 + t / 5) (1 / 5 : ℝ) r := by
      simpa using (hasDerivAt_const r (1 : ℝ)).fun_add ((hasDerivAt_id r).div_const 5)
    convert hnum.fun_div hden' hden using 1
    field_simp; ring
  exact h1.fun_sub h2

theorem angular_riccati_gap {r : ℝ} (hr : 0 < r) :
    (1 + r / 5) ^ 2 * (-(deriv superPhi r + (superPhi r) ^ 2) + 2 / r ^ 2 + r - 10 / 3) =
      r * ((r - 20 / 9) ^ 2 / 25 + 1 / 405) ∧
    0 < -(deriv superPhi r + (superPhi r) ^ 2) + 2 / r ^ 2 + r - 10 / 3 := by
  have hd : deriv superPhi r = -2 / r ^ 2 - (2 / 3 : ℝ) / (1 + r / 5) ^ 2 :=
    (superPhi_hasDerivAt hr).deriv
  have hden : 0 < 1 + r / 5 := by linarith
  have hid : (1 + r / 5) ^ 2 * (-(deriv superPhi r + (superPhi r) ^ 2) + 2 / r ^ 2 + r - 10 / 3) =
      r * ((r - 20 / 9) ^ 2 / 25 + 1 / 405) := by
    rw [hd]; unfold superPhi
    field_simp
    ring
  refine ⟨hid, ?_⟩
  have hrhs : 0 < r * ((r - 20 / 9) ^ 2 / 25 + 1 / 405) := by positivity
  have hden2 : 0 < (1 + r / 5) ^ 2 := sq_pos_of_pos hden
  nlinarith

theorem angular_L_lower_bound {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {v v' : ℝ → ℝ} (hv : ∀ r ∈ uIcc a b, HasDerivAt v (v' r) r)
    (hv'_cont : ContinuousOn v' (uIcc a b)) (hva : v a = 0) (hvb : v b = 0) :
    (10 / 3 : ℝ) * (∫ r in a..b, (v r) ^ 2) ≤
      ∫ r in a..b, ((v' r) ^ 2 + (((ℓ * (ℓ + 1) : ℕ) : ℝ) / r ^ 2 + r) * (v r) ^ 2) := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hpos_on : ∀ r ∈ uIcc a b, 0 < r := fun r hr => by
    rw [hu] at hr; linarith [hr.1]
  have hv_cont : ContinuousOn v (uIcc a b) := fun r hr => (hv r hr).continuousAt.continuousWithinAt
  have hphi_cont : ContinuousOn superPhi (uIcc a b) := fun r hr =>
    (superPhi_hasDerivAt (hpos_on r hr)).continuousAt.continuousWithinAt
  have hdphi_cont : ContinuousOn (deriv superPhi) (uIcc a b) := by
    have heq : EqOn (deriv superPhi) (fun r => -2 / r ^ 2 - (2 / 3 : ℝ) / (1 + r / 5) ^ 2) (uIcc a b) :=
      fun r hr => (superPhi_hasDerivAt (hpos_on r hr)).deriv
    refine ContinuousOn.congr ?_ heq
    intro r hr
    have hrp := hpos_on r hr
    have h1 : ContinuousAt (fun t : ℝ => -2 / t ^ 2) r :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hrp.ne')
    have h2 : ContinuousAt (fun t : ℝ => (2 / 3 : ℝ) / (1 + t / 5) ^ 2) r :=
      continuousAt_const.div ((continuousAt_const.add (continuousAt_id.div_const 5)).pow 2)
        (pow_ne_zero 2 (by linarith))
    exact (h1.sub h2).continuousWithinAt
  let B : ℝ → ℝ := fun r => superPhi r * (v r) ^ 2
  let B' : ℝ → ℝ := fun r => deriv superPhi r * (v r) ^ 2 + superPhi r * (2 * v r * v' r)
  have hB_deriv : ∀ r ∈ uIcc a b, HasDerivAt B (B' r) r := fun r hr => by
    have h1 := superPhi_hasDerivAt (hpos_on r hr)
    have h2 : HasDerivAt (fun t => (v t) ^ 2) (2 * v r * v' r) r := by
      convert (hv r hr).pow 2 using 1; simp only [Nat.cast_ofNat]; ring
    rw [← h1.deriv] at h1
    exact h1.fun_mul h2
  have hB'_int : IntervalIntegrable B' volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (hdphi_cont.mul (hv_cont.pow 2)).add
      (hphi_cont.mul ((continuousOn_const.mul hv_cont).mul hv'_cont))
  have hB_int_zero : ∫ r in a..b, B' r = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hB_deriv hB'_int]
    simp [B, hva, hvb]
  have hint_lhs : IntervalIntegrable (fun r => (10 / 3 : ℝ) * (v r) ^ 2 + B' r) volume a b :=
    ((continuousOn_const.mul (hv_cont.pow 2)).intervalIntegrable).add hB'_int
  have hint_rhs : IntervalIntegrable
      (fun r => (v' r) ^ 2 + (((ℓ * (ℓ + 1) : ℕ) : ℝ) / r ^ 2 + r) * (v r) ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    have hinv : ContinuousOn (fun r : ℝ => (((ℓ * (ℓ + 1) : ℕ) : ℝ) / r ^ 2 + r)) (uIcc a b) :=
      fun r hr => ((continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (hpos_on r hr).ne')).add continuousAt_id).continuousWithinAt
    exact (hv'_cont.pow 2).add (hinv.mul (hv_cont.pow 2))
  have hmono := intervalIntegral.integral_mono_on hab hint_lhs hint_rhs fun r hr => by
    have hrp : 0 < r := by linarith [hr.1]
    have hgap := (angular_riccati_gap hrp).2
    have hℓ2 : (2 : ℝ) ≤ ((ℓ * (ℓ + 1) : ℕ) : ℝ) := by
      have : 2 ≤ ℓ * (ℓ + 1) := by nlinarith
      exact_mod_cast this
    have hcent : 2 / r ^ 2 ≤ ((ℓ * (ℓ + 1) : ℕ) : ℝ) / r ^ 2 :=
      div_le_div_of_nonneg_right hℓ2 (sq_nonneg r)
    have hsq : 0 ≤ (v' r - superPhi r * v r) ^ 2 := sq_nonneg _
    have hid : (v' r) ^ 2 + (2 / r ^ 2 + r) * (v r) ^ 2 - (10 / 3 : ℝ) * (v r) ^ 2 - B' r =
        (v' r - superPhi r * v r) ^ 2 +
        (-(deriv superPhi r + (superPhi r) ^ 2) + 2 / r ^ 2 + r - 10 / 3) * (v r) ^ 2 := by
      dsimp only [B']; ring
    have hge1 : 0 ≤ (v' r) ^ 2 + (2 / r ^ 2 + r) * (v r) ^ 2 - (10 / 3 : ℝ) * (v r) ^ 2 - B' r := by
      rw [hid]; exact add_nonneg hsq (mul_nonneg hgap.le (sq_nonneg _))
    have hge2 : (2 / r ^ 2 + r) * (v r) ^ 2 ≤ (((ℓ * (ℓ + 1) : ℕ) : ℝ) / r ^ 2 + r) * (v r) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    linarith
  have h1_int : IntervalIntegrable (fun r => (10 / 3 : ℝ) * (v r) ^ 2) volume a b :=
    (continuousOn_const.mul (hv_cont.pow 2)).intervalIntegrable
  rw [intervalIntegral.integral_add h1_int hB'_int,
    hB_int_zero, add_zero, intervalIntegral.integral_const_mul] at hmono
  exact hmono

def gauss1 : Measure ℝ := gaussianReal 0 1

def gaussPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => gauss1)

abbrev gauss3 : Measure (Fin 3 → ℝ) := gaussPi 3

abbrev gauss9 : Measure Conf9 := gaussPi 9

instance : IsProbabilityMeasure gauss1 := by unfold gauss1; infer_instance
instance (n : ℕ) : IsProbabilityMeasure (gaussPi n) := by unfold gaussPi; infer_instance

private lemma exp_neg_half_sq_poly_integrable (m : ℕ) :
    Integrable (fun x : ℝ => |x| ^ m * Real.exp (-x ^ 2 / 2)) volume := by
  have hdom : Integrable (fun x : ℝ => (1 + (4 : ℝ) ^ m * (Nat.factorial m : ℝ)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpow : |x| ^ m ≤ 1 + |x| ^ (2 * m) := by
    by_cases hx : |x| ≤ 1
    · have : |x| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg x) hx
      linarith [pow_nonneg (abs_nonneg x) (2 * m)]
    · push Not at hx
      have : |x| ^ m ≤ |x| ^ (2 * m) := pow_le_pow_right₀ hx.le (by omega)
      linarith
  have hexp_ge : (x ^ 2 / 4) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (x ^ 2 / 4) := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 4) (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    exact le_trans (Finset.single_le_sum (f := fun i : ℕ => (x ^ 2 / 4) ^ i / (Nat.factorial i : ℝ))
      (fun k _ => div_nonneg (pow_nonneg (by positivity) k) (Nat.cast_nonneg _)) hmem) hsum
  have h2m : |x| ^ (2 * m) * Real.exp (-x ^ 2 / 4) ≤ (4 : ℝ) ^ m * (Nat.factorial m : ℝ) := by
    have hsq : |x| ^ (2 * m) = (4 : ℝ) ^ m * (x ^ 2 / 4) ^ m := by
      rw [pow_mul, sq_abs, ← mul_pow]; congr 1; ring
    rw [hsq]
    have h1 : (x ^ 2 / 4) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp (x ^ 2 / 4) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ))).mp hexp_ge
      linarith
    have h2 : (x ^ 2 / 4) ^ m * Real.exp (-x ^ 2 / 4) ≤ (Nat.factorial m : ℝ) := by
      calc (x ^ 2 / 4) ^ m * Real.exp (-x ^ 2 / 4)
          ≤ ((Nat.factorial m : ℝ) * Real.exp (x ^ 2 / 4)) * Real.exp (-x ^ 2 / 4) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = (Nat.factorial m : ℝ) * (Real.exp (x ^ 2 / 4) * Real.exp (-x ^ 2 / 4)) := by ring
        _ = (Nat.factorial m : ℝ) := by
            rw [← Real.exp_add, show x ^ 2 / 4 + -x ^ 2 / 4 = 0 by ring, Real.exp_zero, mul_one]
    calc (4 : ℝ) ^ m * (x ^ 2 / 4) ^ m * Real.exp (-x ^ 2 / 4)
        = (4 : ℝ) ^ m * ((x ^ 2 / 4) ^ m * Real.exp (-x ^ 2 / 4)) := by ring
      _ ≤ (4 : ℝ) ^ m * (Nat.factorial m : ℝ) := by gcongr
  have hsplit : Real.exp (-x ^ 2 / 2) = Real.exp (-x ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hle1 : Real.exp (-x ^ 2 / 4) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  rw [hsplit]
  calc |x| ^ m * (Real.exp (-x ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2))
      ≤ (1 + |x| ^ (2 * m)) * (Real.exp (-x ^ 2 / 4) * Real.exp (-(1 / 4 : ℝ) * x ^ 2)) := by
        gcongr
    _ = (Real.exp (-x ^ 2 / 4) + |x| ^ (2 * m) * Real.exp (-x ^ 2 / 4)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by ring
    _ ≤ (1 + (4 : ℝ) ^ m * (Nat.factorial m : ℝ)) * Real.exp (-(1 / 4 : ℝ) * x ^ 2) := by
        gcongr

lemma gauss1_integrable_abs_pow (m : ℕ) : Integrable (fun x : ℝ => |x| ^ m) gauss1 := by
  unfold gauss1
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
    (ae_of_all _ fun _ => gaussianPDF_lt_top)]
  have hpdf : ∀ x : ℝ, (gaussianPDF 0 1 x).toReal = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := fun x => by
    rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
  have heq : (fun x : ℝ => |x| ^ m * (gaussianPDF 0 1 x).toReal) =
      fun x : ℝ => (Real.sqrt (2 * Real.pi))⁻¹ * (|x| ^ m * Real.exp (-x ^ 2 / 2)) := by
    funext x; rw [hpdf]; ring
  rw [heq]
  exact (exp_neg_half_sq_poly_integrable m).const_mul _

def PolyGrowth {n : ℕ} (f : (Fin n → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ Y : Fin n → ℝ, |f Y| ≤ C * (1 + ‖Y‖ ^ M)

lemma polyGrowth_const {n : ℕ} (c : ℝ) : PolyGrowth (fun _ : Fin n → ℝ => c) :=
  ⟨continuous_const, |c|, abs_nonneg c, 0, fun _ => by norm_num; linarith [abs_nonneg c]⟩

lemma polyGrowth_coord {n : ℕ} (k : Fin n) : PolyGrowth (fun Y : Fin n → ℝ => Y k) :=
  ⟨continuous_apply k, 1, by norm_num, 1, fun Y => by
    have hle : |Y k| ≤ ‖Y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm Y k
    simp only [pow_one, one_mul]; linarith⟩

lemma polyGrowth_neg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun Y => -f Y) := by
  rcases hf with ⟨hfc, C, hC, M, hbd⟩
  exact ⟨hfc.neg, C, hC, M, fun Y => by simpa [abs_neg] using hbd Y⟩

lemma polyGrowth_add {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun Y => f Y + g Y) := by
  rcases hf with ⟨hfc, C1, hC1, M1, h1⟩
  rcases hg with ⟨hgc, C2, hC2, M2, h2⟩
  refine ⟨hfc.add hgc, 2 * (C1 + C2), by linarith, max M1 M2, fun Y => ?_⟩
  have hpow : ∀ m ≤ max M1 M2, ‖Y‖ ^ m ≤ 1 + ‖Y‖ ^ max M1 M2 := fun m hm => by
    by_cases hy : ‖Y‖ ≤ 1
    · linarith [pow_le_one₀ (norm_nonneg Y) hy (n := m), pow_nonneg (norm_nonneg Y) (max M1 M2)]
    · push Not at hy
      linarith [pow_le_pow_right₀ hy.le hm]
  have h1' : 1 + ‖Y‖ ^ M1 ≤ 2 * (1 + ‖Y‖ ^ max M1 M2) := by
    linarith [hpow M1 (le_max_left _ _), pow_nonneg (norm_nonneg Y) (max M1 M2)]
  have h2' : 1 + ‖Y‖ ^ M2 ≤ 2 * (1 + ‖Y‖ ^ max M1 M2) := by
    linarith [hpow M2 (le_max_right _ _), pow_nonneg (norm_nonneg Y) (max M1 M2)]
  calc |f Y + g Y| ≤ |f Y| + |g Y| := abs_add_le _ _
    _ ≤ C1 * (1 + ‖Y‖ ^ M1) + C2 * (1 + ‖Y‖ ^ M2) := add_le_add (h1 Y) (h2 Y)
    _ ≤ C1 * (2 * (1 + ‖Y‖ ^ max M1 M2)) + C2 * (2 * (1 + ‖Y‖ ^ max M1 M2)) := by gcongr
    _ = 2 * (C1 + C2) * (1 + ‖Y‖ ^ max M1 M2) := by ring

lemma polyGrowth_sub {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun Y => f Y - g Y) := by
  simpa [sub_eq_add_neg] using polyGrowth_add hf (polyGrowth_neg hg)

lemma polyGrowth_mul {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) (hg : PolyGrowth g) :
    PolyGrowth (fun Y => f Y * g Y) := by
  rcases hf with ⟨hfc, C1, hC1, M1, h1⟩
  rcases hg with ⟨hgc, C2, hC2, M2, h2⟩
  refine ⟨hfc.mul hgc, 3 * (C1 * C2), by positivity, M1 + M2, fun Y => ?_⟩
  have hpow : ∀ m ≤ M1 + M2, ‖Y‖ ^ m ≤ 1 + ‖Y‖ ^ (M1 + M2) := fun m hm => by
    by_cases hy : ‖Y‖ ≤ 1
    · linarith [pow_le_one₀ (norm_nonneg Y) hy (n := m), pow_nonneg (norm_nonneg Y) (M1 + M2)]
    · push Not at hy
      linarith [pow_le_pow_right₀ hy.le hm]
  have hprod : (1 + ‖Y‖ ^ M1) * (1 + ‖Y‖ ^ M2) ≤ 3 * (1 + ‖Y‖ ^ (M1 + M2)) := by
    have h1' := hpow M1 (Nat.le_add_right M1 M2)
    have h2' := hpow M2 (Nat.le_add_left M2 M1)
    have heq : ‖Y‖ ^ M1 * ‖Y‖ ^ M2 = ‖Y‖ ^ (M1 + M2) := (pow_add ‖Y‖ M1 M2).symm
    nlinarith
  calc |f Y * g Y| = |f Y| * |g Y| := abs_mul _ _
    _ ≤ (C1 * (1 + ‖Y‖ ^ M1)) * (C2 * (1 + ‖Y‖ ^ M2)) :=
        mul_le_mul (h1 Y) (h2 Y) (abs_nonneg _) (by positivity)
    _ = (C1 * C2) * ((1 + ‖Y‖ ^ M1) * (1 + ‖Y‖ ^ M2)) := by ring
    _ ≤ (C1 * C2) * (3 * (1 + ‖Y‖ ^ (M1 + M2))) := mul_le_mul_of_nonneg_left hprod (by positivity)
    _ = 3 * (C1 * C2) * (1 + ‖Y‖ ^ (M1 + M2)) := by ring

lemma polyGrowth_const_mul {n : ℕ} (c : ℝ) {f : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) :
    PolyGrowth (fun Y => c * f Y) :=
  polyGrowth_mul (polyGrowth_const c) hf

lemma polyGrowth_pow {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) (m : ℕ) :
    PolyGrowth (fun Y => (f Y) ^ m) := by
  induction m with
  | zero => simpa using polyGrowth_const (n := n) 1
  | succ m ih =>
    simpa [pow_succ] using polyGrowth_mul ih hf

lemma polyGrowth_congr {n : ℕ} {f g : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) (h : ∀ Y, f Y = g Y) :
    PolyGrowth g := by
  rwa [show g = f from funext fun Y => (h Y).symm]

lemma PolyGrowth.integrable {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : PolyGrowth f) :
    Integrable f (gaussPi n) := by
  rcases hf with ⟨hfc, C, hC, M, hbd⟩
  have hterm : ∀ k : Fin n, Integrable (fun Y : Fin n → ℝ => |Y k| ^ M) (gaussPi n) := fun k => by
    have hp := Integrable.fintype_prod (μ := fun _ : Fin n => gauss1)
      (f := fun j (x : ℝ) => if j = k then |x| ^ M else (1 : ℝ)) fun j => by
        by_cases hjk : j = k
        · simp only [hjk, ↓reduceIte]; exact gauss1_integrable_abs_pow M
        · simp only [hjk, ↓reduceIte]; exact integrable_const 1
    refine hp.congr (ae_of_all _ fun Y => ?_)
    simp [Finset.prod_ite_eq']
  have hdom : Integrable (fun Y : Fin n → ℝ => C * (2 + ∑ k : Fin n, |Y k| ^ M)) (gaussPi n) :=
    ((integrable_const (2 : ℝ)).fun_add (integrable_finsetSum _ fun k _ => hterm k)).const_mul C
  refine hdom.mono' hfc.aestronglyMeasurable (ae_of_all _ fun Y => ?_)
  rw [Real.norm_eq_abs]
  have hnorm_le : ‖Y‖ ^ M ≤ 1 + ∑ k : Fin n, |Y k| ^ M := by
    cases n with
    | zero =>
      have : ‖Y‖ = 0 := by simp [Pi.norm_def]
      rw [this]
      cases M with
      | zero => norm_num
      | succ m => rw [zero_pow (Nat.succ_ne_zero m)]; norm_num
    | succ m =>
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin (m + 1))))
        Finset.univ_nonempty (fun k => ‖Y k‖₊)
      have hnorm_eq : ‖Y‖ = |Y k₀| := by
        rw [Pi.norm_def, hk₀]; exact Real.norm_eq_abs (Y k₀)
      have hsum_le : |Y k₀| ^ M ≤ ∑ k : Fin (m + 1), |Y k| ^ M :=
        Finset.single_le_sum (f := fun k : Fin (m + 1) => |Y k| ^ M)
          (fun k _ => pow_nonneg (abs_nonneg _) M) (Finset.mem_univ k₀)
      rw [hnorm_eq]; linarith
  calc |f Y| ≤ C * (1 + ‖Y‖ ^ M) := hbd Y
    _ ≤ C * (2 + ∑ k : Fin n, |Y k| ^ M) := mul_le_mul_of_nonneg_left (by linarith) hC

theorem gauss1_ibp {f f' : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f gauss1) (hxf : Integrable (fun x => x * f x) gauss1)
    (hf' : Integrable f' gauss1) :
    ∫ x, x * f x ∂gauss1 = ∫ x, f' x ∂gauss1 := by
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 1 x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2) := fun x => by
    rw [gaussianPDFReal_def]; simp only [sub_zero, NNReal.coe_one, mul_one]
  have hto_vol : ∀ g : ℝ → ℝ, Integrable g gauss1 → Integrable (fun x => gaussianPDFReal 0 1 x * g x) volume :=
    fun g hg => by
      unfold gauss1 at hg
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hg
      refine hg.congr (ae_of_all _ fun x => ?_)
      dsimp only
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)]; ring
  let g : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * f x
  let g' : ℝ → ℝ := fun x => gaussianPDFReal 0 1 x * (f' x - x * f x)
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x => by
    have hp : HasDerivAt (gaussianPDFReal 0 1) (-x * gaussianPDFReal 0 1 x) x := by
      have heq : gaussianPDFReal 0 1 = fun t => (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := funext hpdf
      rw [heq]
      have harg : HasDerivAt (fun t : ℝ => -t ^ 2 / 2) (-x) x := by
        convert (((hasDerivAt_pow 2 x).neg).div_const 2) using 1; ring
      convert (harg.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹) using 1
      ring
    convert hp.fun_mul (hd x) using 1
    dsimp only [g']; ring
  have hg_int : Integrable g volume := hto_vol f hf
  have hg'_int : Integrable g' volume := by
    have : g' = fun x => gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x) := by
      funext x; dsimp only [g']; ring
    rw [this]
    exact (hto_vol f' hf').sub (hto_vol _ hxf)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hg_deriv hg'_int hg_int
  have hsplit : ∫ x, g' x =
      (∫ x, gaussianPDFReal 0 1 x * f' x) - (∫ x, gaussianPDFReal 0 1 x * (x * f x)) := by
    have : g' = fun x => gaussianPDFReal 0 1 x * f' x - gaussianPDFReal 0 1 x * (x * f x) := by
      funext x; dsimp only [g']; ring
    rw [this, integral_sub (hto_vol f' hf') (hto_vol _ hxf)]
  rw [gauss1, integral_gaussianReal_eq_integral_smul one_ne_zero,
    integral_gaussianReal_eq_integral_smul one_ne_zero]
  simp only [smul_eq_mul]
  linarith

theorem gaussPi_ibp {n : ℕ} (k : Fin (n + 1)) {F F' : (Fin (n + 1) → ℝ) → ℝ}
    (hd : ∀ Y, HasDerivAt (fun t : ℝ => F (Function.update Y k t)) (F' Y) (Y k))
    (hF : Integrable F (gaussPi (n + 1)))
    (hYF : Integrable (fun Y => Y k * F Y) (gaussPi (n + 1)))
    (hF' : Integrable F' (gaussPi (n + 1))) :
    ∫ Y, Y k * F Y ∂(gaussPi (n + 1)) = ∫ Y, F' Y ∂(gaussPi (n + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have hmp : MeasurePreserving e.symm (gauss1.prod (gaussPi n)) (gaussPi (n + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => gauss1) k).symm
  let G : ℝ × (Fin n → ℝ) → ℝ := fun p => F (e.symm p)
  let XG : ℝ × (Fin n → ℝ) → ℝ := fun p => p.1 * F (e.symm p)
  let G' : ℝ × (Fin n → ℝ) → ℝ := fun p => F' (e.symm p)
  have hG_int : Integrable G (gauss1.prod (gaussPi n)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF
  have hXG_int : Integrable XG (gauss1.prod (gaussPi n)) := by
    have h1 : Integrable (fun p : ℝ × (Fin n → ℝ) => (e.symm p) k * F (e.symm p)) (gauss1.prod (gaussPi n)) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hYF
    refine h1.congr (ae_of_all _ fun ⟨t, y⟩ => ?_)
    simp [XG, e, piFinSuccAbove_symm_apply_self]
  have hG'_int : Integrable G' (gauss1.prod (gaussPi n)) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF'
  have hlhs : ∫ Y, Y k * F Y ∂(gaussPi (n + 1)) =
      ∫ y : Fin n → ℝ, (∫ t : ℝ, t * G (t, y) ∂gauss1) ∂(gaussPi n) := by
    rw [← hmp.integral_comp e.symm.measurableEmbedding (fun Y => Y k * F Y)]
    have heq : (fun p : ℝ × (Fin n → ℝ) => (e.symm p) k * F (e.symm p)) = XG := by
      funext ⟨t, y⟩; simp [XG, e, piFinSuccAbove_symm_apply_self]
    rw [heq]
    exact integral_prod_symm XG hXG_int
  have hrhs : ∫ Y, F' Y ∂(gaussPi (n + 1)) =
      ∫ y : Fin n → ℝ, (∫ t : ℝ, G' (t, y) ∂gauss1) ∂(gaussPi n) := by
    rw [← hmp.integral_comp e.symm.measurableEmbedding F']
    exact integral_prod_symm G' hG'_int
  rw [hlhs, hrhs]
  have hae1 : ∀ᵐ y ∂(gaussPi n), Integrable (fun t : ℝ => G (t, y)) gauss1 :=
    ((integrable_prod_iff' hG_int.aestronglyMeasurable).mp hG_int).1
  have hae2 : ∀ᵐ y ∂(gaussPi n), Integrable (fun t : ℝ => t * G (t, y)) gauss1 :=
    ((integrable_prod_iff' hXG_int.aestronglyMeasurable).mp hXG_int).1
  have hae3 : ∀ᵐ y ∂(gaussPi n), Integrable (fun t : ℝ => G' (t, y)) gauss1 :=
    ((integrable_prod_iff' hG'_int.aestronglyMeasurable).mp hG'_int).1
  refine integral_congr_ae ?_
  filter_upwards [hae1, hae2, hae3] with y hyG hyXG hyG'
  refine gauss1_ibp (fun t => ?_) hyG hyXG hyG'
  have h1 : HasDerivAt (fun s : ℝ => F (Function.update (e.symm (t, y)) k s))
      (G' (t, y)) (e.symm (t, y) k) := hd (e.symm (t, y))
  have hk : e.symm (t, y) k = t := piFinSuccAbove_symm_apply_self k t y
  have hup : (fun s : ℝ => F (Function.update (e.symm (t, y)) k s)) = fun s => G (s, y) := by
    funext s; exact congrArg F (piFinSuccAbove_symm_update k t s y)
  rw [hk, hup] at h1
  exact h1

theorem gaussPi_radial_ibp {n : ℕ} {G : (Fin (n + 1) → ℝ) → ℝ}
    {G' : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ} (d : ℝ)
    (hd : ∀ k Y, HasDerivAt (fun t : ℝ => G (Function.update Y k t)) (G' k Y) (Y k))
    (heuler : ∀ Y, ∑ k : Fin (n + 1), Y k * G' k Y = d * G Y)
    (hG : PolyGrowth G) (hG' : ∀ k, PolyGrowth (G' k)) :
    ∫ Y, (∑ k : Fin (n + 1), (Y k) ^ 2) * G Y ∂(gaussPi (n + 1)) =
      (((n + 1 : ℕ) : ℝ) + d) * ∫ Y, G Y ∂(gaussPi (n + 1)) := by
  have hterm : ∀ k : Fin (n + 1),
      ∫ Y, (Y k) ^ 2 * G Y ∂(gaussPi (n + 1)) =
        (∫ Y, G Y ∂(gaussPi (n + 1))) + (∫ Y, Y k * G' k Y ∂(gaussPi (n + 1))) := fun k => by
    have hibp := gaussPi_ibp k (F := fun Y => Y k * G Y)
      (F' := fun Y => G Y + Y k * G' k Y)
      (fun Y => by
        have h1 : HasDerivAt (fun t : ℝ => (Function.update Y k t) k) 1 (Y k) := by
          simpa [Function.update_self] using hasDerivAt_id' (Y k)
        convert h1.fun_mul (hd k Y) using 1
        simp only [Function.update_eq_self, one_mul])
      (polyGrowth_mul (polyGrowth_coord k) hG).integrable
      (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_mul (polyGrowth_coord k) hG)).integrable
      (polyGrowth_add hG (polyGrowth_mul (polyGrowth_coord k) (hG' k))).integrable
    have hlhs : (fun Y : Fin (n + 1) → ℝ => Y k * (Y k * G Y)) = fun Y => (Y k) ^ 2 * G Y := by
      funext Y; ring
    rw [hlhs] at hibp
    rw [hibp, integral_add hG.integrable (polyGrowth_mul (polyGrowth_coord k) (hG' k)).integrable]
  have hsum_lhs : ∫ Y, (∑ k : Fin (n + 1), (Y k) ^ 2) * G Y ∂(gaussPi (n + 1)) =
      ∑ k : Fin (n + 1), ∫ Y, (Y k) ^ 2 * G Y ∂(gaussPi (n + 1)) := by
    have heq : (fun Y : Fin (n + 1) → ℝ => (∑ k : Fin (n + 1), (Y k) ^ 2) * G Y) =
        fun Y => ∑ k : Fin (n + 1), (Y k) ^ 2 * G Y := by funext Y; rw [Finset.sum_mul]
    rw [heq, integral_finsetSum _ fun k _ => (polyGrowth_mul (polyGrowth_pow (polyGrowth_coord k) 2) hG).integrable]
  rw [hsum_lhs]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← integral_finsetSum _ fun k _ => (polyGrowth_mul (polyGrowth_coord k) (hG' k)).integrable]
  simp_rw [heuler]
  rw [integral_const_mul]
  ring

private lemma polyGrowth_dot3 (a : Fin 3 → ℝ) : PolyGrowth (fun v : Fin 3 → ℝ => dot3 a v) := by
  unfold dot3
  exact polyGrowth_add (polyGrowth_add (polyGrowth_const_mul _ (polyGrowth_coord 0))
    (polyGrowth_const_mul _ (polyGrowth_coord 1))) (polyGrowth_const_mul _ (polyGrowth_coord 2))

private lemma polyGrowth_normSq3 : PolyGrowth (fun v : Fin 3 → ℝ => normSq3 v) := by
  unfold normSq3 dot3
  exact polyGrowth_add (polyGrowth_add (polyGrowth_mul (polyGrowth_coord 0) (polyGrowth_coord 0))
    (polyGrowth_mul (polyGrowth_coord 1) (polyGrowth_coord 1)))
    (polyGrowth_mul (polyGrowth_coord 2) (polyGrowth_coord 2))

private lemma dot3_hasDerivAt (a v : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => dot3 a (Function.update v k t)) (a k) (v k) := by
  fin_cases k
  · have hfun : (fun t : ℝ => dot3 a (Function.update v 0 t)) = fun t => a 0 * t + a 1 * v 1 + a 2 * v 2 := by
      funext t; simp [dot3]
    change HasDerivAt (fun t : ℝ => dot3 a (Function.update v 0 t)) (a 0) (v 0)
    rw [hfun]
    convert (((hasDerivAt_id' (v 0)).const_mul (a 0)).add_const (a 1 * v 1)).add_const (a 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => dot3 a (Function.update v 1 t)) = fun t => a 0 * v 0 + a 1 * t + a 2 * v 2 := by
      funext t; simp [dot3]
    change HasDerivAt (fun t : ℝ => dot3 a (Function.update v 1 t)) (a 1) (v 1)
    rw [hfun]
    convert ((hasDerivAt_const (v 1) (a 0 * v 0)).fun_add ((hasDerivAt_id' (v 1)).const_mul (a 1))).add_const (a 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => dot3 a (Function.update v 2 t)) = fun t => a 0 * v 0 + a 1 * v 1 + a 2 * t := by
      funext t; simp [dot3]
    change HasDerivAt (fun t : ℝ => dot3 a (Function.update v 2 t)) (a 2) (v 2)
    rw [hfun]
    convert (hasDerivAt_const (v 2) (a 0 * v 0 + a 1 * v 1)).fun_add ((hasDerivAt_id' (v 2)).const_mul (a 2)) using 1
    ring

private lemma normSq3_hasDerivAt (v : Fin 3 → ℝ) (k : Fin 3) :
    HasDerivAt (fun t : ℝ => normSq3 (Function.update v k t)) (2 * v k) (v k) := by
  fin_cases k
  · have hfun : (fun t : ℝ => normSq3 (Function.update v 0 t)) = fun t => t * t + v 1 * v 1 + v 2 * v 2 := by
      funext t; simp [normSq3, dot3]
    change HasDerivAt (fun t : ℝ => normSq3 (Function.update v 0 t)) (2 * v 0) (v 0)
    rw [hfun]
    convert (((hasDerivAt_id' (v 0)).fun_mul (hasDerivAt_id' (v 0))).add_const (v 1 * v 1)).add_const (v 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => normSq3 (Function.update v 1 t)) = fun t => v 0 * v 0 + t * t + v 2 * v 2 := by
      funext t; simp [normSq3, dot3]
    change HasDerivAt (fun t : ℝ => normSq3 (Function.update v 1 t)) (2 * v 1) (v 1)
    rw [hfun]
    convert ((hasDerivAt_const (v 1) (v 0 * v 0)).fun_add
      ((hasDerivAt_id' (v 1)).fun_mul (hasDerivAt_id' (v 1)))).add_const (v 2 * v 2) using 1
    ring
  · have hfun : (fun t : ℝ => normSq3 (Function.update v 2 t)) = fun t => v 0 * v 0 + v 1 * v 1 + t * t := by
      funext t; simp [normSq3, dot3]
    change HasDerivAt (fun t : ℝ => normSq3 (Function.update v 2 t)) (2 * v 2) (v 2)
    rw [hfun]
    convert (hasDerivAt_const (v 2) (v 0 * v 0 + v 1 * v 1)).fun_add
      ((hasDerivAt_id' (v 2)).fun_mul (hasDerivAt_id' (v 2))) using 1
    ring

private lemma gauss3_dot_ibp (a : Fin 3 → ℝ) {F : (Fin 3 → ℝ) → ℝ} {F' : Fin 3 → (Fin 3 → ℝ) → ℝ}
    (hd : ∀ k v, HasDerivAt (fun t : ℝ => F (Function.update v k t)) (F' k v) (v k))
    (hF : PolyGrowth F) (hF' : ∀ k, PolyGrowth (F' k)) :
    ∫ v, dot3 a v * F v ∂gauss3 = ∑ k : Fin 3, a k * ∫ v, F' k v ∂gauss3 := by
  have hsplit : (fun v : Fin 3 → ℝ => dot3 a v * F v) =
      fun v => ∑ k : Fin 3, a k * (v k * F v) := by
    funext v; rw [Fin.sum_univ_three]; unfold dot3; ring
  rw [hsplit, integral_finsetSum _ fun k _ =>
    (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_coord k) hF)).integrable]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul, gaussPi_ibp k (hd k) hF.integrable
    (polyGrowth_mul (polyGrowth_coord k) hF).integrable (hF' k).integrable]

lemma gauss3_dot_mul_dot (a b : Fin 3 → ℝ) :
    ∫ v, dot3 a v * dot3 b v ∂gauss3 = dot3 a b := by
  rw [gauss3_dot_ibp a (fun k v => dot3_hasDerivAt b v k) (polyGrowth_dot3 b)
    (fun k => polyGrowth_const (b k))]
  simp only [integral_const, probReal_univ, one_smul, Fin.sum_univ_three]
  unfold dot3; ring

lemma gauss3_dot_sq (a : Fin 3 → ℝ) :
    ∫ v, (dot3 a v) ^ 2 ∂gauss3 = normSq3 a := by
  simpa [sq, normSq3] using gauss3_dot_mul_dot a a

lemma gauss3_dot_pow4 (a : Fin 3 → ℝ) :
    ∫ v, (dot3 a v) ^ 4 ∂gauss3 = 3 * (normSq3 a) ^ 2 := by
  have heq : (fun v : Fin 3 → ℝ => (dot3 a v) ^ 4) = fun v => dot3 a v * (dot3 a v) ^ 3 := by
    funext v; ring
  rw [heq, gauss3_dot_ibp a (F' := fun k v => (3 * a k) * (dot3 a v) ^ 2)
    (fun k v => by
      convert (dot3_hasDerivAt a v k).pow 3 using 1
      rw [Function.update_eq_self]; norm_num; ring)
    (polyGrowth_pow (polyGrowth_dot3 a) 3)
    (fun k => polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3 a) 2))]
  simp_rw [integral_const_mul, gauss3_dot_sq]
  rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring

lemma gauss3_dot_pow6 (a : Fin 3 → ℝ) :
    ∫ v, (dot3 a v) ^ 6 ∂gauss3 = 15 * (normSq3 a) ^ 3 := by
  have heq : (fun v : Fin 3 → ℝ => (dot3 a v) ^ 6) = fun v => dot3 a v * (dot3 a v) ^ 5 := by
    funext v; ring
  rw [heq, gauss3_dot_ibp a (F' := fun k v => (5 * a k) * (dot3 a v) ^ 4)
    (fun k v => by
      convert (dot3_hasDerivAt a v k).pow 5 using 1
      rw [Function.update_eq_self]; norm_num; ring)
    (polyGrowth_pow (polyGrowth_dot3 a) 5)
    (fun k => polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3 a) 4))]
  simp_rw [integral_const_mul, gauss3_dot_pow4]
  rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring

lemma gauss3_dot_sq_mul_dot_sq (a b : Fin 3 → ℝ) :
    ∫ v, (dot3 a v) ^ 2 * (dot3 b v) ^ 2 ∂gauss3 =
      normSq3 a * normSq3 b + 2 * (dot3 a b) ^ 2 := by
  have heq : (fun v : Fin 3 → ℝ => (dot3 a v) ^ 2 * (dot3 b v) ^ 2) =
      fun v => dot3 a v * (dot3 a v * (dot3 b v) ^ 2) := by funext v; ring
  rw [heq, gauss3_dot_ibp a (F' := fun k v => a k * (dot3 b v) ^ 2 + (2 * b k) * (dot3 a v * dot3 b v))
    (fun k v => by
      have h1 := dot3_hasDerivAt a v k
      have h2 : HasDerivAt (fun t : ℝ => (dot3 b (Function.update v k t)) ^ 2)
          (2 * b k * dot3 b v) (v k) := by
        convert (dot3_hasDerivAt b v k).pow 2 using 1
        rw [Function.update_eq_self]; norm_num; ring
      convert h1.fun_mul h2 using 1
      rw [Function.update_eq_self]; ring)
    (polyGrowth_mul (polyGrowth_dot3 a) (polyGrowth_pow (polyGrowth_dot3 b) 2))
    (fun k => polyGrowth_add (polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3 b) 2))
      (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_dot3 a) (polyGrowth_dot3 b))))]
  have hterm : ∀ k : Fin 3,
      ∫ v, (a k * (dot3 b v) ^ 2 + (2 * b k) * (dot3 a v * dot3 b v)) ∂gauss3 =
        a k * normSq3 b + 2 * b k * dot3 a b := fun k => by
    rw [integral_add (polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3 b) 2)).integrable
        (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_dot3 a) (polyGrowth_dot3 b))).integrable,
      integral_const_mul, integral_const_mul, gauss3_dot_sq, gauss3_dot_mul_dot]
  simp_rw [hterm]
  rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring

private lemma sum_sq_fin3 (v : Fin 3 → ℝ) : ∑ k : Fin 3, (v k) ^ 2 = normSq3 v := by
  rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring

lemma gauss3_normSq_mul_radial {G : (Fin 3 → ℝ) → ℝ} {G' : Fin 3 → (Fin 3 → ℝ) → ℝ} (d : ℝ)
    (hd : ∀ k v, HasDerivAt (fun t : ℝ => G (Function.update v k t)) (G' k v) (v k))
    (heuler : ∀ v, ∑ k : Fin 3, v k * G' k v = d * G v)
    (hG : PolyGrowth G) (hG' : ∀ k, PolyGrowth (G' k)) :
    ∫ v, normSq3 v * G v ∂gauss3 = (3 + d) * ∫ v, G v ∂gauss3 := by
  simpa [sum_sq_fin3] using gaussPi_radial_ibp d hd heuler hG hG'

lemma gauss3_normSq : ∫ v, normSq3 v ∂gauss3 = 3 := by
  have h := gauss3_normSq_mul_radial (G := fun _ => 1) (G' := fun _ _ => 0) 0
    (fun _ v => hasDerivAt_const _ 1) (fun _ => by simp) (polyGrowth_const 1) (fun _ => polyGrowth_const 0)
  simp only [mul_one, add_zero, integral_const, probReal_univ, one_smul] at h
  exact h

lemma gauss3_normSq_sq : ∫ v, (normSq3 v) ^ 2 ∂gauss3 = 15 := by
  have h := gauss3_normSq_mul_radial (G := normSq3) (G' := fun k v => 2 * v k) 2
    (fun k v => normSq3_hasDerivAt v k)
    (fun v => by rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring)
    polyGrowth_normSq3 (fun k => polyGrowth_const_mul 2 (polyGrowth_coord k))
  have hlhs : (fun v : Fin 3 → ℝ => normSq3 v * normSq3 v) = fun v => (normSq3 v) ^ 2 := by funext v; ring
  rw [hlhs, gauss3_normSq] at h
  linarith

lemma gauss3_normSq_cube : ∫ v, (normSq3 v) ^ 3 ∂gauss3 = 105 := by
  have h := gauss3_normSq_mul_radial (G := fun v => (normSq3 v) ^ 2)
    (G' := fun k v => 4 * v k * normSq3 v) 4
    (fun k v => by
      convert (normSq3_hasDerivAt v k).pow 2 using 1
      rw [Function.update_eq_self]; norm_num; ring)
    (fun v => by rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring)
    (polyGrowth_pow polyGrowth_normSq3 2)
    (fun k => polyGrowth_mul (polyGrowth_const_mul 4 (polyGrowth_coord k)) polyGrowth_normSq3)
  have hlhs : (fun v : Fin 3 → ℝ => normSq3 v * (normSq3 v) ^ 2) = fun v => (normSq3 v) ^ 3 := by funext v; ring
  rw [hlhs, gauss3_normSq_sq] at h
  linarith

lemma gauss3_normSq_mul_dot_sq (a : Fin 3 → ℝ) :
    ∫ v, normSq3 v * (dot3 a v) ^ 2 ∂gauss3 = 5 * normSq3 a := by
  have h := gauss3_normSq_mul_radial (G := fun v => (dot3 a v) ^ 2)
    (G' := fun k v => 2 * a k * dot3 a v) 2
    (fun k v => by
      convert (dot3_hasDerivAt a v k).pow 2 using 1
      rw [Function.update_eq_self]; norm_num; ring)
    (fun v => by rw [Fin.sum_univ_three]; unfold dot3; ring)
    (polyGrowth_pow (polyGrowth_dot3 a) 2)
    (fun k => polyGrowth_const_mul _ (polyGrowth_dot3 a))
  rw [gauss3_dot_sq] at h; linarith

lemma gauss3_normSq_sq_mul_dot_sq (a : Fin 3 → ℝ) :
    ∫ v, (normSq3 v) ^ 2 * (dot3 a v) ^ 2 ∂gauss3 = 35 * normSq3 a := by
  have h := gauss3_normSq_mul_radial (G := fun v => normSq3 v * (dot3 a v) ^ 2)
    (G' := fun k v => 2 * v k * (dot3 a v) ^ 2 + normSq3 v * (2 * a k * dot3 a v)) 4
    (fun k v => by
      have h1 := normSq3_hasDerivAt v k
      have h2 : HasDerivAt (fun t : ℝ => (dot3 a (Function.update v k t)) ^ 2)
          (2 * a k * dot3 a v) (v k) := by
        convert (dot3_hasDerivAt a v k).pow 2 using 1
        rw [Function.update_eq_self]; norm_num; ring
      convert h1.fun_mul h2 using 1
      rw [Function.update_eq_self])
    (fun v => by rw [Fin.sum_univ_three]; unfold normSq3 dot3; ring)
    (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 a) 2))
    (fun k => polyGrowth_add
      (polyGrowth_mul (polyGrowth_const_mul 2 (polyGrowth_coord k)) (polyGrowth_pow (polyGrowth_dot3 a) 2))
      (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_const_mul _ (polyGrowth_dot3 a))))
  have hlhs : (fun v : Fin 3 → ℝ => normSq3 v * (normSq3 v * (dot3 a v) ^ 2)) =
      fun v => (normSq3 v) ^ 2 * (dot3 a v) ^ 2 := by funext v; ring
  rw [hlhs, gauss3_normSq_mul_dot_sq] at h
  linarith

lemma gauss3_normSq_mul_dot_pow4 (a : Fin 3 → ℝ) :
    ∫ v, normSq3 v * (dot3 a v) ^ 4 ∂gauss3 = 21 * (normSq3 a) ^ 2 := by
  have h := gauss3_normSq_mul_radial (G := fun v => (dot3 a v) ^ 4)
    (G' := fun k v => 4 * a k * (dot3 a v) ^ 3) 4
    (fun k v => by
      convert (dot3_hasDerivAt a v k).pow 4 using 1
      rw [Function.update_eq_self]; norm_num; ring)
    (fun v => by rw [Fin.sum_univ_three]; unfold dot3; ring)
    (polyGrowth_pow (polyGrowth_dot3 a) 4)
    (fun k => polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3 a) 3))
  rw [gauss3_dot_pow4] at h; linarith

lemma gauss3_cross_sq (a : Fin 3 → ℝ) :
    ∫ v, normSq3 (cross3 a v) ∂gauss3 = 2 * normSq3 a := by
  simp_rw [normSq3_cross3_eq]
  rw [integral_sub (polyGrowth_const_mul _ polyGrowth_normSq3).integrable
      (polyGrowth_pow (polyGrowth_dot3 a) 2).integrable,
    integral_const_mul, gauss3_normSq, gauss3_dot_sq]
  ring

lemma gauss3_cross_pow4 (a : Fin 3 → ℝ) :
    ∫ v, (normSq3 (cross3 a v)) ^ 2 ∂gauss3 = 8 * (normSq3 a) ^ 2 := by
  have heq : (fun v : Fin 3 → ℝ => (normSq3 (cross3 a v)) ^ 2) =
      fun v => (normSq3 a) ^ 2 * (normSq3 v) ^ 2 - (2 * normSq3 a) * (normSq3 v * (dot3 a v) ^ 2) +
        (dot3 a v) ^ 4 := by
    funext v; rw [normSq3_cross3_eq]; ring
  rw [heq,
    integral_add ((polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 2)).integrable.sub'
        (polyGrowth_const_mul _ (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 a) 2))).integrable)
      (polyGrowth_pow (polyGrowth_dot3 a) 4).integrable,
    integral_sub (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 2)).integrable
      (polyGrowth_const_mul _ (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 a) 2))).integrable,
    integral_const_mul, integral_const_mul,
    gauss3_normSq_sq, gauss3_normSq_mul_dot_sq, gauss3_dot_pow4]
  ring

lemma gauss3_cross_pow6 (a : Fin 3 → ℝ) :
    ∫ v, (normSq3 (cross3 a v)) ^ 3 ∂gauss3 = 48 * (normSq3 a) ^ 3 := by
  have heq : (fun v : Fin 3 → ℝ => (normSq3 (cross3 a v)) ^ 3) =
      fun v => ((normSq3 a) ^ 3 * (normSq3 v) ^ 3 - (3 * (normSq3 a) ^ 2) * ((normSq3 v) ^ 2 * (dot3 a v) ^ 2)) +
        ((3 * normSq3 a) * (normSq3 v * (dot3 a v) ^ 4) - (dot3 a v) ^ 6) := by
    funext v; rw [normSq3_cross3_eq]; ring
  have h1 : Integrable (fun v => (normSq3 a) ^ 3 * (normSq3 v) ^ 3) gauss3 :=
    (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 3)).integrable
  have h2 : Integrable (fun v => (3 * (normSq3 a) ^ 2) * ((normSq3 v) ^ 2 * (dot3 a v) ^ 2)) gauss3 :=
    (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_pow polyGrowth_normSq3 2)
      (polyGrowth_pow (polyGrowth_dot3 a) 2))).integrable
  have h3 : Integrable (fun v => (3 * normSq3 a) * (normSq3 v * (dot3 a v) ^ 4)) gauss3 :=
    (polyGrowth_const_mul _ (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 a) 4))).integrable
  have h4 : Integrable (fun v => (dot3 a v) ^ 6) gauss3 :=
    (polyGrowth_pow (polyGrowth_dot3 a) 6).integrable
  rw [heq, integral_add (h1.sub' h2) (h3.sub' h4), integral_sub h1 h2, integral_sub h3 h4,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gauss3_normSq_cube, gauss3_normSq_sq_mul_dot_sq, gauss3_normSq_mul_dot_pow4, gauss3_dot_pow6]
  ring

lemma gauss3_cross_mul_cross (a b : Fin 3 → ℝ) :
    ∫ v, normSq3 (cross3 a v) * normSq3 (cross3 b v) ∂gauss3 =
      6 * normSq3 a * normSq3 b + 2 * (dot3 a b) ^ 2 := by
  have heq : (fun v : Fin 3 → ℝ => normSq3 (cross3 a v) * normSq3 (cross3 b v)) =
      fun v => ((normSq3 a * normSq3 b) * (normSq3 v) ^ 2 - normSq3 a * (normSq3 v * (dot3 b v) ^ 2)) -
        (normSq3 b * (normSq3 v * (dot3 a v) ^ 2) - (dot3 a v) ^ 2 * (dot3 b v) ^ 2) := by
    funext v; rw [normSq3_cross3_eq, normSq3_cross3_eq]; ring
  have h1 : Integrable (fun v => (normSq3 a * normSq3 b) * (normSq3 v) ^ 2) gauss3 :=
    (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 2)).integrable
  have h2 : Integrable (fun v => normSq3 a * (normSq3 v * (dot3 b v) ^ 2)) gauss3 :=
    (polyGrowth_const_mul _ (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 b) 2))).integrable
  have h3 : Integrable (fun v => normSq3 b * (normSq3 v * (dot3 a v) ^ 2)) gauss3 :=
    (polyGrowth_const_mul _ (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 a) 2))).integrable
  have h4 : Integrable (fun v => (dot3 a v) ^ 2 * (dot3 b v) ^ 2) gauss3 :=
    (polyGrowth_mul (polyGrowth_pow (polyGrowth_dot3 a) 2) (polyGrowth_pow (polyGrowth_dot3 b) 2)).integrable
  rw [heq, integral_sub (h1.sub' h2) (h3.sub' h4), integral_sub h1 h2, integral_sub h3 h4,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gauss3_normSq_sq, gauss3_normSq_mul_dot_sq, gauss3_normSq_mul_dot_sq, gauss3_dot_sq_mul_dot_sq]
  ring

private def split9Equiv : Conf9 ≃ᵐ (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  { toFun := fun Y => (vec3 Y 0, vec3 Y 1, vec3 Y 2)
    invFun := fun p k =>
      if h0 : k.val < 3 then p.1 ⟨k.val, h0⟩
      else if h1 : k.val < 6 then p.2.1 ⟨k.val - 3, by omega⟩
      else p.2.2 ⟨k.val - 6, by omega⟩
    left_inv := fun Y => by
      funext k
      fin_cases k <;> rfl
    right_inv := fun ⟨u, v, w⟩ => by
      ext i <;> fin_cases i <;> rfl
    measurable_toFun := by
      refine Measurable.prodMk (Measurable.of_eval fun a => measurable_pi_apply (idx9 0 a))
        (Measurable.prodMk (Measurable.of_eval fun a => measurable_pi_apply (idx9 1 a))
          (Measurable.of_eval fun a => measurable_pi_apply (idx9 2 a)))
    measurable_invFun := by
      refine Measurable.of_eval fun k => ?_
      fin_cases k <;> dsimp only
      · exact (measurable_pi_apply (0 : Fin 3)).comp measurable_fst
      · exact (measurable_pi_apply (1 : Fin 3)).comp measurable_fst
      · exact (measurable_pi_apply (2 : Fin 3)).comp measurable_fst
      · exact (measurable_pi_apply (0 : Fin 3)).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_pi_apply (1 : Fin 3)).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_pi_apply (2 : Fin 3)).comp (measurable_fst.comp measurable_snd)
      · exact (measurable_pi_apply (0 : Fin 3)).comp (measurable_snd.comp measurable_snd)
      · exact (measurable_pi_apply (1 : Fin 3)).comp (measurable_snd.comp measurable_snd)
      · exact (measurable_pi_apply (2 : Fin 3)).comp (measurable_snd.comp measurable_snd) }

private lemma measurePreserving_split9 :
    MeasurePreserving split9Equiv gauss9 (gauss3.prod (gauss3.prod gauss3)) := by
  refine MeasurePreserving.symm split9Equiv.symm ⟨split9Equiv.symm.measurable, ?_⟩
  symm
  refine Measure.pi_eq fun s _ => ?_
  rw [MeasurableEquiv.map_apply]
  have hpre : split9Equiv.symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun a : Fin 3 => s (idx9 0 a)) ×ˢ
      ((Set.univ.pi fun a : Fin 3 => s (idx9 1 a)) ×ˢ
       (Set.univ.pi fun a : Fin 3 => s (idx9 2 a))) := by
    ext ⟨u, v, w⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun a => ?_, fun a => ?_, fun a => ?_⟩
      · have := h (idx9 0 a); fin_cases a <;> simpa [split9Equiv, idx9] using this
      · have := h (idx9 1 a); fin_cases a <;> simpa [split9Equiv, idx9] using this
      · have := h (idx9 2 a); fin_cases a <;> simpa [split9Equiv, idx9] using this
    · rintro ⟨hu, hv, hw⟩ k
      fin_cases k
      · simpa [split9Equiv, idx9] using hu 0
      · simpa [split9Equiv, idx9] using hu 1
      · simpa [split9Equiv, idx9] using hu 2
      · simpa [split9Equiv, idx9] using hv 0
      · simpa [split9Equiv, idx9] using hv 1
      · simpa [split9Equiv, idx9] using hv 2
      · simpa [split9Equiv, idx9] using hw 0
      · simpa [split9Equiv, idx9] using hw 1
      · simpa [split9Equiv, idx9] using hw 2
  rw [hpre, Measure.prod_prod, Measure.prod_prod, gauss3, gaussPi,
    Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  rw [← Equiv.prod_comp idx9Equiv, Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three, idx9Equiv, Equiv.coe_fn_mk, mul_assoc]

private lemma polyGrowth_vec3 (i a : Fin 3) : PolyGrowth (fun Y : Conf9 => vec3 Y i a) :=
  polyGrowth_coord (idx9 i a)

private lemma polyGrowth_normSq3_vec (i : Fin 3) : PolyGrowth (fun Y : Conf9 => normSq3 (vec3 Y i)) := by
  unfold normSq3 dot3
  exact polyGrowth_add (polyGrowth_add (polyGrowth_mul (polyGrowth_vec3 i 0) (polyGrowth_vec3 i 0))
    (polyGrowth_mul (polyGrowth_vec3 i 1) (polyGrowth_vec3 i 1)))
    (polyGrowth_mul (polyGrowth_vec3 i 2) (polyGrowth_vec3 i 2))

private lemma polyGrowth_cross_sq (i j : Fin 3) :
    PolyGrowth (fun Y : Conf9 => normSq3 (cross3 (vec3 Y i) (vec3 Y j))) := by
  have heq : (fun Y : Conf9 => normSq3 (cross3 (vec3 Y i) (vec3 Y j))) =
      fun Y => normSq3 (vec3 Y i) * normSq3 (vec3 Y j) -
        (vec3 Y i 0 * vec3 Y j 0 + vec3 Y i 1 * vec3 Y j 1 + vec3 Y i 2 * vec3 Y j 2) ^ 2 := by
    funext Y; rw [normSq3_cross3_eq]; rfl
  rw [heq]
  exact polyGrowth_sub (polyGrowth_mul (polyGrowth_normSq3_vec i) (polyGrowth_normSq3_vec j))
    (polyGrowth_pow (polyGrowth_add (polyGrowth_add (polyGrowth_mul (polyGrowth_vec3 i 0) (polyGrowth_vec3 j 0))
      (polyGrowth_mul (polyGrowth_vec3 i 1) (polyGrowth_vec3 j 1)))
      (polyGrowth_mul (polyGrowth_vec3 i 2) (polyGrowth_vec3 j 2))) 2)

lemma polyGrowth_sVal : PolyGrowth sVal :=
  polyGrowth_add (polyGrowth_add (polyGrowth_normSq3_vec 0) (polyGrowth_normSq3_vec 1))
    (polyGrowth_normSq3_vec 2)

lemma polyGrowth_WVal : PolyGrowth WVal :=
  polyGrowth_add (polyGrowth_add (polyGrowth_cross_sq 0 1) (polyGrowth_cross_sq 0 2))
    (polyGrowth_cross_sq 1 2)

private lemma gauss9_integral_triple {f : (Fin 3 → ℝ) → (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ}
    (hf : PolyGrowth (fun Y : Conf9 => f (vec3 Y 0) (vec3 Y 1) (vec3 Y 2))) :
    ∫ Y : Conf9, f (vec3 Y 0) (vec3 Y 1) (vec3 Y 2) ∂gauss9 =
      ∫ u, (∫ v, (∫ w, f u v w ∂gauss3) ∂gauss3) ∂gauss3 := by
  let g : (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℝ := fun p => f p.1 p.2.1 p.2.2
  have hmp := measurePreserving_split9
  have hg_int : Integrable g (gauss3.prod (gauss3.prod gauss3)) :=
    (hmp.integrable_comp_emb split9Equiv.measurableEmbedding).mp hf.integrable
  have h1 : ∫ Y : Conf9, f (vec3 Y 0) (vec3 Y 1) (vec3 Y 2) ∂gauss9 =
      ∫ p, g p ∂(gauss3.prod (gauss3.prod gauss3)) := by
    exact hmp.integral_comp split9Equiv.measurableEmbedding g
  rw [h1, integral_prod g hg_int]
  refine integral_congr_ae ?_
  have hae := ((integrable_prod_iff hg_int.aestronglyMeasurable).mp hg_int).1
  filter_upwards [hae] with u hu
  exact integral_prod (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => f u q.1 q.2) hu

private lemma gauss9_W01 :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) ∂gauss9 = 6 := by
  rw [gauss9_integral_triple (f := fun u v _ => normSq3 (cross3 u v)) (polyGrowth_cross_sq 0 1)]
  simp only [integral_const, probReal_univ, one_smul]
  simp_rw [gauss3_cross_sq, integral_const_mul, gauss3_normSq]; norm_num

private lemma gauss9_W02 :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) ∂gauss9 = 6 := by
  rw [gauss9_integral_triple (f := fun u _ w => normSq3 (cross3 u w)) (polyGrowth_cross_sq 0 2)]
  simp_rw [gauss3_cross_sq]
  simp only [integral_const, probReal_univ, one_smul]
  rw [integral_const_mul, gauss3_normSq]; norm_num

private lemma gauss9_W12 :
    ∫ Y, normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 = 6 := by
  rw [gauss9_integral_triple (f := fun _ v w => normSq3 (cross3 v w)) (polyGrowth_cross_sq 1 2)]
  simp_rw [gauss3_cross_sq, integral_const_mul, gauss3_normSq]
  simp only [integral_const, probReal_univ, one_smul]; norm_num

theorem gauss9_W : ∫ Y, WVal Y ∂gauss9 = 18 := by
  unfold WVal
  rw [integral_add ((polyGrowth_cross_sq 0 1).integrable.fun_add (polyGrowth_cross_sq 0 2).integrable)
      (polyGrowth_cross_sq 1 2).integrable,
    integral_add (polyGrowth_cross_sq 0 1).integrable (polyGrowth_cross_sq 0 2).integrable,
    gauss9_W01, gauss9_W02, gauss9_W12]
  norm_num

private lemma cross3_normSq_comm (u v : Fin 3 → ℝ) :
    normSq3 (cross3 u v) = normSq3 (cross3 v u) := by
  rw [normSq3_cross3_eq, normSq3_cross3_eq]; unfold dot3; ring

private lemma gauss9_W_pair_sq (i j : Fin 3) (hij : i < j) :
    ∫ Y, (normSq3 (cross3 (vec3 Y i) (vec3 Y j))) ^ 2 ∂gauss9 = 120 := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · change ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1))) ^ 2 ∂gauss9 = 120
    rw [gauss9_integral_triple (f := fun u v _ => (normSq3 (cross3 u v)) ^ 2)
      (polyGrowth_pow (polyGrowth_cross_sq 0 1) 2)]
    simp only [integral_const, probReal_univ, one_smul]
    simp_rw [gauss3_cross_pow4, integral_const_mul, gauss3_normSq_sq]; norm_num
  · change ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) ^ 2 ∂gauss9 = 120
    rw [gauss9_integral_triple (f := fun u _ w => (normSq3 (cross3 u w)) ^ 2)
      (polyGrowth_pow (polyGrowth_cross_sq 0 2) 2)]
    simp_rw [gauss3_cross_pow4]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_const_mul, gauss3_normSq_sq]; norm_num
  · change ∫ Y, (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) ^ 2 ∂gauss9 = 120
    rw [gauss9_integral_triple (f := fun _ v w => (normSq3 (cross3 v w)) ^ 2)
      (polyGrowth_pow (polyGrowth_cross_sq 1 2) 2)]
    simp_rw [gauss3_cross_pow4, integral_const_mul, gauss3_normSq_sq]
    simp only [integral_const, probReal_univ, one_smul]; norm_num

private lemma gauss9_W01_W02 :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) ∂gauss9 = 60 := by
  rw [gauss9_integral_triple (f := fun u v w => normSq3 (cross3 u v) * normSq3 (cross3 u w))
    (polyGrowth_mul (polyGrowth_cross_sq 0 1) (polyGrowth_cross_sq 0 2))]
  simp_rw [integral_const_mul, gauss3_cross_sq, integral_mul_const, gauss3_cross_sq]
  have heq : (fun u : Fin 3 → ℝ => (2 * normSq3 u) * (2 * normSq3 u)) = fun u => 4 * (normSq3 u) ^ 2 := by
    funext u; ring
  rw [heq, integral_const_mul, gauss3_normSq_sq]; norm_num

private lemma gauss9_W01_W12 :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 = 60 := by
  rw [gauss9_integral_triple (f := fun u v w => normSq3 (cross3 u v) * normSq3 (cross3 v w))
    (polyGrowth_mul (polyGrowth_cross_sq 0 1) (polyGrowth_cross_sq 1 2))]
  simp_rw [integral_const_mul, gauss3_cross_sq]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ v, normSq3 (cross3 u v) * (2 * normSq3 v) ∂gauss3 = 20 * normSq3 u := fun u => by
    have heq : (fun v : Fin 3 → ℝ => normSq3 (cross3 u v) * (2 * normSq3 v)) =
        fun v => (2 * normSq3 u) * (normSq3 v) ^ 2 - 2 * (normSq3 v * (dot3 u v) ^ 2) := by
      funext v; rw [normSq3_cross3_eq]; ring
    rw [heq, integral_sub (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 2)).integrable
        (polyGrowth_const_mul _ (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 u) 2))).integrable,
      integral_const_mul, integral_const_mul, gauss3_normSq_sq, gauss3_normSq_mul_dot_sq]
    ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq]; norm_num

private lemma gauss9_W02_W12 :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 = 60 := by
  rw [gauss9_integral_triple (f := fun u v w => normSq3 (cross3 u w) * normSq3 (cross3 v w))
    (polyGrowth_mul (polyGrowth_cross_sq 0 2) (polyGrowth_cross_sq 1 2))]
  simp_rw [gauss3_cross_mul_cross]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ v, (6 * normSq3 u * normSq3 v + 2 * (dot3 u v) ^ 2) ∂gauss3 = 20 * normSq3 u := fun u => by
    rw [integral_add (polyGrowth_const_mul _ polyGrowth_normSq3).integrable
        (polyGrowth_const_mul _ (polyGrowth_pow (polyGrowth_dot3 u) 2)).integrable,
      integral_const_mul, integral_const_mul, gauss3_normSq, gauss3_dot_sq]
    ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq]; norm_num

theorem gauss9_W_sq : ∫ Y, (WVal Y) ^ 2 ∂gauss9 = 720 := by
  have heq : (fun Y : Conf9 => (WVal Y) ^ 2) =
      fun Y => ((normSq3 (cross3 (vec3 Y 0) (vec3 Y 1))) ^ 2 +
        (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) ^ 2 +
        (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) ^ 2) +
        (2 * (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) +
         2 * (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) +
         2 * (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)))) := by
    funext Y; unfold WVal; ring
  have i1 := (polyGrowth_pow (polyGrowth_cross_sq 0 1) 2).integrable
  have i2 := (polyGrowth_pow (polyGrowth_cross_sq 0 2) 2).integrable
  have i3 := (polyGrowth_pow (polyGrowth_cross_sq 1 2) 2).integrable
  have i4 := (polyGrowth_const_mul 2 (polyGrowth_mul (polyGrowth_cross_sq 0 1) (polyGrowth_cross_sq 0 2))).integrable
  have i5 := (polyGrowth_const_mul 2 (polyGrowth_mul (polyGrowth_cross_sq 0 1) (polyGrowth_cross_sq 1 2))).integrable
  have i6 := (polyGrowth_const_mul 2 (polyGrowth_mul (polyGrowth_cross_sq 0 2) (polyGrowth_cross_sq 1 2))).integrable
  rw [heq, integral_add ((i1.fun_add i2).fun_add i3) ((i4.fun_add i5).fun_add i6),
    integral_add (i1.fun_add i2) i3, integral_add i1 i2,
    integral_add (i4.fun_add i5) i6, integral_add i4 i5,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gauss9_W_pair_sq 0 1 (by decide), gauss9_W_pair_sq 0 2 (by decide), gauss9_W_pair_sq 1 2 (by decide),
    gauss9_W01_W02, gauss9_W01_W12, gauss9_W02_W12]
  norm_num

private lemma gauss9_W_pair_cube (i j : Fin 3) (hij : i < j) :
    ∫ Y, (normSq3 (cross3 (vec3 Y i) (vec3 Y j))) ^ 3 ∂gauss9 = 5040 := by
  fin_cases i <;> fin_cases j <;> try exact absurd hij (by decide)
  · change ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1))) ^ 3 ∂gauss9 = 5040
    rw [gauss9_integral_triple (f := fun u v _ => (normSq3 (cross3 u v)) ^ 3)
      (polyGrowth_pow (polyGrowth_cross_sq 0 1) 3)]
    simp only [integral_const, probReal_univ, one_smul]
    simp_rw [gauss3_cross_pow6, integral_const_mul, gauss3_normSq_cube]; norm_num
  · change ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) ^ 3 ∂gauss9 = 5040
    rw [gauss9_integral_triple (f := fun u _ w => (normSq3 (cross3 u w)) ^ 3)
      (polyGrowth_pow (polyGrowth_cross_sq 0 2) 3)]
    simp_rw [gauss3_cross_pow6]
    simp only [integral_const, probReal_univ, one_smul]
    rw [integral_const_mul, gauss3_normSq_cube]; norm_num
  · change ∫ Y, (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) ^ 3 ∂gauss9 = 5040
    rw [gauss9_integral_triple (f := fun _ v w => (normSq3 (cross3 v w)) ^ 3)
      (polyGrowth_pow (polyGrowth_cross_sq 1 2) 3)]
    simp_rw [gauss3_cross_pow6, integral_const_mul, gauss3_normSq_cube]
    simp only [integral_const, probReal_univ, one_smul]; norm_num

private lemma gauss3_cross_pow4_mul_normSq (u : Fin 3 → ℝ) :
    ∫ v, (normSq3 (cross3 u v)) ^ 2 * normSq3 v ∂gauss3 = 56 * (normSq3 u) ^ 2 := by
  have heq : (fun v : Fin 3 → ℝ => (normSq3 (cross3 u v)) ^ 2 * normSq3 v) =
      fun v => (normSq3 u) ^ 2 * (normSq3 v) ^ 3 - (2 * normSq3 u) * ((normSq3 v) ^ 2 * (dot3 u v) ^ 2) +
        normSq3 v * (dot3 u v) ^ 4 := by
    funext v; rw [normSq3_cross3_eq]; ring
  rw [heq,
    integral_add ((polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 3)).integrable.sub'
        (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_pow polyGrowth_normSq3 2)
          (polyGrowth_pow (polyGrowth_dot3 u) 2))).integrable)
      (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 u) 4)).integrable,
    integral_sub (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 3)).integrable
      (polyGrowth_const_mul _ (polyGrowth_mul (polyGrowth_pow polyGrowth_normSq3 2)
        (polyGrowth_pow (polyGrowth_dot3 u) 2))).integrable,
    integral_const_mul, integral_const_mul,
    gauss3_normSq_cube, gauss3_normSq_sq_mul_dot_sq, gauss3_normSq_mul_dot_pow4]
  ring

private lemma gauss3_cross_sq_mul_normSq_sq (u : Fin 3 → ℝ) :
    ∫ v, normSq3 (cross3 u v) * (normSq3 v) ^ 2 ∂gauss3 = 70 * normSq3 u := by
  have heq : (fun v : Fin 3 → ℝ => normSq3 (cross3 u v) * (normSq3 v) ^ 2) =
      fun v => normSq3 u * (normSq3 v) ^ 3 - (normSq3 v) ^ 2 * (dot3 u v) ^ 2 := by
    funext v; rw [normSq3_cross3_eq]; ring
  rw [heq, integral_sub (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_normSq3 3)).integrable
      (polyGrowth_mul (polyGrowth_pow polyGrowth_normSq3 2) (polyGrowth_pow (polyGrowth_dot3 u) 2)).integrable,
    integral_const_mul, gauss3_normSq_cube, gauss3_normSq_sq_mul_dot_sq]
  ring

private lemma gauss9_W01_sq_W02 :
    ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1))) ^ 2 * normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) ∂gauss9 = 1680 := by
  rw [gauss9_integral_triple (f := fun u v w => (normSq3 (cross3 u v)) ^ 2 * normSq3 (cross3 u w))
    (polyGrowth_mul (polyGrowth_pow (polyGrowth_cross_sq 0 1) 2) (polyGrowth_cross_sq 0 2))]
  simp_rw [integral_const_mul, gauss3_cross_sq, integral_mul_const, gauss3_cross_pow4]
  have heq : (fun u : Fin 3 → ℝ => (8 * (normSq3 u) ^ 2) * (2 * normSq3 u)) = fun u => 16 * (normSq3 u) ^ 3 := by
    funext u; ring
  rw [heq, integral_const_mul, gauss3_normSq_cube]; norm_num

private lemma gauss9_W01_W02_sq :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) ^ 2 ∂gauss9 = 1680 := by
  rw [gauss9_integral_triple (f := fun u v w => normSq3 (cross3 u v) * (normSq3 (cross3 u w)) ^ 2)
    (polyGrowth_mul (polyGrowth_cross_sq 0 1) (polyGrowth_pow (polyGrowth_cross_sq 0 2) 2))]
  simp_rw [integral_const_mul, gauss3_cross_pow4, integral_mul_const, gauss3_cross_sq]
  have heq : (fun u : Fin 3 → ℝ => (2 * normSq3 u) * (8 * (normSq3 u) ^ 2)) = fun u => 16 * (normSq3 u) ^ 3 := by
    funext u; ring
  rw [heq, integral_const_mul, gauss3_normSq_cube]; norm_num

private lemma gauss9_W01_sq_W12 :
    ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1))) ^ 2 * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 = 1680 := by
  rw [gauss9_integral_triple (f := fun u v w => (normSq3 (cross3 u v)) ^ 2 * normSq3 (cross3 v w))
    (polyGrowth_mul (polyGrowth_pow (polyGrowth_cross_sq 0 1) 2) (polyGrowth_cross_sq 1 2))]
  simp_rw [integral_const_mul, gauss3_cross_sq]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ v, (normSq3 (cross3 u v)) ^ 2 * (2 * normSq3 v) ∂gauss3 = 112 * (normSq3 u) ^ 2 := fun u => by
    have heq : (fun v : Fin 3 → ℝ => (normSq3 (cross3 u v)) ^ 2 * (2 * normSq3 v)) =
        fun v => 2 * ((normSq3 (cross3 u v)) ^ 2 * normSq3 v) := by funext v; ring
    rw [heq, integral_const_mul, gauss3_cross_pow4_mul_normSq]; ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq_sq]; norm_num

private lemma gauss9_W01_W12_sq :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) ^ 2 ∂gauss9 = 1680 := by
  rw [gauss9_integral_triple (f := fun u v w => normSq3 (cross3 u v) * (normSq3 (cross3 v w)) ^ 2)
    (polyGrowth_mul (polyGrowth_cross_sq 0 1) (polyGrowth_pow (polyGrowth_cross_sq 1 2) 2))]
  simp_rw [integral_const_mul, gauss3_cross_pow4]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ v, normSq3 (cross3 u v) * (8 * (normSq3 v) ^ 2) ∂gauss3 = 560 * normSq3 u := fun u => by
    have heq : (fun v : Fin 3 → ℝ => normSq3 (cross3 u v) * (8 * (normSq3 v) ^ 2)) =
        fun v => 8 * (normSq3 (cross3 u v) * (normSq3 v) ^ 2) := by funext v; ring
    rw [heq, integral_const_mul, gauss3_cross_sq_mul_normSq_sq]; ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq]; norm_num

private lemma gauss9_W02_sq_W12 :
    ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) ^ 2 * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 = 1680 := by

  have hswap : ∫ Y, (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))) ^ 2 * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 =
      ∫ u, (∫ w, (normSq3 (cross3 u w)) ^ 2 * (∫ v, normSq3 (cross3 w v) ∂gauss3) ∂gauss3) ∂gauss3 := by
    rw [gauss9_integral_triple (f := fun u v w => (normSq3 (cross3 u w)) ^ 2 * normSq3 (cross3 v w))
      (polyGrowth_mul (polyGrowth_pow (polyGrowth_cross_sq 0 2) 2) (polyGrowth_cross_sq 1 2))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hvw : Integrable (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        (normSq3 (cross3 u q.2)) ^ 2 * normSq3 (cross3 q.1 q.2)) (gauss3.prod gauss3) := by
      have h1 : Integrable (fun v : Fin 3 → ℝ => normSq3 v) gauss3 := polyGrowth_normSq3.integrable
      have h2 : Integrable (fun w : Fin 3 → ℝ => (normSq3 (cross3 u w)) ^ 2 * normSq3 w) gauss3 := by
        have hcw : PolyGrowth (fun w : Fin 3 → ℝ => normSq3 (cross3 u w)) := by
          have : (fun w : Fin 3 → ℝ => normSq3 (cross3 u w)) = fun w => normSq3 u * normSq3 w - (dot3 u w) ^ 2 :=
            funext fun w => normSq3_cross3_eq u w
          rw [this]; exact polyGrowth_sub (polyGrowth_const_mul _ polyGrowth_normSq3)
            (polyGrowth_pow (polyGrowth_dot3 u) 2)
        exact (polyGrowth_mul (polyGrowth_pow hcw 2) polyGrowth_normSq3).integrable
      have hcont : Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
          (normSq3 (cross3 u q.2)) ^ 2 * normSq3 (cross3 q.1 q.2)) := by
        have heq1 : (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => (normSq3 (cross3 u q.2)) ^ 2 * normSq3 (cross3 q.1 q.2)) =
            fun q => (normSq3 u * normSq3 q.2 - (dot3 u q.2) ^ 2) ^ 2 *
              (normSq3 q.1 * normSq3 q.2 - (dot3 q.1 q.2) ^ 2) := by
          funext q; rw [normSq3_cross3_eq, normSq3_cross3_eq]
        rw [heq1]; unfold normSq3 dot3; fun_prop
      refine (h1.smul_prod h2).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun ⟨v, w⟩ => ?_)
      simp only [smul_eq_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (normSq3_nonneg _))]
      have hle : normSq3 (cross3 v w) ≤ normSq3 v * normSq3 w := by
        rw [normSq3_cross3_eq]; linarith [sq_nonneg (dot3 v w)]
      calc (normSq3 (cross3 u w)) ^ 2 * normSq3 (cross3 v w)
          ≤ (normSq3 (cross3 u w)) ^ 2 * (normSq3 v * normSq3 w) :=
            mul_le_mul_of_nonneg_left hle (sq_nonneg _)
        _ = normSq3 v * ((normSq3 (cross3 u w)) ^ 2 * normSq3 w) := by ring
    dsimp only
    rw [← integral_prod _ hvw, integral_prod_symm _ hvw]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun v => cross3_normSq_comm v w)
  rw [hswap]
  simp_rw [gauss3_cross_sq]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ w, (normSq3 (cross3 u w)) ^ 2 * (2 * normSq3 w) ∂gauss3 = 112 * (normSq3 u) ^ 2 := fun u => by
    have heq : (fun w : Fin 3 → ℝ => (normSq3 (cross3 u w)) ^ 2 * (2 * normSq3 w)) =
        fun w => 2 * ((normSq3 (cross3 u w)) ^ 2 * normSq3 w) := by funext w; ring
    rw [heq, integral_const_mul, gauss3_cross_pow4_mul_normSq]; ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq_sq]; norm_num

private lemma gauss9_W02_W12_sq :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) * (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) ^ 2 ∂gauss9 = 1680 := by
  have hswap : ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) * (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) ^ 2 ∂gauss9 =
      ∫ u, (∫ w, normSq3 (cross3 u w) * (∫ v, (normSq3 (cross3 w v)) ^ 2 ∂gauss3) ∂gauss3) ∂gauss3 := by
    rw [gauss9_integral_triple (f := fun u v w => normSq3 (cross3 u w) * (normSq3 (cross3 v w)) ^ 2)
      (polyGrowth_mul (polyGrowth_cross_sq 0 2) (polyGrowth_pow (polyGrowth_cross_sq 1 2) 2))]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hvw : Integrable (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
        normSq3 (cross3 u q.2) * (normSq3 (cross3 q.1 q.2)) ^ 2) (gauss3.prod gauss3) := by
      have h1 : Integrable (fun v : Fin 3 → ℝ => (normSq3 v) ^ 2) gauss3 :=
        (polyGrowth_pow polyGrowth_normSq3 2).integrable
      have h2 : Integrable (fun w : Fin 3 → ℝ => normSq3 (cross3 u w) * (normSq3 w) ^ 2) gauss3 := by
        have hcw : PolyGrowth (fun w : Fin 3 → ℝ => normSq3 (cross3 u w)) := by
          have : (fun w : Fin 3 → ℝ => normSq3 (cross3 u w)) = fun w => normSq3 u * normSq3 w - (dot3 u w) ^ 2 :=
            funext fun w => normSq3_cross3_eq u w
          rw [this]; exact polyGrowth_sub (polyGrowth_const_mul _ polyGrowth_normSq3)
            (polyGrowth_pow (polyGrowth_dot3 u) 2)
        exact (polyGrowth_mul hcw (polyGrowth_pow polyGrowth_normSq3 2)).integrable
      have hcont : Continuous (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) =>
          normSq3 (cross3 u q.2) * (normSq3 (cross3 q.1 q.2)) ^ 2) := by
        have heq1 : (fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => normSq3 (cross3 u q.2) * (normSq3 (cross3 q.1 q.2)) ^ 2) =
            fun q => (normSq3 u * normSq3 q.2 - (dot3 u q.2) ^ 2) *
              (normSq3 q.1 * normSq3 q.2 - (dot3 q.1 q.2) ^ 2) ^ 2 := by
          funext q; rw [normSq3_cross3_eq, normSq3_cross3_eq]
        rw [heq1]; unfold normSq3 dot3; fun_prop
      refine (h1.smul_prod h2).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun ⟨v, w⟩ => ?_)
      simp only [smul_eq_mul]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (normSq3_nonneg _) (sq_nonneg _))]
      have hle : (normSq3 (cross3 v w)) ^ 2 ≤ (normSq3 v) ^ 2 * (normSq3 w) ^ 2 := by
        have h0 : normSq3 (cross3 v w) ≤ normSq3 v * normSq3 w := by
          rw [normSq3_cross3_eq]; linarith [sq_nonneg (dot3 v w)]
        have hsq := pow_le_pow_left₀ (normSq3_nonneg _) h0 2
        simpa [mul_pow] using hsq
      calc normSq3 (cross3 u w) * (normSq3 (cross3 v w)) ^ 2
          ≤ normSq3 (cross3 u w) * ((normSq3 v) ^ 2 * (normSq3 w) ^ 2) :=
            mul_le_mul_of_nonneg_left hle (normSq3_nonneg _)
        _ = (normSq3 v) ^ 2 * (normSq3 (cross3 u w) * (normSq3 w) ^ 2) := by ring
    dsimp only
    rw [← integral_prod _ hvw, integral_prod_symm _ hvw]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [integral_const_mul]
    congr 1; refine integral_congr_ae (ae_of_all _ fun v => by dsimp only; rw [cross3_normSq_comm v w])
  rw [hswap]
  simp_rw [gauss3_cross_pow4]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ w, normSq3 (cross3 u w) * (8 * (normSq3 w) ^ 2) ∂gauss3 = 560 * normSq3 u := fun u => by
    have heq : (fun w : Fin 3 → ℝ => normSq3 (cross3 u w) * (8 * (normSq3 w) ^ 2)) =
        fun w => 8 * (normSq3 (cross3 u w) * (normSq3 w) ^ 2) := by funext w; ring
    rw [heq, integral_const_mul, gauss3_cross_sq_mul_normSq_sq]; ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq]; norm_num

private lemma gauss9_W01_W02_W12 :
    ∫ Y, normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) * normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) *
      normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) ∂gauss9 = 960 := by
  have heq0 : (fun Y : Conf9 => normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) *
        normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) =
      fun Y => normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) *
        (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) * normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))) := by
    funext Y; ring
  rw [heq0, gauss9_integral_triple
    (f := fun u v w => normSq3 (cross3 u v) * (normSq3 (cross3 u w) * normSq3 (cross3 v w)))
    (polyGrowth_mul (polyGrowth_cross_sq 0 1)
      (polyGrowth_mul (polyGrowth_cross_sq 0 2) (polyGrowth_cross_sq 1 2)))]
  simp_rw [integral_const_mul, gauss3_cross_mul_cross]
  have hinner : ∀ u : Fin 3 → ℝ,
      ∫ v, normSq3 (cross3 u v) * (6 * normSq3 u * normSq3 v + 2 * (dot3 u v) ^ 2) ∂gauss3 =
        64 * (normSq3 u) ^ 2 := fun u => by
    have heq : (fun v : Fin 3 → ℝ => normSq3 (cross3 u v) * (6 * normSq3 u * normSq3 v + 2 * (dot3 u v) ^ 2)) =
        fun v => ((6 * (normSq3 u) ^ 2) * (normSq3 v) ^ 2 - (4 * normSq3 u) * (normSq3 v * (dot3 u v) ^ 2)) -
          2 * (dot3 u v) ^ 4 := by
      funext v; rw [normSq3_cross3_eq]; ring
    have h1 := (polyGrowth_const_mul (6 * (normSq3 u) ^ 2) (polyGrowth_pow polyGrowth_normSq3 2)).integrable
    have h2 := (polyGrowth_const_mul (4 * normSq3 u) (polyGrowth_mul polyGrowth_normSq3 (polyGrowth_pow (polyGrowth_dot3 u) 2))).integrable
    have h3 := (polyGrowth_const_mul 2 (polyGrowth_pow (polyGrowth_dot3 u) 4)).integrable
    rw [heq, integral_sub (h1.sub' h2) h3, integral_sub h1 h2,
      integral_const_mul, integral_const_mul, integral_const_mul,
      gauss3_normSq_sq, gauss3_normSq_mul_dot_sq, gauss3_dot_pow4]
    ring
  simp_rw [hinner, integral_const_mul, gauss3_normSq_sq]; norm_num

theorem gauss9_W_cube : ∫ Y, (WVal Y) ^ 3 ∂gauss9 = 51120 := by
  let a : Conf9 → ℝ := fun Y => normSq3 (cross3 (vec3 Y 0) (vec3 Y 1))
  let b : Conf9 → ℝ := fun Y => normSq3 (cross3 (vec3 Y 0) (vec3 Y 2))
  let c : Conf9 → ℝ := fun Y => normSq3 (cross3 (vec3 Y 1) (vec3 Y 2))
  have ha : PolyGrowth a := polyGrowth_cross_sq 0 1
  have hb : PolyGrowth b := polyGrowth_cross_sq 0 2
  have hc : PolyGrowth c := polyGrowth_cross_sq 1 2
  have heq : (fun Y : Conf9 => (WVal Y) ^ 3) =
      fun Y => (((a Y) ^ 3 + (b Y) ^ 3 + (c Y) ^ 3) +
        (3 * ((a Y) ^ 2 * b Y) + 3 * (a Y * (b Y) ^ 2) + 3 * ((a Y) ^ 2 * c Y))) +
        ((3 * (a Y * (c Y) ^ 2) + 3 * ((b Y) ^ 2 * c Y) + 3 * (b Y * (c Y) ^ 2)) +
          6 * (a Y * b Y * c Y)) := by
    funext Y; unfold WVal; dsimp only [a, b, c]; ring
  have i1 := (polyGrowth_pow ha 3).integrable
  have i2 := (polyGrowth_pow hb 3).integrable
  have i3 := (polyGrowth_pow hc 3).integrable
  have i4 := (polyGrowth_const_mul 3 (polyGrowth_mul (polyGrowth_pow ha 2) hb)).integrable
  have i5 := (polyGrowth_const_mul 3 (polyGrowth_mul ha (polyGrowth_pow hb 2))).integrable
  have i6 := (polyGrowth_const_mul 3 (polyGrowth_mul (polyGrowth_pow ha 2) hc)).integrable
  have i7 := (polyGrowth_const_mul 3 (polyGrowth_mul ha (polyGrowth_pow hc 2))).integrable
  have i8 := (polyGrowth_const_mul 3 (polyGrowth_mul (polyGrowth_pow hb 2) hc)).integrable
  have i9 := (polyGrowth_const_mul 3 (polyGrowth_mul hb (polyGrowth_pow hc 2))).integrable
  have i10 := (polyGrowth_const_mul 6 (polyGrowth_mul (polyGrowth_mul ha hb) hc)).integrable
  rw [heq, integral_add (((i1.fun_add i2).fun_add i3).fun_add ((i4.fun_add i5).fun_add i6))
      (((i7.fun_add i8).fun_add i9).fun_add i10),
    integral_add ((i1.fun_add i2).fun_add i3) ((i4.fun_add i5).fun_add i6),
    integral_add (i1.fun_add i2) i3, integral_add i1 i2,
    integral_add (i4.fun_add i5) i6, integral_add i4 i5,
    integral_add ((i7.fun_add i8).fun_add i9) i10,
    integral_add (i7.fun_add i8) i9, integral_add i7 i8]
  simp only [integral_const_mul]
  rw [gauss9_W_pair_cube 0 1 (by decide), gauss9_W_pair_cube 0 2 (by decide), gauss9_W_pair_cube 1 2 (by decide),
    gauss9_W01_sq_W02, gauss9_W01_W02_sq, gauss9_W01_sq_W12, gauss9_W01_W12_sq,
    gauss9_W02_sq_W12, gauss9_W02_W12_sq, gauss9_W01_W02_W12]
  norm_num

private lemma sVal_eq_sum_sq (Y : Conf9) : sVal Y = ∑ k : Fin 9, (Y k) ^ 2 := by
  rw [sum_fin9_eq_sum_idx9]
  simp only [Fin.sum_univ_three]
  unfold sVal normSq3 dot3 vec3
  ring

private lemma sVal_hasDerivAt (Y : Conf9) (k : Fin 9) :
    HasDerivAt (fun t : ℝ => sVal (Function.update Y k t)) (2 * Y k) (Y k) := by
  have heq : (fun t : ℝ => sVal (Function.update Y k t)) =
      fun t => ∑ j : Fin 9, (Function.update Y k t j) ^ 2 := funext fun t => sVal_eq_sum_sq _
  rw [heq]
  have hd : ∀ j : Fin 9, HasDerivAt (fun t : ℝ => (Function.update Y k t j) ^ 2)
      (if j = k then 2 * Y k else 0) (Y k) := fun j => by
    by_cases hjk : j = k
    · subst hjk
      simp only [Function.update_self, ↓reduceIte]
      convert hasDerivAt_pow 2 (Y j) using 1; norm_num
    · simp only [Function.update_of_ne hjk, hjk, ↓reduceIte]
      exact hasDerivAt_const (Y k) ((Y j) ^ 2)
  convert HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hd j) using 1
  simp [Finset.sum_ite_eq']

def dWVal (k : Fin 9) (Y : Conf9) : ℝ :=
  let i : Fin 3 := ⟨k.val / 3, by omega⟩
  let a : Fin 3 := ⟨k.val % 3, by omega⟩
  ∑ j ∈ Finset.univ.erase i,
    (2 * normSq3 (vec3 Y j) * vec3 Y i a - 2 * dot3 (vec3 Y i) (vec3 Y j) * vec3 Y j a)

private lemma polyGrowth_dWVal (k : Fin 9) : PolyGrowth (dWVal k) := by
  unfold dWVal
  dsimp only
  let i : Fin 3 := ⟨k.val / 3, by omega⟩
  let a : Fin 3 := ⟨k.val % 3, by omega⟩
  have hterm : ∀ j : Fin 3, PolyGrowth (fun Y : Conf9 =>
      2 * normSq3 (vec3 Y j) * vec3 Y i a - 2 * dot3 (vec3 Y i) (vec3 Y j) * vec3 Y j a) := fun j => by
    have hdot : PolyGrowth (fun Y : Conf9 => dot3 (vec3 Y i) (vec3 Y j)) := by
      unfold dot3
      exact polyGrowth_add (polyGrowth_add (polyGrowth_mul (polyGrowth_vec3 i 0) (polyGrowth_vec3 j 0))
        (polyGrowth_mul (polyGrowth_vec3 i 1) (polyGrowth_vec3 j 1)))
        (polyGrowth_mul (polyGrowth_vec3 i 2) (polyGrowth_vec3 j 2))
    exact polyGrowth_sub
      (polyGrowth_mul (polyGrowth_const_mul 2 (polyGrowth_normSq3_vec j)) (polyGrowth_vec3 i a))
      (polyGrowth_mul (polyGrowth_const_mul 2 hdot) (polyGrowth_vec3 j a))
  have hsum : ∀ s : Finset (Fin 3), PolyGrowth (fun Y : Conf9 =>
      ∑ j ∈ s, (2 * normSq3 (vec3 Y j) * vec3 Y i a - 2 * dot3 (vec3 Y i) (vec3 Y j) * vec3 Y j a)) := by
    intro s; induction s using Finset.cons_induction with
    | empty => simpa using polyGrowth_const 0
    | cons j s hj ih =>
      simp_rw [Finset.sum_cons]
      exact polyGrowth_add (hterm j) ih
  exact hsum _

private lemma cross_sq_hasDerivAt_left (u v : Fin 3 → ℝ) (a : Fin 3) :
    HasDerivAt (fun t : ℝ => normSq3 (cross3 (Function.update u a t) v))
      (2 * normSq3 v * u a - 2 * dot3 u v * v a) (u a) := by
  have heq : (fun t : ℝ => normSq3 (cross3 (Function.update u a t) v)) =
      fun t => normSq3 (Function.update u a t) * normSq3 v - (dot3 v (Function.update u a t)) ^ 2 := by
    funext t; rw [normSq3_cross3_eq]; unfold dot3; ring
  rw [heq]
  have h1 := (normSq3_hasDerivAt u a).mul_const (normSq3 v)
  have h2 : HasDerivAt (fun t : ℝ => (dot3 v (Function.update u a t)) ^ 2)
      (2 * dot3 v u * v a) (u a) := by
    convert (dot3_hasDerivAt v u a).pow 2 using 1
    rw [Function.update_eq_self]; norm_num
  convert h1.fun_sub h2 using 1
  unfold dot3; ring

private lemma WVal_hasDerivAt_idx9 (Y : Conf9) (i a : Fin 3) :
    HasDerivAt (fun t : ℝ => WVal (Function.update Y (idx9 i a) t)) (dWVal (idx9 i a) Y) (Y (idx9 i a)) := by
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  fin_cases i
  · change HasDerivAt (fun t : ℝ => WVal (Function.update Y (idx9 0 a) t)) (dWVal (idx9 0 a) Y) (vec3 Y 0 a)
    have hfun : (fun t : ℝ => WVal (Function.update Y (idx9 0 a) t)) =
        fun t => normSq3 (cross3 (Function.update (vec3 Y 0) a t) (vec3 Y 1)) +
          normSq3 (cross3 (Function.update (vec3 Y 0) a t) (vec3 Y 2)) +
          normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)) := by
      funext t; unfold WVal
      rw [vec3_update_self, vec3_update_ne (by decide : (1 : Fin 3) ≠ 0),
        vec3_update_ne (by decide : (2 : Fin 3) ≠ 0)]
    rw [hfun]
    have hd := ((cross_sq_hasDerivAt_left (vec3 Y 0) (vec3 Y 1) a).fun_add
      (cross_sq_hasDerivAt_left (vec3 Y 0) (vec3 Y 2) a)).add_const (normSq3 (cross3 (vec3 Y 1) (vec3 Y 2)))
    convert hd using 1
    unfold dWVal
    have hdiv : (idx9 0 a).val / 3 = 0 := by unfold idx9; dsimp; omega
    have hmod : (idx9 0 a).val % 3 = a.val := by unfold idx9; dsimp; omega
    simp only [hdiv, hmod, Fin.mk_zero, Fin.eta, h0, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
  · change HasDerivAt (fun t : ℝ => WVal (Function.update Y (idx9 1 a) t)) (dWVal (idx9 1 a) Y) (vec3 Y 1 a)
    have hfun : (fun t : ℝ => WVal (Function.update Y (idx9 1 a) t)) =
        fun t => normSq3 (cross3 (Function.update (vec3 Y 1) a t) (vec3 Y 0)) +
          normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)) +
          normSq3 (cross3 (Function.update (vec3 Y 1) a t) (vec3 Y 2)) := by
      funext t; unfold WVal
      rw [vec3_update_self, vec3_update_ne (by decide : (0 : Fin 3) ≠ 1),
        vec3_update_ne (by decide : (2 : Fin 3) ≠ 1), cross3_normSq_comm (vec3 Y 0)]
    rw [hfun]
    have hd := ((cross_sq_hasDerivAt_left (vec3 Y 1) (vec3 Y 0) a).add_const
      (normSq3 (cross3 (vec3 Y 0) (vec3 Y 2)))).fun_add
      (cross_sq_hasDerivAt_left (vec3 Y 1) (vec3 Y 2) a)
    convert hd using 1
    unfold dWVal
    have hdiv : (idx9 1 a).val / 3 = 1 := by unfold idx9; dsimp; omega
    have hmod : (idx9 1 a).val % 3 = a.val := by unfold idx9; dsimp; omega
    simp only [hdiv, hmod, Fin.eta]
    change ∑ x ∈ Finset.univ.erase (1 : Fin 3),
        (2 * normSq3 (vec3 Y x) * vec3 Y 1 a - 2 * dot3 (vec3 Y 1) (vec3 Y x) * vec3 Y x a) = _
    rw [h1, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  · change HasDerivAt (fun t : ℝ => WVal (Function.update Y (idx9 2 a) t)) (dWVal (idx9 2 a) Y) (vec3 Y 2 a)
    have hfun : (fun t : ℝ => WVal (Function.update Y (idx9 2 a) t)) =
        fun t => normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)) +
          normSq3 (cross3 (Function.update (vec3 Y 2) a t) (vec3 Y 0)) +
          normSq3 (cross3 (Function.update (vec3 Y 2) a t) (vec3 Y 1)) := by
      funext t; unfold WVal
      rw [vec3_update_self, vec3_update_ne (by decide : (0 : Fin 3) ≠ 2),
        vec3_update_ne (by decide : (1 : Fin 3) ≠ 2),
        cross3_normSq_comm (vec3 Y 0) (Function.update (vec3 Y 2) a t),
        cross3_normSq_comm (vec3 Y 1) (Function.update (vec3 Y 2) a t)]
    rw [hfun]
    have hd := ((hasDerivAt_const (vec3 Y 2 a) (normSq3 (cross3 (vec3 Y 0) (vec3 Y 1)))).fun_add
      (cross_sq_hasDerivAt_left (vec3 Y 2) (vec3 Y 0) a)).fun_add
      (cross_sq_hasDerivAt_left (vec3 Y 2) (vec3 Y 1) a)
    convert hd using 1
    unfold dWVal
    have hdiv : (idx9 2 a).val / 3 = 2 := by unfold idx9; dsimp; omega
    have hmod : (idx9 2 a).val % 3 = a.val := by unfold idx9; dsimp; omega
    simp only [hdiv, hmod, Fin.eta]
    change ∑ x ∈ Finset.univ.erase (2 : Fin 3),
        (2 * normSq3 (vec3 Y x) * vec3 Y 2 a - 2 * dot3 (vec3 Y 2) (vec3 Y x) * vec3 Y x a) = _
    rw [h2, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    ring

private lemma WVal_hasDerivAt (Y : Conf9) (k : Fin 9) :
    HasDerivAt (fun t : ℝ => WVal (Function.update Y k t)) (dWVal k Y) (Y k) := by
  let i : Fin 3 := ⟨k.val / 3, by omega⟩
  let a : Fin 3 := ⟨k.val % 3, by omega⟩
  have hk_eq : k = idx9 i a := by ext; simp [idx9, i, a]; omega
  rw [hk_eq]
  exact WVal_hasDerivAt_idx9 Y i a

lemma WVal_euler (Y : Conf9) : ∑ k : Fin 9, Y k * dWVal k Y = 4 * WVal Y := by
  rw [sum_fin9_eq_sum_idx9]
  have hdw : ∀ i a : Fin 3, dWVal (idx9 i a) Y =
      ∑ j ∈ Finset.univ.erase i,
        (2 * normSq3 (vec3 Y j) * vec3 Y i a - 2 * dot3 (vec3 Y i) (vec3 Y j) * vec3 Y j a) := fun i a => by
    unfold dWVal
    have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
    have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
    simp only [hdiv, hmod, Fin.eta]
  simp_rw [hdw]
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  simp only [Fin.sum_univ_three, h0, h1, h2,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  unfold WVal
  rw [normSq3_cross3_eq, normSq3_cross3_eq, normSq3_cross3_eq]
  unfold normSq3 dot3 vec3
  ring

theorem WVal_laplacian (Y : Conf9) :
    ∑ k : Fin 9, pderiv9 k (dWVal k) Y = 8 * sVal Y := by
  have hd2 : ∀ i a : Fin 3,
      pderiv9 (idx9 i a) (dWVal (idx9 i a)) Y =
        ∑ j ∈ Finset.univ.erase i, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2) := fun i a => by
    unfold pderiv9 pderivN
    have hfun : (fun t : ℝ => dWVal (idx9 i a) (Function.update Y (idx9 i a) t)) =
        fun t => ∑ j ∈ Finset.univ.erase i,
          (2 * normSq3 (vec3 Y j) * t - 2 * dot3 (Function.update (vec3 Y i) a t) (vec3 Y j) * vec3 Y j a) := by
      funext t
      unfold dWVal
      have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
      have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
      simp only [hdiv, hmod, Fin.eta]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hij : j ≠ i := Finset.ne_of_mem_erase hj
      rw [vec3_update_ne hij, vec3_update_self, Function.update_self]
    rw [hfun]
    have hder : ∀ j ∈ Finset.univ.erase i,
        HasDerivAt (fun t : ℝ => 2 * normSq3 (vec3 Y j) * t -
            2 * dot3 (Function.update (vec3 Y i) a t) (vec3 Y j) * vec3 Y j a)
          (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2) (vec3 Y i a) := fun j _ => by
      have h1 : HasDerivAt (fun t : ℝ => 2 * normSq3 (vec3 Y j) * t) (2 * normSq3 (vec3 Y j)) (vec3 Y i a) := by
        simpa using (hasDerivAt_id (vec3 Y i a)).const_mul (2 * normSq3 (vec3 Y j))
      have hdot : HasDerivAt (fun t : ℝ => dot3 (Function.update (vec3 Y i) a t) (vec3 Y j))
          (vec3 Y j a) (vec3 Y i a) := by
        have hcomm : (fun t : ℝ => dot3 (Function.update (vec3 Y i) a t) (vec3 Y j)) =
            fun t => dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) := by
          funext t; unfold dot3; ring
        rw [hcomm]; exact dot3_hasDerivAt (vec3 Y j) (vec3 Y i) a
      have h2 : HasDerivAt (fun t : ℝ => 2 * dot3 (Function.update (vec3 Y i) a t) (vec3 Y j) * vec3 Y j a)
          (2 * (vec3 Y j a) ^ 2) (vec3 Y i a) := by
        convert (hdot.const_mul 2).mul_const (vec3 Y j a) using 1; ring
      exact h1.fun_sub h2
    exact (HasDerivAt.fun_sum hder).deriv
  rw [sum_fin9_eq_sum_idx9]
  simp_rw [hd2]
  have h0 : Finset.univ.erase (0 : Fin 3) = {1, 2} := by decide
  have h1 : Finset.univ.erase (1 : Fin 3) = {0, 2} := by decide
  have h2 : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
  simp only [Fin.sum_univ_three, h0, h1, h2,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
  unfold sVal normSq3 dot3
  ring

theorem gauss9_s_succ_W_pow (i j : ℕ) :
    ∫ Y, (sVal Y) ^ (i + 1) * (WVal Y) ^ j ∂gauss9 =
      (9 + 4 * (j : ℝ) + 2 * (i : ℝ)) * ∫ Y, (sVal Y) ^ i * (WVal Y) ^ j ∂gauss9 := by
  let G : Conf9 → ℝ := fun Y => (sVal Y) ^ i * (WVal Y) ^ j
  let G' : Fin 9 → Conf9 → ℝ := fun k Y =>
    (i : ℝ) * (sVal Y) ^ (i - 1) * (2 * Y k) * (WVal Y) ^ j +
    (sVal Y) ^ i * ((j : ℝ) * (WVal Y) ^ (j - 1) * dWVal k Y)
  have hd : ∀ k Y, HasDerivAt (fun t : ℝ => G (Function.update Y k t)) (G' k Y) (Y k) := fun k Y => by
    have hs := (sVal_hasDerivAt Y k).pow i
    have hW := (WVal_hasDerivAt Y k).pow j
    convert hs.fun_mul hW using 1
    simp only [Pi.pow_apply, Function.update_eq_self]; rfl
  have heuler : ∀ Y, ∑ k : Fin 9, Y k * G' k Y = (2 * (i : ℝ) + 4 * (j : ℝ)) * G Y := fun Y => by
    have hsplit : ∑ k : Fin 9, Y k * G' k Y =
        (2 * (i : ℝ) * (sVal Y) ^ (i - 1) * (WVal Y) ^ j) * (∑ k : Fin 9, (Y k) ^ 2) +
        ((j : ℝ) * (sVal Y) ^ i * (WVal Y) ^ (j - 1)) * (∑ k : Fin 9, Y k * dWVal k Y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by dsimp only [G']; ring
    rw [hsplit, ← sVal_eq_sum_sq, WVal_euler]
    have hi : (i : ℝ) * (sVal Y) ^ (i - 1) * sVal Y = (i : ℝ) * (sVal Y) ^ i := by
      cases i with
      | zero => simp
      | succ m => simp [pow_succ, mul_assoc]
    have hj : (j : ℝ) * (WVal Y) ^ (j - 1) * WVal Y = (j : ℝ) * (WVal Y) ^ j := by
      cases j with
      | zero => simp
      | succ m => simp [pow_succ, mul_assoc]
    dsimp only [G]
    calc 2 * (i : ℝ) * (sVal Y) ^ (i - 1) * (WVal Y) ^ j * sVal Y +
          (j : ℝ) * (sVal Y) ^ i * (WVal Y) ^ (j - 1) * (4 * WVal Y)
        = 2 * ((i : ℝ) * (sVal Y) ^ (i - 1) * sVal Y) * (WVal Y) ^ j +
          4 * (sVal Y) ^ i * ((j : ℝ) * (WVal Y) ^ (j - 1) * WVal Y) := by ring
      _ = 2 * ((i : ℝ) * (sVal Y) ^ i) * (WVal Y) ^ j +
          4 * (sVal Y) ^ i * ((j : ℝ) * (WVal Y) ^ j) := by rw [hi, hj]
      _ = (2 * (i : ℝ) + 4 * (j : ℝ)) * ((sVal Y) ^ i * (WVal Y) ^ j) := by ring
  have hG : PolyGrowth G := polyGrowth_mul (polyGrowth_pow polyGrowth_sVal i) (polyGrowth_pow polyGrowth_WVal j)
  have hG' : ∀ k, PolyGrowth (G' k) := fun k =>
    polyGrowth_add
      (polyGrowth_mul (polyGrowth_mul (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_sVal (i - 1)))
        (polyGrowth_const_mul 2 (polyGrowth_coord k))) (polyGrowth_pow polyGrowth_WVal j))
      (polyGrowth_mul (polyGrowth_pow polyGrowth_sVal i)
        (polyGrowth_mul (polyGrowth_const_mul _ (polyGrowth_pow polyGrowth_WVal (j - 1))) (polyGrowth_dWVal k)))
  have hrad := gaussPi_radial_ibp (2 * (i : ℝ) + 4 * (j : ℝ)) hd heuler hG hG'
  have hlhs : (fun Y : Conf9 => (∑ k : Fin 9, (Y k) ^ 2) * G Y) =
      fun Y => (sVal Y) ^ (i + 1) * (WVal Y) ^ j := by
    funext Y; rw [← sVal_eq_sum_sq]; dsimp only [G]; rw [pow_succ]; ring
  rw [hlhs] at hrad
  convert hrad using 2; norm_num; ring

def trialP (Y : Conf9) : ℝ := 320 + 32 * sVal Y + (sVal Y) ^ 2 - 9 * WVal Y

def dTrialP (k : Fin 9) (Y : Conf9) : ℝ := (64 + 4 * sVal Y) * Y k - 9 * dWVal k Y

def trialNP (Y : Conf9) : ℝ := 4 * (sVal Y) ^ 2 - 36 * WVal Y + 92 * sVal Y - 576

lemma polyGrowth_trialP : PolyGrowth trialP :=
  polyGrowth_sub (polyGrowth_add (polyGrowth_add (polyGrowth_const 320) (polyGrowth_const_mul 32 polyGrowth_sVal))
    (polyGrowth_pow polyGrowth_sVal 2)) (polyGrowth_const_mul 9 polyGrowth_WVal)

lemma polyGrowth_dTrialP (k : Fin 9) : PolyGrowth (dTrialP k) :=
  polyGrowth_sub (polyGrowth_mul (polyGrowth_add (polyGrowth_const 64) (polyGrowth_const_mul 4 polyGrowth_sVal))
    (polyGrowth_coord k)) (polyGrowth_const_mul 9 (polyGrowth_dWVal k))

lemma polyGrowth_trialNP : PolyGrowth trialNP :=
  polyGrowth_sub (polyGrowth_add (polyGrowth_sub (polyGrowth_const_mul 4 (polyGrowth_pow polyGrowth_sVal 2))
    (polyGrowth_const_mul 36 polyGrowth_WVal)) (polyGrowth_const_mul 92 polyGrowth_sVal))
    (polyGrowth_const 576)

lemma trialP_hasDerivAt (Y : Conf9) (k : Fin 9) :
    HasDerivAt (fun t : ℝ => trialP (Function.update Y k t)) (dTrialP k Y) (Y k) := by
  unfold trialP
  have hs := sVal_hasDerivAt Y k
  have hs2 : HasDerivAt (fun t : ℝ => (sVal (Function.update Y k t)) ^ 2) (4 * sVal Y * Y k) (Y k) := by
    convert hs.pow 2 using 1
    rw [Function.update_eq_self]; norm_num; ring
  have hW := WVal_hasDerivAt Y k
  convert (((hasDerivAt_const (Y k) (320 : ℝ)).fun_add (hs.const_mul 32)).fun_add hs2).fun_sub
    (hW.const_mul 9) using 1
  unfold dTrialP; ring

theorem trialP_OU_eq (Y : Conf9) :
    ∑ k : Fin 9, (Y k * dTrialP k Y - pderiv9 k (dTrialP k) Y) = trialNP Y := by
  have hd2 : ∀ k : Fin 9, pderiv9 k (dTrialP k) Y =
      64 + 4 * sVal Y + 8 * (Y k) ^ 2 - 9 * pderiv9 k (dWVal k) Y := fun k => by
    unfold pderiv9 pderivN dTrialP
    have h1 : HasDerivAt (fun t : ℝ => (64 + 4 * sVal (Function.update Y k t)) * Function.update Y k t k)
        (64 + 4 * sVal Y + 8 * (Y k) ^ 2) (Y k) := by
      have ha : HasDerivAt (fun t : ℝ => 64 + 4 * sVal (Function.update Y k t)) (8 * Y k) (Y k) := by
        convert (hasDerivAt_const (Y k) (64 : ℝ)).fun_add ((sVal_hasDerivAt Y k).const_mul 4) using 1; ring
      have hb : HasDerivAt (fun t : ℝ => Function.update Y k t k) 1 (Y k) := by
        simpa [Function.update_self] using hasDerivAt_id' (Y k)
      convert ha.fun_mul hb using 1
      rw [Function.update_eq_self]; ring
    have h2 : DifferentiableAt ℝ (fun t : ℝ => dWVal k (Function.update Y k t)) (Y k) := by

      let i : Fin 3 := ⟨k.val / 3, by omega⟩
      let a : Fin 3 := ⟨k.val % 3, by omega⟩
      have hk_eq : k = idx9 i a := by ext; simp [idx9, i, a]; omega
      rw [hk_eq]
      have hfun : (fun t : ℝ => dWVal (idx9 i a) (Function.update Y (idx9 i a) t)) =
          fun t => ∑ j ∈ Finset.univ.erase i,
            (2 * normSq3 (vec3 Y j) * t - 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a) := by
        funext t; unfold dWVal
        have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
        have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
        simp only [hdiv, hmod, Fin.eta]
        refine Finset.sum_congr rfl fun j hj => ?_
        have hij : j ≠ i := Finset.ne_of_mem_erase hj
        rw [vec3_update_ne hij, vec3_update_self, Function.update_self]
        unfold dot3; ring
      rw [hfun]
      refine DifferentiableAt.fun_sum fun j _ => ?_
      exact ((differentiableAt_id.const_mul _).sub
        (((dot3_hasDerivAt (vec3 Y j) (vec3 Y i) a).differentiableAt.const_mul 2).mul_const _))
    have hsub := h1.fun_sub (h2.hasDerivAt.const_mul 9)
    exact hsub.deriv
  simp_rw [hd2]
  have hsum_dP : ∑ k : Fin 9, Y k * dTrialP k Y = 64 * sVal Y + 4 * (sVal Y) ^ 2 - 36 * WVal Y := by
    have hsplit : ∑ k : Fin 9, Y k * dTrialP k Y =
        (64 + 4 * sVal Y) * (∑ k : Fin 9, (Y k) ^ 2) - 9 * (∑ k : Fin 9, Y k * dWVal k Y) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => by unfold dTrialP; ring
    rw [hsplit, ← sVal_eq_sum_sq, WVal_euler]; ring
  have hsum_d2 : ∑ k : Fin 9, (64 + 4 * sVal Y + 8 * (Y k) ^ 2 - 9 * pderiv9 k (dWVal k) Y) =
      576 + 36 * sVal Y + 8 * sVal Y - 9 * (8 * sVal Y) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, ← sVal_eq_sum_sq, WVal_laplacian]
    ring
  rw [Finset.sum_sub_distrib, hsum_dP, hsum_d2]
  unfold trialNP; ring

theorem gauss9_shifted_grad_eq_bracket :
    ∫ Y, (∑ k : Fin 9, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) ∂gauss9 =
      ∫ Y, (trialP Y * trialNP Y + (9 / 2 - sVal Y / 4) * (trialP Y) ^ 2) ∂gauss9 := by
  have hterm : ∀ k : Fin 9,
      ∫ Y, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2 ∂gauss9 =
        ∫ Y, (trialP Y * (Y k * dTrialP k Y - pderiv9 k (dTrialP k) Y) +
          (1 / 2 - (Y k) ^ 2 / 4) * (trialP Y) ^ 2) ∂gauss9 := fun k => by

    have hd2_eq : ∀ Y, HasDerivAt (fun t : ℝ => dTrialP k (Function.update Y k t))
        (pderiv9 k (dTrialP k) Y) (Y k) := fun Y => by
      let i : Fin 3 := ⟨k.val / 3, by omega⟩
      let a : Fin 3 := ⟨k.val % 3, by omega⟩
      have hk_eq : k = idx9 i a := by ext; simp [idx9, i, a]; omega
      have hdiff : DifferentiableAt ℝ (fun t : ℝ => dTrialP k (Function.update Y k t)) (Y k) := by
        unfold dTrialP
        have h1 : DifferentiableAt ℝ (fun t : ℝ => (64 + 4 * sVal (Function.update Y k t)) * Function.update Y k t k) (Y k) :=
          (((sVal_hasDerivAt Y k).differentiableAt.const_mul 4).const_add 64).mul
            (by simp [Function.update_self])
        have h2 : DifferentiableAt ℝ (fun t : ℝ => dWVal k (Function.update Y k t)) (Y k) := by
          rw [hk_eq]
          have hfun : (fun t : ℝ => dWVal (idx9 i a) (Function.update Y (idx9 i a) t)) =
              fun t => ∑ j ∈ Finset.univ.erase i,
                (2 * normSq3 (vec3 Y j) * t - 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a) := by
            funext t; unfold dWVal
            have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
            have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
            simp only [hdiv, hmod, Fin.eta]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [vec3_update_ne (Finset.ne_of_mem_erase hj), vec3_update_self, Function.update_self]
            unfold dot3; ring
          rw [hfun]
          refine DifferentiableAt.fun_sum fun j _ =>
            (differentiableAt_id.const_mul _).sub
              (((dot3_hasDerivAt (vec3 Y j) (vec3 Y i) a).differentiableAt.const_mul 2).mul_const _)
        exact h1.sub (h2.const_mul 9)
      exact hdiff.hasDerivAt
    have hpd2_poly : PolyGrowth (pderiv9 k (dTrialP k)) := by
      have hform : pderiv9 k (dTrialP k) = fun Y =>
          64 + 4 * sVal Y + 8 * (Y k) ^ 2 - 9 * pderiv9 k (dWVal k) Y := by
        funext Y
        have h1 : HasDerivAt (fun t : ℝ => (64 + 4 * sVal (Function.update Y k t)) * Function.update Y k t k)
            (64 + 4 * sVal Y + 8 * (Y k) ^ 2) (Y k) := by
          have ha : HasDerivAt (fun t : ℝ => 64 + 4 * sVal (Function.update Y k t)) (8 * Y k) (Y k) := by
            convert (hasDerivAt_const (Y k) (64 : ℝ)).fun_add ((sVal_hasDerivAt Y k).const_mul 4) using 1; ring
          have hb : HasDerivAt (fun t : ℝ => Function.update Y k t k) 1 (Y k) := by
            simpa [Function.update_self] using hasDerivAt_id' (Y k)
          convert ha.fun_mul hb using 1; rw [Function.update_eq_self]; ring
        let i : Fin 3 := ⟨k.val / 3, by omega⟩
        let a : Fin 3 := ⟨k.val % 3, by omega⟩
        have hk_eq : k = idx9 i a := by ext; simp [idx9, i, a]; omega
        have h2 : DifferentiableAt ℝ (fun t : ℝ => dWVal k (Function.update Y k t)) (Y k) := by
          rw [hk_eq]
          have hfun : (fun t : ℝ => dWVal (idx9 i a) (Function.update Y (idx9 i a) t)) =
              fun t => ∑ j ∈ Finset.univ.erase i,
                (2 * normSq3 (vec3 Y j) * t - 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a) := by
            funext t; unfold dWVal
            have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
            have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
            simp only [hdiv, hmod, Fin.eta]
            refine Finset.sum_congr rfl fun j hj => ?_
            rw [vec3_update_ne (Finset.ne_of_mem_erase hj), vec3_update_self, Function.update_self]
            unfold dot3; ring
          rw [hfun]
          refine DifferentiableAt.fun_sum fun j _ =>
            (differentiableAt_id.const_mul _).sub
              (((dot3_hasDerivAt (vec3 Y j) (vec3 Y i) a).differentiableAt.const_mul 2).mul_const _)
        exact (h1.fun_sub (h2.hasDerivAt.const_mul 9)).deriv
      let i : Fin 3 := ⟨k.val / 3, by omega⟩
      let a : Fin 3 := ⟨k.val % 3, by omega⟩
      have hk_eq : k = idx9 i a := by ext; simp [idx9, i, a]; omega
      have hdw_eq : pderiv9 k (dWVal k) = fun Y =>
          ∑ j ∈ Finset.univ.erase i, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2) := by
        funext Y; rw [hk_eq]; unfold pderiv9 pderivN
        have hfun : (fun t : ℝ => dWVal (idx9 i a) (Function.update Y (idx9 i a) t)) =
            fun t => ∑ j ∈ Finset.univ.erase i,
              (2 * normSq3 (vec3 Y j) * t - 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a) := by
          funext t; unfold dWVal
          have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
          have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
          simp only [hdiv, hmod, Fin.eta]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [vec3_update_ne (Finset.ne_of_mem_erase hj), vec3_update_self, Function.update_self]
          unfold dot3; ring
        rw [hfun]
        refine (HasDerivAt.fun_sum fun j _ => ?_).deriv
        have h1' : HasDerivAt (fun t : ℝ => 2 * normSq3 (vec3 Y j) * t) (2 * normSq3 (vec3 Y j)) (vec3 Y i a) := by
          simpa using (hasDerivAt_id (vec3 Y i a)).const_mul (2 * normSq3 (vec3 Y j))
        have h2' : HasDerivAt (fun t : ℝ => 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a)
            (2 * (vec3 Y j a) ^ 2) (vec3 Y i a) := by
          convert ((dot3_hasDerivAt (vec3 Y j) (vec3 Y i) a).const_mul 2).mul_const (vec3 Y j a) using 1; ring
        exact h1'.fun_sub h2'
      rw [hform, hdw_eq]
      have hpg_dw : PolyGrowth (fun Y : Conf9 => ∑ j ∈ Finset.univ.erase i, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2)) := by
        have hs : ∀ s : Finset (Fin 3), PolyGrowth (fun Y : Conf9 => ∑ j ∈ s, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2)) := by
          intro s; induction s using Finset.cons_induction with
          | empty => simpa using polyGrowth_const 0
          | cons j s hj ih =>
            simp_rw [Finset.sum_cons]
            exact polyGrowth_add (polyGrowth_sub (polyGrowth_const_mul 2 (polyGrowth_normSq3_vec j))
              (polyGrowth_const_mul 2 (polyGrowth_pow (polyGrowth_vec3 j a) 2))) ih
        exact hs _
      exact polyGrowth_sub (polyGrowth_add (polyGrowth_add (polyGrowth_const 64) (polyGrowth_const_mul 4 polyGrowth_sVal))
        (polyGrowth_const_mul 8 (polyGrowth_pow (polyGrowth_coord k) 2))) (polyGrowth_const_mul 9 hpg_dw)
    have hibp1 := gaussPi_ibp k (F := fun Y => trialP Y * dTrialP k Y)
      (F' := fun Y => (dTrialP k Y) ^ 2 + trialP Y * pderiv9 k (dTrialP k) Y)
      (fun Y => by
        convert (trialP_hasDerivAt Y k).fun_mul (hd2_eq Y) using 1
        rw [Function.update_eq_self]; ring)
      (polyGrowth_mul polyGrowth_trialP (polyGrowth_dTrialP k)).integrable
      (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_mul polyGrowth_trialP (polyGrowth_dTrialP k))).integrable
      (polyGrowth_add (polyGrowth_pow (polyGrowth_dTrialP k) 2) (polyGrowth_mul polyGrowth_trialP hpd2_poly)).integrable

    have hibp2 := gaussPi_ibp k (F := fun Y => Y k * (trialP Y) ^ 2)
      (F' := fun Y => (trialP Y) ^ 2 + 2 * Y k * trialP Y * dTrialP k Y)
      (fun Y => by
        have h1 : HasDerivAt (fun t : ℝ => Function.update Y k t k) 1 (Y k) := by
          simpa [Function.update_self] using hasDerivAt_id' (Y k)
        have h2 : HasDerivAt (fun t : ℝ => (trialP (Function.update Y k t)) ^ 2)
            (2 * trialP Y * dTrialP k Y) (Y k) := by
          convert (trialP_hasDerivAt Y k).pow 2 using 1
          rw [Function.update_eq_self]; norm_num
        convert h1.fun_mul h2 using 1
        rw [Function.update_eq_self]; ring)
      (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_pow polyGrowth_trialP 2)).integrable
      (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_pow polyGrowth_trialP 2))).integrable
      (polyGrowth_add (polyGrowth_pow polyGrowth_trialP 2)
        (polyGrowth_mul (polyGrowth_mul (polyGrowth_const_mul 2 (polyGrowth_coord k)) polyGrowth_trialP)
          (polyGrowth_dTrialP k))).integrable

    have iA := (polyGrowth_pow (polyGrowth_dTrialP k) 2).integrable
    have iB := (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_mul polyGrowth_trialP (polyGrowth_dTrialP k))).integrable
    have iC := (polyGrowth_mul (polyGrowth_pow (polyGrowth_coord k) 2) (polyGrowth_pow polyGrowth_trialP 2)).integrable
    have iD := (polyGrowth_mul polyGrowth_trialP hpd2_poly).integrable
    have iE := (polyGrowth_pow polyGrowth_trialP 2).integrable
    have h1eq : ∫ Y, Y k * (trialP Y * dTrialP k Y) ∂gauss9 =
        (∫ Y, (dTrialP k Y) ^ 2 ∂gauss9) + (∫ Y, trialP Y * pderiv9 k (dTrialP k) Y ∂gauss9) := by
      rw [hibp1, integral_add iA iD]
    have h2eq : ∫ Y, (Y k) ^ 2 * (trialP Y) ^ 2 ∂gauss9 =
        (∫ Y, (trialP Y) ^ 2 ∂gauss9) + 2 * ∫ Y, Y k * (trialP Y * dTrialP k Y) ∂gauss9 := by
      have hl : (fun Y : Conf9 => Y k * (Y k * (trialP Y) ^ 2)) = fun Y => (Y k) ^ 2 * (trialP Y) ^ 2 := by
        funext Y; ring
      have hr : (fun Y : Conf9 => (trialP Y) ^ 2 + 2 * Y k * trialP Y * dTrialP k Y) =
          fun Y => (trialP Y) ^ 2 + 2 * (Y k * (trialP Y * dTrialP k Y)) := by funext Y; ring
      rw [hl, hr, integral_add iE (iB.const_mul 2), integral_const_mul] at hibp2
      exact hibp2
    have hL : ∫ Y, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2 ∂gauss9 =
        (∫ Y, (dTrialP k Y) ^ 2 ∂gauss9) - (∫ Y, Y k * (trialP Y * dTrialP k Y) ∂gauss9) +
        (1 / 4 : ℝ) * ∫ Y, (Y k) ^ 2 * (trialP Y) ^ 2 ∂gauss9 := by
      have heq : (fun Y : Conf9 => (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) =
          fun Y => ((dTrialP k Y) ^ 2 - Y k * (trialP Y * dTrialP k Y)) +
            (1 / 4 : ℝ) * ((Y k) ^ 2 * (trialP Y) ^ 2) := by funext Y; ring
      rw [heq, integral_add (iA.sub' iB) (iC.const_mul _), integral_sub iA iB, integral_const_mul]
    have hR : ∫ Y, (trialP Y * (Y k * dTrialP k Y - pderiv9 k (dTrialP k) Y) +
          (1 / 2 - (Y k) ^ 2 / 4) * (trialP Y) ^ 2) ∂gauss9 =
        (∫ Y, Y k * (trialP Y * dTrialP k Y) ∂gauss9) - (∫ Y, trialP Y * pderiv9 k (dTrialP k) Y ∂gauss9) +
        (1 / 2 : ℝ) * (∫ Y, (trialP Y) ^ 2 ∂gauss9) - (1 / 4 : ℝ) * ∫ Y, (Y k) ^ 2 * (trialP Y) ^ 2 ∂gauss9 := by
      have heq : (fun Y : Conf9 => trialP Y * (Y k * dTrialP k Y - pderiv9 k (dTrialP k) Y) +
            (1 / 2 - (Y k) ^ 2 / 4) * (trialP Y) ^ 2) =
          fun Y => ((Y k * (trialP Y * dTrialP k Y) - trialP Y * pderiv9 k (dTrialP k) Y) +
            (1 / 2 : ℝ) * (trialP Y) ^ 2) - (1 / 4 : ℝ) * ((Y k) ^ 2 * (trialP Y) ^ 2) := by funext Y; ring
      rw [heq, integral_sub ((iB.sub' iD).fun_add (iE.const_mul _)) (iC.const_mul _),
        integral_add (iB.sub' iD) (iE.const_mul _), integral_sub iB iD, integral_const_mul, integral_const_mul]
    rw [hL, hR]; linarith [h1eq, h2eq]
  have hsumL : ∫ Y, (∑ k : Fin 9, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) ∂gauss9 =
      ∑ k : Fin 9, ∫ Y, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2 ∂gauss9 :=
    integral_finsetSum _ fun k _ => (polyGrowth_pow
      (polyGrowth_sub (polyGrowth_dTrialP k)
        (polyGrowth_mul (polyGrowth_const_mul (1 / 2) (polyGrowth_coord k)) polyGrowth_trialP)) 2).integrable
  rw [hsumL]
  simp_rw [hterm]
  have hint_rhs : ∀ k : Fin 9, Integrable (fun Y =>
      trialP Y * (Y k * dTrialP k Y - pderiv9 k (dTrialP k) Y) +
        (1 / 2 - (Y k) ^ 2 / 4) * (trialP Y) ^ 2) gauss9 := fun k => by
    have h1 := (polyGrowth_mul (polyGrowth_coord k) (polyGrowth_mul polyGrowth_trialP (polyGrowth_dTrialP k))).integrable
    have h3 := (polyGrowth_mul (polyGrowth_sub (polyGrowth_const (1 / 2))
      (polyGrowth_const_mul (1 / 4) (polyGrowth_pow (polyGrowth_coord k) 2)))
      (polyGrowth_pow polyGrowth_trialP 2)).integrable
    have hpd : Integrable (fun Y => trialP Y * pderiv9 k (dTrialP k) Y) gauss9 := by
      let i : Fin 3 := ⟨k.val / 3, by omega⟩
      let a : Fin 3 := ⟨k.val % 3, by omega⟩
      have hk_eq : k = idx9 i a := by ext; simp [idx9, i, a]; omega
      have hpg : PolyGrowth (pderiv9 k (dTrialP k)) := by
        have hform : pderiv9 k (dTrialP k) = fun Y =>
            64 + 4 * sVal Y + 8 * (Y k) ^ 2 -
            9 * ∑ j ∈ Finset.univ.erase i, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2) := by
          funext Y
          have h1' : HasDerivAt (fun t : ℝ => (64 + 4 * sVal (Function.update Y k t)) * Function.update Y k t k)
              (64 + 4 * sVal Y + 8 * (Y k) ^ 2) (Y k) := by
            have ha : HasDerivAt (fun t : ℝ => 64 + 4 * sVal (Function.update Y k t)) (8 * Y k) (Y k) := by
              convert (hasDerivAt_const (Y k) (64 : ℝ)).fun_add ((sVal_hasDerivAt Y k).const_mul 4) using 1; ring
            have hb : HasDerivAt (fun t : ℝ => Function.update Y k t k) 1 (Y k) := by
              simpa [Function.update_self] using hasDerivAt_id' (Y k)
            convert ha.fun_mul hb using 1; rw [Function.update_eq_self]; ring
          have h2' : HasDerivAt (fun t : ℝ => dWVal k (Function.update Y k t))
              (∑ j ∈ Finset.univ.erase i, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2)) (Y k) := by
            rw [hk_eq]
            have hfun : (fun t : ℝ => dWVal (idx9 i a) (Function.update Y (idx9 i a) t)) =
                fun t => ∑ j ∈ Finset.univ.erase i,
                  (2 * normSq3 (vec3 Y j) * t - 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a) := by
              funext t; unfold dWVal
              have hdiv : (idx9 i a).val / 3 = i.val := by unfold idx9; dsimp; omega
              have hmod : (idx9 i a).val % 3 = a.val := by unfold idx9; dsimp; omega
              simp only [hdiv, hmod, Fin.eta]
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [vec3_update_ne (Finset.ne_of_mem_erase hj), vec3_update_self, Function.update_self]
              unfold dot3; ring
            rw [hfun]
            refine HasDerivAt.fun_sum fun j _ => ?_
            have ha' : HasDerivAt (fun t : ℝ => 2 * normSq3 (vec3 Y j) * t) (2 * normSq3 (vec3 Y j)) (vec3 Y i a) := by
              simpa using (hasDerivAt_id' (vec3 Y i a)).const_mul (2 * normSq3 (vec3 Y j))
            have hb' : HasDerivAt (fun t : ℝ => 2 * dot3 (vec3 Y j) (Function.update (vec3 Y i) a t) * vec3 Y j a)
                (2 * (vec3 Y j a) ^ 2) (vec3 Y i a) := by
              convert ((dot3_hasDerivAt (vec3 Y j) (vec3 Y i) a).const_mul 2).mul_const (vec3 Y j a) using 1; ring
            exact ha'.fun_sub hb'
          exact (h1'.fun_sub (h2'.const_mul 9)).deriv
        rw [hform]
        have hs : ∀ s : Finset (Fin 3), PolyGrowth (fun Y : Conf9 => ∑ j ∈ s, (2 * normSq3 (vec3 Y j) - 2 * (vec3 Y j a) ^ 2)) := by
          intro s; induction s using Finset.cons_induction with
          | empty => simpa using polyGrowth_const 0
          | cons j s hj ih =>
            simp_rw [Finset.sum_cons]
            exact polyGrowth_add (polyGrowth_sub (polyGrowth_const_mul 2 (polyGrowth_normSq3_vec j))
              (polyGrowth_const_mul 2 (polyGrowth_pow (polyGrowth_vec3 j a) 2))) ih
        exact polyGrowth_sub (polyGrowth_add (polyGrowth_add (polyGrowth_const 64) (polyGrowth_const_mul 4 polyGrowth_sVal))
          (polyGrowth_const_mul 8 (polyGrowth_pow (polyGrowth_coord k) 2))) (polyGrowth_const_mul 9 (hs _))
      exact (polyGrowth_mul polyGrowth_trialP hpg).integrable
    have heq' : (fun Y => trialP Y * (Y k * dTrialP k Y - pderiv9 k (dTrialP k) Y) +
          (1 / 2 - (Y k) ^ 2 / 4) * (trialP Y) ^ 2) =
        fun Y => (Y k * (trialP Y * dTrialP k Y) - trialP Y * pderiv9 k (dTrialP k) Y) +
          (1 / 2 - (1 / 4) * (Y k) ^ 2) * (trialP Y) ^ 2 := by funext Y; ring
    rw [heq']; exact (h1.sub' hpd).fun_add h3
  rw [← integral_finsetSum _ fun k _ => hint_rhs k]
  refine integral_congr_ae (ae_of_all _ fun Y => ?_)
  dsimp only
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, trialP_OU_eq, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.sum_div, ← sVal_eq_sum_sq]
  ring

private lemma m_0_0 : ∫ Y, (sVal Y) ^ 0 * (WVal Y) ^ 0 ∂gauss9 = 1 := by simp [probReal_univ]
private lemma m_1_0 : ∫ Y, (sVal Y) ^ 1 * (WVal Y) ^ 0 ∂gauss9 = 9 := by
  rw [gauss9_s_succ_W_pow 0 0, m_0_0]; norm_num
private lemma m_2_0 : ∫ Y, (sVal Y) ^ 2 * (WVal Y) ^ 0 ∂gauss9 = 99 := by
  rw [gauss9_s_succ_W_pow 1 0, m_1_0]; norm_num
private lemma m_3_0 : ∫ Y, (sVal Y) ^ 3 * (WVal Y) ^ 0 ∂gauss9 = 1287 := by
  rw [gauss9_s_succ_W_pow 2 0, m_2_0]; norm_num
private lemma m_4_0 : ∫ Y, (sVal Y) ^ 4 * (WVal Y) ^ 0 ∂gauss9 = 19305 := by
  rw [gauss9_s_succ_W_pow 3 0, m_3_0]; norm_num
private lemma m_5_0 : ∫ Y, (sVal Y) ^ 5 * (WVal Y) ^ 0 ∂gauss9 = 328185 := by
  rw [gauss9_s_succ_W_pow 4 0, m_4_0]; norm_num

private lemma m_0_1 : ∫ Y, (sVal Y) ^ 0 * (WVal Y) ^ 1 ∂gauss9 = 18 := by
  simpa using gauss9_W
private lemma m_1_1 : ∫ Y, (sVal Y) ^ 1 * (WVal Y) ^ 1 ∂gauss9 = 234 := by
  rw [gauss9_s_succ_W_pow 0 1, m_0_1]; norm_num
private lemma m_2_1 : ∫ Y, (sVal Y) ^ 2 * (WVal Y) ^ 1 ∂gauss9 = 3510 := by
  rw [gauss9_s_succ_W_pow 1 1, m_1_1]; norm_num
private lemma m_3_1 : ∫ Y, (sVal Y) ^ 3 * (WVal Y) ^ 1 ∂gauss9 = 59670 := by
  rw [gauss9_s_succ_W_pow 2 1, m_2_1]; norm_num
private lemma m_4_1 : ∫ Y, (sVal Y) ^ 4 * (WVal Y) ^ 1 ∂gauss9 = 1133730 := by
  rw [gauss9_s_succ_W_pow 3 1, m_3_1]; norm_num

private lemma m_0_2 : ∫ Y, (sVal Y) ^ 0 * (WVal Y) ^ 2 ∂gauss9 = 720 := by
  simpa using gauss9_W_sq
private lemma m_1_2 : ∫ Y, (sVal Y) ^ 1 * (WVal Y) ^ 2 ∂gauss9 = 12240 := by
  rw [gauss9_s_succ_W_pow 0 2, m_0_2]; norm_num
private lemma m_2_2 : ∫ Y, (sVal Y) ^ 2 * (WVal Y) ^ 2 ∂gauss9 = 232560 := by
  rw [gauss9_s_succ_W_pow 1 2, m_1_2]; norm_num
private lemma m_3_2 : ∫ Y, (sVal Y) ^ 3 * (WVal Y) ^ 2 ∂gauss9 = 4883760 := by
  rw [gauss9_s_succ_W_pow 2 2, m_2_2]; norm_num

private lemma m_0_3 : ∫ Y, (sVal Y) ^ 0 * (WVal Y) ^ 3 ∂gauss9 = 51120 := by
  simpa using gauss9_W_cube

private lemma int_s_W (i j : ℕ) : Integrable (fun Y => (sVal Y) ^ i * (WVal Y) ^ j) gauss9 :=
  (polyGrowth_mul (polyGrowth_pow polyGrowth_sVal i) (polyGrowth_pow polyGrowth_WVal j)).integrable

private lemma gauss9_sum_sW (terms : List (ℝ × ℕ × ℕ)) :
    Integrable (fun Y => (terms.map fun t => t.1 * ((sVal Y) ^ t.2.1 * (WVal Y) ^ t.2.2)).sum) gauss9 ∧
    ∫ Y, (terms.map fun t => t.1 * ((sVal Y) ^ t.2.1 * (WVal Y) ^ t.2.2)).sum ∂gauss9 =
      (terms.map fun t => t.1 * ∫ Y, (sVal Y) ^ t.2.1 * (WVal Y) ^ t.2.2 ∂gauss9).sum := by
  induction terms with
  | nil =>
    simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hhd : Integrable (fun Y => hd.1 * ((sVal Y) ^ hd.2.1 * (WVal Y) ^ hd.2.2)) gauss9 :=
      (int_s_W hd.2.1 hd.2.2).const_mul hd.1
    refine ⟨hhd.fun_add ih.1, ?_⟩
    rw [integral_add hhd ih.1, integral_const_mul, ih.2]

theorem gauss9_trialP_sq : ∫ Y, (trialP Y) ^ 2 ∂gauss9 = 309805 := by
  let L : List (ℝ × ℕ × ℕ) :=
    [(102400, 0, 0), (20480, 1, 0), (1664, 2, 0), (64, 3, 0), (1, 4, 0),
     (-5760, 0, 1), (-576, 1, 1), (-18, 2, 1), (81, 0, 2)]
  have heq : (fun Y : Conf9 => (trialP Y) ^ 2) =
      fun Y => (L.map fun t => t.1 * ((sVal Y) ^ t.2.1 * (WVal Y) ^ t.2.2)).sum := by
    funext Y; unfold trialP; dsimp only [L]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [heq, (gauss9_sum_sW L).2]
  dsimp only [L]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    m_0_0, m_1_0, m_2_0, m_3_0, m_4_0, m_0_1, m_1_1, m_2_1, m_0_2]
  norm_num

theorem gauss9_W_mul_trialP_sq : ∫ Y, WVal Y * (trialP Y) ^ 2 ∂gauss9 = 6185970 := by
  let L : List (ℝ × ℕ × ℕ) :=
    [(102400, 0, 1), (20480, 1, 1), (1664, 2, 1), (64, 3, 1), (1, 4, 1),
     (-5760, 0, 2), (-576, 1, 2), (-18, 2, 2), (81, 0, 3)]
  have heq : (fun Y : Conf9 => WVal Y * (trialP Y) ^ 2) =
      fun Y => (L.map fun t => t.1 * ((sVal Y) ^ t.2.1 * (WVal Y) ^ t.2.2)).sum := by
    funext Y; unfold trialP; dsimp only [L]; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [heq, (gauss9_sum_sW L).2]
  dsimp only [L]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    m_0_1, m_1_1, m_2_1, m_3_1, m_4_1, m_0_2, m_1_2, m_2_2, m_0_3]
  norm_num

theorem gauss9_kinetic_bracket :
    ∫ Y, (trialP Y * trialNP Y + (9 / 2 - sVal Y / 4) * (trialP Y) ^ 2) ∂gauss9 = 2532141 / 4 := by
  let L : List (ℝ × ℕ × ℕ) :=
    [(276480, 0, 0), (77568, 1, 0), (6016, 2, 0), (92, 3, 0), (-15 / 2, 4, 0), (-1 / 4, 5, 0),
     (-32256, 0, 1), (-3132, 1, 1), (-9, 2, 1), (9 / 2, 3, 1), (1377 / 2, 0, 2), (-81 / 4, 1, 2)]
  have heq : (fun Y : Conf9 => trialP Y * trialNP Y + (9 / 2 - sVal Y / 4) * (trialP Y) ^ 2) =
      fun Y => (L.map fun t => t.1 * ((sVal Y) ^ t.2.1 * (WVal Y) ^ t.2.2)).sum := by
    funext Y; unfold trialP trialNP; dsimp only [L]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring
  rw [heq, (gauss9_sum_sW L).2]
  dsimp only [L]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    m_0_0, m_1_0, m_2_0, m_3_0, m_4_0, m_5_0, m_0_1, m_1_1, m_2_1, m_3_1, m_0_2, m_1_2]
  norm_num

theorem variational_vacuum_energy_exact :
    let ω : ℝ := 4 / 3
    (ω * (∫ Y, (∑ k : Fin 9, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) ∂gauss9) +
      (8 * ω ^ 2)⁻¹ * (∫ Y, WVal Y * (trialP Y) ^ 2 ∂gauss9)) /
      (∫ Y, (trialP Y) ^ 2 ∂gauss9) = 81855873 / 19827520 := by
  dsimp only
  rw [gauss9_shifted_grad_eq_bracket, gauss9_kinetic_bracket, gauss9_W_mul_trialP_sq, gauss9_trialP_sq]
  norm_num

def lebPi (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n => (volume : Measure ℝ))

private instance (n : ℕ) : SigmaFinite (lebPi n) := by unfold lebPi; infer_instance

private lemma gaussPi_eq_withDensity_lebPi (n : ℕ) :
    gaussPi n = (lebPi n).withDensity (fun Y => ∏ k : Fin n, gaussianPDF 0 1 (Y k)) := by
  have hmeas : Measurable (fun Y : Fin n → ℝ => ∏ k : Fin n, gaussianPDF 0 1 (Y k)) :=
    Finset.measurable_prod _ fun k _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)
  unfold gaussPi
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : ∫⁻ Y in Set.univ.pi s, ∏ k : Fin n, gaussianPDF 0 1 (Y k) ∂(lebPi n) =
      ∫⁻ Y, ∏ k : Fin n, (s k).indicator (gaussianPDF 0 1) (Y k) ∂(lebPi n) := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
    congr 1; funext Y
    by_cases hY : Y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hY]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Set.indicator_of_mem (hY k (Set.mem_univ k))]
    · rw [Set.indicator_of_notMem hY]
      simp only [Set.mem_univ_pi, not_forall] at hY
      rcases hY with ⟨k, hk⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ k) (Set.indicator_of_notMem hk _)
  rw [hind]

  have hprod_lint : ∀ (m : ℕ) (f : Fin m → ℝ → ENNReal), (∀ k, Measurable (f k)) →
      ∫⁻ Y : Fin m → ℝ, ∏ k : Fin m, f k (Y k) ∂(lebPi m) = ∏ k : Fin m, ∫⁻ x : ℝ, f k x := by
    intro m
    induction m with
    | zero =>
      intro f _
      have hvol : (lebPi 0) Set.univ = 1 := by
        unfold lebPi
        have h : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ => Set.univ) := by ext; simp
        rw [h, Measure.pi_pi]; simp
      simp [hvol]
    | succ m ihm =>
      intro f hf
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0
      have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod (lebPi m)) (lebPi (m + 1)) :=
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      rw [← hmp.lintegral_comp_emb e.symm.measurableEmbedding]
      have hsplit : (fun p : ℝ × (Fin m → ℝ) => ∏ k : Fin (m + 1), f k (e.symm p k)) =
          fun p => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j) := by
        funext ⟨t, y⟩
        rw [Fin.prod_univ_succ]
        have h0 : e.symm (t, y) 0 = t := piFinSuccAbove_symm_apply_self 0 t y
        have hsucc : ∀ j : Fin m, e.symm (t, y) j.succ = y j := fun j =>
          Fin.insertNth_apply_succAbove (α := fun _ : Fin (m + 1) => ℝ) 0 t y j
        simp_rw [h0, hsucc]
      have hm_split : Measurable (fun p : ℝ × (Fin m → ℝ) => f 0 p.1 * ∏ j : Fin m, f j.succ (p.2 j)) :=
        ((hf 0).comp measurable_fst).mul
          (Finset.measurable_prod _ fun j _ => (hf j.succ).comp ((measurable_pi_apply j).comp measurable_snd))
      rw [hsplit, lintegral_prod _ hm_split.aemeasurable]
      have hinner : ∀ x : ℝ, ∫⁻ y : Fin m → ℝ, f 0 x * ∏ j : Fin m, f j.succ (y j) ∂(lebPi m) =
          f 0 x * ∫⁻ y : Fin m → ℝ, ∏ j : Fin m, f j.succ (y j) ∂(lebPi m) := fun x =>
        lintegral_const_mul _ (Finset.measurable_prod _ fun (j : Fin m) _ => (hf j.succ).comp (measurable_pi_apply j))
      have houter : (∫⁻ x : ℝ, ∫⁻ y : Fin m → ℝ, f 0 x * ∏ j : Fin m, f j.succ (y j) ∂(lebPi m)) =
          ∫⁻ x : ℝ, f 0 x * ∫⁻ y : Fin m → ℝ, ∏ j : Fin m, f j.succ (y j) ∂(lebPi m) :=
        lintegral_congr hinner
      change (∫⁻ x : ℝ, ∫⁻ y : Fin m → ℝ, f 0 x * ∏ j : Fin m, f j.succ (y j) ∂(lebPi m)) = _
      rw [houter, lintegral_mul_const _ (hf 0), ihm (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]
  rw [hprod_lint n (fun k => (s k).indicator (gaussianPDF 0 1))
    (fun k => (measurable_gaussianPDF 0 1).indicator (hs k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [lintegral_indicator (hs k), gauss1, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    withDensity_apply _ (hs k)]

private lemma gaussPi_integral_eq_lebPi (n : ℕ) (f : (Fin n → ℝ) → ℝ) :
    ∫ Y : Fin n → ℝ, f Y ∂(gaussPi n) =
      ((Real.sqrt (2 * Real.pi))⁻¹) ^ n *
        ∫ Y : Fin n → ℝ, f Y * Real.exp (-(∑ k : Fin n, (Y k) ^ 2) / 2) ∂(lebPi n) := by
  have hmeas : Measurable (fun Y : Fin n → ℝ => ∏ k : Fin n, gaussianPDF 0 1 (Y k)) :=
    Finset.measurable_prod _ fun k _ => (measurable_gaussianPDF 0 1).comp (measurable_pi_apply k)
  have hlt : ∀ᵐ Y ∂(lebPi n), (∏ k : Fin n, gaussianPDF 0 1 (Y k)) < ⊤ :=
    ae_of_all _ fun Y => ENNReal.prod_lt_top fun k _ => gaussianPDF_lt_top (μ := 0) (v := 1) (x := Y k)
  rw [gaussPi_eq_withDensity_lebPi n, integral_withDensity_eq_integral_toReal_smul hmeas hlt]
  have hpdf : ∀ Y : Fin n → ℝ,
      (∏ k : Fin n, gaussianPDF 0 1 (Y k)).toReal =
        ((Real.sqrt (2 * Real.pi))⁻¹) ^ n * Real.exp (-(∑ k : Fin n, (Y k) ^ 2) / 2) := fun Y => by
    rw [ENNReal.toReal_prod]
    have h1 : ∀ k : Fin n, (gaussianPDF 0 1 (Y k)).toReal =
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(Y k) ^ 2 / 2) := fun k => by
      rw [gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal_def]
      simp only [sub_zero, NNReal.coe_one, mul_one]
    simp_rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum]
    congr 2
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  simp_rw [smul_eq_mul, hpdf]
  rw [← integral_const_mul]
  congr 1; funext Y; ring

private lemma lebPi_integral_comp_mul_left : ∀ (n : ℕ) {c : ℝ}, 0 < c → ∀ (f : (Fin n → ℝ) → ℝ),
    ∫ X : Fin n → ℝ, f (fun k => c * X k) ∂(lebPi n) = (c⁻¹) ^ n * ∫ Y : Fin n → ℝ, f Y ∂(lebPi n) := by
  intro n
  induction n with
  | zero =>
    intro c _ f
    have hu : ∀ X : Fin 0 → ℝ, (fun k => c * X k) = X := fun X => funext fun i => i.elim0
    simp [hu]
  | succ m _ =>
    intro c hc f
    let sc : (Fin (m + 1) → ℝ) ≃ᵐ (Fin (m + 1) → ℝ) :=
      { toFun := fun X k => c * X k
        invFun := fun Y k => c⁻¹ * Y k
        left_inv := fun X => funext fun k => by field_simp
        right_inv := fun Y => funext fun k => by field_simp
        measurable_toFun := Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k)
        measurable_invFun := Measurable.of_eval fun k => measurable_const.mul (measurable_pi_apply k) }
    have hmap : (lebPi (m + 1)).map sc = (ENNReal.ofReal (c⁻¹)) ^ (m + 1) • lebPi (m + 1) := by
      have hmap' : lebPi (m + 1) = (ENNReal.ofReal c) ^ (m + 1) • (lebPi (m + 1)).map sc := by
        open scoped Pointwise in
        unfold lebPi
        refine Measure.pi_eq fun s _ => ?_
        rw [smul_apply, smul_eq_mul, MeasurableEquiv.map_apply]
        have hpre : sc ⁻¹' Set.univ.pi s = Set.univ.pi (fun k => (fun x : ℝ => c * x) ⁻¹' s k) := by
          ext X; simp [sc]
        rw [hpre, Measure.pi_pi]
        have hvol1 : ∀ k : Fin (m + 1), volume ((fun x : ℝ => c * x) ⁻¹' s k) =
            ENNReal.ofReal c⁻¹ * volume (s k) := fun k => by
          have hsmul : (fun x : ℝ => c * x) ⁻¹' s k = (c⁻¹) • s k := by
            ext x
            simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem₀ (inv_ne_zero hc.ne'),
              inv_inv, smul_eq_mul]
          rw [hsmul, Measure.addHaar_smul volume c⁻¹ (s k)]
          simp [abs_of_pos (inv_pos.mpr hc)]
        simp_rw [hvol1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [← mul_assoc, ← mul_pow, ← ENNReal.ofReal_mul hc.le, mul_inv_cancel₀ hc.ne',
          ENNReal.ofReal_one, one_pow, one_mul]
      calc (lebPi (m + 1)).map sc
          = ((ENNReal.ofReal c⁻¹) ^ (m + 1) * (ENNReal.ofReal c) ^ (m + 1)) • (lebPi (m + 1)).map sc := by
            rw [← mul_pow, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne',
              ENNReal.ofReal_one, one_pow, one_smul]
        _ = (ENNReal.ofReal c⁻¹) ^ (m + 1) • ((ENNReal.ofReal c) ^ (m + 1) • (lebPi (m + 1)).map sc) :=
            mul_smul _ _ _
        _ = (ENNReal.ofReal c⁻¹) ^ (m + 1) • lebPi (m + 1) := by rw [← hmap']
    change ∫ X : Fin (m + 1) → ℝ, f (sc X) ∂(lebPi (m + 1)) = _
    rw [← sc.measurableEmbedding.integral_map f, hmap, integral_smul_measure]
    simp only [smul_eq_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (inv_nonneg.mpr hc.le)]

def psiPhys (X : Conf9) : ℝ :=
  trialP (fun k => Real.sqrt (8 / 3) * X k) * Real.exp (-(2 / 3 : ℝ) * sVal X)

theorem variational_rayleigh_L2_exact :
    0 < ∫ X, (psiPhys X) ^ 2 ∂leb9 ∧
    (∫ X, ((1 / 2 : ℝ) * (∑ k : Fin 9, (pderiv9 k psiPhys X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (psiPhys X) ^ 2) ∂leb9) /
      (∫ X, (psiPhys X) ^ 2 ∂leb9) = 81855873 / 19827520 := by
  let c : ℝ := Real.sqrt (8 / 3)
  have hc : 0 < c := Real.sqrt_pos.mpr (by norm_num)
  have hc2 : c ^ 2 = 8 / 3 := Real.sq_sqrt (by norm_num)
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hfac_pos : 0 < (c⁻¹) ^ 9 * (Real.sqrt (2 * Real.pi)) ^ 9 := by positivity

  have hconv : ∀ F : Conf9 → ℝ,
      ∫ X, F (fun k => c * X k) * Real.exp (-(4 / 3 : ℝ) * sVal X) ∂leb9 =
        ((c⁻¹) ^ 9 * (Real.sqrt (2 * Real.pi)) ^ 9) * ∫ Y, F Y ∂gauss9 := fun F => by
    have hscale : ∀ X : Conf9, -(4 / 3 : ℝ) * sVal X = -(∑ k : Fin 9, (c * X k) ^ 2) / 2 := fun X => by
      rw [sVal_eq_sum_sq]
      have h1 : ∑ k : Fin 9, (c * X k) ^ 2 = c ^ 2 * ∑ k : Fin 9, (X k) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, hc2]; ring
    have heq : (fun X : Conf9 => F (fun k => c * X k) * Real.exp (-(4 / 3 : ℝ) * sVal X)) =
        fun X => (fun Y : Conf9 => F Y * Real.exp (-(∑ k : Fin 9, (Y k) ^ 2) / 2)) (fun k => c * X k) := by
      funext X; rw [hscale X]
    change ∫ X : Fin 9 → ℝ, F (fun k => c * X k) * Real.exp (-(4 / 3 : ℝ) * sVal X) ∂(lebPi 9) = _
    rw [heq, lebPi_integral_comp_mul_left 9 hc (fun Y : Fin 9 → ℝ => F Y * Real.exp (-(∑ k : Fin 9, (Y k) ^ 2) / 2))]
    have hg := gaussPi_integral_eq_lebPi 9 F
    have hinv : ((Real.sqrt (2 * Real.pi)) ^ 9) * (((Real.sqrt (2 * Real.pi))⁻¹) ^ 9) = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hpi.ne', one_pow]
    calc (c⁻¹) ^ 9 * ∫ Y, F Y * Real.exp (-(∑ k : Fin 9, (Y k) ^ 2) / 2) ∂(lebPi 9)
        = (c⁻¹) ^ 9 * (Real.sqrt (2 * Real.pi)) ^ 9 *
            (((Real.sqrt (2 * Real.pi))⁻¹) ^ 9 *
              ∫ Y, F Y * Real.exp (-(∑ k : Fin 9, (Y k) ^ 2) / 2) ∂(lebPi 9)) := by
          rw [mul_assoc, ← mul_assoc ((Real.sqrt (2 * Real.pi)) ^ 9), hinv, one_mul]
      _ = ((c⁻¹) ^ 9 * (Real.sqrt (2 * Real.pi)) ^ 9) * ∫ Y, F Y ∂gauss9 := by rw [← hg]

  have hden : ∫ X, (psiPhys X) ^ 2 ∂leb9 =
      ((c⁻¹) ^ 9 * (Real.sqrt (2 * Real.pi)) ^ 9) * ∫ Y, (trialP Y) ^ 2 ∂gauss9 := by
    have heq : (fun X : Conf9 => (psiPhys X) ^ 2) =
        fun X => (trialP (fun k => c * X k)) ^ 2 * Real.exp (-(4 / 3 : ℝ) * sVal X) := by
      funext X; unfold psiPhys
      rw [mul_pow, ← Real.exp_natCast_mul]; congr 2; ring
    rw [heq]; exact hconv (fun Y => (trialP Y) ^ 2)

  have hpd_psi : ∀ k X, pderiv9 k psiPhys X =
      c * (dTrialP k (fun j => c * X j) - (1 / 2 : ℝ) * (c * X k) * trialP (fun j => c * X j)) *
        Real.exp (-(2 / 3 : ℝ) * sVal X) := fun k X => by
    unfold pderiv9 pderivN psiPhys
    have hP_comp : HasDerivAt (fun t : ℝ => trialP (fun j => c * Function.update X k t j))
        (c * dTrialP k (fun j => c * X j)) (X k) := by
      have hfun : (fun t : ℝ => trialP (fun j => c * Function.update X k t j)) =
          fun t => trialP (Function.update (fun j => c * X j) k (c * t)) := by
        funext t; congr 1; funext j
        by_cases hjk : j = k
        · subst hjk; simp
        · simp [Function.update_of_ne hjk]
      rw [hfun]
      have hlin : HasDerivAt (fun t : ℝ => c * t) c (X k) := by simpa using (hasDerivAt_id' (X k)).const_mul c
      have hcomp := (trialP_hasDerivAt (fun j => c * X j) k).comp (X k) hlin
      convert hcomp using 1
      · rfl
      · ring
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(2 / 3 : ℝ) * sVal (Function.update X k t)))
        ((-(4 / 3 : ℝ) * X k) * Real.exp (-(2 / 3 : ℝ) * sVal X)) (X k) := by
      have harg : HasDerivAt (fun t : ℝ => -(2 / 3 : ℝ) * sVal (Function.update X k t))
          (-(4 / 3 : ℝ) * X k) (X k) := by
        convert (sVal_hasDerivAt X k).const_mul (-(2 / 3 : ℝ)) using 1; ring
      have hself : Function.update X k (X k) = X := Function.update_eq_self _ _
      convert harg.exp using 1
      rw [hself]; ring
    have hmul := hP_comp.fun_mul hexp
    rw [hmul.deriv, Function.update_eq_self]
    have h43 : -(4 / 3 : ℝ) * X k = -(1 / 2 : ℝ) * c ^ 2 * X k := by rw [hc2]; ring
    rw [h43]; ring

  have hW_scale : ∀ X : Conf9, (1 / 2 : ℝ) * WVal X =
      (8 * (4 / 3 : ℝ) ^ 2)⁻¹ * WVal (fun k => c * X k) := fun X => by
    have hpair : ∀ i j : Fin 3,
        normSq3 (cross3 (vec3 (fun k => c * X k) i) (vec3 (fun k => c * X k) j)) =
          c ^ 4 * normSq3 (cross3 (vec3 X i) (vec3 X j)) := fun i j => by
      unfold normSq3 dot3 cross3 vec3
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    unfold WVal
    rw [hpair 0 1, hpair 0 2, hpair 1 2]
    have hc4 : c ^ 4 = 64 / 9 := by rw [show c ^ 4 = (c ^ 2) ^ 2 by ring, hc2]; norm_num
    rw [hc4]; ring

  have hnum : ∫ X, ((1 / 2 : ℝ) * (∑ k : Fin 9, (pderiv9 k psiPhys X) ^ 2) +
        (1 / 2 : ℝ) * WVal X * (psiPhys X) ^ 2) ∂leb9 =
      ((c⁻¹) ^ 9 * (Real.sqrt (2 * Real.pi)) ^ 9) *
        ∫ Y, ((4 / 3 : ℝ) * (∑ k : Fin 9, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) +
          (8 * (4 / 3 : ℝ) ^ 2)⁻¹ * (WVal Y * (trialP Y) ^ 2)) ∂gauss9 := by
    have heq : (fun X : Conf9 => (1 / 2 : ℝ) * (∑ k : Fin 9, (pderiv9 k psiPhys X) ^ 2) +
          (1 / 2 : ℝ) * WVal X * (psiPhys X) ^ 2) =
        fun X => ((4 / 3 : ℝ) * (∑ k : Fin 9,
            (dTrialP k (fun j => c * X j) - (1 / 2 : ℝ) * (c * X k) * trialP (fun j => c * X j)) ^ 2) +
          (8 * (4 / 3 : ℝ) ^ 2)⁻¹ * (WVal (fun j => c * X j) * (trialP (fun j => c * X j)) ^ 2)) *
          Real.exp (-(4 / 3 : ℝ) * sVal X) := by
      funext X
      simp_rw [hpd_psi]
      have hsum_eq : ∑ k : Fin 9, (c * (dTrialP k (fun j => c * X j) - (1 / 2 : ℝ) * (c * X k) *
            trialP (fun j => c * X j)) * Real.exp (-(2 / 3 : ℝ) * sVal X)) ^ 2 =
          (c ^ 2 * Real.exp (-(4 / 3 : ℝ) * sVal X)) *
            ∑ k : Fin 9, (dTrialP k (fun j => c * X j) - (1 / 2 : ℝ) * (c * X k) *
              trialP (fun j => c * X j)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_pow, mul_pow, ← Real.exp_natCast_mul]
        have : (2 : ℕ) * (-(2 / 3 : ℝ) * sVal X) = -(4 / 3 : ℝ) * sVal X := by push_cast; ring
        rw [this]; ring
      rw [hsum_eq, hc2, hW_scale X]
      unfold psiPhys
      rw [mul_pow, ← Real.exp_natCast_mul]
      have : (2 : ℕ) * (-(2 / 3 : ℝ) * sVal X) = -(4 / 3 : ℝ) * sVal X := by push_cast; ring
      rw [this]; ring
    rw [heq]
    exact hconv (fun Y => (4 / 3 : ℝ) * (∑ k : Fin 9, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) +
      (8 * (4 / 3 : ℝ) ^ 2)⁻¹ * (WVal Y * (trialP Y) ^ 2))
  have hint_g1 : Integrable (fun Y : Conf9 => ∑ k : Fin 9, (dTrialP k Y - (1 / 2 : ℝ) * Y k * trialP Y) ^ 2) gauss9 :=
    integrable_finsetSum _ fun k _ => (polyGrowth_pow
      (polyGrowth_sub (polyGrowth_dTrialP k)
        (polyGrowth_mul (polyGrowth_const_mul (1 / 2) (polyGrowth_coord k)) polyGrowth_trialP)) 2).integrable
  have hint_g2 : Integrable (fun Y : Conf9 => WVal Y * (trialP Y) ^ 2) gauss9 :=
    (polyGrowth_mul polyGrowth_WVal (polyGrowth_pow polyGrowth_trialP 2)).integrable
  rw [hden, hnum, integral_add (hint_g1.const_mul _) (hint_g2.const_mul _),
    integral_const_mul, integral_const_mul]
  constructor
  · rw [gauss9_trialP_sq]; positivity
  · rw [mul_div_mul_left _ _ hfac_pos.ne']
    exact variational_vacuum_energy_exact

end YMMassGap.Bending.GaussCost.MatrixValley
