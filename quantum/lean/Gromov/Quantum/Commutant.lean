module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped Topology ComplexStarModule ComplexOrder
open Filter Complex NormedSpace

namespace Gromov.Quantum.Commutant

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A] [StarModule ℂ A]

def Preserves (M : Set A) (u : A) : Prop := ∀ a ∈ M, Commute u a

def Rigid (M : Set A) (φ : A →L[ℂ] ℂ) : Prop :=
  ∀ u ∈ unitary A, Preserves M u → ∀ b : A, φ (star u * b * u) = φ b

def Mobile (M : Set A) (φ : A →L[ℂ] ℂ) : Prop :=
  ∃ h b : A, IsSelfAdjoint h ∧ Preserves M h ∧ IsSelfAdjoint b ∧ φ (b * h) ≠ φ (h * b)

omit [NormedAlgebra ℂ A] [StarModule ℂ A] in
theorem fixes_operator {u a : A} (hu : u ∈ unitary A) (ha : Commute u a) :
    star u * a * u = a := by
  rw [mul_assoc, ← ha.eq, ← mul_assoc, (Unitary.mem_iff.mp hu).1, one_mul]

omit [NormedAlgebra ℂ A] [StarModule ℂ A] in
theorem Preserves.adjoint {M : Set A} {u : A} (h : Preserves M u) (hu : u ∈ unitary A) :
    Preserves M (star u) := by
  obtain ⟨hl, hr⟩ := Unitary.mem_iff.mp hu
  let v : Aˣ := ⟨u, star u, hr, hl⟩
  exact fun a ha => Commute.units_inv_left (u := v) (h a ha)

theorem rigid_of_not_mobile {M : Set A} {φ : A →L[ℂ] ℂ} (hn : ¬ Mobile M φ) :
    Rigid M φ := by
  intro u hu h b
  have hs := h.adjoint hu
  have commute (x : A) (hx : IsSelfAdjoint x) (hm : Preserves M x) (y : A) :
      φ (y * x) = φ (x * y) := by
    have test (z : selfAdjoint A) : φ ((z : A) * x) = φ (x * (z : A)) :=
      by_contra fun he => hn ⟨x, z, hx, hm, z.prop, he⟩
    rw [← realPart_add_I_smul_imaginaryPart y]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      test (ℜ y), test (ℑ y)]
  have hre : Preserves M (ℜ u : A) := by
    rw [realPart_apply_coe]
    exact fun a ha => ((h a ha).add_left (hs a ha)).smul_left _
  have him : Preserves M (ℑ u : A) := by
    rw [imaginaryPart_apply_coe]
    exact fun a ha => (((h a ha).sub_left (hs a ha)).smul_left _).smul_left _
  have move (y : A) : φ (y * u) = φ (u * y) := by
    rw [← realPart_add_I_smul_imaginaryPart u]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      commute _ (ℜ u).prop hre y, commute _ (ℑ u).prop him y]
  rw [move, ← mul_assoc, (Unitary.mem_iff.mp hu).2, one_mul]

def flow (h : A) (t : ℝ) : A := NormedSpace.exp (t • (I • h))

omit [StarRing A] [StarModule ℂ A] in
@[simp] theorem flow_zero (h : A) : flow h 0 = 1 := by simp [flow]

omit [StarRing A] [StarModule ℂ A] in
theorem flow_preserves {M : Set A} {h : A} (hm : Preserves M h) (t : ℝ) :
    Preserves M (flow h t) :=
  fun a ha => (((hm a ha).smul_left I).smul_left t).exp_left

variable [CompleteSpace A] [ContinuousStar A]

theorem flow_unitary {h : A} (hh : IsSelfAdjoint h) (t : ℝ) :
    flow h t ∈ unitary A := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  apply exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, star_trivial,
    skewAdjoint.mem_iff.mp (hh.smul_mem_skewAdjoint conj_I), smul_neg]

omit [StarRing A] [StarModule ℂ A] [ContinuousStar A] in
theorem continuous_flow (h : A) : Continuous (flow h) :=
  continuous_iff_continuousAt.mpr fun t =>
    (hasDerivAt_exp_smul_const (I • h) t).continuousAt

theorem response_deriv (φ : A →L[ℂ] ℂ) {h : A} (hh : IsSelfAdjoint h) (b : A) :
    HasDerivAt (fun t => φ (star (flow h t) * b * flow h t))
      (I * (φ (b * h) - φ (h * b))) 0 := by
  have d : HasDerivAt (flow h) (I • h) 0 := by
    simpa [flow] using! hasDerivAt_exp_smul_const (I • h) (0 : ℝ)
  have ds : HasDerivAt (fun t => star (flow h t)) (-(I • h)) 0 := by
    simp only [flow, star_exp, star_smul, star_trivial, hh.star_eq, Complex.star_def,
      conj_I, neg_smul]
    simpa using hasDerivAt_exp_smul_const (-(I • h)) (0 : ℝ)
  have dp := (ds.mul_const b).mul d
  have dc := (φ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dp
  simpa [Function.comp_def, Pi.mul_def, smul_mul_assoc, mul_smul_comm, mul_sub,
    sub_eq_neg_add, mul_add] using dc

theorem mobile_iff_not_rigid (M : Set A) (φ : A →L[ℂ] ℂ) :
    Mobile M φ ↔ ¬ Rigid M φ := by
  refine ⟨?_, fun hn => by_contra fun hm => hn (rigid_of_not_mobile hm)⟩
  rintro ⟨h, b, hh, hm, _, he⟩ hr
  have sep := (response_deriv φ hh b).eventually_ne (c := φ b)
    (mul_ne_zero I_ne_zero (sub_ne_zero.mpr he))
  obtain ⟨t, ht⟩ := sep.exists
  exact ht (hr _ (flow_unitary hh t) (flow_preserves hm t) b)

theorem local_bend {M : Set A} {φ : A →L[ℂ] ℂ} (hn : ¬ Rigid M φ) :
    ∃ h b : A, IsSelfAdjoint h ∧ IsSelfAdjoint b ∧ Continuous (flow h) ∧ flow h 0 = 1 ∧
      (∀ t, flow h t ∈ unitary A ∧ Preserves M (flow h t) ∧
        ∀ a ∈ M, star (flow h t) * a * flow h t = a) ∧
      ∀ᶠ t in 𝓝[≠] (0 : ℝ), φ (star (flow h t) * b * flow h t) ≠ φ b := by
  obtain ⟨h, b, hh, hm, hb, he⟩ := (mobile_iff_not_rigid M φ).mpr hn
  exact ⟨h, b, hh, hb, continuous_flow h, flow_zero h, fun t =>
    ⟨flow_unitary hh t, flow_preserves hm t, fun a ha =>
      fixes_operator (flow_unitary hh t) (flow_preserves hm t a ha)⟩,
    (response_deriv φ hh b).eventually_ne (mul_ne_zero I_ne_zero (sub_ne_zero.mpr he))⟩

section States

def IsState (φ : A →L[ℂ] ℂ) : Prop := φ 1 = 1 ∧ ∀ x : A, 0 ≤ φ (star x * x)

def transport (u : A) (φ : A →L[ℂ] ℂ) : A →L[ℂ] ℂ where
  toFun x := φ (star u * x * u)
  map_add' x y := by simp [mul_add, add_mul]
  map_smul' z x := by simp
  cont := by fun_prop

omit [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] in
theorem transport_apply (u : A) (φ : A →L[ℂ] ℂ) (b : A) :
    transport u φ b = φ (star u * b * u) := rfl

omit [StarModule ℂ A] [ContinuousStar A] [CompleteSpace A] in
theorem IsState.transport_unitary {φ : A →L[ℂ] ℂ} (hφ : IsState φ)
    {u : A} (hu : u ∈ unitary A) : IsState (transport u φ) := by
  constructor
  · change φ (star u * 1 * u) = 1
    rw [mul_one, (Unitary.mem_iff.mp hu).1, hφ.1]
  · intro x
    change 0 ≤ φ (star u * (star x * x) * u)
    simpa [mul_assoc] using hφ.2 (x * u)

end States

namespace Qubit

open scoped Matrix.Norms.L2Operator

abbrev Q := Matrix (Fin 2) (Fin 2) ℂ

def X : Q := !![0, 1; 1, 0]
def Y : Q := !![0, -I; I, 0]
def P : Q := !![1, 0; 0, 0]

def ground : Q →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ 0 0)

@[simp] theorem ground_apply (a : Q) : ground a = a 0 0 := rfl

theorem ground_state : IsState ground := by
  constructor
  · simp
  · intro a
    rw [ground_apply, Matrix.mul_apply]
    exact Finset.sum_nonneg fun j _ => star_mul_self_nonneg (a j 0)

theorem X_self : IsSelfAdjoint X := by
  change star X = X
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, X]

theorem Y_self : IsSelfAdjoint Y := by
  change star Y = Y
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply, Y]

theorem mobile_X : Mobile {X} ground := by
  refine ⟨X, Y, X_self, ?_, Y_self, ?_⟩
  · rintro a (rfl : a = X)
    exact Commute.refl X
  · simp [X, Y]
    exact neg_ne_self.mpr I_ne_zero

theorem Y_response : HasDerivAt (fun t => ground (star (flow X t) * Y * flow X t)) 2 0 := by
  convert response_deriv ground X_self Y using 1
  simp [X, Y, mul_sub, ← one_add_one_eq_two]

theorem rigid_XP (φ : Q →L[ℂ] ℂ) : Rigid {X, P} φ := by
  intro u hu hp b
  have he (i j : Fin 2) : (u * P) i j = (P * u) i j := by rw [(hp P (by simp)).eq]
  have hx : (u * X) 0 1 = (X * u) 0 1 := by rw [(hp X (by simp)).eq]
  have h₀ : u 0 1 = 0 := by
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two, eq_comm] using he 0 1
  have h₁ : u 1 0 = 0 := by
    simpa [P, Matrix.mul_apply, Fin.sum_univ_two] using he 1 0
  have hd : u 0 0 = u 1 1 := by
    simpa [X, Matrix.mul_apply, Fin.sum_univ_two] using hx
  apply congrArg φ
  apply fixes_operator hu
  change u * b = b * u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hd, h₀, h₁] <;> exact mul_comm _ _

def Z : Q := !![1, 0; 0, -1]

theorem equal_readings_XP :
    ∃ φ ψ : Q →L[ℂ] ℂ, IsState φ ∧ IsState ψ ∧ φ X = ψ X ∧ φ P = ψ P ∧ φ Y ≠ ψ Y := by
  have hz : Z ∈ unitary Q := by
    rw [Unitary.mem_iff]
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have zx : star Z * X * Z = -X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have zp : star Z * P * Z = P := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [P, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  have zy : star Z * Y * Z = -Y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Y, Z, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]
  obtain ⟨t, ht⟩ := (Y_response.eventually_ne (c := 0) two_ne_zero).exists
  let φ := transport (flow X t) ground
  have hφ : IsState φ := ground_state.transport_unitary (flow_unitary X_self t)
  have fx : φ X = 0 := by
    have hc : Commute (flow X t) X := (((Commute.refl X).smul_left I).smul_left t).exp_left
    change ground (star (flow X t) * X * flow X t) = 0
    rw [fixes_operator (flow_unitary X_self t) hc]
    simp [X]
  refine ⟨φ, transport Z φ, hφ, hφ.transport_unitary hz, ?_, ?_, ?_⟩
  · rw [transport_apply Z φ, zx, map_neg, fx, neg_zero]
  · rw [transport_apply Z φ, zp]
  · rw [transport_apply Z φ, zy, map_neg]
    exact (neg_ne_self.mpr ht).symm

end Qubit

end Gromov.Quantum.Commutant
