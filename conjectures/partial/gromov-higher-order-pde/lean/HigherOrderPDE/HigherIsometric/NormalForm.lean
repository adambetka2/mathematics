module

public import HigherOrderPDE.HigherIsometric.Decomposition
public import HigherOrderPDE.Engine.JetEstimates
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Topology
open Filter Finset Gromov.Targets Gromov.Nash
open HigherOrderPDE.MongeAmpere HigherOrderPDE.Engine

namespace HigherOrderPDE.HigherIsometric.Normal

variable {n q : ℕ}

def tangential (f : R n → R q) (x : R n) (a i j : Fin n) : ℝ :=
  ∑ r, d1 a f x r * d2 i j f x r

def coefficient (f : R n → R q) (x : R n) (i j a : Fin n) : ℝ :=
  ∑ b, (Matrix.of (metric2 f x))⁻¹ a b * tangential f x b i j

def secondForm (f : R n → R q) (x : R n) (i j : Fin n) : R q :=
  fun r => d2 i j f x r - ∑ a, coefficient f x i j a * d1 a f x r

def normalGram (f : R n → R q) (x : R n) : TenP n 4 :=
  fun I => ∑ r, secondForm f x (I 0) (I 1) r * secondForm f x (I 2) (I 3) r

def three (B : TenP n 4) : TenP n 4 :=
  fun I => (1 / 3 : ℝ) * (B I + B ![I 0, I 2, I 1, I 3] + B ![I 0, I 3, I 1, I 2])

def curvature4 (f : R n → R q) (x : R n) : TenP n 4 := three (normalGram f x)

def Omega2 (f : R n → R q) (x : R n) : Target2 n := (metric2 f x, curvature4 f x)

def christoffel (D : Fin n → Mat n) (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * (D i j a + D j i a - D a i j)

def correction (G : Mat n) (D : Fin n → Mat n) : TenP n 4 :=
  fun I => ∑ a, ∑ b, (Matrix.of G)⁻¹ a b * christoffel D a (I 0) (I 1) * christoffel D b (I 2) (I 3)

def Immersed (f : R n → R q) (x : R n) : Prop := (Matrix.of (metric2 f x)).det ≠ 0

lemma metric2_comm (f : R n → R q) (x : R n) (i j : Fin n) :
    metric2 f x i j = metric2 f x j i :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma metric_quadratic (f : R n → R q) (x v : R n) :
    ∑ i, ∑ j, v i * v j * metric2 f x i j = ∑ r, (∑ i, v i * d1 i f x r) ^ 2 := by
  have e (r : Fin q) : (∑ i, v i * d1 i f x r) ^ 2 =
      ∑ i, ∑ j, v i * v j * (d1 i f x r * d1 j f x r) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [e, metric2, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

lemma immersed_iff (f : R n → R q) (x : R n) :
    Immersed f x ↔ LinearIndependent ℝ (fun i => d1 i f x) := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h v hv
    by_contra hne
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    apply h
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨v, fun h0 => hi (congrFun h0 i), ?_⟩
    funext i
    have hr (r : Fin q) : ∑ j, v j * d1 j f x r = 0 := by
      simpa [Finset.sum_apply] using congrFun hv r
    change ∑ j, (∑ r, d1 i f x r * d1 j f x r) * v j = 0
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have : ∑ j, d1 i f x r * d1 j f x r * v j = d1 i f x r * ∑ j, v j * d1 j f x r := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, hr, mul_zero]
  · intro h h0
    obtain ⟨v, hv, he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    apply hv
    have hq : ∑ r, (∑ i, v i * d1 i f x r) ^ 2 = 0 := by
      rw [← metric_quadratic]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun he i
      change ∑ j, metric2 f x i j * v j = 0 at this
      calc ∑ j, v i * v j * metric2 f x i j = v i * ∑ j, metric2 f x i j * v j := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [this, mul_zero]
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun r _ => sq_nonneg _).mp hq
    funext i
    refine h v ?_ i
    funext r
    simpa [Finset.sum_apply] using hz r (mem_univ r)

lemma inverse_symm (f : R n → R q) (x : R n) (a b : Fin n) :
    (Matrix.of (metric2 f x))⁻¹ a b = (Matrix.of (metric2 f x))⁻¹ b a := by
  have h : (Matrix.of (metric2 f x)).transpose = Matrix.of (metric2 f x) := by
    ext i j
    exact metric2_comm f x j i
  have e := Matrix.transpose_nonsing_inv (Matrix.of (metric2 f x))
  rw [h] at e
  exact congrFun (congrFun e b) a

lemma lower_coefficient {f : R n → R q} {x : R n} (h : Immersed f x) (i j b : Fin n) :
    ∑ a, metric2 f x b a * coefficient f x i j a = tangential f x b i j := by
  have hm := Matrix.mul_nonsing_inv (Matrix.of (metric2 f x)) (isUnit_iff_ne_zero.mpr h)
  have e : (Matrix.of (metric2 f x)).mulVec ((Matrix.of (metric2 f x))⁻¹.mulVec
      (fun b => tangential f x b i j)) = fun b => tangential f x b i j := by
    rw [Matrix.mulVec_mulVec, hm, Matrix.one_mulVec]
  exact congrFun e b

theorem secondForm_normal {f : R n → R q} {x : R n} (h : Immersed f x) (i j b : Fin n) :
    ∑ r, d1 b f x r * secondForm f x i j r = 0 := by
  have e : ∑ r, d1 b f x r * ∑ a, coefficient f x i j a * d1 a f x r =
      ∑ a, metric2 f x b a * coefficient f x i j a := by
    simp_rw [Finset.mul_sum, metric2, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [secondForm, mul_sub, Finset.sum_sub_distrib]
  rw [e, lower_coefficient h]
  exact sub_self _

theorem push_forward {f : R n → R q} {x : R n} (h : Immersed f x) (t : Fin n → Fin n → ℝ) :
    IsLeast {s : ℝ | ∃ v : R n, s = ∑ r, (∑ i, ∑ j, t i j * d2 i j f x r +
        ∑ a, v a * d1 a f x r) ^ 2}
      (∑ r, (∑ i, ∑ j, t i j * secondForm f x i j r) ^ 2) := by
  let c : R n := fun a => ∑ i, ∑ j, t i j * coefficient f x i j a
  let N : R q := fun r => ∑ i, ∑ j, t i j * secondForm f x i j r
  have hN (r : Fin q) : ∑ i, ∑ j, t i j * d2 i j f x r = N r + ∑ a, c a * d1 a f x r := by
    have e : ∑ a, c a * d1 a f x r =
        ∑ i, ∑ j, t i j * ∑ a, coefficient f x i j a * d1 a f x r := by
      simp only [c, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e]
    simp only [N, secondForm, mul_sub, Finset.sum_sub_distrib]
    ring
  have ho (v : R n) : ∑ r, N r * ∑ a, v a * d1 a f x r = 0 := by
    have hb (b : Fin n) : ∑ r, d1 b f x r * N r = 0 := by
      simp only [N, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      calc ∑ r, d1 b f x r * (t i j * secondForm f x i j r)
          = t i j * ∑ r, d1 b f x r * secondForm f x i j r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [secondForm_normal h, mul_zero]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a _ => ?_
    calc ∑ r, N r * (v a * d1 a f x r) = v a * ∑ r, d1 a f x r * N r := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hb, mul_zero]
  constructor
  · refine ⟨fun a => -c a, Finset.sum_congr rfl fun r _ => ?_⟩
    rw [hN]
    simp only [neg_mul, Finset.sum_neg_distrib]
    ring
  · rintro _ ⟨v, rfl⟩
    have e : ∑ r, (∑ i, ∑ j, t i j * d2 i j f x r + ∑ a, v a * d1 a f x r) ^ 2 =
        ∑ r, N r ^ 2 + ∑ r, (∑ a, (c a + v a) * d1 a f x r) ^ 2 := by
      have h2 := ho (fun a => c a + v a)
      have : ∀ r, (∑ i, ∑ j, t i j * d2 i j f x r + ∑ a, v a * d1 a f x r) ^ 2 =
          N r ^ 2 + (∑ a, (c a + v a) * d1 a f x r) ^ 2 +
            2 * (N r * ∑ a, (c a + v a) * d1 a f x r) := by
        intro r
        rw [hN]
        have : ∑ a, (c a + v a) * d1 a f x r = ∑ a, c a * d1 a f x r + ∑ a, v a * d1 a f x r := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
        rw [this]
        ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [h2]
      ring
    rw [e]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma d1_metric2 {f : R n → R q} {x : R n} (hf : Reg f x) (k i j : Fin n) :
    d1 k (metric2 f) x i j = ∑ r, (d2 k i f x r * d1 j f x r + d1 i f x r * d2 k j f x r) := by
  have hg : DifferentiableAt ℝ (metric2 f) x := (reg_metric2 hf).atPt.differentiableAt (by simp)
  have h1 : d1 k (metric2 f) x i j = d1 k (fun y => metric2 f y i j) x := by
    have a := (hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hg.hasFDerivAt i) j).fderiv
    exact (congrArg (fun L : R n →L[ℝ] ℝ => L (basisVector k)) a).symm
  have hd (a : Fin n) (r : Fin q) : DifferentiableAt ℝ (fun y => d1 a f y r) x :=
    (reg_coord (reg_d1 hf a) r).atPt.differentiableAt (by simp)
  have hc (a : Fin n) (r : Fin q) : d1 k (fun y => d1 a f y r) x = d2 k a f x r :=
    d1_eval_coord ((reg_d1 hf a).atPt.differentiableAt (by simp)) k r
  rw [h1]
  refine (d1_sum (G := fun r y => d1 i f y r * d1 j f y r)
    (fun r => (hd i r).mul (hd j r)) k).trans ?_
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [d1_fun_mul (hd i r) (hd j r), hc, hc]

lemma tangential_eq {f : R n → R q} {x : R n} (hf : Reg f x) (a i j : Fin n) :
    tangential f x a i j = christoffel (fun k => d1 k (metric2 f) x) a i j := by
  simp only [christoffel, d1_metric2 hf, tangential]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [congrFun (d2_comm hf.atPt i a) r, congrFun (d2_comm hf.atPt j a) r,
    congrFun (d2_comm hf.atPt j i) r]
  ring

theorem normalGram_eq {f : R n → R q} {x : R n} (hf : Reg f x) (h : Immersed f x) :
    normalGram f x = gram2 f x - correction (metric2 f x) (fun k => d1 k (metric2 f) x) := by
  funext I
  have e : normalGram f x I = ∑ r, d2 (I 0) (I 1) f x r * secondForm f x (I 2) (I 3) r := by
    have hz : ∑ r, (∑ a, coefficient f x (I 0) (I 1) a * d1 a f x r) *
        secondForm f x (I 2) (I 3) r = 0 := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun a _ => ?_
      calc ∑ r, coefficient f x (I 0) (I 1) a * d1 a f x r * secondForm f x (I 2) (I 3) r
          = coefficient f x (I 0) (I 1) a * ∑ r, d1 a f x r * secondForm f x (I 2) (I 3) r := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [secondForm_normal h, mul_zero]
    unfold normalGram
    conv_lhs =>
      enter [2, r]
      rw [show secondForm f x (I 0) (I 1) r * secondForm f x (I 2) (I 3) r =
        d2 (I 0) (I 1) f x r * secondForm f x (I 2) (I 3) r -
          (∑ a, coefficient f x (I 0) (I 1) a * d1 a f x r) * secondForm f x (I 2) (I 3) r by
        conv_lhs => rw [secondForm]
        ring]
    rw [Finset.sum_sub_distrib, hz, sub_zero]
  rw [e]
  simp only [secondForm, mul_sub, Finset.sum_sub_distrib, Pi.sub_apply, correction]
  congr 1
  simp only [← tangential_eq hf, coefficient, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [tangential, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring

lemma three_sub (A B : TenP n 4) : three (A - B) = three A - three B := by
  funext I
  simp only [three, Pi.sub_apply]
  ring

theorem curvature4_eq {f : R n → R q} {x : R n} (hf : Reg f x) (h : Immersed f x) :
    curvature4 f x = extrinsic4 f x -
      three (correction (metric2 f x) (fun k => d1 k (metric2 f) x)) := by
  rw [curvature4, normalGram_eq hf h, three_sub]
  rfl

lemma christoffel_symm {D : Fin n → Mat n} (h : ∀ k i j, D k i j = D k j i) (a i j : Fin n) :
    christoffel D a i j = christoffel D a j i := by
  unfold christoffel
  rw [h a i j]
  ring

theorem three_correction_symm {G : Mat n} {D : Fin n → Mat n} (hG : ∀ i j, G i j = G j i)
    (h : ∀ k i j, D k i j = D k j i) : IsSymTen (three (correction G D)) := by
  have hi (a b : Fin n) : (Matrix.of G)⁻¹ a b = (Matrix.of G)⁻¹ b a := by
    have ht : (Matrix.of G).transpose = Matrix.of G := by
      ext i j
      exact hG j i
    have e := Matrix.transpose_nonsing_inv (Matrix.of G)
    rw [ht] at e
    exact congrFun (congrFun e b) a
  have e : three (correction G D) = symTen (correction G D) :=
    three_term_eq_symTen (correction G D)
      (fun a b c d => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        change _ * christoffel D k a b * _ = _ * christoffel D k b a * _
        rw [christoffel_symm h k a b]
        rfl)
      (fun a b c d => Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by
        change _ * _ * christoffel D l c d = _ * _ * christoffel D l d c
        rw [christoffel_symm h l c d]
        rfl)
      (fun a b c d => by
        change ∑ k, ∑ l, (Matrix.of G)⁻¹ k l * christoffel D k a b * christoffel D l c d =
          ∑ k, ∑ l, (Matrix.of G)⁻¹ k l * christoffel D k c d * christoffel D l a b
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [hi l k]
        ring)
  rw [e]
  exact symTen_isSym _

end HigherOrderPDE.HigherIsometric.Normal
end
