module

public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

set_option autoImplicit false

namespace Gromov

open scoped BigOperators
open Matrix
noncomputable section

variable {R : Type*} [CommRing R] {W : Type*} [AddCommGroup W] [Module R W]
variable {ι κ σ : Type*}

def Clears (S : Submodule R W) (e : σ → W) (c : R) : Prop :=
  ∀ j, c • e j ∈ S

def multipliers (S : Submodule R W) (e : σ → W) : Ideal R where
  carrier := {c | Clears S e c}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro a b ha hb i
    rw [add_smul]
    exact S.add_mem (ha i) (hb i)
  smul_mem' := by
    intro a b hb i
    rw [smul_eq_mul, mul_smul]
    exact S.smul_mem a (hb i)

variable [Fintype σ] [DecidableEq σ]

def rows (A : Matrix σ σ R) (e : σ → W) (i : σ) : W :=
  ∑ j, A i j • e j

omit [DecidableEq σ] in
theorem rows_mul (A B : Matrix σ σ R) (e : σ → W) :
    rows A (rows B e) = rows (A * B) e := by
  funext i
  simp only [rows, Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]

theorem clear_adjugate (A : Matrix σ σ R) (e : σ → W) (S : Submodule R W)
    (c : R) (hc : Clears S (rows A e) c) : Clears S e (A.det * c) := by
  intro i
  have hh : c • rows A.adjugate (rows A e) i ∈ S := by
    unfold rows
    rw [Finset.smul_sum]
    refine S.sum_mem fun j _ => ?_
    rw [smul_comm]
    exact S.smul_mem _ (hc j)
  rw [rows_mul, Matrix.adjugate_mul] at hh
  have eq : rows (A.det • (1 : Matrix σ σ R)) e i = A.det • e i := by
    simp [rows, Matrix.one_apply, ite_smul]
  rw [eq, smul_comm, ← mul_smul] at hh
  exact hh

variable [Algebra ℚ R]

theorem derivative_power_step (D : Derivation ℚ R R) (b f : R) (a r : ℕ) :
    b * D (b ^ a * f ^ (r+1)) =
      (a : R) * D b * (b ^ a * f ^ (r+1)) +
      ((↑(r+1 : ℕ) : R) * (b ^ (a+1) * f ^ r)) * D f := by
  cases a with
  | zero =>
    simp only [pow_zero, one_mul, Nat.cast_zero, zero_mul, zero_add,
      Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul, nsmul_eq_mul]
    ring
  | succ a =>
    rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, pow_succ]
    ring

variable [Fintype ι]

def flux (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W) (k : κ) (i : ι) : W :=
  ∑ j, U k j • e (slot i j)

def div (nabla : ι → W →+ W) (v : ι → W) : W := ∑ i, nabla i (v i)

def symb (D : ι → Derivation ℚ R R) (v : ι → W) (f : R) : W :=
  ∑ i, D i f • v i

omit [Fintype σ] [DecidableEq σ] [Algebra ℚ R] in
theorem flux_cleared (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W)
    (S : Submodule R W) (c : R) (hc : Clears S e c) (k : κ) :
    Clears S (flux U slot e k) c := by
  intro i
  rw [flux, Finset.smul_sum]
  refine S.sum_mem fun j _ => ?_
  rw [smul_comm]
  exact S.smul_mem _ (hc (slot i j))

theorem symb_mem (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (v : ι → W) (hv : div nabla v ∈ S) (w : R) (hw : Clears S v w) :
    symb D v w ∈ S := by
  have h : (∑ i, nabla i (w • v i)) ∈ S := S.sum_mem fun i _ => closed i _ (hw i)
  simp_rw [product] at h
  rw [Finset.sum_add_distrib, ← Finset.smul_sum] at h
  exact (S.add_mem_iff_left (S.smul_mem w hv)).mp h

theorem symb_power_step (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (v : ι → W) (b f : R) (a r : ℕ)
    (hw : Clears S v (b ^ a * f ^ (r+1)))
    (hs : symb D v (b ^ a * f ^ (r+1)) ∈ S) :
    (b ^ (a+1) * f ^ r) • symb D v f ∈ S := by
  have h := S.smul_mem b hs
  unfold symb at h
  rw [Finset.smul_sum] at h
  simp_rw [← mul_smul, derivative_power_step, add_smul] at h
  rw [Finset.sum_add_distrib] at h
  have h₁ : (∑ i, ((a : R) * D i b * (b ^ a * f ^ (r+1))) • v i) ∈ S :=
    S.sum_mem fun i _ => by rw [mul_smul]; exact S.smul_mem _ (hw i)
  have h₂ := (S.add_mem_iff_right h₁).mp h
  have h₃ : (↑(r+1 : ℕ) : R) • (b ^ (a+1) * f ^ r) • symb D v f ∈ S := by
    unfold symb
    simp only [Finset.smul_sum, mul_smul] at h₂ ⊢
    exact h₂
  have hu : IsUnit (↑(r+1 : ℕ) : R) := by
    have hn : (↑(r+1 : ℕ) : ℚ) ≠ 0 := by positivity
    simpa using (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℚ R)
  obtain ⟨u,hu⟩ := hu
  rw [← hu] at h₃
  have h₄ := S.smul_mem (↑(u⁻¹) : R) h₃
  rw [← mul_smul, Units.inv_mul, one_smul] at h₄
  exact h₄

variable [Fintype κ]

def Stacked (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W) (f : R)
    (A : Matrix σ σ R) : Prop :=
  ∀ i, ∃ d : κ → R,
    rows A e i - ∑ k, d k • symb D (flux U slot e k) f ∈ S

theorem remove_powers (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W)
    (eqs : ∀ k, div nabla (flux U slot e k) ∈ S)
    (f : R) (A : Matrix σ σ R) (stack : Stacked S D U slot e f A)
    (m a : ℕ) (h : Clears S e (A.det ^ a * f ^ m)) :
    Clears S e (A.det ^ (a + 2 * m)) := by
  induction m generalizing a with
  | zero => simpa using h
  | succ r ih =>
    have step : Clears S (rows A e) (A.det ^ (a+1) * f ^ r) := by
      intro i
      obtain ⟨d, hi⟩ := stack i
      have hsum : (A.det ^ (a+1) * f ^ r) •
          (∑ k, d k • symb D (flux U slot e k) f) ∈ S := by
        rw [Finset.smul_sum]
        refine S.sum_mem fun k _ => ?_
        rw [smul_comm]
        have hv := flux_cleared U slot e S _ h k
        exact S.smul_mem _ (symb_power_step S D _ _ _ a r hv
          (symb_mem S D nabla product closed _ (eqs k) _ hv))
      have tmp := S.smul_mem (A.det ^ (a+1) * f ^ r) hi
      rw [smul_sub] at tmp
      exact (S.sub_mem_iff_left hsum).mp tmp
    have next := clear_adjugate A e S _ step
    rw [← mul_assoc, ← pow_succ'] at next
    rw [show a + 2 * (r + 1) = a + 1 + 1 + 2 * r by omega]
    exact ih _ next

theorem minor_power (S : Submodule R W) (D : ι → Derivation ℚ R R)
    (nabla : ι → W →+ W)
    (product : ∀ i c x, nabla i (c • x) = D i c • x + c • nabla i x)
    (closed : ∀ i x, x ∈ S → nabla i x ∈ S)
    (U : κ → ι → R) (slot : ι → ι → σ) (e : σ → W)
    (eqs : ∀ k, div nabla (flux U slot e k) ∈ S)
    (f : R) (A : Matrix σ σ R) (stack : Stacked S D U slot e f A)
    (m : ℕ) (hf : f ^ m ∈ multipliers S e) :
    A.det ^ (2 * m) ∈ multipliers S e := by
  have h : Clears S e (A.det ^ 0 * f ^ m) := by
    rw [pow_zero, one_mul]
    exact hf
  change Clears S e (A.det ^ (2 * m))
  simpa only [zero_add] using
    remove_powers S D nabla product closed U slot e eqs f A stack m 0 h

end
end Gromov
