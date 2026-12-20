module
public import wave3.free_tori.limit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
@[expose] public section
noncomputable section
namespace Wave3.FreeTori
namespace Mixed
open Matrix Real Wave3.MixedHessian
variable {n : ℕ} (U V : Fin n → ℝ → ℝ) (N : ℝ)
abbrev Domain (n : ℕ) := Fin 2 ⊕ Fin n
abbrev Block (n : ℕ) := Fin n ⊕ Fin n

def w (i : Fin n) : Domain n → ℤ :=
  Sum.elim (fun a => if a = 0 then 1 else 0) (fun j => if i = j then 1 else 0)

def v : Domain n → ℤ := Sum.elim (fun a => if a = 1 then 1 else 0) (fun _ => 1)

def W : Block n → Space (Domain n) → ℝ :=
  Sum.elim (fun i => modR N (U i) (V i) (w i) v) (fun i => modI N (U i) (V i) (w i) v)

def A (x : Space (Domain n)) : Matrix (Block n) (Block n) ℝ :=
  of fun i j => H (W U V N i) (.inl (Sum.elim (fun _ => 0) (fun _ => 1) j))
    (.inr (Sum.elim id id j)) x

def P (x : Space (Domain n)) : Matrix (Block n) (Block n) ℝ :=
  of (Sum.elim (fun i => Pi.single (.inl i) (cos (angle (w i) x)) +
    Pi.single (.inr i) (sin (angle (w i) x))) (fun i =>
    Pi.single (.inl i) (-sin (angle (w i) x)) + Pi.single (.inr i) (cos (angle (w i) x))))

set_option maxHeartbeats 1600000 in
theorem rotated (hu : ∀ i, Loop (U i)) (hv : ∀ i, Loop (V i))
    (hN : N ≠ 0) (x : Space (Domain n)) :
    M U V N⁻¹ (angle v x) = of (fun i j =>
      Sum.elim (fun _ => N⁻¹) (fun _ => 1) j * (P x * A U V N x) i j) := by
  have pm (B C : Matrix (Block n) (Block n) ℝ) (i j) : (B*C) i j = B i ⬝ᵥ (fun l => C l j) := rfl
  have po (i) : P x i = Sum.elim (fun a => Pi.single (.inl a) (cos (angle (w a) x)) + Pi.single (.inr a) (sin (angle (w a) x))) (fun a => Pi.single (.inl a) (-sin (angle (w a) x)) + Pi.single (.inr a) (cos (angle (w a) x))) i := rfl
  ext (i|i) (j|j)
  all_goals
    simp only [M,fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,
      of_apply,Sum.elim_inl,Sum.elim_inr,pm,po,
      add_dotProduct,single_dotProduct,A,W,id_eq]
  · rw [(mod_rotate N (hu i) (hv i) (w i) v (.inl 0) (.inr j) x).1]
    by_cases h : i = j <;> simp [w,v,h]; field_simp
  · rw [(mod_rotate N (hu i) (hv i) (w i) v (.inl 1) (.inr j) x).1]
    by_cases h : i = j <;> simp [w,v,h]
  · rw [(mod_rotate N (hu i) (hv i) (w i) v (.inl 0) (.inr j) x).2]
    by_cases h : i = j <;> simp [w,v,h]
  · rw [(mod_rotate N (hu i) (hv i) (w i) v (.inl 1) (.inr j) x).2]
    by_cases h : i = j <;> simp [w,v,h]
end Mixed

open Mixed Matrix Wave3.MixedHessian

theorem seed_cross {n : ℕ} (h : Seed n) : ExistsCross 2 n := by
  obtain ⟨U,V,hu,hv,hd⟩ := h
  obtain ⟨N,hN,hn⟩ := large U V hu hv hd
  refine ⟨Fin 2,Fin n,Mixed.Block n,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,by simp,by simp,by simp [Mixed.Block,two_mul],W U V N,?_,?_⟩
  · rintro (i|i)
    · exact modR_ok N (hu i) (hv i) _ _
    · exact modI_ok N (hu i) (hv i) _ _
  intro x g
  have ha : (A U V N x).det ≠ 0 := by
    intro he
    apply hn (angle v x)
    rw [rotated U V N hu hv hN x,det_mul_row,det_mul,he,mul_zero,mul_zero]
  obtain ⟨c,hc⟩ := vecMul_surjective_iff_isUnit.mpr
    ((A U V N x).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr ha)) (Sum.elim (g 0) (g 1))
  refine ⟨c,fun i j => ?_⟩
  fin_cases i
  · exact congrFun hc (.inl j)
  · exact congrFun hc (.inr j)
end Wave3.FreeTori
