module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace YMMassGap.Freedom

open scoped RealInnerProductSpace
open Finset

section Balance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Core (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  H : E →ₗ[ℝ] E
  K : E →ₗ[ℝ] E
  U : E →ₗ[ℝ] E
  W : E →ₗ[ℝ] E
  D : E →ₗ[ℝ] E
  symm : ∀ x y, ⟪H x, y⟫ = ⟪x, H y⟫
  split : ∀ x, H x = K x + U x
  scale : ∀ x, H (D x) - D (H x) = (2 : ℝ) • K x - (2 : ℝ) • U x - W x

def mean (A : E →ₗ[ℝ] E) (x : E) : ℝ := ⟪x, A x⟫

theorem Core.balance (C : Core E) {x : E} {e : ℝ} (hx : C.H x = e • x) :
    2 * (mean C.K x - mean C.U x) = mean C.W x := by
  have h : ⟪x, C.H (C.D x) - C.D (C.H x)⟫ = 0 := by
    rw [inner_sub_right, ← C.symm, hx, map_smul, real_inner_smul_left,
      real_inner_smul_right, sub_self]
  rw [C.scale, inner_sub_right, inner_sub_right, real_inner_smul_right,
    real_inner_smul_right] at h
  unfold mean
  linarith

def excess (A : E →ₗ[ℝ] E) (x v : E) : ℝ := mean A x - mean A v

theorem Core.excess_balance (C : Core E) {x v : E} {e₁ e₀ : ℝ}
    (hx : C.H x = e₁ • x) (hv : C.H v = e₀ • v) :
    2 * (excess C.K x v - excess C.U x v) = excess C.W x v := by
  have h1 := C.balance hx
  have h0 := C.balance hv
  unfold excess
  linarith

theorem Core.equal_parts (C : Core E) (hW : ∀ y, C.W y = 0) {x v : E} {e₁ e₀ : ℝ}
    (hx : C.H x = e₁ • x) (hv : C.H v = e₀ • v) :
    excess C.K x v = excess C.U x v := by
  have h := C.excess_balance hx hv
  have h0 : excess C.W x v = 0 := by simp [excess, mean, hW]
  linarith

end Balance

theorem price {c l z : ℝ → ℝ} {u run work : ℝ} (hz : ∀ s, z s = c (l s))
    (hc : HasDerivAt c work (l u)) (hl : HasDerivAt l run u) :
    HasDerivAt z (run * work) u := by
  have h : z = c ∘ l := funext hz
  rw [h, mul_comm]
  exact hc.comp u hl

theorem free_size {c l z : ℝ → ℝ} {u work : ℝ} (hz : ∀ s, z s = c (l s))
    (hc : HasDerivAt c work (l u)) (hl : HasDerivAt l 0 u) : HasDerivAt z 0 u := by
  simpa using price hz hc hl

section Flux

variable {V Λ F : Type*} [DecidableEq V] [Fintype Λ]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Lattice (V Λ F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] where
  src : Λ → V
  tgt : Λ → V
  T : Λ → F ≃ₗᵢ[ℝ] F

def Gauss (G : Lattice V Λ F) (f : Λ → F) : Prop :=
  ∀ x, ∑ e with G.src e = x, f e = ∑ e with G.tgt e = x, (G.T e).symm (f e)

def turn (G : Lattice V Λ F) (n : V → F) (e : Λ) : F := G.T e (n (G.tgt e)) - n (G.src e)

def flux (G : Lattice V Λ F) (n : V → F) (f : Λ → F) (S : Finset V) : ℝ :=
  (∑ e with G.src e ∈ S ∧ G.tgt e ∉ S, ⟪n (G.src e), f e⟫) -
    ∑ e with G.src e ∉ S ∧ G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)), f e⟫

def inside (G : Lattice V Λ F) (S : Finset V) : Finset Λ :=
  univ.filter fun e => G.src e ∈ S ∧ G.tgt e ∈ S

theorem site_sum (G : Lattice V Λ F) {n : V → F} {f : Λ → F} (hf : Gauss G f) (S : Finset V) :
    ∑ e with G.src e ∈ S, ⟪n (G.src e), f e⟫ =
      ∑ e with G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)), f e⟫ := by
  have hl : ∑ x ∈ S, ⟪n x, ∑ e with G.src e = x, f e⟫ =
      ∑ e with G.src e ∈ S, ⟪n (G.src e), f e⟫ := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun e => G.src e ∈ S) (t := S)
      (g := G.src) (fun e he => (mem_filter.1 he).2)]
    refine sum_congr rfl fun x hx => ?_
    rw [inner_sum, filter_filter]
    have hs : (univ.filter fun e => G.src e ∈ S ∧ G.src e = x) =
        univ.filter fun e => G.src e = x := by
      ext e; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
    rw [hs]
    refine sum_congr rfl fun e he => ?_
    rw [(mem_filter.1 he).2]
  have hr : ∑ x ∈ S, ⟪n x, ∑ e with G.tgt e = x, (G.T e).symm (f e)⟫ =
      ∑ e with G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)), f e⟫ := by
    rw [← sum_fiberwise_of_maps_to (s := univ.filter fun e => G.tgt e ∈ S) (t := S)
      (g := G.tgt) (fun e he => (mem_filter.1 he).2)]
    refine sum_congr rfl fun x hx => ?_
    rw [inner_sum, filter_filter]
    have hs : (univ.filter fun e => G.tgt e ∈ S ∧ G.tgt e = x) =
        univ.filter fun e => G.tgt e = x := by
      ext e; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hx, h⟩⟩
    rw [hs]
    refine sum_congr rfl fun e he => ?_
    rw [(mem_filter.1 he).2, ← (G.T e).inner_map_map (n x), LinearIsometryEquiv.apply_symm_apply]
  rw [← hl, ← hr]
  exact sum_congr rfl fun x _ => by rw [hf x]

theorem leak (G : Lattice V Λ F) {n : V → F} {f : Λ → F} (hf : Gauss G f) (S : Finset V) :
    flux G n f S = ∑ e ∈ inside G S, ⟪turn G n e, f e⟫ := by
  have h := site_sum G (n := n) hf S
  have hs : ∑ e with G.src e ∈ S, ⟪n (G.src e), f e⟫ =
      (∑ e ∈ inside G S, ⟪n (G.src e), f e⟫) +
        ∑ e with G.src e ∈ S ∧ G.tgt e ∉ S, ⟪n (G.src e), f e⟫ := by
    rw [← sum_filter_add_sum_filter_not _ (fun e => G.tgt e ∈ S)]
    simp only [filter_filter, inside]
  have ht : ∑ e with G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)), f e⟫ =
      (∑ e ∈ inside G S, ⟪G.T e (n (G.tgt e)), f e⟫) +
        ∑ e with G.src e ∉ S ∧ G.tgt e ∈ S, ⟪G.T e (n (G.tgt e)), f e⟫ := by
    rw [← sum_filter_add_sum_filter_not _ (fun e => G.src e ∈ S)]
    simp only [filter_filter, inside]
    congr 1 <;> refine sum_congr ?_ fun _ _ => rfl <;> ext e <;>
      simp only [mem_filter, mem_univ, true_and] <;> tauto
  unfold flux turn
  simp only [inner_sub_left, sum_sub_distrib]
  linarith

theorem conserved (G : Lattice V Λ F) {n : V → F} {f : Λ → F} (hf : Gauss G f) (S : Finset V)
    (hn : ∀ e ∈ inside G S, turn G n e = 0) : flux G n f S = 0 := by
  rw [leak G hf S]
  exact sum_eq_zero fun e he => by rw [hn e he, inner_zero_left]

theorem leak_bound (G : Lattice V Λ F) {n : V → F} {f : Λ → F} (hf : Gauss G f)
    (S : Finset V) :
    flux G n f S ^ 2 ≤
      (∑ e ∈ inside G S, ‖turn G n e‖ ^ 2) * ∑ e ∈ inside G S, ‖f e‖ ^ 2 := by
  rw [leak G hf S]
  have h1 : |∑ e ∈ inside G S, ⟪turn G n e, f e⟫| ≤
      ∑ e ∈ inside G S, ‖turn G n e‖ * ‖f e‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => abs_real_inner_le_norm _ _)
  calc (∑ e ∈ inside G S, ⟪turn G n e, f e⟫) ^ 2
      = |∑ e ∈ inside G S, ⟪turn G n e, f e⟫| ^ 2 := (sq_abs _).symm
    _ ≤ (∑ e ∈ inside G S, ‖turn G n e‖ * ‖f e‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h1 2
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

end Flux

end YMMassGap.Freedom
