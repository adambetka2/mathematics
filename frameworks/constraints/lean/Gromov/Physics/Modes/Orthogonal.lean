module

public import Gromov.Physics.Modes.Finite

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Modes
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter

variable {V H G W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def pairs (S : Submodule ℝ V) (T : V →L[ℝ] W) : V →L[ℝ] (S →L[ℝ] ℝ) :=
  (((ContinuousLinearMap.compL ℝ S W ℝ).flip (T.comp S.subtypeL)).comp
    ((innerSL ℝ : W →L[ℝ] W →L[ℝ] ℝ).comp T))

theorem pairs_zero {S : Submodule ℝ V} {T : V →L[ℝ] W} {x y : V}
    (h : pairs S T x = 0) (hy : y ∈ S) : ⟪T y,T x⟫ = 0 := by
  rw [real_inner_comm]
  exact congrArg (fun f : S →L[ℝ] ℝ => f ⟨y,hy⟩) h

theorem pythagoras {y x : H} {v u : W} {θ : ℝ} (hθ : 0 ≤ θ)
    (hy : θ*‖y‖ ≤ ‖v‖) (hx : θ*‖x‖ ≤ ‖u‖)
    (hh : ⟪y,x⟫ = 0) (hw : ⟪v,u⟫ = 0) (a : ℝ) :
    θ*‖y + a • x‖ ≤ ‖v + a • u‖ := by
  apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
  simp only [mul_pow,norm_add_sq_real,real_inner_smul_right,hh,hw,mul_zero,add_zero,norm_smul]
  rw [mul_add, mul_left_comm (θ^2),← mul_pow θ ‖y‖,← mul_pow θ ‖x‖]
  exact add_le_add (pow_le_pow_left₀ (by positivity) hy _)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx _) (sq_nonneg _))

def orth (S : Submodule ℝ (H × G)) (T : H × G →L[ℝ] W) :=
  (pairs S T).prod ((pairs S (ContinuousLinearMap.fst ℝ H G)).prod
    (pairs S (ContinuousLinearMap.snd ℝ H G)))

variable {S : Submodule ℝ (H × G)} {T : H × G →L[ℝ] W} {θ : ℝ}

theorem extend (hθ : 0 ≤ θ) (hs : ∀ y ∈ S, θ*‖y‖ ≤ ‖T y‖)
    {x : H × G} (hx : θ*‖x‖ ≤ ‖T x‖) (ho : orth S T x = 0) :
    ∀ z ∈ S ⊔ Submodule.span ℝ ({x} : Set (H × G)), θ*‖z‖ ≤ ‖T z‖ := by
  intro z hz
  obtain ⟨y,hy,w,hw,rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ht := pairs_zero (T := T) (x := x) (congrArg Prod.fst ho) hy
  have h₁ : ⟪y.1,x.1⟫ = 0 := pairs_zero (T := ContinuousLinearMap.fst ℝ H G)
    (x := x) (congrArg Prod.fst (congrArg Prod.snd ho)) hy
  have h₂ : ⟪y.2,x.2⟫ = 0 := pairs_zero (T := ContinuousLinearMap.snd ℝ H G)
    (x := x) (congrArg Prod.snd (congrArg Prod.snd ho)) hy
  rw [map_add,map_smul,Prod.norm_def,mul_max_of_nonneg _ _ hθ]
  exact max_le
    (pythagoras hθ ((mul_le_mul_of_nonneg_left (norm_fst_le y) hθ).trans (hs _ hy))
      ((mul_le_mul_of_nonneg_left (norm_fst_le x) hθ).trans hx) h₁ ht a)
    (pythagoras hθ ((mul_le_mul_of_nonneg_left (norm_snd_le y) hθ).trans (hs _ hy))
      ((mul_le_mul_of_nonneg_left (norm_snd_le x) hθ).trans hx) h₂ ht a)

end Gromov.Physics.Modes
