module

public import Gromov.Physics.Modes.Orthogonal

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

variable {V F H G W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def good (K : Submodule ℝ V) (T : V →L[ℝ] W) (θ : ℝ) :=
  {S : Submodule ℝ V | S ≤ K ∧ ∀ x ∈ S, θ*‖x‖ ≤ ‖T x‖}

theorem maximal (K : Submodule ℝ V) (T : V →L[ℝ] W) (θ : ℝ) :
    ∃ S, Maximal (fun U => U ∈ good K T θ) S := by
  obtain ⟨S,_,hS⟩ := zorn_le_nonempty₀ (good K T θ) (by
    intro c hs hc y hy
    refine ⟨sSup c,⟨sSup_le fun z hz => (hs hz).1,fun x hx => ?_⟩,fun z hz => le_sSup hz⟩
    obtain ⟨z,hz,hxz⟩ := (Submodule.mem_sSup_of_directed ⟨y,hy⟩ hc.directedOn).mp hx
    exact (hs hz).2 x hxz)
    ⊥ ⟨bot_le,fun x hx => by have he : x = 0 := hx; simp [he]⟩
  exact ⟨S,hS⟩

theorem maximal_closed {K S : Submodule ℝ V} {T : V →L[ℝ] W} {θ : ℝ}
    (hk : IsClosed (K : Set V)) (hs : Maximal (fun U => U ∈ good K T θ) S) :
    IsClosed (S : Set V) := by
  have he : S.topologicalClosure ∈ good K T θ := by
    refine ⟨S.topologicalClosure_minimal hs.1.1 hk,?_⟩
    have hc : IsClosed {x | θ*‖x‖ ≤ ‖T x‖} :=
      isClosed_le (continuous_const.mul continuous_norm) T.continuous.norm
    exact fun _ hx => closure_minimal (fun x hx => hs.1.2 x hx) hc hx
  exact isClosed_of_closure_subset (hs.2 he (Submodule.le_topologicalClosure _))

theorem subspace {K : Submodule ℝ (H × G)} {T : H × G →L[ℝ] W} {z : ℕ → H × G} {C ε : ℝ}
    (hC : 0 < C) (hε : 0 < ε) (hk : IsClosed (K : Set (H × G)))
    (hz : ∀ n, z n ∈ K ∧ ‖z n‖ ≤ C)
    (hd : ∀ n m, m < n → ε ≤ ‖T (z n) - T (z m)‖) (A : H × G →L[ℝ] F) :
    ∃ S : Submodule ℝ (H × G), S ≤ K ∧ S ≤ LinearMap.ker A.toLinearMap ∧
      IsClosed (S : Set (H × G)) ∧ ¬ FiniteDimensional ℝ S ∧
      ∀ x ∈ S, (ε/2/(2*C+1))*‖x‖ ≤ ‖T x‖ := by
  let θ := ε/2/(2*C+1)
  have hθ : 0 < θ := by unfold θ; positivity
  obtain ⟨S,hS⟩ := maximal (K ⊓ LinearMap.ker A.toLinearMap) T θ
  obtain ⟨h₁,h₂⟩ := le_inf_iff.mp hS.1.1
  refine ⟨S,h₁,h₂,maximal_closed (hk.inter A.isClosed_ker) hS,?_,hS.1.2⟩
  intro hf
  obtain ⟨x,hx,he,hb,hl⟩ := survives (F := F × (S →L[ℝ] ℝ) × (S →L[ℝ] ℝ) × (S →L[ℝ] ℝ)) hε hz hd (A.prod (orth S T))
  have ho : orth S T x = 0 := congrArg Prod.snd he
  have ha : A x = 0 := congrArg Prod.fst he
  have hp : θ*‖x‖ ≤ ‖T x‖ :=
    (mul_le_mul_of_nonneg_left hb hθ.le).trans (by
      unfold θ; rw [div_mul_cancel₀ _ (by positivity)]; exact hl)
  have hg : S ⊔ Submodule.span ℝ ({x} : Set (H × G)) ∈ good
      (K ⊓ LinearMap.ker A.toLinearMap) T θ :=
    ⟨sup_le hS.1.1 (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨hx,ha⟩)),extend hθ.le hS.1.2 hp ho⟩
  have hu : Submodule.span ℝ ({x} : Set (H × G)) ≤ S := le_sup_right.trans (hS.2 hg le_sup_left)
  have hm : x ∈ S := hu (Submodule.subset_span (Set.mem_singleton x))
  have hu := pairs_zero (T := T) (x := x) (congrArg Prod.fst ho) hm
  rw [real_inner_self_eq_norm_sq] at hu
  nlinarith

end Gromov.Physics.Modes
