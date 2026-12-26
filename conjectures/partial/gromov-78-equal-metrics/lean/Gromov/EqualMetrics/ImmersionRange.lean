module

public import Gromov.EqualMetrics.ImmersiveFold
public import Gromov.Lorentz.Algebraic

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Gromov.Targets Gromov.Lorentz
open scoped Manifold ContDiff

theorem immersion_range : ImmersionRange := by
  intro n k q hn hk hq M _ _ _ _ _ _ F hF K hK ε hε
  let T := Option (Fin k × Fin q)
  let e (i : Fin k) (j : Fin q) : T := some (i,j)
  have hT : q < Fintype.card T := by
    simp only [T,Fintype.card_option,Fintype.card_prod,Fintype.card_fin]
    exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hk)
  let B := 1 + (diameter T + margin T / 2) + shrink T q * 3
  have hd := diameter_pos T
  have hm := margin_pos T
  have hs := shrink_pos T q
  have hB : 0 < B := by unfold B; positivity
  let μ := ε / 2 / B
  have hμ : 0 < μ := by unfold μ; positivity
  let f (x : M) (j : T) := Option.elim j (0:ℝ) (fun i => (μ * shrink T q)⁻¹ * F i.1 x i.2)
  have hf : Continuous f := by
    apply continuous_pi
    intro j
    cases j with
    | none => exact continuous_const
    | some i => exact continuous_const.mul ((continuous_apply i.2).comp (hF i.1))
  obtain ⟨h,hh,hc,he⟩ := compact_approx (n := n) hf hK
  refine immerse_grid hn hq hT hF hK hh hc hμ e ?_ ?_
  · intro x hx a i
    exact (Real.dist_eq _ _).symm.trans_lt ((dist_le_pi_dist (h x) (f x) (e a i)).trans_lt (he x hx))
  · change ε / 2 / B * B < ε
    rw [div_mul_cancel₀ _ hB.ne']
    exact half_lt_self hε

lemma pair_immersed {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {f g : M → R q} (hf : Immersion n f) (hg : SmoothMap n g) : Immersion n (pairMap f g) := by
  have hs := pairMap_smooth hf.1 hg
  refine ⟨hs,?_⟩
  intro c x hx
  let P : R (q+q) →L[ℝ] R q :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd q i)
  have he : P ∘ localMap (pairMap f g) c = localMap f c := by
    funext y i
    change pairMap f g (c.val.symm y) (Fin.castAdd q i) = _
    simp [pairMap,localMap,i.isLt]
  have hd := (hs c).contDiffAt (c.val.open_target.mem_nhds hx)
  have hu := (P.hasFDerivAt.comp x (hd.differentiableAt (by simp)).hasFDerivAt).fderiv
  rw [he] at hu
  intro y z hyz
  apply hf.2 c x hx
  rw [hu]
  exact congrArg P hyz

theorem pair_immersion_range : PairImmersionRange := by
  intro n q hn hq M _ _ _ _ _ _ f g hf hg K hK ε hε
  let F (i : Fin 2) := if i = 0 then f else g
  have hF (i : Fin 2) : Continuous (F i) := by
    unfold F
    split <;> assumption
  obtain ⟨G,hG,he,ha⟩ := immersion_range n 2 q hn (by decide) hq M F hF K hK ε hε
  refine ⟨G 0,G 1,(hG 0).1,(hG 1).1,pair_immersed (hG 0) (hG 1).1,he 0 1,?_⟩
  intro x hx
  exact ⟨by simpa [F] using ha 0 x hx,by simpa [F] using ha 1 x hx⟩

end Gromov.EqualMetrics.Folding
end
