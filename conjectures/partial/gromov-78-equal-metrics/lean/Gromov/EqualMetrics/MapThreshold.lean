module

public import Gromov.EqualMetrics.Approximate
public import Gromov.EqualMetrics.CommonKernel

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Gromov.Targets
open scoped Matrix Manifold ContDiff

theorem map_threshold : MapThreshold := by
  intro n k q _ hk hq r hr hs
  refine ⟨?_,fun hn => sufficient (by omega) hn hs⟩
  intro h
  by_contra! hbad
  obtain ⟨f,g,K,hf,hg,hK,hobs⟩ := obstruction hbad hq
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,by omega⟩
  have hb : b ≠ a := by simp [a,b]
  let F (i : Fin k) := if i = a then f else g
  have hF (i : Fin k) : Continuous (F i) := by
    unfold F
    split <;> assumption
  obtain ⟨G,hG,he,ha⟩ := h (R n) F hF K hK (1/4) (by norm_num)
  have hd (i : Fin k) : Differentiable ℝ (G i) := (contMDiff_iff_contDiff.mp (hG i)).differentiable (ne_of_gt (lt_of_lt_of_le zero_lt_one hr))
  apply hobs (G a) (G b) (hd a) (hd b) (he a b)
  intro x hx
  exact ⟨by simpa [F] using ha a x hx,by simpa [F,hb] using ha b x hx⟩

theorem pair_threshold : PairThreshold := by
  intro n q _ hq
  constructor
  · intro h
    by_contra! hbad
    obtain ⟨f,g,K,hf,hg,hK,hobs⟩ := obstruction hbad hq
    obtain ⟨u,v,hu,hv,he,ha⟩ := h (R n) f g hf hg K hK (1/4) (by norm_num)
    exact hobs u v ((smoothMap_rn_iff.mp hu).differentiable (by simp))
      ((smoothMap_rn_iff.mp hv).differentiable (by simp)) he ha
  · intro hn M _ _ _ _ _ _ f g hf hg K hK ε hε
    let F (i : Fin 2) := if i = 0 then f else g
    have hF (i : Fin 2) : Continuous (F i) := by
      unfold F
      split <;> assumption
    obtain ⟨G,hG,he,ha⟩ := sufficient (r := ∞) (by decide : 0 < 2) hn le_rfl M F hF K hK ε hε
    refine ⟨G 0,G 1,smooth_map (hG 0),smooth_map (hG 1),he 0 1,?_⟩
    intro x hx
    exact ⟨by simpa [F] using ha 0 x hx,by simpa [F] using ha 1 x hx⟩

end Gromov.EqualMetrics.Folding
end
