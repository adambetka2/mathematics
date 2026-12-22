module

public import HigherOrderPDE.Engine.JetEstimates
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.UniformSpace.HeineCantor

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff Topology
open Filter Gromov.Targets Gromov.Nash

namespace HigherOrderPDE.Engine

variable {n k : ℕ} {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def basePoint (τ : Tower n k E) : E := τ ⟨0, by omega⟩ 0

def composeJet (F : E → V) (τ : Tower n k E) : Tower n k V :=
  fun i => ∑ c : OrderedFinpartition i.val,
    c.compAlongOrderedFinpartitionL ℝ (R n) E V (iteratedFDeriv ℝ c.length F (basePoint τ))
      (fun m => τ ⟨c.partSize m, by have := c.partSize_le m; omega⟩)

lemma basePoint_jet (w : R n → E) (x : R n) : basePoint (jet k w x) = w x := by
  simp [basePoint, jet]

lemma basePoint_continuous : Continuous (basePoint : Tower n k E → E) :=
  (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 => R n) E 0).continuous.comp
    (continuous_apply (⟨0, by omega⟩ : Fin (k + 1)))

lemma jet_comp {F : E → V} {w : R n → E} {x : R n} (hF : ContDiffAt ℝ ∞ F (w x))
    (hw : ContDiffAt ℝ ∞ w x) : jet k (F ∘ w) x = composeJet F (jet k w x) := by
  funext i
  have h := iteratedFDeriv_comp (i := i.val) hF hw (by exact_mod_cast le_top)
  refine h.trans ?_
  unfold composeJet FormalMultilinearSeries.taylorComp
  rw [basePoint_jet]
  rfl

lemma composeJet_continuousAt {F : E → V} {τ : Tower n k E}
    (hF : ContDiffAt ℝ ∞ F (basePoint τ)) : ContinuousAt (composeJet (k := k) F) τ := by
  apply continuousAt_pi.mpr
  intro i
  refine tendsto_finsetSum _ fun c _ => ?_
  have h1 : ContinuousAt (fun σ : Tower n k E => iteratedFDeriv ℝ c.length F (basePoint σ)) τ :=
    ContinuousAt.comp (f := basePoint) (g := iteratedFDeriv ℝ c.length F)
      (hF.iteratedFDeriv_right (m := ∞) (by simp)).continuousAt
      basePoint_continuous.continuousAt
  have h2 : ContinuousAt (fun σ : Tower n k E => fun m : Fin c.length =>
      σ ⟨c.partSize m, by have := c.partSize_le m; omega⟩) τ :=
    continuousAt_pi.mpr fun m => (continuous_apply _).continuousAt
  have hB : Continuous (fun p : (E [×c.length]→L[ℝ] V) ×
      (∀ m : Fin c.length, (R n) [×c.partSize m]→L[ℝ] E) =>
      c.compAlongOrderedFinpartitionL ℝ (R n) E V p.1 p.2) :=
    ((c.compAlongOrderedFinpartitionL ℝ (R n) E V).continuous.comp continuous_fst).eval
      continuous_snd
  exact hB.continuousAt.comp (h1.prodMk h2)

theorem control_comp {F : E → V} {Ω : Set E} (ho : IsOpen Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    {w₀ : R n → E} {C : Set (R n)} (hC : IsCompact C) (hr : ∀ x ∈ C, Reg w₀ x)
    (hw : ∀ x ∈ C, w₀ x ∈ Ω) (k : ℕ) {r : ℝ} (hp : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {w : R n → E}, ∀ x ∈ C, Reg w x → Control k (w - w₀) x ε →
      w x ∈ Ω ∧ Control k (F ∘ w - F ∘ w₀) x r := by
  have hj : ContinuousOn (jet k w₀) C := fun x hx => ContinuousAt.continuousWithinAt
    (continuousAt_pi.mpr fun i =>
      ((hr x hx).atPt.iteratedFDeriv_right (m := ∞) (by simp)).continuousAt)
  have hF' (y : E) (hy : y ∈ Ω) : ContDiffAt ℝ ∞ F y := hF.contDiffAt (ho.mem_nhds hy)
  have hS : IsCompact (jet k w₀ '' C) := hC.image_of_continuousOn hj
  have hc : ∀ τ ∈ jet k w₀ '' C, ContinuousAt (composeJet (k := k) F) τ := by
    rintro _ ⟨x, hx, rfl⟩
    exact composeJet_continuousAt (by rw [basePoint_jet]; exact hF' _ (hw x hx))
  obtain ⟨ε, he, hu⟩ := Metric.mem_uniformity_dist.mp
    (hS.uniformContinuousAt_of_continuousAt _ hc (Metric.dist_mem_uniformity hp))
  have hwc : ContinuousOn w₀ C := fun x hx => (hr x hx).atPt.continuousAt.continuousWithinAt
  obtain ⟨δ, hd, hs⟩ := (hC.image_of_continuousOn hwc).exists_thickening_subset_open ho
    (by rintro _ ⟨x, hx, rfl⟩; exact hw x hx)
  refine ⟨min ε δ / 2, by positivity, fun {w} x hx hwr hwe => ?_⟩
  have hlt : min ε δ / 2 < min ε δ := half_lt_self (lt_min he hd)
  have hm : w x ∈ Ω := by
    apply hs
    refine Metric.mem_thickening_iff.mpr ⟨w₀ x, ⟨x, hx, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact (hwe.val.trans_lt hlt).trans_le (min_le_right _ _)
  refine ⟨hm, control_iff.mpr ?_⟩
  have sub {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f g : R n → G}
      (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
      jet k (f - g) x = jet k f x - jet k g x := by
    funext i
    exact iteratedFDeriv_sub_apply (hf.of_le (by simp)) (hg.of_le (by simp))
  have hn : dist (jet k w₀ x) (jet k w x) < ε := by
    rw [dist_comm, dist_eq_norm, ← sub hwr.atPt (hr x hx).atPt]
    exact ((control_iff.mp hwe).trans_lt hlt).trans_le (min_le_left _ _)
  have h := hu hn ⟨x, hx, rfl⟩
  rw [sub ((hF' _ hm).comp x hwr.atPt) ((hF' _ (hw x hx)).comp x (hr x hx).atPt),
    jet_comp (hF' _ hm) hwr.atPt, jet_comp (hF' _ (hw x hx)) (hr x hx).atPt, ← dist_eq_norm,
    dist_comm]
  exact le_of_lt h

end HigherOrderPDE.Engine
end
