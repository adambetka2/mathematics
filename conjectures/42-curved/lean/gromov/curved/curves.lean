module

public import gromov.curved.curve_avoid
public import gromov.curved.whitney

@[expose] public section

/-! The full simultaneous conclusion for maps from the line to a coordinate space with any smooth nondegenerate metric. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

open Gromov.Compare

def allowed (G : R q × R q → R q) := {w : Tower 1 3 (R q) | d G (read q w) ≠ 0}

lemma fits {X : R 1 → R q} (hx : ContDiff ℝ ∞ X) :
    Whitney.Meets (allowed G) X univ ↔ Good G X := by
  unfold Whitney.Meets allowed Good
  simp only [Set.mem_ofPred_eq,read_jet hx,mem_univ,true_implies]

lemma generic (hq : 1 < q) (hg : ContDiff ℝ ∞ G) :
    Generic 1 q (Whitney.family (allowed G)) := by
  obtain ⟨Y,hy,hd⟩ := avoid hq hg
  refine Whitney.generic (Y := Y) ?_ (fun i => smooth_self.mpr (hy i)) ?_
  · exact isOpen_ne_fun ((smooth_d hg).continuous.comp (read q).continuous) continuous_const
  intro X hx
  apply (hd X (smooth_self.mp hx)).mono
  intro u hu
  exact (fits (smooth_self.mp (adjust_smooth hx (fun i => smooth_self.mpr (hy i)) u))).mpr hu

lemma chart_metric {a : Tensors q (R q)} (ha : PseudoMetric a) : Metric (a (std q)) :=
  ⟨contDiffOn_univ.mp (ha.1.1 (std q)),fun y => ha.1.2.1 (std q) y (mem_univ _),
    fun y => ha.2 (std q) y (mem_univ _)⟩

theorem inverts {a : Tensors q (R q)} (ha : PseudoMetric a) :
    Inverts 1 a (Whitney.family (allowed (gamma (a (std q))))) := by
  let m := chart_metric ha
  let h := a (std q)
  refine ⟨4,1,fun _ _ => region (gamma h),fun _ _ => rule h,fun _ _ => smooth_rule m,?_,?_⟩
  · intro X hx c t x _
    rw [only c,only t]
    have hs := smooth_self.mp hx.1
    change d (gamma h) (read q (jet 3 X x)) ≠ 0
    rw [read_jet hs]
    exact (fits hs).mp hx.2 x
  intro X hx g hg
  have hs := smooth_self.mp hx.1
  have hX := (fits hs).mp hx.2
  have hG : ContDiff ℝ ∞ (g (std 1)) := contDiffOn_univ.mp (hg.1 (std 1))
  let f := datum (g (std 1))
  have hf : ContDiff ℝ ∞ f := half.contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun _ => jet_smooth hG.contDiffAt 0)
  let W := output (gamma h) X f
  let V := raiseAlong h X W
  have hw : ContDiff ℝ ∞ W := output_smooth m.gamma_smooth hs hX hf
  have hv : ContDiff ℝ ∞ V := (m.raise.comp hs).clm_apply hw
  refine ⟨fun _ => V,along_std X (smooth_self.mpr hv),?_⟩
  intro c t x _
  rw [only c,only t]
  constructor
  · funext i j
    rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
    exact (inverse m hs hX hf x).trans (datum_eq _ x)
  · exact (read_rule m hs hX hG x).symm

/-- All signatures. No polynomial, curvature or projective assumption. -/
theorem coordinate_line (hq : slots 1 < q) {a : Tensors q (R q)} (ha : PseudoMetric a) :
    ∃ U : Set (R 1 → R q), Generic 1 q U ∧ Inverts 1 a U :=
  ⟨_,generic (show 1 < q from hq) (chart_metric ha).gamma_smooth,inverts ha⟩

end Gromov.Curved.Curve
end
