module

public import gromov.curved.atlas_family

@[expose] public section

/-! The full range q > 1 for arbitrary smooth one-manifolds and arbitrary smooth ambient manifolds. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

variable {G : R q × R q → R q} {m : R q → Mat q}

def test4 (G : R q × R q → R q) :=
  (truncateTower (n := 1) (F := R q) (by decide : 3 ≤ 4)) ⁻¹' allowed G

lemma family (hq : 1 < q) (hg : ContDiff ℝ ∞ G) :
    ∃ Y : ↥(indices q) → R 1 → R q, Atlas.Family (test4 G) Y := by
  obtain ⟨Y,hy,hd⟩ := avoid hq hg
  refine ⟨Y,⟨?_,hy,?_⟩⟩
  · have ho : IsOpen (allowed G) :=
      isOpen_ne_fun ((smooth_d hg).continuous.comp (read q).continuous) continuous_const
    exact ho.preimage (truncateTower _).continuous
  intro X hx
  apply (hd X hx).mono
  intro u hu
  exact (fits (smooth_self.mp (adjust_smooth (smooth_self.mpr hx)
    (fun i => smooth_self.mpr (hy i)) u))).mpr hu

def op (m : R q → Mat q) (z : Tower 1 4 (R q)) :=
  (rule m (0,z)).comp (truncateTower (by decide : 1 ≤ 4))

lemma global_eq (hm : Metric m) {X : R 1 → R q} (hx : ContDiff ℝ ∞ X)
    (ht : Whitney.Meets (test4 (gamma m)) X univ) {g : R 1 → Mat 1} (hg : ContDiff ℝ ∞ g)
    (x : R 1) :
    change m X (fun w => op m (jet 4 X w) (jet 4 g w)) x = g x := by
  have H := (fits (G := gamma m) hx).mp ht
  have hf : ContDiff ℝ ∞ (datum g) := half.contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun _ => jet_smooth hg.contDiffAt 0)
  have he : (fun w => op m (jet 4 X w) (jet 4 g w)) =
      raiseAlong m X (output (gamma m) X (datum g)) :=
    funext fun w => read_rule hm hx H hg w
  rw [he]
  funext i j
  rw [Subsingleton.elim i 0,Subsingleton.elim j 0]
  exact (inverse hm hx H hf x).trans (datum_eq _ x)

theorem patch_solver (hq : 1 < q) : Atlas.Coordinate 1 q 4 := by
  intro m hm
  obtain ⟨Y,H⟩ := family hq hm.gamma_smooth
  refine ⟨test4 (gamma m),op m,H.opened,H.patches,?_,?_⟩
  · intro z hz
    exact ((regular_formula hm (z := (0,z)) hz).comp (f := fun z => (0,z)) z
      (contDiffAt_const.prodMk contDiffAt_id)).clm_comp contDiffAt_const
  intro U X g ho hx ht hg _ x hv
  obtain ⟨F,hF,hA,he⟩ := H.globalize ho hx ht hv
  obtain ⟨Z,hZ,he'⟩ := Atlas.extension ho hg hv
  have eq : (fun w => op m (jet 4 F w) (jet 4 Z w)) =ᶠ[𝓝 x]
      (fun w => op m (jet 4 X w) (jet 4 g w)) := by
    filter_upwards [eventually_eventually_nhds.mpr he,eventually_eventually_nhds.mpr he']
      with w hw hw'
    rw [Atlas.jet_eq hw,Atlas.jet_eq hw']
  exact (Atlas.germ he eq).symm.trans ((global_eq hm hF hA hZ x).trans he'.eq_of_nhds)

theorem manifold (hq : slots 1 < q) (M N : Type)
    [Nonempty M] [Nonempty N] [TopologicalSpace M] [TopologicalSpace N]
    [T2Space M] [T2Space N] [SecondCountableTopology M] [SecondCountableTopology N]
    [ChartedSpace (R 1) M] [ChartedSpace (R q) N]
    [IsManifold 𝓘(ℝ,R 1) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]
    {h : Tensors q N} (hh : PseudoMetric h) :
    ∃ U : Set (M → N), Generic 1 q U ∧ Inverts 1 h U :=
  Atlas.local_to_global (patch_solver (show 1 < q from hq)) M N hh

end Gromov.Curved.Curve
end
