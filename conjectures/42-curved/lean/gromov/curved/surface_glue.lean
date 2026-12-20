module

public import gromov.curved.surface_weights
public import gromov.curved.surface_scale

@[expose] public section

/-! Apply each local rule to a weighted tensor with all derivatives of the weight included. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {m : R 4 → Mat 4} {F : R 2 → R 4} {g : R 2 → Mat 2} {O : Set (R 2)}
    {p : Pair} {K : Param}

abbrev orderBound := bound + bound
abbrev Large := Tower 2 orderBound (R 4)
abbrev DataJet := Tower 2 orderBound (Mat 2)
def restrictJet : Large →L[ℝ] Source := down 2 bound (R 4)

def domain (K : Param) : Set Large := restrictJet ⁻¹' valid K

def term (hm : Metric m) (p : Pair) (z : Large) : DataJet →L[ℝ] R 4 :=
  (localRule p hm (restrictJet z)).comp
    (scale ((weights (ambient hm)).w p) (Mat 2) z)

variable {z : Large}

lemma term_off (hm : Metric m) (hz : z ∈ domain (ambient hm))
    (hp : restrictJet z ∉ good p (ambient hm)) :
    term hm p =ᶠ[𝓝 z] 0 := by
  have he := (weights (ambient hm)).off p _ hz hp
  filter_upwards [restrictJet.continuous.continuousAt.eventually
    (eventually_eventually_nhds.mpr he)] with w hw
  change term hm p w = 0
  rw [term,scale_zero (z := w) hw]
  exact ContinuousLinearMap.ext fun _ => map_zero (localRule p hm (restrictJet w))

lemma term_smooth (hm : Metric m) (hz : z ∈ domain (ambient hm)) (p : Pair) :
    ContDiffAt ℝ ∞ (term hm p) z := by
  by_cases hp : restrictJet z ∈ good p (ambient hm)
  · exact ((local_smooth hm hp).comp (f := restrictJet) z
      restrictJet.contDiff.contDiffAt).clm_comp
      (scale_smooth (z := z) ((weights (ambient hm)).smooth p _ hz))
  exact contDiffAt_const.congr_of_eventuallyEq (term_off hm hz hp)

def blockTerm (hm : Metric m) (p : Pair) (F : R 2 → R 4) (g : R 2 → Mat 2) (x : R 2) :=
  term hm p (jet orderBound F x) (jet orderBound g x)

lemma term_correct (hm : Metric m) (ho : IsOpen O) (hf : OnPatch O F)
    (ht : Whitney.Meets (domain (ambient hm)) F O) (hg : OnPatch O g)
    (hs : SymmetricOn O g) (p : Pair) (x : O) :
    change m F (blockTerm hm p F g) x.val =
      (weights (ambient hm)).w p (jet bound F x.val) • g x.val := by
  let K := ambient hm
  let w := (weights K).w p
  let G := fun y => w (jet bound F y) • g y
  have hd (y) (hy : y ∈ O) : jet bound F y ∈ valid K := ht y hy
  have hv (y) (hy : y ∈ O) : Nash.Reg w (jet bound F y) :=
    ((open_valid K).eventually_mem (hd y hy)).mono fun _ hz => (weights K).smooth p _ hz
  have hc : OnPatch O G := fun y => ((hv _ y.property).atPt.comp (f := jet bound F)
    _ (jet_smooth (hf y) bound)).smul (hg y)
  have he : blockTerm hm p F g =ᶠ[𝓝 x.val]
      (fun y => localRule p hm (jet bound F y) (jet bound G y)) := by
    filter_upwards [ho.eventually_mem x.property] with y hy
    have Hf : Nash.Reg F y := (ho.eventually_mem hy).mono fun _ h => hf ⟨_,h⟩
    have Hg : Nash.Reg g y := (ho.eventually_mem hy).mono fun _ h => hg ⟨_,h⟩
    rw [blockTerm,term,ContinuousLinearMap.comp_apply,scale_spec Hf Hg (hv y hy)]
    rfl
  by_cases hp : jet bound F x.val ∈ good p K
  · have hh := (jet_smooth (hf x) bound).continuousAt.eventually ((open_good p K).eventually_mem hp)
    obtain ⟨U,hu,hU,hx⟩ := _root_.mem_nhds_iff.mp (inter_mem (ho.mem_nhds x.property) hh)
    refine (Atlas.germ .rfl he).trans (local_correct hm hU
      (fun y => hf ⟨_,(hu y.property).1⟩) (fun _ hy => (hu hy).2)
      (fun y => hc ⟨_,(hu y.property).1⟩) ?_ ⟨x.val,hx⟩)
    intro y hy i j
    simp only [G,Pi.smul_apply,hs y (hu hy).1 i j]
  · have hz := term_off hm (ht _ x.property) (p := p) hp
    have h0 : blockTerm hm p F g =ᶠ[𝓝 x.val] 0 := by
      filter_upwards [(jet_smooth (hf x) orderBound).continuousAt.eventually hz] with y hy
      simp only [blockTerm,hy,Pi.zero_apply]
      rfl
    have hw : w (jet bound F x.val) = 0 := ((weights K).off p _ (hd _ x.property) hp).eq_of_nhds
    rw [Atlas.germ .rfl h0,show (weights (ambient hm)).w p _ = 0 from hw,zero_smul]
    funext i j
    simp [change,contract]

end Gromov.Curved.Surface.ChartRing
end
