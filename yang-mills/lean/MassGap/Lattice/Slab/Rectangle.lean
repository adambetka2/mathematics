module

public import MassGap.Lattice.Slab.Response

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

def temporal (U : ConfigZ4) := SU2.normTrace (plaquetteHolZ4 U originZ4 0 3)
def rectangle := temporal ∘ decimate

lemma temporal_local : IsLocalObs4 temporal := by
  refine ⟨1,1,SU2.continuous_normTrace.measurable.comp
    (measurable_plaquetteHolZ4 originZ4 0 3),fun _ => SU2.abs_normTrace_le_one _,?_⟩
  intro U V h
  unfold temporal plaquetteHolZ4
  rw [h (originZ4,0) (by decide),h (stepSiteZ4 originZ4 0,3) (by decide),
    h (stepSiteZ4 originZ4 3,0) (by decide),h (originZ4,3) (by decide)]

theorem temporal_gauge (g : SiteZ4 → SU2) (U : ConfigZ4) :
    temporal (gaugeTransformZ4 g U) = temporal U := by
  unfold temporal
  rw [plaquetteHolZ4_gaugeTransformZ4,SU2.normTrace_conj]

theorem rectangle_gauge (g : SiteZ4 → SU2) (U : ConfigZ4) :
    rectangle (gaugeTransformZ4 g U) = rectangle U := by
  simp only [rectangle, Function.comp_apply, gauge_block, temporal_gauge]

def topSite : SiteZ4 := (0,0,0,2)

lemma rectangle_product (U : ConfigZ4) :
    rectangle U = SU2.normTrace (
      U (originZ4,0) * (U ((1,0,0,0),3) * U ((1,0,0,1),3)) *
      (U (topSite,0))⁻¹ * (U (originZ4,3) * U ((0,0,0,1),3))⁻¹) := by
  norm_num [rectangle, temporal, originZ4, topSite, decimate, evenSite, plaquetteHolZ4,stepSiteZ4]

namespace Patch
variable {K : ℕ}

def edge (z : SiteZ4) (h : siteZ4Norm z ≤ K) : CubeLink K := (z4ToCube K z h,0)

lemma rooted_edge (z : SiteZ4) (h : siteZ4Norm z ≤ K) : rooted (edge z h) = (z,0) := by
  simp [rooted,edge,cubeToZ4_z4ToCube]

lemma extend_flip (e : CubeLink K) (W : Field K) (l : LinkZ4) :
    extendCubeConfig K (flip e W) l =
      if l = rooted e then SU2.negOne * extendCubeConfig K W l else extendCubeConfig K W l := by
  by_cases hl : l = rooted e
  · subst l
    have hnorm := siteZ4Norm_cubeToZ4_le K e.1
    simp only [extendCubeConfig, rooted, flip, hnorm, ↓reduceDIte, ↓reduceIte]
    rw [z4ToCube_cubeToZ4 K e.1 hnorm]
    exact Function.update_self _ _ _
  · rw [ite_eq_right hl]
    by_cases hn : siteZ4Norm l.1 ≤ K
    · simp only [extendCubeConfig, hn, ↓reduceDIte]
      have hne : (z4ToCube K l.1 hn, l.2) ≠ e := by
        intro he
        apply hl
        rw [← he]; simp [rooted,cubeToZ4_z4ToCube]
      simp [flip,Function.update,hne]
    · simp only [extendCubeConfig,hn,↓reduceDIte]

lemma no_span (z : SiteZ4) (i j : Fin 4) :
    ¬ ((originZ4,(0:Fin 4)) ∈ plaqLinksZ4 z i j ∧
       (topSite,(0:Fin 4)) ∈ plaqLinksZ4 z i j) := by
  have within (l : LinkZ4) (hl : l ∈ plaqLinksZ4 z i j) :
      z.2.2.2 ≤ l.1.2.2.2 ∧ l.1.2.2.2 ≤ z.2.2.2 + 1 := by
    have step (k : Fin 4) : z.2.2.2 ≤ (stepSiteZ4 z k).2.2.2 ∧
        (stepSiteZ4 z k).2.2.2 ≤ z.2.2.2 + 1 := by
      fin_cases k <;> simp [stepSiteZ4]
    simp only [plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · simp
    · exact step i
    · exact step j
    · simp
  rintro ⟨h0,h2⟩
  have a : z.2.2.2 ≤ 0 := (within _ h0).1
  have b : 2 ≤ z.2.2.2 + 1 := (within _ h2).2
  omega

lemma rect_flip_low (h : siteZ4Norm originZ4 ≤ K) :
    OddOn (edge originZ4 h) (fun W => rectangle (extendCubeConfig K W)) := by
  intro W
  dsimp only
  rw [rectangle_product,rectangle_product]
  norm_num [extend_flip, rooted_edge, originZ4, topSite, mul_assoc, SU2.normTrace_negOne_mul]

lemma rect_flip_high (h : siteZ4Norm topSite ≤ K) :
    OddOn (edge topSite h) (fun W => rectangle (extendCubeConfig K W)) := by
  intro W
  dsimp only
  rw [rectangle_product,rectangle_product]
  norm_num [extend_flip, rooted_edge, originZ4, topSite, mul_inv_rev, SU2.negOne_inv]
  simp only [← mul_assoc]
  rw [← SU2.negOne_mul_comm]
  simp only [mul_assoc,SU2.normTrace_negOne_mul]

lemma rect_cube {b : ℝ} (hb : Window b) (hK : 2 ≤ K) :
    |wilsonCubeExpect K b rectangle| ≤ 256*b^2 := by
  have lo : siteZ4Norm originZ4 ≤ K := by simp [originZ4,siteZ4Norm]
  have hi : siteZ4Norm topSite ≤ K := hK
  obtain ⟨_,_,hm,_,_⟩ := local_block temporal_local
  refine separated_estimate hb (e := edge originZ4 lo) (f := edge topSite hi) rfl rfl
    (hm.comp (measurable_extendCubeConfig K)) (fun _ => SU2.abs_normTrace_le_one _)
    (rect_flip_low lo) (rect_flip_high hi) ?_
  intro q _
  rw [rooted_edge,rooted_edge]
  exact no_span _ _ _

end Patch

end YMMassGap.Slab
end
