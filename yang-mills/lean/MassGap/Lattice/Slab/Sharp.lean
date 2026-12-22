module

public import MassGap.Lattice.Slab.LocalLaw
public import MassGap.Lattice.Slab.Flow

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Eliminate

variable {K R : ℕ} {d : ℝ}

theorem slices_time (hK : 2 ≤ K) (d : ℝ) : slices K d temporal = 0 := by
  let w : Face K → ℝ :=
    fun q => if q.2.2.val < 3 ∧ (cubeToZ4 K q.1).2.2.2 % 2 = 0 then d else 0
  let e := Strip.left0 hK
  have he : erase {e} w = w := by
    funext q
    unfold erase
    rw [Finset.singleton_biUnion]
    split_ifs with h
    · have hq := Fit.touches_time (e := e) rfl h
      simp [w,hq]
    · rfl
  have hs := erase_one e w
  rw [he] at hs
  change gibbsExpect (Fit.sum w (cubePlaqSet K)) (Strip.loop K) = 0
  rw [hs]
  exact Fit.odd w (Or.inl rfl) (Strip.odd0 hK)

def Test (R : ℕ) (G : ConfigZ4 → ℝ) : Prop :=
  Measurable G ∧ (∀ U, |G U| ≤ 1) ∧
  ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → G U = G V

lemma temporal_test (hr : 1 ≤ R) : Test R temporal := by
  refine ⟨SU2.continuous_normTrace.measurable.comp
    (measurable_plaquetteHolZ4 originZ4 0 3),fun _ => SU2.abs_normTrace_le_one _,?_⟩
  intro U V h
  unfold temporal plaquetteHolZ4
  rw [h (originZ4,0) (by exact le_trans (by decide : siteZ4Norm originZ4 ≤ 1) hr),
    h (stepSiteZ4 originZ4 0,3) hr,h (stepSiteZ4 originZ4 3,0) hr,
    h (originZ4,3) (le_trans (by decide : siteZ4Norm originZ4 ≤ 1) hr)]

def discrepancy (R : ℕ) (d : ℝ) : ℝ :=
  sSup ((fun G => |blocked G d - slices (2*R+3) d G|) '' {G | Test R G})

theorem sharp (hr : 1 ≤ R) (hd : Window d) (hs : d ≤ 1/1920000) :
    d^2/32 ≤ discrepancy R d ∧ discrepancy R d ≤ localCost R * d^2 := by
  let X := (fun G => |blocked G d - slices (2*R+3) d G|) '' {G | Test R G}
  have ht : |blocked temporal d - slices (2*R+3) d temporal| ∈ X :=
    ⟨temporal,temporal_test hr,rfl⟩
  have hu : ∀ x ∈ X, x ≤ localCost R*d^2 := by
    rintro _ ⟨G,⟨hm,hb,hf⟩,rfl⟩
    exact local_law hd R hm hb hf
  refine ⟨le_trans ?_ (le_csSup ⟨_,hu⟩ ht),csSup_le ⟨_,ht⟩ hu⟩
  rw [slices_time (by omega),sub_zero]
  exact (rectangle_positive hd hs).trans (le_abs_self _)

end Eliminate

end YMMassGap.Slab
end
