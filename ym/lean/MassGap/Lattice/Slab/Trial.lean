module

public import MassGap.Lattice.Slab.Weighted

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Fit

variable {K : ℕ} {e f : CubeLink K} {q : Face K}

variable {s t b d : ℝ}

def weight (s t : ℝ) (q : Face K) := if q.2.2 = 3 then t else s
def trial (K : ℕ) (s t : ℝ) (F : ConfigZ4 → ℝ) :=
  gibbsExpect (sum (weight s t) (cubePlaqSet K)) (fun W => F (extendCubeConfig K W))

theorem isotropic (K : ℕ) (b : ℝ) (F : ConfigZ4 → ℝ) :
    trial K b b F = wilsonCubeExpect K b F := by
  have he : sum (weight b b) (cubePlaqSet K) = wilsonCubeAction K b := by
    funext W
    rw [wilsonCubeAction_eq_mul_sum,sum,Finset.mul_sum]
    simp [weight]
  rw [trial,he]; rfl

theorem space (hs : Window s) (ht : |t| ≤ s) (hK : 1 ≤ K) :
    |trial K s t spatialPlaqObs - s*(1/4)| ≤ 256*s^2 := by
  let e := edge originZ4 (show siteZ4Norm originZ4 ≤ K by simp [originZ4,siteZ4Norm])
  let f := edge (0,1,0,0) (show siteZ4Norm (0,1,0,0) ≤ K from hK)
  have he : rooted e = (originZ4,0) := rooted_edge _ _
  have hf : rooted f = ((0,1,0,0),0) := rooted_edge _ _
  have hw (q : Face K) (_ : q ∈ faces e f) : |weight s t q| ≤ s := by
    unfold weight
    split_ifs
    · exact ht
    · exact (abs_of_pos hs.1).le
  have hm := local_square (weight s t) hs (e := e) (f := f) (faces_card rfl rfl)
    (unitPlaq0_mem hK) (by rw [he,hf]; decide)
    (by rw [he,cubePlaqLinks_unitPlaq0_eq hK]; decide)
    (by rw [hf,cubePlaqLinks_unitPlaq0_eq hK]; decide) hw rfl
  have hF : cubePlaqVal K (unitPlaq0 K hK) = fun W => spatialPlaqObs (extendCubeConfig K W) :=
    funext (cubePlaqVal_unitPlaq0 hK)
  rw [hF] at hm
  exact hm

lemma touches_time (he : e.2 = 3) (hq : q ∈ touches e) : q.2.2 = 3 := by
  obtain ⟨hq,hmem⟩ := Finset.mem_filter.mp hq
  have hp := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
  have hn : q.2.1 ≠ 3 := by omega
  simp only [rooted,cubePlaqLinks,he,plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton,
    Prod.mk.injEq] at hmem
  rcases hmem with ⟨_,hh⟩ | ⟨_,hh⟩ | ⟨_,hh⟩ | ⟨_,hh⟩
  · exact (hn hh.symm).elim
  · exact hh.symm
  · exact (hn hh.symm).elim
  · exact hh.symm

theorem time (s : ℝ) (ht : Window t) (hK : 1 ≤ K) :
    |trial K s t temporal - t*(1/4)| ≤ 256*t^2 := by
  let e : CubeLink K := (z4ToCube K originZ4 (by simp [originZ4,siteZ4Norm]),3)
  let f : CubeLink K := (z4ToCube K (1,0,0,0) hK,3)
  have he : rooted e = (originZ4,3) := by simp [rooted,e,cubeToZ4_z4ToCube]
  have hf : rooted f = ((1,0,0,0),3) := by
    simp [rooted,f]
    exact cubeToZ4_z4ToCube K (1,0,0,0) hK
  have hq : cubePlaqLinks K (unitSide1 K hK) = plaqLinksZ4 originZ4 0 3 := by
    simp only [cubePlaqLinks,unitSide1,mkCubePlaq,originZ4,cubeToZ4_z4ToCube]
  have hw (q : Face K) (hr : q ∈ faces e f) : |weight s t q| ≤ t := by
    have hh : q.2.2 = 3 := (Finset.mem_union.mp hr).elim
      (touches_time (e := e) rfl) (touches_time (e := f) rfl)
    rw [weight,ite_eq_left hh,abs_of_pos ht.1]
  have hc : (faces e f).card ≤ 12 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add (Strip.time_card e rfl) (Strip.time_card f rfl))
  have hm := local_square (weight s t) ht hc (unitSide1_mem hK) (by rw [he,hf]; decide)
    (by rw [he,hq]; decide) (by rw [hf,hq]; decide) hw rfl
  have hF : cubePlaqVal K (unitSide1 K hK) = fun W => temporal (extendCubeConfig K W) := by
    funext W
    simp only [cubePlaqVal,unitSide1,mkCubePlaq,temporal,originZ4,cubeToZ4_z4ToCube]
  rw [hF] at hm
  exact hm

lemma trial_window (hd : Window d) : Window (d^2/4) ∧ |d^2/4| ≤ d := by
  have hp := hd.1
  have he : d^2/4 ≤ d := by nlinarith [hd.2]
  exact ⟨⟨by positivity,he.trans_lt hd.2⟩,by rwa [abs_of_pos (by positivity : 0 < d^2/4)]⟩

end Fit

namespace Patch
variable {K : ℕ} {b : ℝ}

lemma spatial_cube (hb : Window b) (hK : 1 ≤ K) :
    |wilsonCubeExpect K b spatialPlaqObs - b*(1/4)| ≤ 256*b^2 := by
  rw [← Fit.isotropic]
  exact Fit.space hb (abs_of_pos hb.1).le hK

lemma temporal_cube (hb : Window b) (hK : 1 ≤ K) :
    |wilsonCubeExpect K b temporal - b*(1/4)| ≤ 256*b^2 := by
  rw [← Fit.isotropic]
  exact Fit.time b hb hK

end Patch

end YMMassGap.Slab
end
