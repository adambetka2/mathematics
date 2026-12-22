module

public import MassGap.Lattice.Slab.Rectangle
public import MassGap.Lattice.Slab.Quadratic

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Strip

variable {K : ℕ}

def middle : SiteZ4 := (0,0,0,1)
def low (_h : 2 ≤ K) := edge originZ4 (show siteZ4Norm originZ4 ≤ K by simp [originZ4,siteZ4Norm])
def mid (h : 2 ≤ K) := edge middle (show siteZ4Norm middle ≤ K from by
  change 1 ≤ K; omega)
def high (h : 2 ≤ K) := edge topSite (show siteZ4Norm topSite ≤ K from h)
def left0 (_h : 2 ≤ K) : CubeLink K :=
  (z4ToCube K originZ4 (by simp [originZ4,siteZ4Norm]),3)
def left1 (h : 2 ≤ K) : CubeLink K :=
  (z4ToCube K middle (by change 1 ≤ K; omega),3)

def a (h : 2 ≤ K) := unitSide1 K (show 1 ≤ K by omega)
def c (h : 2 ≤ K) := mkCubePlaq K middle (by change 1 ≤ K; omega) (0,3)

variable (h : 2 ≤ K)

lemma amem : a h ∈ cubePlaqSet K := unitSide1_mem _
lemma cmem : c h ∈ cubePlaqSet K := by
  simp only [cubePlaqSet, Finset.mem_filter, Finset.mem_univ, true_and, mem_plaqPairs4_iff,
    isCubePlaq, c, mkCubePlaq, cubeToZ4_z4ToCube]
  refine ⟨by decide, by change 1 ≤ K; omega, by change 1 ≤ K; omega, h⟩

lemma roots :
    rooted (low h) = (originZ4,0) ∧ rooted (mid h) = (middle,0) ∧
    rooted (high h) = (topSite,0) ∧ rooted (left0 h) = (originZ4,3) ∧
    rooted (left1 h) = (middle,3) := by
  simp [low,mid,high,left0,left1,rooted,edge,cubeToZ4_z4ToCube]

lemma alinks : cubePlaqLinks K (a h) = plaqLinksZ4 originZ4 0 3 := by
  simp [cubePlaqLinks,a,unitSide1,mkCubePlaq,originZ4,cubeToZ4_z4ToCube]
lemma clinks : cubePlaqLinks K (c h) = plaqLinksZ4 middle 0 3 := by
  simp [cubePlaqLinks,c,mkCubePlaq,cubeToZ4_z4ToCube]
lemma distinct : a h ≠ c h := by
  intro eq
  have ha := alinks h
  rw [eq,clinks] at ha
  exact (by decide : plaqLinksZ4 middle 0 3 ≠ plaqLinksZ4 originZ4 0 3) ha

lemma time_card (e : CubeLink K) (he : e.2 = 3) : (touches e).card ≤ 6 := by
  let z := cubeToZ4 K e.1
  let index := fun i : Fin 3 × Bool =>
    let j : Fin 4 := i.1.castSucc
    ((if i.2 then z else backSiteZ4 z j), (j, (3:Fin 4)))
  have sub : (touches e).card ≤ (Finset.univ.image index).card := by
    refine Finset.card_le_card_of_injOn (fun q => (cubeToZ4 K q.1,q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq,hmem⟩ := Finset.mem_filter.mp hq
      have hp := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
      change (z,e.2) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 at hmem
      rw [he] at hmem
      simp only [plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hmem
      have hn : q.2.1 ≠ 3 := by omega
      let j : Fin 3 := ⟨q.2.1.val, by omega⟩
      have hj : j.castSucc = q.2.1 := rfl
      rcases hmem with ⟨_,hh⟩ | ⟨hz,hq0⟩ | ⟨_,hh⟩ | ⟨hz,hq0⟩
      · exact (hn hh.symm).elim
      · exact Finset.mem_image.mpr ⟨(j,false),Finset.mem_univ _,by
          simp [index,hj,hz,hq0,backSiteZ4_stepSiteZ4]⟩
      · exact (hn hh.symm).elim
      · exact Finset.mem_image.mpr ⟨(j,true),Finset.mem_univ _,by
          simp only [index,hj,hz,hq0,↓reduceIte]⟩
    · intro p _ q _ h
      exact Prod.ext (cubeToZ4_injective K (congrArg Prod.fst h))
        (by simpa using congrArg Prod.snd h)
  exact sub.trans (Finset.card_image_le.trans (by simp [Fintype.card_prod]))

def links (h : 2 ≤ K) : Finset (CubeLink K) := {low h,mid h,high h,left0 h,left1 h}
def nearby (h : 2 ≤ K) := (links h).biUnion touches

lemma local_card : (nearby h).card ≤ 30 := by
  have hc : (links h).card ≤ 5 := by
    unfold links
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (Finset.card_insert_le _ _).trans
    simp
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum
    (g := fun _ => 6) ?_).trans (by simp; omega))
  intro e he
  simp only [links,Finset.mem_insert,Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl | rfl | rfl
  · exact touch_card _ rfl
  · exact touch_card _ rfl
  · exact touch_card _ rfl
  · exact time_card _ rfl
  · exact time_card _ rfl

lemma sub : nearby h ⊆ cubePlaqSet K := by
  intro q hq
  obtain ⟨e,_,he⟩ := Finset.mem_biUnion.mp hq
  exact (Finset.mem_filter.mp he).1

lemma anear : a h ∈ nearby h := by
  refine Finset.mem_biUnion.mpr ⟨low h,by simp [links],Finset.mem_filter.mpr ⟨amem h,?_⟩⟩
  rw [(roots h).1,alinks]; decide
lemma cnear : c h ∈ nearby h := by
  refine Finset.mem_biUnion.mpr ⟨high h,by simp [links],Finset.mem_filter.mpr ⟨cmem h,?_⟩⟩
  rw [(roots h).2.2.1,clinks]; decide

def outside (h : 2 ≤ K) (b : ℝ) (W : Field K) :=
  b * energy (cubePlaqSet K \ nearby h) W
lemma measurable (b : ℝ) : Measurable (outside h b) :=
  measurable_const.mul (energy_meas _)
lemma bounded (b : ℝ) : ∃ B, ∀ U, |outside h b U| ≤ B := by
  refine ⟨|b| * ((cubePlaqSet K \ nearby h).card : ℝ),fun U => ?_⟩
  rw [outside,abs_mul]
  exact mul_le_mul_of_nonneg_left (energy_abs _ U) (abs_nonneg _)
lemma split (b : ℝ) :
    wilsonCubeAction K b = fun W => outside h b W + b * energy (nearby h) W := by
  funext W
  rw [wilsonCubeAction_eq_mul_sum,outside,← mul_add]
  exact congrArg (b * ·) (Finset.sum_sdiff (sub h)).symm
lemma free {l : CubeLink K} (hl : l ∈ links h) (b : ℝ) (W : Field K) (u : SU2) :
    outside h b (Function.update W l u) = outside h b W := by
  unfold outside energy
  congr 1
  refine Finset.sum_congr rfl fun q hq => cubePlaqVal_update_indep (e := l) ?_ W u
  obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hq
  exact fun hm => hn (Finset.mem_biUnion.mpr ⟨l,hl,Finset.mem_filter.mpr ⟨hq,hm⟩⟩)

def loop (K : ℕ) (W : Field K) := rectangle (extendCubeConfig K W)
lemma loop_meas : Measurable (loop K) := by
  obtain ⟨_,_,hm,_,_⟩ := local_block temporal_local
  exact hm.comp (measurable_extendCubeConfig K)
lemma loop_abs (W : Field K) : |loop K W| ≤ 1 := SU2.abs_normTrace_le_one _

end Strip

end YMMassGap.Slab
end
