module

public import MassGap.Lattice.Slab.LocalWeight

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation

namespace Patch
abbrev Face (K : ℕ) := CubeSite K × Fin 4 × Fin 4
abbrev Field (K : ℕ) := CubeLink K → SU2

variable {K : ℕ}

def rooted (e : CubeLink K) : LinkZ4 := (cubeToZ4 K e.1,e.2)
def touches (e : CubeLink K) := (cubePlaqSet K).filter (fun q => rooted e ∈ cubePlaqLinks K q)
def faces (e f : CubeLink K) := touches e ∪ touches f

lemma touch_card (e : CubeLink K) (he : e.2 = 0) : (touches e).card ≤ 6 := by
  let z := cubeToZ4 K e.1
  let index := fun i : Fin 3 × Bool =>
    let j : Fin 4 := i.1.succ
    ((if i.2 then z else backSiteZ4 z j), ((0:Fin 4), j))
  have sub : (touches e).card ≤ (Finset.univ.image index).card := by
    refine Finset.card_le_card_of_injOn (fun q => (cubeToZ4 K q.1,q.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq,hmem⟩ := Finset.mem_filter.mp hq
      have hp := (mem_plaqPairs4_iff q.2).mp (Finset.mem_filter.mp hq).2.1
      change (z,e.2) ∈ plaqLinksZ4 (cubeToZ4 K q.1) q.2.1 q.2.2 at hmem
      rw [he] at hmem
      simp only [plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hmem
      have hn : q.2.2 ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hp)
      let j : Fin 3 := q.2.2.pred hn
      have hj : j.succ = q.2.2 := by simp [j]
      rcases hmem with ⟨hz,hq0⟩ | ⟨_,hh⟩ | ⟨hz,hq0⟩ | ⟨_,hh⟩
      · exact Finset.mem_image.mpr ⟨(j,true),Finset.mem_univ _,by
          simp only [index,hj,hz,hq0,↓reduceIte]⟩
      · exact (hn hh.symm).elim
      · exact Finset.mem_image.mpr ⟨(j,false),Finset.mem_univ _,by
          simp [index,hj,hz,hq0,backSiteZ4_stepSiteZ4]⟩
      · exact (hn hh.symm).elim
    · intro p _ q _ h
      exact Prod.ext (cubeToZ4_injective K (congrArg Prod.fst h))
        (by simpa using congrArg Prod.snd h)
  exact sub.trans (Finset.card_image_le.trans (by simp [Fintype.card_prod]))

lemma faces_sub (e f : CubeLink K) : faces e f ⊆ cubePlaqSet K :=
  Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)

lemma faces_card {e f : CubeLink K} (he : e.2 = 0) (hf : f.2 = 0) :
    (faces e f).card ≤ 12 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add (touch_card e he) (touch_card f hf))

def energy (s : Finset (Face K)) (W : Field K) := ∑ q ∈ s, cubePlaqVal K q W

lemma energy_meas (s : Finset (Face K)) : Measurable (energy s) :=
  Finset.measurable_sum _ fun q _ => measurable_cubePlaqVal K q

lemma energy_abs (s : Finset (Face K)) (W : Field K) : |energy s W| ≤ (s.card : ℝ) := by
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun q _ => abs_cubePlaqVal_le_one K q W)).trans_eq (by simp))

def exterior (e f : CubeLink K) (b : ℝ) (W : Field K) :=
  b * energy (cubePlaqSet K \ faces e f) W

lemma exterior_meas (e f : CubeLink K) (b : ℝ) : Measurable (exterior e f b) :=
  measurable_const.mul (energy_meas _)

lemma exterior_bound (e f : CubeLink K) (b : ℝ) : ∃ B, ∀ U, |exterior e f b U| ≤ B := by
  refine ⟨|b| * ((cubePlaqSet K \ faces e f).card : ℝ),fun U => ?_⟩
  rw [exterior,abs_mul]
  exact mul_le_mul_of_nonneg_left (energy_abs _ U) (abs_nonneg _)

lemma split_action (e f : CubeLink K) (b : ℝ) :
    wilsonCubeAction K b = fun W => exterior e f b W + b * energy (faces e f) W := by
  funext W
  rw [wilsonCubeAction_eq_mul_sum,exterior,← mul_add]
  exact congrArg (b * ·) (Finset.sum_sdiff (faces_sub e f)).symm

lemma exterior_independent {e f l : CubeLink K} (b : ℝ) (hl : l = e ∨ l = f)
    (W : Field K) (u : SU2) : exterior e f b (Function.update W l u) = exterior e f b W := by
  unfold exterior energy
  congr 1
  refine Finset.sum_congr rfl fun q hq => cubePlaqVal_update_indep (e := l) ?_ W u
  obtain ⟨hq,hn⟩ := Finset.mem_sdiff.mp hq
  intro h
  have ht : q ∈ touches l := Finset.mem_filter.mpr ⟨hq,h⟩
  rcases hl with rfl | rfl
  · exact hn (Finset.mem_union.mpr (Or.inl ht))
  · exact hn (Finset.mem_union.mpr (Or.inr ht))

def flip (e : CubeLink K) (W : Field K) := Function.update W e (SU2.negOne * W e)

def OddOn (e : CubeLink K) (F : Field K → ℝ) := ∀ W, F (flip e W) = -F W

lemma vanishes {e f l : CubeLink K} {F : Field K → ℝ} (b : ℝ)
    (hl : l = e ∨ l = f) (ho : OddOn l F) : gibbsExpect (exterior e f b) F = 0 := by
  unfold gibbsExpect
  have h : ∫ W, F W * gibbsWeight (exterior e f b) W ∂piHaar (CubeLink K) = 0 := by
    refine integral_piHaar_eq_zero_of_negOne_flip l fun W => ?_
    change F (flip l W) * gibbsWeight _ _ = _
    rw [ho, gibbsWeight, exterior_independent b hl, neg_mul]; rfl
  rw [h, mul_zero]

lemma cross {e f : CubeLink K} {F : Field K → ℝ} (b : ℝ)
    (h1 : OddOn e F) (h2 : OddOn f F)
    {q : Face K} (hq : q ∈ cubePlaqSet K)
    (hh : ¬ (rooted e ∈ cubePlaqLinks K q ∧ rooted f ∈ cubePlaqLinks K q)) :
    gibbsExpect (exterior e f b) (fun W => F W * cubePlaqVal K q W) = 0 := by
  have avoid {l : CubeLink K} (hl : l = e ∨ l = f) (ho : OddOn l F)
      (hm : rooted l ∉ cubePlaqLinks K q) :
      gibbsExpect (exterior e f b) (fun W => F W * cubePlaqVal K q W) = 0 := by
    refine vanishes b hl fun W => ?_
    rw [ho,flip,cubePlaqVal_update_negOne hq]
    change -F W * (if rooted l ∈ cubePlaqLinks K q then _ else _) = _
    simp [hm]
  by_cases hh1 : rooted e ∈ cubePlaqLinks K q
  · exact avoid (Or.inr rfl) h2 (fun h => hh ⟨hh1,h⟩)
  · exact avoid (Or.inl rfl) h1 hh1

end Patch

end YMMassGap.Slab
end
