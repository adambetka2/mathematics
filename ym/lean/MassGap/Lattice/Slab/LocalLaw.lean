module

public import MassGap.Lattice.Slab.Hidden
public import MassGap.Lattice.Slab.Trial

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Eliminate

variable {K : ℕ} {d : ℝ} {G : ConfigZ4 → ℝ}

def omitted (K : ℕ) : Finset (CubeLink K) :=
  Finset.univ.filter (fun e => e.2.val < 3 ∧ (rooted e).1.2.2.2 % 2 = 1)

lemma omitted_hidden {e : CubeLink K} (he : e ∈ omitted K) : hidden e := by
  obtain ⟨_,hi,ht⟩ := Finset.mem_filter.mp he
  exact ⟨hi,(rooted e).1.2.2.2 / 2,by omega⟩

def visible (q : Face K) := q.2.2.val < 3 ∧ (cubeToZ4 K q.1).2.2.2 % 2 = 0

lemma space_time (z : SiteZ4) {i : Fin 4} (hi : i.val < 3) :
    (stepSiteZ4 z i).2.2.2 = z.2.2.2 := by
  fin_cases i <;> first | rfl | exact absurd hi (by decide)

lemma keep_iff {q : Face K} (hq : q ∈ cubePlaqSet K) :
    q ∉ (omitted K).biUnion touches ↔ visible q := by
  obtain ⟨_,hp,hq'⟩ := Finset.mem_filter.mp hq
  have hp' := (mem_plaqPairs4_iff q.2).mp hp
  have hi : q.2.1.val < 3 := by omega
  let z := cubeToZ4 K q.1
  constructor
  · intro hn
    have even : z.2.2.2 % 2 = 0 := by
      by_contra ht
      apply hn
      refine Finset.mem_biUnion.mpr ⟨(q.1,q.2.1),Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,hi,?_⟩, Finset.mem_filter.mpr ⟨hq,?_⟩⟩
      · change z.2.2.2 % 2 = 1
        omega
      · simp [rooted,cubePlaqLinks,plaqLinksZ4]
    refine ⟨?_,even⟩
    by_contra ht
    have hj : q.2.2 = 3 := by omega
    let y := stepSiteZ4 z q.2.2
    have hy : siteZ4Norm y ≤ K := hq'.2.2
    let e : CubeLink K := (z4ToCube K y hy,q.2.1)
    have he : rooted e = (y,q.2.1) := by simp [e,rooted,cubeToZ4_z4ToCube]
    apply hn
    refine Finset.mem_biUnion.mpr ⟨e,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,hi,?_⟩,Finset.mem_filter.mpr ⟨hq,?_⟩⟩
    · rw [he]
      change y.2.2.2 % 2 = 1
      unfold y
      rw [hj]
      change (z.2.2.2+1) % 2 = 1
      omega
    · rw [he]
      simp [y,z,cubePlaqLinks,plaqLinksZ4]
  · rintro ⟨hj,ht⟩ hm
    obtain ⟨e,he,hmem⟩ := Finset.mem_biUnion.mp hm
    have ho := (Finset.mem_filter.mp he).2.2
    have hh := (Finset.mem_filter.mp hmem).2
    have eq : (rooted e).1.2.2.2 = z.2.2.2 := by
      change rooted e ∈ plaqLinksZ4 z q.2.1 q.2.2 at hh
      simp only [plaqLinksZ4,Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with hh | hh | hh | hh <;> rw [hh]
      · exact space_time _ hi
      · exact space_time _ hj
    change z.2.2.2 % 2 = 0 at ht
    omega

def slices (K : ℕ) (d : ℝ) (G : ConfigZ4 → ℝ) :=
  law (K := K) (fun q => if q.2.2.val < 3 ∧ (cubeToZ4 K q.1).2.2.2 % 2 = 0 then d else 0)
    (fun W => G (decimate (extendCubeConfig K W)))

theorem cube (K : ℕ) (hd : Window d) (hm : Measurable G) (hu : ∀ U, |G U| ≤ 1) :
    |wilsonCubeExpect K d (G ∘ decimate) - slices K d G| ≤
      ((omitted K).card : ℝ) * (80*d^2) := by
  have hh := blocked_tests (omitted K) (fun _ => omitted_hidden) hd (w := fun _ => d)
    (fun _ => (abs_of_pos hd.1).le) hm hu
  have hw : Fit.sum (K := K) (fun _ => d) (cubePlaqSet K) = wilsonCubeAction K d := by
    funext W
    rw [Fit.sum,wilsonCubeAction_eq_mul_sum,Finset.mul_sum]
  have he : Fit.sum (erase (omitted K) (fun _ => d)) (cubePlaqSet K) =
      Fit.sum (fun q => if q.2.2.val < 3 ∧ (cubeToZ4 K q.1).2.2.2 % 2 = 0 then d else 0)
        (cubePlaqSet K) := by
    funext W
    refine Finset.sum_congr rfl fun q hq => ?_
    have iff := keep_iff hq
    unfold visible at iff
    dsimp only [erase]
    split_ifs <;> first | rfl | tauto
  dsimp only [law] at hh
  rw [hw,he] at hh
  exact hh

def localCost (R : ℕ) : ℝ :=
  2 * (Fintype.card (CubeLink (2*R+1)) : ℝ) * 72^2 +
    ((omitted (2*R+3)).card : ℝ) * 80

theorem local_law (hd : Window d) (R : ℕ) (hm : Measurable G) (hu : ∀ U, |G U| ≤ 1)
    (hdep : ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → G U = G V) :
    |blocked G d - slices (2*R+3) d G| ≤ localCost R * d^2 := by
  have hf := finite_error (F := G ∘ decimate) (R := 2*R+1)
    (hm.comp measurable_decimate) (M := 1) (fun U => hu _)
    (fun U V h => hdep _ _ (block_dep U V h)) hd 1
  rw [max_eq_left zero_le_one] at hf
  unfold blocked
  refine (abs_sub_le _ _ _).trans ((add_le_add hf (cube (2*R+3) hd hm hu)).trans_eq ?_)
  unfold localCost
  ring

end Eliminate

end YMMassGap.Slab
end
