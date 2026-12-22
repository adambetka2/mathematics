module

public import MassGap.Lattice.Slab.Removal

@[expose] public section

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter Set Topology
open scoped RealInnerProductSpace
namespace YMMassGap.Slab

open Excitation Patch
namespace Eliminate

variable {K : ℕ} {d : ℝ} {w : Face K → ℝ} {F : Patch.Field K → ℝ}

def law (w : Face K → ℝ) (F : Patch.Field K → ℝ) :=
  gibbsExpect (Fit.sum w (cubePlaqSet K)) F

def erase (H : Finset (CubeLink K)) (w : Face K → ℝ) (q : Face K) :=
  if q ∈ H.biUnion touches then 0 else w q

lemma erase_one (e : CubeLink K) (w : Face K → ℝ) :
    Fit.sum (erase {e} w) (cubePlaqSet K) = Fit.rest w e e := by
  funext W
  simp only [Fit.rest,faces,Finset.union_self,Fit.sum,erase,Finset.singleton_biUnion]
  rw [← Finset.sum_sdiff (show touches e ⊆ cubePlaqSet K from Finset.filter_subset _ _)
    (f := fun q => (if q ∈ touches e then 0 else w q) * cubePlaqVal K q W)]
  rw [Finset.sum_eq_zero (s := touches e) (fun q hq => by rw [ite_eq_left hq,zero_mul]),add_zero]
  exact Finset.sum_congr rfl fun q hq => by rw [ite_eq_right (Finset.mem_sdiff.mp hq).2]

theorem single (e : CubeLink K) (hd : Window d) (hw : ∀ q, |w q| ≤ d)
    (hm : Measurable F) (hu : ∀ W, |F W| ≤ 1) (he : ∀ W, F (Patch.flip e W) = F W) :
    |law w F - law (erase {e} w) F| ≤ 80*d^2 := by
  let A := Fit.sum w (touches e)
  have heq : Fit.sum w (cubePlaqSet K) = fun W => Fit.rest w e e W + A W := by
    funext W
    simp only [Fit.rest,faces,Finset.union_self,Fit.sum,A]
    exact (Finset.sum_sdiff (Finset.filter_subset _ _)).symm
  have ha : OddOn e A := by
    intro W
    unfold A Fit.sum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨hr,hh⟩ := Finset.mem_filter.mp hq
    rw [odd_face hr hh,mul_neg]
  have hb (W) : |A W| ≤ 6*d := by
    refine (Fit.bound w (touches e) W).trans
      ((Finset.sum_le_sum (fun q _ => hw q)).trans ?_)
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast six e) hd.1.le
  rw [law,law,erase_one,heq]
  refine cost hd (Fit.rest_meas _ _ _) (Fit.rest_bound _ _ _) (Fit.meas _ _) hb hm hu
    (Fit.odd w (Or.inl rfl) ha) (Fit.odd w (Or.inl rfl) ?_)
  intro W
  dsimp only
  rw [he,ha W,mul_neg]

lemma insert_erase (e : CubeLink K) (H : Finset (CubeLink K)) (w : Face K → ℝ) :
    erase (insert e H) w = erase {e} (erase H w) := by
  funext q
  simp only [erase,Finset.biUnion_insert,Finset.mem_union,Finset.singleton_biUnion]
  split_ifs <;> first | rfl | tauto

theorem many (H : Finset (CubeLink K)) (hd : Window d) (hw : ∀ q, |w q| ≤ d)
    (hm : Measurable F) (hu : ∀ W, |F W| ≤ 1)
    (he : ∀ e ∈ H, ∀ W, F (Patch.flip e W) = F W) :
    |law w F - law (erase H w) F| ≤ H.card * (80*d^2) := by
  induction H using Finset.induction_on with
  | empty => simp [show erase ∅ w = w by funext q; simp [erase]]
  | @insert e H hmem ih =>
    have hh (q) : |erase H w q| ≤ d := by
      unfold erase
      split_ifs
      · rw [abs_zero]; exact hd.1.le
      · exact hw q
    have old := ih fun l hl => he l (Finset.mem_insert_of_mem hl)
    have new := single e hd hh hm hu (he e (Finset.mem_insert_self _ _))
    rw [insert_erase,Finset.card_insert_of_notMem hmem,Nat.cast_succ,add_mul,one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add old new)

def hidden (e : CubeLink K) := e.2.val < 3 ∧ ∃ t : ℤ, (rooted e).1.2.2.2 = 2*t+1

lemma unseen {e : CubeLink K} (he : hidden e) (W : Patch.Field K) :
    decimate (extendCubeConfig K (Patch.flip e W)) = decimate (extendCubeConfig K W) := by
  obtain ⟨hi,t,ht⟩ := he
  funext l
  unfold decimate
  split_ifs
  · rw [extend_flip,ite_eq_right]
    intro h
    have hh := congrArg (fun x : LinkZ4 => x.1.2.2.2) h
    change 2*l.1.2.2.2 = (rooted e).1.2.2.2 at hh
    omega
  · have hn (z : SiteZ4) : (z,(3:Fin 4)) ≠ rooted e := by
      intro h
      have hh : (3:Fin 4) = e.2 := congrArg Prod.snd h
      omega
    rw [extend_flip,extend_flip,ite_eq_right (hn _),ite_eq_right (hn _)]

theorem blocked_tests (H : Finset (CubeLink K)) (hh : ∀ e ∈ H, hidden e)
    (hd : Window d) (hw : ∀ q, |w q| ≤ d) {G : ConfigZ4 → ℝ}
    (hm : Measurable G) (hu : ∀ U, |G U| ≤ 1) :
    let F := fun W => G (decimate (extendCubeConfig K W))
    |law w F - law (erase H w) F| ≤ H.card * (80*d^2) := by
  exact many H hd hw (hm.comp (measurable_decimate.comp (measurable_extendCubeConfig _)))
    (fun W => hu _) (fun e he W => congrArg G (unseen (hh e he) W))

end Eliminate

end YMMassGap.Slab
end
