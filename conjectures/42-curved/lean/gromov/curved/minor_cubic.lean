module

public import gromov.curved.minor_avoid

@[expose] public section

/-! A single symmetric cubic component can move the contracted derivative of the frame arbitrarily. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Minor

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Curved.FreeMap

def response (f : MI n → R q) (u : R n) : Packet n q :=
  fun a => ∑ j, u j • f (code a + unitMI j)

def pure (z : Packet n q) := z none = 0 ∧ ∀ i, z (some (.inl i)) = 0
def project (z : Packet n q) : Frame n q := fun t => z (some t)

lemma response_pure {f : MI n → R q} (hf : ∀ a, deg a ≤ 2 → f a = 0)
    (u : R n) : pure (response f u) := by
  constructor
  · exact Finset.sum_eq_zero fun j _ => by
      rw [hf _ (by rw [deg_step,FreeMap.code]; simp [deg]),smul_zero]
  · intro i
    exact Finset.sum_eq_zero fun j _ => by
      rw [hf _ (by rw [deg_step,FreeMap.code,single_deg]),smul_zero]

lemma cubic {b : Vec n} {u : R n} (hb : ∃ s, b (.inr s) ≠ 0) (hu : u ≠ 0) (w : R q) :
    ∃ f : MI n → R q, (∀ a, deg a ≤ 2 → f a = 0) ∧
      columns _ _ (project (response f u)) b = w := by
  classical
  obtain ⟨s,hs⟩ := hb
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hu
  let S := Finset.univ.filter fun p : SymSlot n => b (.inr p) ≠ 0
  let I := Finset.univ.filter fun i => u i ≠ 0
  obtain ⟨a,ha,hm⟩ := S.exists_max_image (fun p => toLex (pairIndex p))
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  obtain ⟨i,hi,hi'⟩ := I.exists_max_image (fun l => toLex (unitMI l))
    ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
  have ha' := (Finset.mem_filter.mp ha).2
  have hn := (Finset.mem_filter.mp hi).2
  let T := pairIndex a + unitMI i
  let v := (u i)⁻¹ • (b (.inr a))⁻¹ • w
  let f := fun t : MI n => if t = T then v else (0 : R q)
  have hf (t) (ht : deg t ≤ 2) : f t = 0 := by
    refine ite_eq_right fun h => ?_
    rw [h,show T = _ from rfl,deg_step,pair_degree] at ht
    omega
  have he (m : SymSlot n) (l : Fin n) (hm' : b (.inr m) ≠ 0) (hl : u l ≠ 0)
      (e : pairIndex m + unitMI l = T) : m = a ∧ l = i := by
    have H := hm m (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm'⟩)
    have h := hi' l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl⟩)
    have ht : toLex (pairIndex m) + toLex (unitMI l) =
        toLex (pairIndex a) + toLex (unitMI i) := congrArg toLex e
    have h' : pairIndex m = pairIndex a :=
      toLex.injective (H.eq_of_not_lt fun hh => (add_lt_add_of_lt_of_le hh h).ne ht)
    rw [h'] at e
    exact ⟨pair_injective h',unit_inj.mp (add_left_cancel e)⟩
  refine ⟨f,hf,?_⟩
  rw [columns_apply,Finset.sum_eq_single_of_mem (.inr a) (Finset.mem_univ _)]
  · change b (.inr a) • (∑ l, u l • f (pairIndex a + unitMI l)) = w
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · change b (.inr a) • u i • f T = w
      rw [show f T = v from ite_eq_left rfl,show v = _ from rfl,smul_inv_smul₀ hn,smul_inv_smul₀ ha']
    intro l _ hl
    have hh : pairIndex a + unitMI l ≠ T := fun e => hl (unit_inj.mp (add_left_cancel e))
    simp [f,hh]
  intro t _ ht
  rcases t with k|m
  · rw [project,(response_pure hf u).2,smul_zero]
  by_cases hm' : b (.inr m) = 0
  · rw [hm',zero_smul]
  apply smul_eq_zero_of_right
  rw [project,response]
  apply Finset.sum_eq_zero
  intro l _
  by_cases hl : u l = 0
  · rw [hl,zero_smul]
  have h : pairIndex m + unitMI l ≠ T := fun e => ht (congrArg Sum.inr (he m l hm' hl e).1)
  simp [FreeMap.code,f,h]

variable {K : Correction q} {z z' : Packet n q}

lemma frame_pure (K : Correction q) (z : Packet n q) (hp : pure z') (t : ℝ) :
    frame K (z + t • z') = frame K z + t • project z' := by
  funext a
  rcases a with i|s
  · rfl
  · simp [FreeMap.frame,project,hp.1,hp.2,add_right_comm]

lemma df_pure (hK : Regular K) (z : Packet n q) (hp : pure z') :
    fderiv ℝ (frame K) z z' = project z' := by
  have hh := ((smooth_frame hK).differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line z z') (by simp)
  simp only [Function.comp_def,frame_pure K z hp] at hh
  exact hh.unique (line _ _)


def liftFrame (A : Frame n q) : Packet n q := fun a => a.elim 0 A

lemma frame_onto (hK : Regular K) (z : Packet n q) :
    Function.Surjective (fderiv ℝ (FreeMap.frame K) z) := by
  intro W
  let D := fderiv ℝ (FreeMap.frame K) z
  let v := liftFrame W
  have he (i : Fin n) : D v (.inl i) = W (.inl i) := by
    let T : Frame n q →L[ℝ] R q := ContinuousLinearMap.proj (.inl i)
    let L : Packet n q →L[ℝ] R q := ContinuousLinearMap.proj (some (.inl i))
    have ht := T.hasFDerivAt.comp z ((smooth_frame hK).differentiable (by simp) z).hasFDerivAt
    have hh : T ∘ FreeMap.frame K = L := rfl
    rw [hh] at ht
    exact DFunLike.congr_fun (ht.unique L.hasFDerivAt) v
  have hp : pure (liftFrame (W - D v)) :=
    ⟨rfl,fun i => sub_eq_zero.mpr (he i).symm⟩
  refine ⟨v + liftFrame (W-D v),?_⟩
  rw [map_add,df_pure hK z hp]
  exact add_sub_cancel _ _

end Gromov.Curved.Minor
end
