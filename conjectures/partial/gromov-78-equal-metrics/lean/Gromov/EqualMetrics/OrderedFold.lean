module

public import Gromov.EqualMetrics.Cubes
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set AffineMap
variable {T : Type} [Fintype T] [DecidableEq T]
variable {a c : Node T} {C : Cube T} {x y : A T}


def tent (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

lemma tent_cast (z : ℤ) : tent z = 0 := by simp [tent]

lemma tent_nonneg (t : ℝ) : 0 ≤ tent t :=
  le_min (Int.fract_nonneg _) (sub_nonneg.mpr (Int.fract_lt_one t).le)

lemma tent_interval (u : ℝ) (z : ℤ) (hl : (z : ℝ) ≤ u) (hh : u ≤ (z : ℝ)+1) :
    tent u = min (u - (z : ℝ)) (1 - (u - (z : ℝ))) := by
  rcases hh.eq_or_lt with h|h
  · have he : u = ((z+1:ℤ) : ℝ) := by simpa using h
    rw [show tent u = 0 from he ▸ tent_cast _]
    simp [h]
  · have he : Int.fract u = u - (z : ℝ) :=
      (Int.fract_sub_intCast u z).symm.trans (Int.fract_eq_self.mpr ⟨sub_nonneg.mpr hl,by linarith⟩)
    simp only [tent,he]

abbrev Rank (T : Type) [Fintype T] := Fin (Fintype.card T)
abbrev Orderings (T : Type) [Fintype T] := Equiv.Perm (Rank T)

def coord (σ : Orderings T) : Rank T ≃ T := σ.trans (Fintype.equivFin T).symm

def levels (x : A T) (i : Rank T) : ℝ := tent (x ((Fintype.equivFin T).symm i))

def Ordered (σ : Orderings T) (x : A T) : Prop := Antitone (levels x ∘ σ)

def seed (hq : q ≤ Fintype.card T) (x : A T) : A (Fin q) :=
  WithLp.toLp 2 fun i : Fin q => levels x (Tuple.sortDesc (levels x) (Fin.castLE hq i))

variable {σ : Orderings T}

omit [DecidableEq T] in
lemma Ordered.value (h : Ordered σ x) (hq : q ≤ Fintype.card T) (i : Fin q) :
    seed hq x i = tent (x (coord σ (Fin.castLE hq i))) :=
  congrFun (Tuple.unique_antitone (Tuple.antitone_sortDesc (levels x)) h) _

omit [DecidableEq T] in
lemma seed_vertex (hq : q ≤ Fintype.card T) (a : Node T) : seed hq (point a) = 0 := by
  ext i
  simp [seed,levels,tent_cast]

lemma Ordered.vanish (h : Ordered σ x) (hx : x ∈ C.carrier) (hc : C.axes.card ≤ q)
    (j : Rank T) (hj : q ≤ j.val) : tent (x (coord σ j)) = 0 := by
  by_contra hn
  have hp := lt_of_le_of_ne (tent_nonneg _) (Ne.symm hn)
  have he : q + 1 ≤ Fintype.card T := by omega
  have huv : ∀ i : Fin (q+1), coord σ (Fin.castLE he i) ∈ C.axes := by
    intro i
    by_contra hi
    have hh : tent (x (coord σ j)) ≤ tent (x (coord σ (Fin.castLE he i))) :=
      h (show Fin.castLE he i ≤ j from Fin.le_def.mpr (by simp; omega))
    rw [Cube.fixed hx hi,tent_cast] at hh
    exact hp.not_ge hh
  let e (i : Fin (q+1)) : C.axes := ⟨_,huv i⟩
  have hi : Function.Injective e := fun _ _ heq =>
    Fin.castLE_injective he ((coord σ).injective (congrArg Subtype.val heq))
  have hh := Fintype.card_le_of_injective e hi
  simp only [Fintype.card_fin,Fintype.card_coe] at hh
  omega

lemma seed_dist (hq : q ≤ Fintype.card T) (hc : C.axes.card ≤ q)
    (hx : x ∈ C.carrier) (hy : y ∈ C.carrier) (hu : Ordered σ x) (hv : Ordered σ y)
    (hd : ∀ i, dist (tent (x i)) (tent (y i)) = dist (x i) (y i)) :
    dist (seed hq x) (seed hq y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [EuclideanSpace.dist_sq_eq,EuclideanSpace.dist_sq_eq,← Equiv.sum_comp (coord σ)]
  refine Fintype.sum_of_injective (Fin.castLE hq) (Fin.castLE_injective hq) _ _ ?_ ?_
  · intro j hj
    have hj' : q ≤ j.val := le_of_not_gt fun h => hj ⟨⟨j.val,h⟩,rfl⟩
    rw [← hd,hu.vanish hx hc j hj',hv.vanish hy hc j hj',dist_self]
    norm_num
  · intro i
    rw [hu.value,hv.value,hd]


def sliceValue (C : Cube T) (x : A T) (i : T) : ℝ :=
  min (x i - (C.low i : ℝ)) (1 - (x i - (C.low i : ℝ)))

def branch (C : Cube T) (s : T → Bool) (x : A T) (i : T) : ℝ :=
  if s i then x i - (C.low i : ℝ) else 1 - (x i - (C.low i : ℝ))

def tile (C : Cube T) (p : Orderings T × (T → Bool)) : Set (A T) :=
  C.carrier ∩ ({x | ∀ i, sliceValue C x i = branch C p.2 x i} ∩
    {x | ∀ i j : Rank T, i ≤ j → sliceValue C x (coord p.1 j) ≤ sliceValue C x (coord p.1 i)})

omit [Fintype T] in
lemma slice_tent (hx : x ∈ C.carrier) (i : T) : sliceValue C x i = tent (x i) :=
  (tent_interval _ _ (hx i).1 ((hx i).2.trans (C.size i))).symm

omit [Fintype T] [DecidableEq T] in
lemma continuous_slice (C : Cube T) (i : T) : Continuous (fun x => sliceValue C x i) := by
  have hc : Continuous (fun x : A T => x i) := PiLp.continuous_apply _ _ _
  unfold sliceValue
  exact (hc.sub continuous_const).min (continuous_const.sub (hc.sub continuous_const))

omit [Fintype T] [DecidableEq T] in
lemma continuous_branch (C : Cube T) (s : T → Bool) (i : T) :
    Continuous (fun x => branch C s x i) := by
  have hc : Continuous (fun x : A T => x i) := PiLp.continuous_apply _ _ _
  by_cases h : s i = true
  · simp only [branch,h]
    exact hc.sub continuous_const
  · simp only [branch,h]
    exact continuous_const.sub (hc.sub continuous_const)

lemma tile_compact (C : Cube T) (p : Orderings T × (T → Bool)) :
    IsCompact (tile C p) := by
  apply C.compact.inter_right
  refine IsClosed.inter ?_ ?_
  · rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (continuous_slice _ _) (continuous_branch _ _ _)
  · simp only [ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_slice _ _) (continuous_slice _ _)

lemma tile_order {p : Orderings T × (T → Bool)} (hx : x ∈ tile C p) : Ordered p.1 x := by
  intro i j hij
  change tent (x (coord p.1 j)) ≤ tent (x (coord p.1 i))
  rw [← slice_tent hx.1,← slice_tent hx.1]
  exact hx.2.2 i j hij

lemma tile_dist {p : Orderings T × (T → Bool)} (hx : x ∈ tile C p) (hy : y ∈ tile C p)
    (i : T) : dist (tent (x i)) (tent (y i)) = dist (x i) (y i) := by
  rw [← slice_tent hx.1,← slice_tent hy.1,hx.2.1,hy.2.1,Real.dist_eq,Real.dist_eq]
  unfold branch
  split
  · simp
  · rw [sub_sub_sub_cancel_left,sub_sub_sub_cancel_right,abs_sub_comm]

lemma tile_cover (hx : x ∈ C.carrier) : ∃ p, x ∈ tile C p := by
  classical
  let s (i : T) := decide (x i - (C.low i : ℝ) ≤ 1 - (x i - (C.low i : ℝ)))
  let σ := Tuple.sortDesc (levels x)
  refine ⟨(σ,s),hx,?_,?_⟩
  · intro i
    simp only [sliceValue,branch,s,decide_eq_true_eq,min_def]
  · intro i j hij
    rw [slice_tent hx,slice_tent hx]
    exact Tuple.antitone_sortDesc (levels x) hij

lemma seed_tiled (hq : q ≤ Fintype.card T) (hc : C.axes.card ≤ q) :
    Tiled (seed hq) C.carrier := by
  classical
  refine ⟨range (tile C),finite_range _,?_,?_⟩
  · rintro _ ⟨p,rfl⟩
    exact ⟨fun _ h => h.1,tile_compact C p,fun _ hx _ hy =>
      seed_dist hq hc hx.1 hy.1 (tile_order hx) (tile_order hy) (tile_dist hx hy)⟩
  · intro x hx
    obtain ⟨p,hp⟩ := tile_cover hx
    exact ⟨_,mem_range_self p,hp⟩

end Gromov.EqualMetrics.Folding
end
