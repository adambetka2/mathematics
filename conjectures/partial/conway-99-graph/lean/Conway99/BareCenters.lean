module

public import Conway99.HeadVectors

@[expose] public section
set_option autoImplicit false

namespace Conway99.Cells

open Finset Rigidity Diagonal
open Axis (Node)

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v w : V} {i j k l : Node} {s t e f : Bool}

namespace Root

variable (r : Root G x)

def tally (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) : ℤ :=
  ∑ z ∈ far G x y, bareWeight G x y z

def share (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) : ℤ :=
  if z ∈ far G x y then bareWeight G x y z else 0

def apart (y z : V) := ∀ k, r.uses k y → ¬ r.uses k z

lemma share_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y z : V) :
    0 ≤ share G x y z := by
  unfold share bareWeight bare
  split_ifs <;> norm_num

lemma share_sum (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    ∑ z, share G x y z = tally G x y := by
  simp only [share,tally,← sum_filter,filter_mem_eq_inter,univ_inter]

lemma tally_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    0 ≤ tally G x y := by
  rw [← share_sum]
  exact sum_nonneg fun z _ => share_nonneg _ _ _ _

lemma apart_of (m : y ∈ active G x) (n : z ∈ active G x)
    (a : r.tail z ≠ r.tail y) (b : r.tail z ≠ r.head y)
    (c : r.head z ≠ r.tail y) (d : r.head z ≠ r.head y) : r.apart y z := by
  intro k h u
  rcases (r.active_uses m).mp h with rfl | rfl <;>
    rcases (r.active_uses n).mp u with e|e <;> exact absurd e.symm (by assumption)

lemma apart_far (m : y ∈ active G x) (n : z ∈ active G x) (a : r.apart y z)
    (b : ¬ G.Adj y z) : z ∈ far G x y ∧ turn G x y z = 0 := by
  obtain ⟨d,p⟩ := r.label_spec m
  generalize hi : r.tail y = i at d p
  generalize hj : r.head y = j at d p
  obtain ⟨s,t,rfl⟩ := r.mem_cell.mp p
  have I := a i ((r.active_uses m).mpr (Or.inl hi.symm))
  have J := a j ((r.active_uses m).mpr (Or.inr hj.symm))
  have u (e : Bool) : ¬G.Adj z (r.pt i e) := fun h => I ⟨e,h⟩
  have v (e : Bool) : ¬G.Adj z (r.pt j e) := fun h => J ⟨e,h⟩
  have ne : r.point i j s t ≠ z := fun e => u s (e ▸ (r.sides d.1 s t).2.1)
  refine ⟨mem_far.mpr ⟨active_xy n,mem_across.mpr ⟨ne,b⟩,?_⟩,hit_zero ?_⟩
  · intro l hl
    rw [(r.coords d.1 s t).2,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact u s
    · exact v t
  · intro l hl
    rw [r.point_tips d.1,mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact u _
    · exact v _

lemma tip_cases (m : y ∈ active G x) (a : u ∈ tips G y x) :
    u = r.inner y ∨ u = r.mate y := by
  have xy := active_xy m
  have xu := tip_across r.h xy a
  obtain ⟨yu,z,hz,uz⟩ := mem_tips.mp a
  obtain ⟨yz,xz⟩ := mem_common.mp hz
  obtain ⟨i,s,rfl⟩ := r.onto _ xz
  rcases (r.active_uses m (i := i)).mp ⟨s,yz⟩ with rfl | rfl
  · exact Or.inl (r.follows_eq xy (show r.contact (r.tail y) false y u from
      ⟨xu,yu,s,yz,uz⟩)).symm
  · exact Or.inr (r.follows_eq xy (show r.contact (r.head y) false y u from
      ⟨xu,yu,s,yz,uz⟩)).symm

lemma no_turn (m : y ∈ active G x) (a : ¬ G.Adj (r.inner y) z)
    (b : ¬ G.Adj (r.mate y) z) : turn G y x z = 0 := by
  refine hit_zero fun u p k => ?_
  rcases r.tip_cases m p with rfl | rfl
  · exact a k.symm
  · exact b k.symm

lemma cover_pair (m : y ∈ active G x) (n : z ∈ active G x) (a : r.apart y z) :
    1 ≤ share G x y z + edge G y z + edge G (r.inner y) z + edge G (r.mate y) z +
      edge G y (r.inner z) + edge G y (r.mate z) := by
  have h := share_nonneg G x y z
  unfold edge
  split_ifs <;> try omega
  rename_i yz u v s t
  obtain ⟨fz,p⟩ := r.apart_far m n a yz
  have q := r.no_turn m u v
  have e := r.no_turn n (z := y) (fun k => s k.symm) (fun k => t k.symm)
  simp [share,fz,bareWeight,bare,p,q,e]

lemma inner_inner (m : y ∈ active G x) : r.inner (r.inner y) = y := by
  rw [inner,(r.inner_data m).2.1]
  exact r.returns (active_xy m) ((r.active_uses m).mpr (Or.inl rfl)) false

omit [Fintype V] in
lemma moved_hit {S T : Finset V} (f : V → V) (move : ∀ z ∈ S, f z ∈ T)
    (inv : ∀ z ∈ S, f (f z) = z) :
    ∑ z ∈ S, edge G y (f z) ≤ hit G T y := by
  have sub : S.image f ⊆ T := image_subset_iff.mpr move
  have inj : Set.InjOn f S := fun u hu v hv e =>
    (inv u hu).symm.trans ((congrArg f e).trans (inv v hv))
  have a := sum_le_sum_of_subset_of_nonneg (f := edge G y) sub fun _ _ _ => by
    unfold edge
    split <;> simp
  rw [sum_image inj] at a
  exact a

lemma cover_part (m : y ∈ active G x) {S T : Finset V} (a : S ⊆ active G x)
    (b : ∀ z ∈ S, r.apart y z) (u : ∀ z ∈ S, r.inner z ∈ S)
    (v : ∀ z ∈ S, r.mate z ∈ T) :
    (S.card : ℤ) ≤ (∑ z ∈ S, share G x y z) + 2 * hit G S y + hit G S (r.inner y) +
      hit G S (r.mate y) + hit G T y := by
  have p := sum_le_sum (s := S) fun z hz => r.cover_pair m (a hz) (b z hz)
  simp only [sum_const,nsmul_eq_mul,mul_one,sum_add_distrib] at p
  have l := moved_hit (G := G) (y := y) _ u fun z hz => r.inner_inner (a hz)
  have k := moved_hit (G := G) (y := y) _ v fun z hz => (r.mate_data (a hz)).2.1
  unfold hit at *
  omega

lemma cover_set (m : y ∈ active G x) {S T : Finset V} (a : S ⊆ active G x)
    (b : ∀ z ∈ S, r.apart y z) (u : ∀ z ∈ S, r.inner z ∈ S)
    (v : ∀ z ∈ S, r.mate z ∈ T) :
    (S.card : ℤ) ≤ tally G x y + 2 * hit G S y + hit G S (r.inner y) +
      hit G S (r.mate y) + hit G T y := by
  have p := r.cover_part m a b u v
  have t := sum_le_sum_of_subset_of_nonneg (f := share G x y) (subset_univ S)
    fun z _ _ => share_nonneg _ _ _ _
  rw [share_sum] at t
  omega

end Root

end Conway99.Cells
