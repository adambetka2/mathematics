module

public import Conway99.GridIncidence

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def square (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :=
  insert x (insert y (common G x y))

def uncovered (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  (univ.powersetCard 4).filter (fun S =>
    ∀ x ∈ S, hit G S x = 2 ∧ ∀ y ∈ S, y ∈ across G x → directions G x y = 0)

lemma square_symm (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) :
    square G x y = square G y x := by rw [square, square, insert_comm, common_symm]

lemma square_card (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    (square G x y).card = 4 := by
  rw [square, card_insert_of_notMem (by simp [(mem_across.mp xy).1]),
    card_insert_of_notMem (by simp), two h xy]

lemma square_corner (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    hit G (square G x y) x = 2 := by
  have K : hit G (common G x y) x = 2 := by rw [hit_all (common_sub G x y),two h xy]; rfl
  unfold square hit
  rw [sum_insert (by simp [(mem_across.mp xy).1]), sum_insert (by simp)]
  unfold hit at K
  rw [K]
  simp [edge,(mem_across.mp xy).2]

lemma dual_corners (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y) (ab : a ≠ b) :
    b ∈ across G a ∧ common G a b = {x,y} ∧ square G x y = square G a b := by
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  obtain ⟨xb,yb⟩ := mem_common.mp hb
  have n := (mem_across.mp xy).1
  have e := two_eq h n ab xa ya xb yb
  have f := two_eq h ab n xa.symm xb.symm ya.symm yb.symm
  refine ⟨mem_across.mpr ⟨ab, independent h xy ha hb⟩,f,?_⟩
  ext
  simp only [square,e,f,mem_insert,mem_singleton]
  tauto

lemma dual_positive (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y) (ab : a ≠ b)
    (p : 0 < directions G x y) : 0 < directions G a b := by
  obtain ⟨u,hu,v,hv,uv⟩ := mass_pos.mp p
  obtain ⟨xu,c,hc,uc⟩ := mem_tips.mp hu
  obtain ⟨yv,d,hd,vd⟩ := mem_tips.mp hv
  rw [common_symm G y x] at hd
  obtain ⟨xc,yc⟩ := mem_common.mp hc
  obtain ⟨xd,yd⟩ := mem_common.mp hd
  have cd : c ≠ d := by
    rintro rfl
    have := unique h uc xu.symm xc.symm uv vd.symm
    exact (mem_across.mp xy).2 (this.symm ▸ yv.symm)
  have f : 0 < directions G c d := mass_pos.mpr
    ⟨u,mem_tips.mpr ⟨uc.symm,x,mem_common.mpr ⟨xc.symm,xd.symm⟩,xu.symm⟩,
      v,mem_tips.mpr ⟨vd.symm,y,mem_common.mpr ⟨yd.symm,yc.symm⟩,yv.symm⟩,uv⟩
  have e := two_eq h (mem_across.mp xy).1 cd xc yc xd yd
  simp only [e,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact (ab rfl).elim
  · exact f
  · rwa [direction_symm]
  · exact (ab rfl).elim

lemma square_transpose (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (p : directions G x y = 0) (ua : u ∈ square G x y) (va : v ∈ square G x y)
    (uv : v ∈ across G u) : square G x y = square G u v ∧ directions G u v = 0 := by
  simp only [square,mem_insert] at ua va
  have n := mem_across.mp uv
  rcases ua with rfl|rfl|hu <;> rcases va with rfl|rfl|hv
  · exact (n.1 rfl).elim
  · exact ⟨rfl,p⟩
  · exact (n.2 (mem_common.mp hv).1).elim
  · exact ⟨square_symm _ _ _,(direction_symm _ _ _).trans p⟩
  · exact (n.1 rfl).elim
  · exact (n.2 (mem_common.mp hv).2).elim
  · exact (n.2 (mem_common.mp hu).1.symm).elim
  · exact (n.2 (mem_common.mp hu).2.symm).elim
  · obtain ⟨_,e,q⟩ := dual_corners h xy hu hv n.1
    refine ⟨q,le_antisymm ?_ (direction_bounds h uv).1⟩
    by_contra! a
    have k := dual_positive h uv (show x ∈ common G u v by rw [e]; simp)
      (show y ∈ common G u v by rw [e]; simp) (mem_across.mp xy).1 a
    omega

lemma mem_uncovered : S ∈ uncovered G ↔ S.card = 4 ∧
    ∀ x ∈ S, hit G S x = 2 ∧ ∀ y ∈ S, y ∈ across G x → directions G x y = 0 := by
  simp [uncovered]

lemma open_square (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (p : directions G x y = 0) : square G x y ∈ uncovered G := by
  refine mem_uncovered.mpr ⟨square_card h xy,fun u hu => ⟨?_,fun v hv uv =>
    (square_transpose h xy p hu hv uv).2⟩⟩
  simp only [square,mem_insert] at hu
  rcases hu with rfl|rfl|hu
  · exact square_corner h xy
  · rw [square_symm]
    exact square_corner h (reverse xy)
  · obtain ⟨v,hv⟩ := card_pos.mp (show 0 < ((common G x y).erase u).card by
      rw [card_erase_of_mem hu,two h xy]; decide)
    obtain ⟨n,hv⟩ := mem_erase.mp hv
    obtain ⟨uv,_,e⟩ := dual_corners h xy hu hv n.symm
    rw [e]
    exact square_corner h uv

lemma square_unique (xy : y ∈ across G x) (xs : x ∈ S) (ys : y ∈ S) (sz : S.card = 4)
    (dx : hit G S x = 2) (dy : hit G S y = 2) (h : G.IsSRGWith 99 14 1 2) :
    S = square G x y := by
  have k (a b : V) (ns : b ∈ across G a) (as' : a ∈ S) (bs : b ∈ S) (d : hit G S a = 2) :
      S ∩ G.neighborFinset a = (S.erase a).erase b := by
    rw [hit_eq] at d
    refine eq_of_subset_of_card_le ?_ ?_
    · intro t ht
      obtain ⟨ts,at'⟩ := mem_inter.mp ht
      rw [SimpleGraph.mem_neighborFinset] at at'
      exact mem_erase.mpr ⟨fun e => (mem_across.mp ns).2 (e ▸ at'),
        mem_erase.mpr ⟨at'.ne.symm,ts⟩⟩
    · rw [card_erase_of_mem (mem_erase.mpr ⟨(mem_across.mp ns).1.symm, bs⟩),
        card_erase_of_mem as']
      omega
  have a := k x y xy xs ys dx
  have b := k y x (reverse xy) ys xs dy
  rw [erase_right_comm] at b
  have q : (S.erase x).erase y = common G x y := by
    apply eq_of_subset_of_card_le
    · exact subset_inter (a ▸ inter_subset_right) (b ▸ inter_subset_right)
    rw [two h xy,card_erase_of_mem (mem_erase.mpr ⟨(mem_across.mp xy).1.symm, ys⟩),
      card_erase_of_mem xs,sz]
  rw [square, ← q, insert_erase (mem_erase.mpr ⟨(mem_across.mp xy).1.symm, ys⟩),insert_erase xs]

lemma square_fiber (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    (if directions G x y = 0 then (1 : ℤ) else 0) =
    ∑ S ∈ uncovered G, if x ∈ S ∧ y ∈ S then 1 else 0 := by
  rw [sum_boole]
  have k {S : Finset V} (e : S ∈ (uncovered G).filter (fun S => x ∈ S ∧ y ∈ S)) :
      S = square G x y ∧ directions G x y = 0 := by
    obtain ⟨gs,xs,ys⟩ := mem_filter.mp e
    obtain ⟨sz,r⟩ := mem_uncovered.mp gs
    exact ⟨square_unique xy xs ys sz (r x xs).1 (r y ys).1 h, (r x xs).2 y ys xy⟩
  split
  · rename_i p
    have e : (uncovered G).filter (fun S => x ∈ S ∧ y ∈ S) = {square G x y} := by
      ext S
      rw [mem_singleton]
      exact ⟨fun a => (k a).1,fun a => a.symm ▸ mem_filter.mpr ⟨open_square h xy p,by simp [square]⟩⟩
    simp [e]
  · rename_i p
    have e : (uncovered G).filter (fun S => x ∈ S ∧ y ∈ S) = ∅ :=
      eq_empty_of_forall_notMem fun _ e => p (k e).2
    simp [e]

theorem uncovered_count (h : G.IsSRGWith 99 14 1 2) :
    squares G = 4 * (uncovered G).card := by
  unfold squares
  rw [sum_congr rfl fun x _ => sum_congr rfl fun _ hy => square_fiber h hy]
  have k (S : Finset V) (gs : S ∈ uncovered G) (x : V) (hx : x ∈ S) :
      (S.card : ℤ) - 1 - hit G S x = 1 := by
    rw [(mem_uncovered.mp gs).1, ((mem_uncovered.mp gs).2 x hx).1]
    rfl
  rw [inside_sum k, sum_congr rfl fun _ gs => congrArg (fun n : ℕ => (n : ℤ) * 1)
    (mem_uncovered.mp gs).1, sum_const, nsmul_eq_mul]
  ring

end Conway99.Diagonal
