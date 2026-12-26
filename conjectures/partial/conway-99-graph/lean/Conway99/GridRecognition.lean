module

public import Conway99.GridIncidence
public import Mathlib.Combinatorics.SimpleGraph.Prod

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

open SimpleGraph

abbrev rook := completeGraph (Fin 3) □ completeGraph (Fin 3)

local instance rookDec : DecidableRel rook.Adj :=
  fun i j => inferInstanceAs (Decidable ((i.1 ≠ j.1 ∧ i.2 = j.2) ∨ (i.2 ≠ j.2 ∧ i.1 = j.1)))

lemma rook_degree (i : Fin 3 × Fin 3) : rook.degree i = 4 := by
  simp [rook, degree_boxProd]

lemma induced_degree (S : Finset V) (i : (S : Set V)) :
    ((G.induce (S : Set V)).degree i : ℤ) = hit G S i.val := by
  rw [← card_neighborFinset_eq_degree,hit_eq]
  congr 1
  refine card_bij (fun j _ => j.val) ?_ ?_ ?_
  · intro j hj
    exact mem_inter.mpr ⟨j.property,(G.mem_neighborFinset _ _).mpr
      (induce_adj.mp ((mem_neighborFinset _ _ _).mp hj))⟩
  · intro j _ k _ e
    exact Subtype.ext e
  · intro j hj
    obtain ⟨js,aj⟩ := mem_inter.mp hj
    exact ⟨⟨j,js⟩,(mem_neighborFinset _ _ _).mpr
      (induce_adj.mpr ((G.mem_neighborFinset _ _).mp aj)), rfl⟩

lemma grid_relabel (gs : S ∈ grids G) (f : Fin 3 × Fin 3 → V)
    (im : ∀ v, v ∈ S ↔ ∃ i, f i = v)
    (l : ∀ i j, rook.Adj i j → G.Adj (f i) (f j)) :
    Nonempty (rook ≃g G.induce (S : Set V)) := by
  let g : Fin 3 × Fin 3 → (S : Set V) := fun i => ⟨f i, (im _).mpr ⟨i,rfl⟩⟩
  have b : Function.Bijective g := by
    refine (Fintype.bijective_iff_surjective_and_card _).mpr ⟨?_,?_⟩
    · intro v
      obtain ⟨i,hv⟩ := (im _).mp v.property
      exact ⟨i,Subtype.ext hv⟩
    · simp [(mem_grids.mp gs).1]
  let e := Equiv.ofBijective g b
  let H := G.induce (S : Set V)
  have he (i : Fin 3 × Fin 3) : (rook.neighborFinset i).image e = H.neighborFinset (e i) := by
    apply eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact (mem_neighborFinset _ _ _).mpr (l _ _ ((mem_neighborFinset _ _ _).mp hu))
    rw [card_image_of_injective _ e.injective,card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree,rook_degree]
    have K := induced_degree (G := G) S (e i)
    rw [(mem_grids.mp gs).2 _ (e i).property] at K
    exact (show H.degree (e i) = 4 by exact_mod_cast K).le
  refine ⟨e,?_⟩
  intro i j
  change H.Adj (e i) (e j) ↔ rook.Adj i j
  rw [← mem_neighborFinset, ← he]
  simp

lemma grid_of_iso (e : rook ≃g G.induce (S : Set V)) : S ∈ grids G := by
  have sz := Fintype.card_congr e.toEquiv
  simp at sz
  refine mem_grids.mpr ⟨?_,?_⟩
  · exact sz.symm
  · intro x hx
    let i : (S : Set V) := ⟨x,hx⟩
    obtain ⟨a,ha⟩ := e.surjective i
    change hit G S i.val = 4
    rw [← induced_degree, ← ha, e.degree_eq, rook_degree]
    rfl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma triple_adj (f : Fin 3 → V) (a : G.Adj (f 0) (f 1)) (b : G.Adj (f 0) (f 2))
    (c : G.Adj (f 1) (f 2)) {i j : Fin 3} (d : i ≠ j) : G.Adj (f i) (f j) := by
  fin_cases i <;> fin_cases j <;>
    first | exact (d rfl).elim | exact a | exact b | exact c | exact a.symm | exact b.symm | exact c.symm

lemma grid_array (gs : S ∈ grids G) (x y z a b u v r w : V)
    (F : S = insert x (insert y (insert z ( {a,b} ∪ ({u,v} ∪ {w,r})))))
    (xa : G.Adj x a) (xu : G.Adj x u) (au : G.Adj a u)
    (by' : G.Adj b y) (br : G.Adj b r) (yr : G.Adj y r)
    (vw : G.Adj v w) (vz : G.Adj v z) (wz : G.Adj w z)
    (xb : G.Adj x b) (xv : G.Adj x v) (bv : G.Adj b v)
    (ay : G.Adj a y) (aw : G.Adj a w) (yw : G.Adj y w)
    (ur : G.Adj u r) (uz : G.Adj u z) (rz : G.Adj r z) :
    Nonempty (rook ≃g G.induce (S : Set V)) := by
  let f : Fin 3 × Fin 3 → V := fun i => ![![x,a,u],![b,y,r],![v,w,z]] i.1 i.2
  apply grid_relabel gs f
  · intro j
    simp [F, f, Prod.exists, Fin.exists_fin_succ, eq_comm, or_comm, or_left_comm]
  · rintro ⟨i,j⟩ ⟨k,l⟩ H
    change (i ≠ k ∧ j = l) ∨ (j ≠ l ∧ i = k) at H
    rcases H with ⟨ik,rfl⟩ | ⟨jl,rfl⟩
    · fin_cases j
      · exact triple_adj (fun m => f (m,0)) xb xv bv ik
      · exact triple_adj (fun m => f (m,1)) ay aw yw ik
      · exact triple_adj (fun m => f (m,2)) ur uz rz ik
    · fin_cases i
      · exact triple_adj (fun m => f (0,m)) xa xu au jl
      · exact triple_adj (fun m => f (1,m)) by' br yr jl
      · exact triple_adj (fun m => f (2,m)) vw vz wz jl

lemma marked_pair (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (ha : a ∈ common G x y) (hb : b ∈ common G x y) (d : a ≠ b) :
    ∃ u v, G.Adj a u ∧ G.Adj b v ∧ tips G x y = {u,v} := by
  have xa := (mem_common.mp ha).1
  have xb := (mem_common.mp hb).1
  obtain ⟨u,xu,au⟩ := triangle h xa
  obtain ⟨v,xv,bv⟩ := triangle h xb
  have n : u ≠ v := by
    rintro rfl
    exact d (unique h xu xa au.symm xb bv.symm)
  exact ⟨u,v,au,bv,(eq_of_subset_of_card_le
    (insert_subset (mem_tips.mpr ⟨xu,a,ha,au.symm⟩)
      (singleton_subset_iff.mpr (mem_tips.mpr ⟨xv,b,hb,bv.symm⟩)))
    (by rw [tips_card h xy,card_pair n])).symm⟩

lemma grid_iso (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ grids G) (xs : x ∈ S)
    (ys : y ∈ S) (xy : y ∈ across G x) :
    Nonempty (rook ≃g G.induce (S : Set V)) := by
  obtain ⟨z,xz,q⟩ := other_corner h xy
  obtain ⟨fz,F,L⟩ := grid_corner h gs xs ys xy xz q
  have q' := (full_turn h (reverse xy) (mem_far.mp fz).2.1).mp L
  have p := grid_directions h gs xs ys xy
  obtain ⟨a,b,d,c⟩ := card_eq_two.mp (two h xy)
  have ha : a ∈ common G x y := by rw [c]; simp
  have hb : b ∈ common G x y := by rw [c]; simp
  obtain ⟨u,v,au,bv,m⟩ := marked_pair h xy ha hb d
  obtain ⟨w,r,aw,br,n⟩ := marked_pair h (reverse xy) (by rwa [common_symm]) (by rwa [common_symm]) d
  have hu : u ∈ tips G x y := by rw [m]; simp
  have hv : v ∈ tips G x y := by rw [m]; simp
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  obtain ⟨xb,yb⟩ := mem_common.mp hb
  obtain ⟨xu,zu⟩ := mem_common.mp (show u ∈ common G x z by rwa [q])
  obtain ⟨xv,zv⟩ := mem_common.mp (show v ∈ common G x z by rwa [q])
  obtain ⟨yw,zw⟩ := mem_common.mp (show w ∈ common G y z by rw [q',n]; simp)
  obtain ⟨yr,zr⟩ := mem_common.mp (show r ∈ common G y z by rw [q',n]; simp)
  have ur : G.Adj u r := by
    obtain ⟨t,ht,ut⟩ := hit_pos.mp (show 0 < hit G (tips G y x) u by rw [all_linked h xy p hu]; decide)
    simp only [n, mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ((mem_across.mp xy).2 (unique h au xa.symm xu.symm aw ut |>.symm ▸ yw.symm)).elim
    · exact ut
  have vw : G.Adj v w := by
    obtain ⟨t,ht,vt⟩ := hit_pos.mp (show 0 < hit G (tips G y x) v by rw [all_linked h xy p hv]; decide)
    simp only [n, mem_insert,mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact vt
    · exact ((mem_across.mp xy).2 (unique h bv xb.symm xv.symm br vt |>.symm ▸ yr.symm)).elim
  exact grid_array gs x y z a b u v r w (by rw [← F, frame, c, m, n])
    xa xu au yb.symm br yr vw zv.symm zw.symm xb xv bv ya.symm aw yw ur zu.symm zr.symm

theorem grid_iff (h : G.IsSRGWith 99 14 1 2) :
    S ∈ grids G ↔ Nonempty (rook ≃g G.induce (S : Set V)) := by
  refine ⟨fun gs => ?_,fun ⟨e⟩ => grid_of_iso e⟩
  obtain ⟨sz,H⟩ := mem_grids.mp gs
  obtain ⟨x,xs⟩ := card_pos.mp (show 0 < S.card by omega)
  have c := inside_count (G := G) xs
  rw [sz,H x xs,sum_boole] at c
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < ((across G x).filter (· ∈ S)).card by omega)
  exact grid_iso h gs xs (mem_filter.mp hy).2 (mem_filter.mp hy).1

end Conway99.Diagonal
