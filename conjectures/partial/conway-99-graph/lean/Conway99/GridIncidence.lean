module

public import Conway99.PrismDirections

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def grids (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  (univ.powersetCard 9).filter (fun S => ∀ x ∈ S, hit G S x = 4)

lemma mem_grids : S ∈ grids G ↔ S.card = 9 ∧ ∀ x ∈ S, hit G S x = 4 := by
  simp [grids]

lemma grid_mass (gs : S ∈ grids G) : mass G S S = 36 := by
  obtain ⟨sz,H⟩ := mem_grids.mp gs
  unfold mass
  rw [sum_congr rfl H, sum_const, sz]
  norm_num

lemma grid_closure (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ grids G) (xs : x ∈ S)
    (ys : y ∈ S) (ne : x ≠ y) : common G x y ⊆ S := by
  intro u hu
  by_contra e
  have E := nine_regular h (mem_grids.mp gs).1 (grid_mass gs) u
  rw [mark_zero _ e, hit_eq] at E
  obtain ⟨xu,yu⟩ := mem_common.mp hu
  have L : (S ∩ G.neighborFinset u).card ≤ 1 := by omega
  exact ne (card_le_one.mp L x (by simp [xs,xu.symm]) y (by simp [ys,yu.symm]))

lemma grid_tips (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ grids G) (xs : x ∈ S)
    (ys : y ∈ S) (xy : y ∈ across G x) : tips G x y ⊆ S := by
  intro u hu
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  have H := grid_closure h gs xs ys (mem_across.mp xy).1 ha
  exact grid_closure h gs xs H (mem_common.mp ha).1.ne (mem_common.mpr ⟨xu,ua.symm⟩)

lemma grid_neighbors (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ grids G) (xs : x ∈ S)
    (ys : y ∈ S) (xy : y ∈ across G x) :
    S ∩ G.neighborFinset x = common G x y ∪ tips G x y := by
  symm
  have L := (mem_grids.mp gs).2 x xs
  rw [hit_eq] at L
  apply eq_of_subset_of_card_le
  · exact union_subset
      (subset_inter (grid_closure h gs xs ys (mem_across.mp xy).1) (common_sub G x y))
      (subset_inter (grid_tips h gs xs ys xy) (tips_sub G x y))
  · rw [card_union_of_disjoint (common_tips h xy), two h xy, tips_card h xy]
    omega

lemma grid_corner (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ grids G) (xs : x ∈ S)
    (ys : y ∈ S) (xy : y ∈ across G x) (xz : z ∈ across G x) (q : common G x z = tips G x y) :
    z ∈ far G x y ∧ frame G x y z = S ∧ turn G y x z = 2 := by
  have c := grid_closure h gs xs ys (mem_across.mp xy).1
  have a := grid_tips h gs xs ys xy
  have b := grid_tips h gs ys xs (reverse xy)
  have zs : z ∈ S := by
    obtain ⟨p,r,d,pr⟩ := card_eq_two.mp (tips_card h xy)
    have hp : p ∈ tips G x y := by rw [pr]; simp
    have hr : r ∈ tips G x y := by rw [pr]; simp
    have zp := (mem_common.mp (show p ∈ common G x z by rwa [q])).2
    have zr := (mem_common.mp (show r ∈ common G x z by rwa [q])).2
    exact grid_closure h gs (a hp) (a hr) d (mem_common.mpr ⟨zp.symm,zr.symm⟩)
  have E := grid_neighbors h gs ys xs (reverse xy)
  rw [common_symm G y x] at E
  have yz : z ∈ across G y := by
    refine mem_across.mpr ⟨corner_distinct h xy q, fun l => ?_⟩
    have t : z ∈ S ∩ G.neighborFinset y := by simp [zs,l]
    rw [E,mem_union] at t
    exact t.elim (fun d => (mem_across.mp xz).2 (mem_common.mp d).1) (missing_tip h xy q)
  have fz := mem_far.mpr ⟨xz,yz,fun _ ha => corner_avoids h xy q ha⟩
  have sub : frame G x y z ⊆ S :=
    insert_subset xs (insert_subset ys (insert_subset zs (union_subset c (union_subset a b))))
  refine ⟨fz,eq_of_subset_of_card_le sub (by rw [frame_size h xy fz,(mem_grids.mp gs).1]),?_⟩
  apply (full_turn h (reverse xy) yz).mpr
  apply eq_of_subset_of_card_le _ (by rw [tips_card h (reverse xy),two h yz])
  intro u hu
  have us := grid_closure h gs ys zs (mem_across.mp yz).1 hu
  have t : u ∈ S ∩ G.neighborFinset y := mem_inter.mpr ⟨us,common_sub G y z hu⟩
  rw [E,mem_union] at t
  exact t.resolve_left (fun l => corner_avoids h xy q l (mem_common.mp hu).2)

lemma grid_directions (h : G.IsSRGWith 99 14 1 2) (gs : S ∈ grids G) (xs : x ∈ S)
    (ys : y ∈ S) (xy : y ∈ across G x) : directions G x y = 2 := by
  obtain ⟨z,xz,q⟩ := other_corner h xy
  obtain ⟨fz,F,_⟩ := grid_corner h gs xs ys xy xz q
  have k (u : V) (hu : u ∈ tips G x y) : hit G (tips G y x) u = 1 := by
    have xu := (mem_tips.mp hu).1
    have zu := (mem_common.mp (show u ∈ common G x z by rwa [q])).2
    have E := (mem_grids.mp gs).2 u (grid_tips h gs xs ys xy hu)
    rw [← F, frame_hit h xy fz, tip_hit h xu,
      hit_zero (fun v hv => tips_independent h xy hu hv)] at E
    simp [edge, mark, hu, xu, zu, tip_private h xy hu] at E
    omega
  unfold directions mass
  rw [sum_congr rfl k, sum_const, tips_card h xy]
  simp

lemma triple_grid (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) (fz : z ∈ far G x y)
    (r : turn G x y z = 2 ∧ turn G y x z = 2 ∧ turn G z x y = 2) :
    frame G x y z ∈ grids G := by
  have q := (full_turn h xy (mem_far.mp fz).1).mp r.1
  have p := (last_turn h xy fz r.1 r.2.1).symm.trans r.2.2
  have m := frame_mass h xy fz p q
  rw [r.2.1] at m
  have sz := frame_size h xy fz
  refine mem_grids.mpr ⟨sz, fun a ha => ?_⟩
  rw [nine_regular h sz m]
  simp [mark, ha]

lemma grid_fiber (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    coveredTriples G x y = ∑ S ∈ grids G, if x ∈ S ∧ y ∈ S then 1 else 0 := by
  unfold coveredTriples closed
  rw [sum_boole, sum_boole]
  congr 1
  refine card_bij (fun z _ => frame G x y z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨fz,r⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨triple_grid h xy fz r,by simp [frame]⟩
  · intro a ha b hb _
    obtain ⟨fa,ta,_⟩ := mem_filter.mp ha
    obtain ⟨fb,tb,_⟩ := mem_filter.mp hb
    have xa := (mem_far.mp fa).1
    have xb := (mem_far.mp fb).1
    exact corner_unique h xa xb (((full_turn h xy xa).mp ta).trans ((full_turn h xy xb).mp tb).symm)
  · intro S hS
    obtain ⟨gs,xs,ys⟩ := mem_filter.mp hS
    obtain ⟨z,xz,q⟩ := other_corner h xy
    obtain ⟨fz,F,L⟩ := grid_corner h gs xs ys xy xz q
    have t := (full_turn h xy xz).mpr q
    exact ⟨z,mem_filter.mpr ⟨fz,t,L,(last_turn h xy fz t L).trans (grid_directions h gs xs ys xy)⟩,F⟩

lemma inside_count (xs : x ∈ S) :
    (∑ y ∈ across G x, if y ∈ S then (1 : ℤ) else 0) = S.card - 1 - hit G S x := by
  have K : (∑ y ∈ across G x, if y ∈ S then (1 : ℤ) else 0) =
      ∑ y ∈ S, if y ∈ across G x then (1 : ℤ) else 0 := by
    rw [sum_boole, sum_boole]
    congr 2
    ext
    simp [and_comm]
  rw [K]
  have e (y : V) :
      (if y ∈ across G x then (1 : ℤ) else 0) =
      1 - (if x = y then 1 else 0) - edge G x y := by
    by_cases h : x = y
    · subst y
      simp [edge]
    by_cases a : G.Adj x y <;> simp [h,a,edge]
  rw [sum_congr rfl fun y _ => e y, sum_sub_distrib, sum_sub_distrib, sum_ite_eq, sum_const,
    ite_eq_left xs, nsmul_eq_mul, mul_one]
  rfl

lemma inside_sum {F : Finset (Finset V)} {c : ℤ}
    (k : ∀ S ∈ F, ∀ x ∈ S, (S.card : ℤ) - 1 - hit G S x = c) :
    (∑ x, ∑ y ∈ across G x, ∑ S ∈ F, if x ∈ S ∧ y ∈ S then (1 : ℤ) else 0) =
    ∑ S ∈ F, S.card * c := by
  have L (x : V) (S : Finset V) (hs : S ∈ F) :
      (∑ y ∈ across G x, if x ∈ S ∧ y ∈ S then (1 : ℤ) else 0) = if x ∈ S then c else 0 := by
    by_cases xs : x ∈ S
    · simp only [xs, true_and, ↓reduceIte]
      exact (inside_count xs).trans (k S hs x xs)
    · simp [xs]
  simp_rw [sum_comm (s := across G _) (t := F)]
  rw [sum_comm]
  refine sum_congr rfl fun S hs => ?_
  rw [sum_congr rfl fun x _ => L x S hs]
  simp

theorem grid_count (h : G.IsSRGWith 99 14 1 2) :
    triples G = 36 * (grids G).card := by
  change (∑ x, ∑ y ∈ across G x, coveredTriples G x y) = _
  rw [sum_congr rfl fun x _ => sum_congr rfl fun _ hy => grid_fiber h hy]
  have k (S : Finset V) (gs : S ∈ grids G) (x : V) (hx : x ∈ S) :
      (S.card : ℤ) - 1 - hit G S x = 4 := by
    rw [(mem_grids.mp gs).1, (mem_grids.mp gs).2 x hx]
    rfl
  rw [inside_sum k, sum_congr rfl fun _ gs => congrArg (fun n : ℕ => (n : ℤ) * 4)
    (mem_grids.mp gs).1, sum_const, nsmul_eq_mul]
  ring

end Conway99.Diagonal
