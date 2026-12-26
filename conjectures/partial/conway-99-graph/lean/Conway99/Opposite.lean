module

public import Conway99.DiagonalBound

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma tip_capacity (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G x y) : hit G (tips G y x) u ≤ 1 := by
  have n : u ≠ y := fun e => (mem_across.mp xy).2 (e ▸ (mem_tips.mp hu).1)
  have f : ¬ G.Adj u y := fun e => tip_private h xy hu e.symm
  have H := sum_le_sum_of_subset_of_nonneg (f := fun a => edge G u a)
    (union_subset (show common G x y ⊆ G.neighborFinset y from inter_subset_right)
      (tips_sub G y x)) (by intro i _ _; unfold edge; split <;> norm_num)
  rw [sum_union (show Disjoint (common G x y) (tips G y x) by
    rw [common_symm]; exact common_tips h (reverse xy))] at H
  change hit G (common G x y) u + hit G (tips G y x) u ≤ hit G (G.neighborFinset y) u at H
  rw [hit_nbr h, tip_hit h (mem_tips.mp hu).1] at H
  simp [n, edge, f, mark, hu] at H
  omega

lemma direction_bounds (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    0 ≤ directions G x y ∧ directions G x y ≤ 2 := by
  have k := sum_le_sum (s := tips G x y) fun _ hu => tip_capacity h xy hu
  rw [sum_const, tips_card h xy] at k
  exact ⟨mass_nonneg _ _,by simpa only [directions, mass, nsmul_eq_mul, mul_one, Nat.cast_ofNat] using k⟩

lemma all_linked (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (p : directions G x y = 2) (hu : u ∈ tips G x y) : hit G (tips G y x) u = 1 := by
  have e : (∑ u ∈ tips G x y, hit G (tips G y x) u) = ∑ _ ∈ tips G x y, (1 : ℤ) := by
    rw [sum_const, tips_card h xy]
    simpa [directions, mass] using p
  exact (sum_eq_sum_iff_of_le (fun _ q => tip_capacity h xy q)).mp e u hu

lemma tips_independent (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G x y) (hv : v ∈ tips G x y) : ¬ G.Adj u v := by
  intro uv
  have m : 0 < mass G (tips G x y) (tips G x y) := mass_pos.mpr ⟨u,hu,v,hv,uv⟩
  rw [tip_mass h xy] at m
  omega

lemma switch_tips (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) :
    tips G x z = common G x y := by
  symm
  refine eq_of_subset_of_card_le ?_ (by rw [tips_card h xz, two h xy])
  intro a ha
  have p := tips_at_common h ha
  obtain ⟨u, hu, au⟩ := hit_pos.mp (show 0 < hit G (tips G x y) a by omega)
  exact mem_tips.mpr ⟨(mem_common.mp ha).1, u, by rwa [q], au⟩

lemma other_corner (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    ∃ z ∈ across G x, common G x z = tips G x y := by
  obtain ⟨p,q,d,pq⟩ := card_eq_two.mp (tips_card h xy)
  have hp : p ∈ tips G x y := by rw [pq]; simp
  have hq : q ∈ tips G x y := by rw [pq]; simp
  have xp := (mem_tips.mp hp).1
  have xq := (mem_tips.mp hq).1
  have l : q ∈ across G p := mem_across.mpr ⟨d, tips_independent h xy hp hq⟩
  have hx : x ∈ common G p q := mem_common.mpr ⟨xp.symm,xq.symm⟩
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < ((common G p q).erase x).card by
    rw [card_erase_of_mem hx, two h l]; decide)
  obtain ⟨n,hz⟩ := mem_erase.mp hz
  obtain ⟨pz,qz⟩ := mem_common.mp hz
  exact ⟨z,mem_across.mpr ⟨n.symm,fun xz => d (unique h xz xp pz.symm xq qz.symm)⟩,
    (two_eq h n.symm d xp pz.symm xq qz.symm).trans pq.symm⟩

lemma corner_unique (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (e : common G x y = common G x z) : y = z := by
  have a : hit G (common G x y) z = 2 := by
    rw [e, hit_all (show common G x z ⊆ G.neighborFinset z from inter_subset_right), two h xz]
    rfl
  exact ((both h xy a.ge).resolve_left (mem_across.mp xz).1.symm).symm

lemma corner_distinct (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (q : common G x z = tips G x y) : y ≠ z := by
  rintro rfl
  have d := common_tips h xy
  rw [← q] at d
  have := two h xy
  simp at d
  simp [d] at this

lemma corner_avoids (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (q : common G x z = tips G x y) (ha : a ∈ common G x y) : ¬ G.Adj z a := by
  intro za
  have k : a ∈ common G x z := mem_common.mpr ⟨(mem_common.mp ha).1,za⟩
  exact disjoint_left.mp (common_tips h xy) ha (q ▸ k)

lemma missing_tip (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (q : common G x z = tips G x y) : z ∉ tips G y x := by
  intro t
  obtain ⟨_, a,ha,za⟩ := mem_tips.mp t
  rw [common_symm] at ha
  exact corner_avoids h xy q ha za

lemma corner_far (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) (p : 0 < directions G x y) :
    z ∈ far G x y := by
  obtain ⟨u,hu,v,hv,uv⟩ := mass_pos.mp p
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  have ne : y ≠ u := fun l => (mem_across.mp xy).2 (l.symm ▸ xu)
  have av : a ≠ v := fun l => tip_private h (reverse xy) hv (l ▸ (mem_common.mp ha).1)
  have C := two_eq h ne av (mem_common.mp ha).2 ua (mem_tips.mp hv).1 uv
  refine mem_far.mpr ⟨xz,mem_across.mpr ⟨corner_distinct h xy q,?_⟩,fun _ e => corner_avoids h xy q e⟩
  intro yz
  have L := (mem_common.mp (show u ∈ common G x z by rwa [q])).2
  have J : z ∈ common G y u := mem_common.mpr ⟨yz,L.symm⟩
  simp only [C, mem_insert, mem_singleton] at J
  rcases J with rfl | rfl
  · exact (mem_across.mp xz).2 (mem_common.mp ha).1
  · exact missing_tip h xy q hv

lemma opposite_link (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (xz : z ∈ across G x) (q : common G x z = tips G x y) (p : directions G x y = 2)
    (r : 0 < directions G x z) : 0 < turn G y x z := by
  obtain ⟨a,ha,t,ht,at'⟩ := mass_pos.mp r
  rw [switch_tips h xy xz q] at ha
  obtain ⟨zt,u,hu,tu⟩ := mem_tips.mp ht
  rw [common_symm, q] at hu
  obtain ⟨xu,c,hc,uc⟩ := mem_tips.mp hu
  obtain ⟨v,hv,uv⟩ := hit_pos.mp (show 0 < hit G (tips G y x) u by rw [all_linked h xy p hu]; decide)
  obtain ⟨yv,b,hb,vb⟩ := mem_tips.mp hv
  rw [common_symm] at hb
  have xa := (mem_common.mp ha).1
  have xc := (mem_common.mp hc).1
  have ca : c ≠ a := by
    rintro rfl
    have := unique h uc xu.symm xc.symm tu.symm at'
    exact (mem_across.mp xz).2 (this.symm ▸ zt.symm)
  have cb : c ≠ b := by
    rintro rfl
    have := unique h uc xu.symm xc.symm uv vb.symm
    exact (mem_across.mp xy).2 (this.symm ▸ yv.symm)
  have cl : common G x y = {c,a} :=
    two_eq h (mem_across.mp xy).1 ca xc (mem_common.mp hc).2 xa (mem_common.mp ha).2
  have ab : b = a := by
    simp only [cl, mem_insert, mem_singleton] at hb
    exact hb.resolve_left cb.symm
  subst b
  have ua : u ≠ a := fun e => tip_private h xy hu (e.symm ▸ (mem_common.mp ha).2)
  have xv : x ≠ v := fun e => (mem_across.mp xy).2 (e.symm ▸ yv.symm)
  have eq := two_eq h ua xv xu.symm xa.symm uv vb.symm
  have tv : t ∈ common G u a := mem_common.mpr ⟨tu.symm,at'⟩
  simp only [eq, mem_insert, mem_singleton] at tv
  rcases tv with rfl | rfl
  · exact ((mem_across.mp xz).2 zt.symm).elim
  · exact hit_pos.mpr ⟨_,hv,zt⟩

end Conway99.Diagonal
