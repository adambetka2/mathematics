module

public import Conway99.TriangleMatching
public import Conway99.UncoveredSquares

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

lemma to_bases (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G x y) (hv : v ∈ tips G y x) (uv : G.Adj u v) :
    (line G x u, line G y v) ∈ bases G := by
  obtain ⟨xu,a,ha,ua⟩ := mem_tips.mp hu
  obtain ⟨yv,b,hb,vb⟩ := mem_tips.mp hv
  obtain ⟨xa,ya⟩ := mem_common.mp ha
  obtain ⟨yb,xb⟩ := mem_common.mp hb
  have n := mem_across.mp xy
  have ab : a ≠ b := by
    rintro rfl
    have := unique h ua xu.symm xa.symm uv vb.symm
    exact n.2 (this.symm ▸ yv.symm)
  rw [line_eq h xu xa ua,line_eq h yv yb vb]
  have s := SimpleGraph.is3Clique_triple_iff.mpr ⟨xu,xa,ua⟩
  have t := SimpleGraph.is3Clique_triple_iff.mpr ⟨yv,yb,vb⟩
  have d : Disjoint ({x,u,a} : Finset V) ({y,v,b} : Finset V) := by
    have xv : x ≠ v := fun q => n.2 (q.symm ▸ yv.symm)
    have uy : u ≠ y := fun q => n.2 (q ▸ xu)
    have ub : u ≠ b := fun q => tip_private h xy hu (q.symm ▸ yb)
    have av : a ≠ v := fun q => tip_private h (reverse xy) hv (q ▸ xa)
    simp [n.1.symm,xv.symm,xb.ne.symm,uy.symm,uv.ne.symm,ub.symm,ya.ne,av.symm,ab.symm]
  refine mem_bases.mpr ⟨s,t,d,?_⟩
  have K (a' : V) (m : a' ∈ ({x,u,a} : Finset V)) : hit G {y,v,b} a' = 1 := by
    have l := outsider h t (disjoint_left.mp d m)
    have p : 0 < hit G {y,v,b} a' := by
      apply hit_pos.mpr
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl
      · exact ⟨_,by simp,xb⟩
      · exact ⟨_,by simp,uv⟩
      · exact ⟨_,by simp,ya.symm⟩
    omega
  unfold mass
  rw [sum_congr rfl K, sum_const,s.card_eq]
  rfl

lemma tip_line_unique (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (hu : u ∈ tips G x y) (hv : v ∈ tips G x y) (e : line G x u = line G x v) : u = v := by
  have t : u ∈ line G x v := by rw [← e]; simp [line]
  obtain ⟨xv,a,ha,va⟩ := mem_tips.mp hv
  rw [line_eq h xv (mem_common.mp ha).1 va] at t
  simp only [mem_insert,mem_singleton] at t
  exact (t.resolve_left (mem_tips.mp hu).1.ne.symm).resolve_right
    (fun m => tip_private h xy hu (m.symm ▸ (mem_common.mp ha).2))

lemma from_bases (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x)
    (r : (S,T) ∈ bases G) (xs : x ∈ S) (yt : y ∈ T) :
    ∃ u v, u ∈ tips G x y ∧ v ∈ tips G y x ∧ G.Adj u v ∧ line G x u = S ∧ line G y v = T := by
  obtain ⟨s,t,d,_⟩ := mem_bases.mp r
  obtain ⟨a,sa,ya⟩ := hit_pos.mp (show 0 < hit G S y by rw [base_hit h (bases_swap r) yt]; decide)
  obtain ⟨b,tb,xb⟩ := hit_pos.mp (show 0 < hit G T x by rw [base_hit h r xs]; decide)
  have nx := (mem_across.mp xy).2
  have xa : x ≠ a := fun e => nx (e.symm ▸ ya.symm)
  have yb : y ≠ b := fun e => nx (e.symm ▸ xb)
  have ra := s.isClique xs sa xa
  have rb := t.isClique yt tb yb
  obtain ⟨u,xu,au,Ss⟩ := line_triple s xs sa xa
  obtain ⟨v,yv,bv,Tt⟩ := line_triple t yt tb yb
  have hu : u ∈ tips G x y := mem_tips.mpr ⟨xu,a,mem_common.mpr ⟨ra,ya⟩,au.symm⟩
  have hv : v ∈ tips G y x := mem_tips.mpr ⟨yv,b,mem_common.mpr ⟨rb,xb⟩,bv.symm⟩
  have us : u ∈ S := by rw [Ss]; simp
  have uv : G.Adj u v := by
    obtain ⟨w,wt,uw⟩ := hit_pos.mp (show 0 < hit G T u by rw [base_hit h r us]; decide)
    have ub : ¬ G.Adj u b := by
      intro q
      have l := unique h xu ra au.symm xb q
      exact disjoint_left.mp d sa (l.symm ▸ tb)
    simp only [Tt,mem_insert,mem_singleton] at wt
    rcases wt with rfl|rfl|rfl
    · exact (tip_private h xy hu uw.symm).elim
    · exact (ub uw).elim
    · exact uw
  refine ⟨u,v,hu,hv,uv,?_,?_⟩
  · rw [Ss,line_eq h xu ra au.symm,pair_comm u a]
  · rw [Tt,line_eq h yv rb bv.symm,pair_comm v b]

lemma prism_fiber (h : G.IsSRGWith 99 14 1 2) (xy : y ∈ across G x) :
    directions G x y = ∑ r ∈ bases G, if x ∈ r.1 ∧ y ∈ r.2 then 1 else 0 := by
  rw [directions, ← links_card, sum_boole]
  congr 1
  refine card_bij (fun r _ => (line G x r.1, line G y r.2)) ?_ ?_ ?_
  · rintro ⟨u,v⟩ m
    obtain ⟨e,uv⟩ := mem_filter.mp m
    obtain ⟨hu,hv⟩ := mem_product.mp e
    exact mem_filter.mpr ⟨to_bases h xy hu hv uv, by simp [line]⟩
  · rintro ⟨u,v⟩ e ⟨u',v'⟩ e' r
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp e).1
    obtain ⟨hu',hv'⟩ := mem_product.mp (mem_filter.mp e').1
    exact Prod.ext (tip_line_unique h xy hu hu' (congrArg Prod.fst r))
      (tip_line_unique h (reverse xy) hv hv' (congrArg Prod.snd r))
  · rintro ⟨S,T⟩ e
    obtain ⟨r,xs,yt⟩ := mem_filter.mp e
    obtain ⟨u,v,hu,hv,uv,s,t⟩ := from_bases h xy r xs yt
    exact ⟨(u,v),mem_filter.mpr ⟨mem_product.mpr ⟨hu,hv⟩,uv⟩,Prod.ext s t⟩

lemma base_sum (h : G.IsSRGWith 99 14 1 2) (r : (S,T) ∈ bases G) :
    (∑ x, ∑ y ∈ across G x, if x ∈ S ∧ y ∈ T then (1 : ℤ) else 0) = 6 := by
  obtain ⟨s,t,d,_⟩ := mem_bases.mp r
  have E (x : V) : (∑ y ∈ across G x, if x ∈ S ∧ y ∈ T then (1 : ℤ) else 0) =
      if x ∈ S then 2 else 0 := by
    by_cases xs : x ∈ S
    · have l : ∀ y ∈ T, (if y ∈ across G x then (1 : ℤ) else 0) = 1 - edge G x y := by
        intro y yt
        have n : x ≠ y := fun e => disjoint_left.mp d xs (e.symm ▸ yt)
        by_cases q : G.Adj x y <;> simp [n,q,edge]
      simp only [xs,true_and,↓reduceIte]
      rw [show (∑ y ∈ across G x, if y ∈ T then (1 : ℤ) else 0) =
        ∑ y ∈ T, if y ∈ across G x then (1 : ℤ) else 0 by
          rw [sum_boole,sum_boole]; congr 2; ext; simp [and_comm]]
      rw [sum_congr rfl l,sum_sub_distrib,sum_const,t.card_eq]
      have k := base_hit h r xs
      unfold hit at k
      rw [k]
      rfl
    · simp [xs]
  rw [sum_congr rfl fun x _ => E x]
  simp [s.card_eq]

theorem prism_count (h : G.IsSRGWith 99 14 1 2) : prisms G = 12 * (prismPairs G).card := by
  unfold prisms
  rw [sum_congr rfl fun x _ => sum_congr rfl fun _ hy => prism_fiber h hy]
  simp_rw [sum_comm (s := across G _) (t := bases G)]
  rw [sum_comm,sum_congr rfl fun _ hr => base_sum h hr,sum_const,bases_count,nsmul_eq_mul]
  push_cast
  ring

end Conway99.Diagonal
