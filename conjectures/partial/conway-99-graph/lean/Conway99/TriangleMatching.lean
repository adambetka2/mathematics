module

public import Conway99.WingCounts
public import Mathlib.Combinatorics.SimpleGraph.Clique

@[expose] public section
set_option autoImplicit false

namespace Conway99.Diagonal

open Finset Rigidity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {x y z a b u v : V} {S T : Finset V}

def bases (G : SimpleGraph V) [DecidableRel G.Adj] :=
  (G.cliqueFinset 3 ×ˢ G.cliqueFinset 3).filter fun r =>
    Disjoint r.1 r.2 ∧ mass G r.1 r.2 = 3

def prismPairs (G : SimpleGraph V) [DecidableRel G.Adj] :=
  ((G.cliqueFinset 3).powersetCard 2).filter fun p => ∀ L ∈ p, ∀ M ∈ p, L ≠ M →
    Disjoint L M ∧ ((L ×ˢ M).filter fun e => G.Adj e.1 e.2).card = 3

def line (G : SimpleGraph V) [DecidableRel G.Adj] (x u : V) :=
  insert x (insert u (common G x u))

def links (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :=
  (S ×ˢ T).filter fun e => G.Adj e.1 e.2

omit [Fintype V] [DecidableEq V] in
lemma links_card (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ((links G S T).card : ℤ) = mass G S T := by
  unfold links
  rw [← sum_boole, sum_product]
  rfl

lemma mem_bases : (S,T) ∈ bases G ↔ G.IsNClique 3 S ∧ G.IsNClique 3 T ∧
    Disjoint S T ∧ mass G S T = 3 := by
  simp [bases, and_assoc]

lemma bases_swap (r : (S,T) ∈ bases G) : (T,S) ∈ bases G := by
  obtain ⟨s,t,d,e⟩ := mem_bases.mp r
  exact mem_bases.mpr ⟨t,s,d.symm,(mass_symm _ _).trans e⟩

lemma bases_ne (r : (S,T) ∈ bases G) : S ≠ T := by
  rintro rfl
  obtain ⟨s,_,d,_⟩ := mem_bases.mp r
  have k := s.card_eq
  simp at d
  simp [d] at k

lemma mem_pair : ({S,T} : Finset (Finset V)) ∈ prismPairs G ↔ (S,T) ∈ bases G := by
  constructor
  · intro l
    obtain ⟨m,e⟩ := mem_filter.mp l
    obtain ⟨t,q⟩ := mem_powersetCard.mp m
    have d : S ≠ T := by rintro rfl; simp at q
    obtain ⟨f,c⟩ := e S (by simp) T (by simp) d
    rw [mem_bases, ← links_card]
    exact ⟨SimpleGraph.mem_cliqueFinset_iff.mp (t (by simp)),
      SimpleGraph.mem_cliqueFinset_iff.mp (t (by simp)), f, by rw [links,c]; rfl⟩
  · intro r
    obtain ⟨s,t,d,e⟩ := mem_bases.mp r
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_,card_pair (bases_ne r)⟩,?_⟩
    · exact insert_subset (SimpleGraph.mem_cliqueFinset_iff.mpr s)
        (singleton_subset_iff.mpr (SimpleGraph.mem_cliqueFinset_iff.mpr t))
    · intro L hl M hm ne
      have c : (links G S T).card = 3 := by rw [← links_card] at e; omega
      have c' : (links G T S).card = 3 := by
        rw [mass_symm, ← links_card] at e
        omega
      simp only [mem_insert, mem_singleton] at hl hm
      rcases hl with rfl|rfl <;> rcases hm with rfl|rfl
      · exact (ne rfl).elim
      · exact ⟨d,c⟩
      · exact ⟨d.symm,c'⟩
      · exact (ne rfl).elim

lemma bases_count (G : SimpleGraph V) [DecidableRel G.Adj] :
    (bases G).card = 2 * (prismPairs G).card := by
  let f := fun r : Finset V × Finset V => ({r.1,r.2} : Finset (Finset V))
  have inF : ∀ r ∈ bases G, f r ∈ prismPairs G := fun _ h => mem_pair.mpr h
  have k (p : Finset (Finset V)) (hp : p ∈ prismPairs G) :
      ∑ r ∈ bases G with f r = p, (1 : ℕ) = 2 := by
    obtain ⟨a,b,d,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hp).1).2
    have h := mem_pair.mp hp
    have ne : (a,b) ≠ (b,a) := fun j => d (congrArg Prod.fst j)
    have E : (bases G).filter (fun r => f r = {a,b}) = {(a,b),(b,a)} := by
      ext ⟨p,q⟩
      rw [mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨m,g⟩
        have r : p ∈ ({a,b} : Finset (Finset V)) := by rw [← g]; simp [f]
        have t : q ∈ ({a,b} : Finset (Finset V)) := by rw [← g]; simp [f]
        simp only [mem_insert,mem_singleton] at r t
        rcases r with rfl|rfl <;> rcases t with rfl|rfl
        · exact (bases_ne m rfl).elim
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (bases_ne m rfl).elim
      · rintro (e|e) <;> rw [e]
        · exact ⟨h,rfl⟩
        · exact ⟨bases_swap h,pair_comm _ _⟩
    rw [E, sum_const, card_pair ne]
    simp
  have t := sum_fiberwise_of_maps_to inF (fun _ => (1 : ℕ))
  rw [sum_congr rfl k] at t
  simpa [mul_comm] using t.symm

lemma line_eq (h : G.IsSRGWith 99 14 1 2) (xu : G.Adj x u) (xa : G.Adj x a) (ua : G.Adj u a) :
    line G x u = {x,u,a} := by
  have e : common G x u = {a} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_common.mpr ⟨xa,ua⟩))
      (by rw [one h xu, card_singleton])).symm
  rw [line,e]

omit [Fintype V] [DecidableRel G.Adj] in
lemma line_triple (s : G.IsNClique 3 S) (xs : x ∈ S) (us : u ∈ S) (n : x ≠ u) :
    ∃ a, G.Adj x a ∧ G.Adj u a ∧ S = {x,u,a} := by
  have e : ((S.erase x).erase u).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨n.symm,us⟩), card_erase_of_mem xs, s.card_eq]
  obtain ⟨a,ha⟩ := card_eq_one.mp e
  have aa : a ∈ (S.erase x).erase u := by rw [ha]; simp
  obtain ⟨au,ax,as'⟩ := (show a ≠ u ∧ a ≠ x ∧ a ∈ S by simpa only [mem_erase] using aa)
  exact ⟨a, s.isClique xs as' ax.symm, s.isClique us as' au.symm,
    by rw [← show insert x (insert u ((S.erase x).erase u)) = S from
      by rw [insert_erase (mem_erase.mpr ⟨n.symm,us⟩), insert_erase xs],ha]⟩

lemma outsider (h : G.IsSRGWith 99 14 1 2) (s : G.IsNClique 3 S) (nx : x ∉ S) :
    hit G S x ≤ 1 := by
  rw [hit_eq]
  suffices (S ∩ G.neighborFinset x).card ≤ 1 by omega
  rw [card_le_one]
  intro a ha b hb
  obtain ⟨sa,xa⟩ := mem_inter.mp ha
  obtain ⟨sb,xb⟩ := mem_inter.mp hb
  rw [SimpleGraph.mem_neighborFinset] at xa xb
  by_contra n
  obtain ⟨c,ac,bc,e⟩ := line_triple s sa sb n
  have := unique h (s.isClique sa sb n) xa.symm xb.symm ac bc
  exact nx (by rw [e,this]; simp)

lemma base_hit (h : G.IsSRGWith 99 14 1 2) (r : (S,T) ∈ bases G) (xs : x ∈ S) :
    hit G T x = 1 := by
  obtain ⟨s,t,d,e⟩ := mem_bases.mp r
  have eq : (∑ x ∈ S, hit G T x) = ∑ _ ∈ S, (1 : ℤ) := by
    rw [sum_const,s.card_eq]
    exact e
  exact (sum_eq_sum_iff_of_le (fun _ a => outsider h t (disjoint_left.mp d a))).mp eq x xs

end Conway99.Diagonal
