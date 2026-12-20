module

public import gromov.seed
public import gromov.curved.descent

@[expose] public section

/-! A field-valued rank test tolerating arbitrary lower-order terms. Only top derivative entries are prescribed. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Set

namespace Gromov.Curved

variable {n q : ℕ}
  {k : ℕ} {K : Type} [Field K] [Algebra ℚ K]

open Gromov.Jets Module

namespace Symbol

abbrev Rows (n q k : ℕ) := Fin q × Box n k
abbrev Cols (n k : ℕ) := SymSlot n × Box n (k+1)
def base (s : SymSlot n) : Cols n k := (s,fun _ => ⟨0,Nat.succ_pos k⟩)

def index (i : Rows n q k) (s : SymSlot n) := (i.1,coord i.2 + pairIndex s)
def order (i : Rows n q k) := deg (coord i.2)

lemma gap (hq : slots n < q) :
    Fintype.card (Cols n (side n)) < Fintype.card (Rows n q (side n)) := by
  simpa only [Density,Outputs,finrank_fintype_fun_eq_card] using adjoint_gap hq

omit [Algebra ℚ K] in
lemma dependence {I J : Type} [Fintype I] [Fintype J] (h : Fintype.card J < Fintype.card I)
    (A : I → J → K) :
    ∃ c : I → K, c ≠ 0 ∧ ∀ t, ∑ i, c i * A i t = 0 := by
  classical
  let L := Fintype.linearCombination K A
  have hn : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt
    (by simpa only [finrank_fintype_fun_eq_card] using h)
  obtain ⟨c,hc,he⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨c,he,fun t => ?_⟩
  have h := congrFun (LinearMap.mem_ker.mp hc) t
  simpa [L,Fintype.linearCombination_apply,Finset.sum_apply] using h

/-- Differentiate the kernel equations and contract with a row dependence. -/
lemma tangent {I J : Type} [Fintype I] [Fintype J] (A : I → J → K)
    (c : I → K) (e : J → K) (hc : ∀ t, ∑ i, c i * A i t = 0)
    (he : ∀ i, ∑ t, A i t * e t = 0) (δ : Derivation ℚ K K) :
    ∑ i, c i * ∑ t, δ (A i t) * e t = 0 := by
  have hh (i : I) : ∑ t, δ (A i t) * e t = - ∑ t, A i t * δ (e t) := by
    have hu := congrArg δ (he i)
    simp only [map_sum,Derivation.leibniz,smul_eq_mul,Finset.sum_add_distrib,map_zero] at hu
    simp_rw [mul_comm (e _)] at hu
    exact eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact hu)
  simp_rw [hh, mul_neg,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_neg_distrib,Finset.sum_comm]
  simp_rw [← Finset.sum_mul,hc,zero_mul]
  simp

/-- For an output derivative of order a, the only entries seeing a derivative of
the map of order a+2 are its density-value columns. The condition places no
linearity requirement on the lower-order coefficients. -/
def Triangular (A : Rows n q k → Cols n k → K) : Prop :=
  ∀ (r : Rows n q k) p, ∃ δ : Derivation ℚ K K, ∀ i, order i ≤ order r → ∀ t,
    δ (A i t) = if t = base t.1 ∧ index i t.1 = index r p then 1 else 0

omit [Algebra ℚ K] in
lemma leading_row {c : Rows n q k → K} (hc : c ≠ 0) :
    ∃ r, c r ≠ 0 ∧ ∀ i, c i ≠ 0 → order i ≤ order r ∧
      (order i = order r → toLex (coord i.2) ≤ toLex (coord r.2)) := by
  classical
  let F := Finset.univ.filter fun i => c i ≠ 0
  have h : F.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hc
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨z,hz,hm⟩ := F.exists_max_image order h
  let G := F.filter fun i => order i = order z
  obtain ⟨r,hr,hg⟩ := G.exists_max_image (fun i => toLex (coord i.2))
    ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  obtain ⟨hr',he⟩ := Finset.mem_filter.mp hr
  refine ⟨r,(Finset.mem_filter.mp hr').2,fun i hi => ?_⟩
  have he' : i ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
  exact ⟨(hm i he').trans_eq he.symm,fun h' => hg i (Finset.mem_filter.mpr ⟨he',h'.trans he⟩)⟩

omit [Algebra ℚ K] in
lemma leading_col {e : Cols n k → K} (he : ∃ t, e (base t) ≠ 0) :
    ∃ p, e (base p) ≠ 0 ∧ ∀ t, e (base t) ≠ 0 → toLex (pairIndex t) ≤ toLex (pairIndex p) := by
  classical
  obtain ⟨s,hs⟩ := he
  let F := Finset.univ.filter fun t => e (base t) ≠ 0
  obtain ⟨p,hp,h⟩ := F.exists_max_image (fun t => toLex (pairIndex t))
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hs⟩⟩
  exact ⟨p,(Finset.mem_filter.mp hp).2,fun t ht => h t (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩)⟩

lemma unique_entry {i r : Rows n q k} {s p : SymSlot n}
    (hi : order i = order r → toLex (coord i.2) ≤ toLex (coord r.2))
    (hs : toLex (pairIndex s) ≤ toLex (pairIndex p)) (he : index i s = index r p) :
    i = r ∧ s = p := by
  have ha : coord i.2 + pairIndex s = coord r.2 + pairIndex p := congrArg Prod.snd he
  have hd := congrArg deg ha
  rw [deg_add,deg_add,pair_degree,pair_degree] at hd
  have hb := hi (Nat.add_right_cancel hd)
  have he' : toLex (coord i.2) + toLex (pairIndex s) =
      toLex (coord r.2) + toLex (pairIndex p) := congrArg toLex ha
  have hj : coord i.2 = coord r.2 := toLex.injective (hb.eq_of_not_lt fun h =>
    (add_lt_add_of_lt_of_le h hs).ne he')
  rw [hj] at ha
  have hfst := congrArg Prod.fst he
  exact ⟨Prod.ext hfst (coord_injective hj), pair_injective (add_left_cancel ha)⟩

theorem recover (hq : slots n < q) {A : Rows n q (side n) → Cols n (side n) → K}
    (hA : Triangular A) (e : Cols n (side n) → K) (he : ∀ i, ∑ t, A i t * e t = 0) :
    ∀ p : SymSlot n, e (base p) = 0 := by
  classical
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := dependence (gap hq) A
  obtain ⟨r,hr,hr'⟩ := leading_row hc
  obtain ⟨p,hp,hp'⟩ := leading_col h
  obtain ⟨δ,hδ⟩ := hA r p
  have hx := tangent A c e hc' he δ
  have ht (i : Rows n q (side n)) (t : Cols n (side n))
      (hi : c i ≠ 0) (h : δ (A i t) * e t ≠ 0) : i = r ∧ t = base p := by
    have ho := hr' i hi
    rw [hδ i ho.1] at h
    split at h
    · rename_i h'
      obtain ⟨a,b⟩ := unique_entry ho.2 (hp' t.1 (by rw [← h'.1]; exact right_ne_zero_of_mul h)) h'.2
      exact ⟨a,h'.1.trans (congrArg base b)⟩
    · exact False.elim (h (zero_mul _))
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at hx
  · rw [Finset.sum_eq_single_of_mem (base p) (Finset.mem_univ _)] at hx
    · rw [hδ _ le_rfl,ite_eq_left (show base (k := side n) p = base (base (k := side n) p).1 ∧
          index r (base (k := side n) p).1 = index r p from ⟨rfl,rfl⟩),one_mul] at hx
      exact mul_ne_zero hr hp hx
    · intro t _ tn
      exact Classical.byContradiction fun h => tn (ht _ _ hr h).2
  · intro i _ hn
    by_cases h : c i = 0
    · rw [h,zero_mul]
    rw [Finset.sum_eq_zero (fun t _ => Classical.byContradiction fun he' => hn (ht _ _ h he').1),mul_zero]

end Symbol

end Gromov.Curved
end
