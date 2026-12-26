module

public import Conway99.DiagramCoverage
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.PiLex
public import Mathlib.Order.WellFounded

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

open Finset

def relabel {α : Type*} (f : α → α → ℕ) (e : Node ≃ α) : Matrix7 :=
  fun i j => f (e i) (e j)

variable {α : Type*} [Fintype α] (f : α → α → ℕ)

lemma indegree (e : Node ≃ α) (j : Node) :
    incoming (relabel f e) j = ∑ i, f i (e j) :=
  Equiv.sum_comp e (fun i => f i (e j))

lemma outdegree (e : Node ≃ α) (j : Node) :
    outgoing (relabel f e) j = ∑ i, f (e j) i :=
  Equiv.sum_comp e (f (e j))

lemma relabel_order (e : Node ≃ α) :
    order (relabel f e) = ∑ j, ∑ i, f i j := by
  unfold order
  simp_rw [indegree]
  exact Equiv.sum_comp e fun j => ∑ i, f i j

def firstKey (e : Node ≃ α) : Lex (Node → ℕ) := toLex (incoming (relabel f e))

def lastKey (e : Node ≃ α) : Lex (Node → Lex (Node → ℕ)) :=
  toLex fun j => toLex fun i => f (e i) (e j)

lemma best_first (e : Node ≃ α) (h : ∀ a, firstKey f a ≤ firstKey f e) :
    Antitone (incoming (relabel f e)) := by
  intro i j ij
  by_contra! p
  let a := (Equiv.swap i j).trans e
  apply not_lt_of_ge (h a)
  refine ⟨i, ?_, ?_⟩
  · intro l li
    change incoming (relabel f e) l = incoming (relabel f a) l
    rw [indegree, indegree, show a l = e l by
      simp only [a, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne li.ne (li.trans_le ij).ne]]
  · change incoming (relabel f e) i < incoming (relabel f a) i
    rw [indegree f a, show a i = e j by simp [a], ← indegree f e]
    exact p

lemma sorted_labelling (card : Fintype.card α = 7) :
    ∃ e : Node ≃ α, Sorted (relabel f e) := by
  classical
  let t : Node ≃ α := (Fintype.equivFinOfCardEq card).symm
  obtain ⟨a,_,hm⟩ := exists_max_image univ (firstKey f) ⟨t,mem_univ t⟩
  let S := univ.filter fun e => firstKey f e = firstKey f a
  obtain ⟨e,he,hmax⟩ := exists_max_image S (lastKey f) ⟨a,by simp [S]⟩
  have E := (mem_filter.mp he).2
  refine ⟨e,best_first f e (fun b => E.symm ▸ hm b (mem_univ _)), ?_⟩
  intro i j k ij jk eq before
  by_contra! p
  let b := (Equiv.swap j k).trans e
  have bj : b j = e k := by simp [b]
  have bk : b k = e j := by simp [b]
  have fixed (l : Node) (lj : l ≠ j) (lk : l ≠ k) : b l = e l := by
    simp only [b, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne lj lk]
  have hb : b ∈ S := by
    refine mem_filter.mpr ⟨mem_univ _, Eq.trans ?_ E⟩
    unfold firstKey
    congr 1
    funext l
    rw [indegree, indegree]
    rw [indegree,indegree] at eq
    by_cases hj : l = j
    · rw [hj,bj,eq]
    by_cases hk : l = k
    · rw [hk,bk,eq]
    rw [fixed l hj hk]
  apply not_lt_of_ge (hmax b hb)
  refine ⟨i, ?_, j, ?_, ?_⟩
  · intro l li
    change (toLex fun x => f (e x) (e l)) = (toLex fun x => f (b x) (b l))
    rw [fixed l (li.trans ij).ne ((li.trans ij).trans jk).ne]
    congr 1
    funext x
    by_cases xj : x = j
    · rw [xj,bj]
      exact before l li
    by_cases xk : x = k
    · rw [xk,bk]
      exact (before l li).symm
    rw [fixed x xj xk]
  · intro l lj
    change f (e l) (e i) = f (b l) (b i)
    rw [fixed i ij.ne (ij.trans jk).ne, fixed l lj.ne (lj.trans jk).ne]
  · change f (e j) (e i) < f (b j) (b i)
    rw [bj, fixed i ij.ne (ij.trans jk).ne]
    exact p

end Conway99.Axis
