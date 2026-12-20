module

public import gromov.truncation
public import gromov.chain
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section

/-! A nonzero tensor of order a pairs with arbitrary tensors of order a+1
to give every covector. A lexicographic pivot handles the collisions due
to commuting derivatives. Only one target component needs to be varied. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet

namespace Gromov.Universal

variable {K : Type*} [Field K] {n q a : ℕ}

def shift (i : Fin n) (t : Index n q) : Index n q := (t.1,t.2 + unitMI i)

def level (n q a : ℕ) : Finset (Index n q) :=
  ((Finset.univ : Finset (Fin q × Box n (a+1))).image
    (fun p => (p.1,coord p.2))).filter (fun t => t.2 ≠ 0 ∧ deg t.2 ≤ a)

theorem mem_level {t : Index n q} : t ∈ level n q a ↔ allowed a t.2 := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  have hb (i : Fin n) : t.2 i ≤ a :=
    (Finset.single_le_sum (f := t.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.2
  exact Finset.mem_image.mpr ⟨(t.1,fun i => ⟨t.2 i,Nat.lt_succ_of_le (hb i)⟩),
    Finset.mem_univ _,rfl⟩

lemma shift_mem {t : Index n q} (ht : t ∈ level n q a) (i : Fin n) :
    shift i t ∈ level n q (a+1) := by
  rw [mem_level] at *
  refine ⟨?_, ?_⟩
  · intro h
    have := congrFun h i
    simp [shift,unitMI] at this
  · simpa [shift,deg_step] using ht.2

def effect (a : ℕ) (w : Index n q → K) (j : Index n q) : Vec K n :=
  fun i => ∑ t ∈ level n q a, w t * (if shift i t = j then 1 else 0)

lemma shift_inj (i : Fin n) : Function.Injective (shift (q := q) i) := by
  intro u v h
  have h₁ := congrArg Prod.fst h
  exact Prod.ext h₁ (add_right_cancel (congrArg Prod.snd h :
    u.2 + unitMI i = v.2 + unitMI i))

lemma diagonal (w : Index n q → K) (b : Index n q) (hb : b ∈ level n q a)
    (i : Fin n) : effect a w (shift i b) i = w b := by
  simp [effect, (shift_inj i).eq_iff,hb]

lemma off_diagonal (w : Index n q → K) (b : Index n q) (ha : deg b.2 = a)
    (maximal : ∀ t ∈ level n q a, t.1 = b.1 → deg t.2 = a → w t ≠ 0 →
      toLex t.2 ≤ toLex b.2) {i j : Fin n} (h : toLex (unitMI i) < toLex (unitMI j)) :
    effect a w (shift j b) i = 0 := by
  apply Finset.sum_eq_zero
  intro t ht
  by_cases hn : w t = 0
  · rw [hn,zero_mul]
  have ne : shift i t ≠ shift j b := by
    intro he
    have hs : t.2 + unitMI i = b.2 + unitMI j := congrArg Prod.snd he
    have hd := congrArg deg hs
    rw [deg_step,deg_step,ha] at hd
    have h₁ := congrArg Prod.fst he
    have hm := maximal t ht h₁ (Nat.succ.inj hd) hn
    have hl : toLex (t.2 + unitMI i) < toLex (b.2 + unitMI j) :=
      add_lt_add_of_le_of_lt hm h
    exact hl.ne (congrArg toLex hs)
  simp [ne]

theorem shift_onto (w : Index n q → K) (u : Index n q)
    (hu : u ∈ level n q a) (ha : deg u.2 = a) (hw : w u ≠ 0) :
    ∃ b ∈ level n q a, deg b.2 = a ∧ b.1 = u.1 ∧
      Function.Surjective (Fintype.linearCombination K (fun j => effect a w (shift j b))) := by
  classical
  let L := (level n q a).filter (fun t => t.1 = u.1 ∧ deg t.2 = a ∧ w t ≠ 0)
  have he : u ∈ L := Finset.mem_filter.mpr ⟨hu,rfl,ha,hw⟩
  obtain ⟨b,hb,hmax⟩ := L.exists_max_image (fun b => toLex b.2) ⟨u,he⟩
  obtain ⟨hb',hbu,hba,hbn⟩ := Finset.mem_filter.mp hb
  have hm (t : Index n q) (ht : t ∈ level n q a) (h : t.1 = b.1) (e : deg t.2 = a)
      (g : w t ≠ 0) : toLex t.2 ≤ toLex b.2 :=
    hmax t (Finset.mem_filter.mpr ⟨ht,h.trans hbu,e,g⟩)
  refine ⟨b,hb',hba,hbu,LinearMap.injective_iff_surjective.mp ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra hn
  let I := Finset.univ.filter (fun i => c i ≠ 0)
  obtain ⟨i,hi,hle⟩ := I.exists_min_image (fun i => toLex (unitMI i)) (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩)
  have h := congrFun hc i
  simp only [Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
  · rw [diagonal w b hb'] at h
    exact mul_ne_zero (Finset.mem_filter.mp hi).2 hbn h
  · intro j _ hj
    by_cases hz : c j = 0
    · rw [hz,zero_mul]
    have hl : toLex (unitMI i) < toLex (unitMI j) := by
      refine lt_of_le_of_ne (hle j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩)) ?_
      intro he
      have := congrFun (toLex.injective he) j
      simp [unitMI,hj] at this
    rw [off_diagonal w b hba hm hl,mul_zero]

end Gromov.Universal
end
