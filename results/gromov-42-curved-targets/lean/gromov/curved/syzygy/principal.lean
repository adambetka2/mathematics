module

public import gromov.curved.syzygy.expansion

@[expose] public section

/-! Recovering the entire system of density values from one principal symbol. No rank or dimension assumption enters this step. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Syzygy

open Gromov.Jets Ambient Ambient.Graded Adjoint Descent MvPolynomial
open Gromov.Jets.RealChart
variable {n q : ℕ} {P : Ideal (Pol n q)}
    {t : Universal.Index n q} {a : MI n} {v : Row n q}

variable {T : Finset (Universal.Index n q)} {c : Universal.Index n q → Pol n q} {d : ℕ}

def Relation (T : Finset (Universal.Index n q)) (c : Universal.Index n q → Pol n q) :=
  ∑ j ∈ T, c j • jetRow j = 0

def BoundedBy (T : Finset (Universal.Index n q)) (d : ℕ) :=
  ∀ j ∈ T, deg j.2 ≤ d

def term (c : Universal.Index n q → Pol n q) (t j : Universal.Index n q) (s : SymSlot n) :=
  if pos j s = t then c j • units q s 0 else (0 : Row n q)

def selected (T : Finset (Universal.Index n q)) : Submodule (Pol n q) (Row n q) :=
  Submodule.span _ (jetRow '' (T : Set _))

lemma selected_le (T : Finset (Universal.Index n q)) : selected T ≤ equations row := by
  apply Submodule.span_le.mpr
  rintro _ ⟨j,_,rfl⟩
  exact in_module j

def ideal (T : Finset (Universal.Index n q)) := multipliers (selected T) (valueRow q)

lemma ideal_le (T : Finset (Universal.Index n q)) : ideal T ≤ I n q :=
  fun _ h s => selected_le T (h s)

lemma extracted (hc : Relation T c) (hd : BoundedBy T d) (ht : deg t.2 = d+2) :
    ∑ j ∈ T, ∑ s, term c t j s ∈ selected T := by
  have he := congrArg (probe t) (show ∑ j ∈ T, c j • jetRow j = 0 from hc)
  simp only [map_zero,map_sum,product,Finset.sum_add_distrib] at he
  have he' : ∑ j ∈ T, c j • probe t (jetRow j) ∈ selected T := by
    exact ((selected T).add_mem_iff_right
      ((selected T).sum_mem fun j hj => (selected T).smul_mem (Ambient.diff t (c j))
        (Submodule.subset_span ⟨j,hj,rfl⟩))).mp (he.symm ▸ (selected T).zero_mem)
  convert he' using 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [formula j (by have := hd _ hj; omega),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro s _
  unfold term
  split <;> simp

lemma unique {i r : Universal.Index n q} {s b : SymSlot n}
    (hi : toLex i.2 ≤ toLex r.2) (hs : toLex (pairIndex s) ≤ toLex (pairIndex b))
    (h : pos i s = pos r b) : i = r ∧ s = b := by
  have ha : i.2 + pairIndex s = r.2 + pairIndex b := congrArg Prod.snd h
  have he : toLex i.2 + toLex (pairIndex s) = toLex r.2 + toLex (pairIndex b) :=
    congrArg toLex ha
  have hb : i.2 = r.2 := toLex.injective (hi.eq_of_not_lt fun hh =>
    (add_lt_add_of_lt_of_le hh hs).ne he)
  rw [hb] at ha
  have hi' := congrArg Prod.fst h
  exact ⟨Prod.ext hi' hb,pair_injective (add_left_cancel ha)⟩

lemma off_diagonal (S : Submodule (Pol n q) (Row n q))
    {ι κ : Type} [Fintype κ] {A : Finset ι} {r : ι} (hr : r ∈ A) (b : κ) (z : ι → κ → Row n q)
    (he : ∑ i ∈ A, ∑ j, z i j ∈ S)
    (hm : ∀ i ∈ A, ∀ j, z i j ∉ S → i = r ∧ j = b) : z r b ∈ S := by
  classical
  rw [← Finset.add_sum_erase _ _ hr] at he
  have hh : ∑ j, z r j ∈ S := by
    refine (S.add_mem_iff_left (S.sum_mem fun i hi => ?_)).mp he
    obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
    exact S.sum_mem fun j _ => Classical.byContradiction fun h => hne (hm i hi' j h).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)] at hh
  exact (S.add_mem_iff_left (S.sum_mem fun j hj => Classical.byContradiction fun h =>
    (Finset.mem_erase.mp hj).1 (hm r hr j h).2)).mp hh

lemma unit_mem (s : SymSlot n) : units (n := n) q s 0 ∈ level n q 0 := by
  have h : cell q s 0 ∈ level n q 0 := cell_mem _ (by simp [deg])
  unfold units
  split
  · exact h
  exact (level n q 0).add_mem h h

lemma pivot (hp : P.IsPrime) (hc : Relation T c) (hd : BoundedBy T d)
    (ht : t ∈ T) (he : deg t.2 = d) (hn : c t ∉ P) :
    ∀ b : SymSlot n, units q b 0 ∈ sat (selected T ⊔ P • level n q 0) hp := by
  classical
  let S := sat (selected T ⊔ P • level n q 0) hp
  let A := T.filter fun j => deg j.2 = d ∧ c j ∉ P
  obtain ⟨r,hr,hr'⟩ := A.exists_max_image (fun j => toLex j.2)
    ⟨t,Finset.mem_filter.mpr ⟨ht,he,hn⟩⟩
  obtain ⟨hrT,hd',hne⟩ := Finset.mem_filter.mp hr
  by_contra! h
  let B := Finset.univ.filter fun s => units q s 0 ∉ S
  obtain ⟨b,hb,hb'⟩ := B.exists_max_image (fun s => toLex (pairIndex s))
    (by obtain ⟨b,h⟩ := h; exact ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)
  have heq : deg (pos r b).2 = d + 2 := by simp [pos,deg_add,pair_degree,hd']
  have hz : ∑ j ∈ T, ∑ s, term c (pos r b) j s ∈ S :=
    le_sat _ hp (Submodule.mem_sup_left (extracted hc hd heq))
  apply (Finset.mem_filter.mp hb).2
  apply cancel_sat hp hne
  have ee : term c (pos r b) r b = c r • units q b 0 := ite_eq_left rfl
  rw [← ee]
  refine off_diagonal S hrT b (term c (pos r b)) hz ?_
  intro j hj s hs
  unfold term at hs
  split at hs
  · rename_i hjs
    have hg : deg j.2 = d := by
      rw [← hjs] at heq
      simpa [pos,deg_add,pair_degree] using heq
    have hm : c j ∉ P := fun hp' => hs (le_sat _ hp
      (Submodule.mem_sup_right (Submodule.smul_mem_smul hp' (unit_mem s))))
    have hu : units q s 0 ∉ S := fun h => hs (S.smul_mem _ h)
    exact unique (hr' j (Finset.mem_filter.mpr ⟨hj,hg,hm⟩))
      (hb' s (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩)) hjs
  exact (hs S.zero_mem).elim

theorem solve (hp : P.IsPrime) (hc : Relation T c) (hd : BoundedBy T d)
    (ht : t ∈ T) (he : deg t.2 = d) (hn : c t ∉ P) : ¬ ideal T ≤ P := by
  have hu := pivot hp hc hd ht he hn
  have hl : level n q 0 ≤ sat (selected T) hp := by
    apply Local.eliminate hp (level_fg n q 0) le_rfl (le_sup_right.trans (le_sat _ hp))
    apply level_le
    intro s a ha
    have he : a = 0 := by
      ext i
      exact Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha)
    rw [he,unit_eq]
    exact (sat _ hp).smul_mem _ (hu _)
  exact annihilator_le hp (fun s => hl (show valueRow q s ∈ level n q 0 from
    cell_mem s (by simp [deg])))

theorem power (hc : Relation T c) (hd : BoundedBy T d) (ht : t ∈ T) (he : deg t.2 = d) :
    ∃ k : ℕ, (c t)^k ∈ ideal T := by
  rw [← Ideal.mem_radical_iff,Ideal.radical_eq_sInf,Ideal.mem_sInf]
  rintro P ⟨hi,hp⟩
  exact Classical.byContradiction fun hn => solve hp hc hd ht he hn hi

end Gromov.Curved.Conormal.Syzygy
end
