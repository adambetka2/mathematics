module

public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.BilinearMap

@[expose] public section

set_option autoImplicit false
noncomputable section

open LinearMap Module

namespace Gromov.Conormal

variable {k K V T L B ι : Type*} [Field k] [Field K]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup L] [Module K L] [AddCommGroup B] [Module K B] [Module k B] [SMulCommClass k K B]

lemma positive_range {f : T →ₗ[K] L} {t : T} (h : f t ≠ 0) :
    0 < finrank K (LinearMap.range f) := by
  apply finrank_pos_iff.mpr
  exact ⟨⟨⟨f t, t, rfl⟩, 0, fun he => h (congrArg Subtype.val he)⟩⟩

theorem weak (ℓ : ι → Dual k V) (A : ι → T →ₗ[K] L)
    (h : ∀ x : V, x ≠ 0 → ∃ t : T, (∃ i, A i t ≠ 0) ∧
      ∀ i, ℓ i x = 0 → A i t = 0) : finrank k V ≤ finrank K T := by
  suffices ∀ m : ℕ, ∀ (P : Submodule k V) (Q : Submodule K T),
      finrank K Q ≤ m →
      (∀ x ∈ P, x ≠ 0 → ∃ t ∈ Q, (∃ i, A i t ≠ 0) ∧
        ∀ i, ℓ i x = 0 → A i t = 0) →
      finrank k P ≤ finrank K Q by
    simpa using this (finrank K T) ⊤ ⊤ (by simp) (by simpa using h)
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro P Q hm hw
    by_cases hz : P = ⊥
    · rw [hz, finrank_bot]; exact Nat.zero_le _
    obtain ⟨x,hx,hx'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨t,ht,⟨i,hi⟩,_⟩ := hw x hx hx'
    have hq : Q ⊓ LinearMap.ker (A i) < Q := by
      exact lt_of_le_not_ge inf_le_left (fun le => hi (le ht).2)
    have hlt := Submodule.finrank_lt_finrank_of_lt hq
    have hn := ih _ (hlt.trans_le hm) (P ⊓ LinearMap.ker (ℓ i))
      (Q ⊓ LinearMap.ker (A i)) le_rfl (by
        intro y hy hy'
        obtain ⟨s,hs,hs',hb⟩ := hw y hy.1 hy'
        exact ⟨s, ⟨hs,hb i hy.2⟩, hs', hb⟩)
    have hr := (ℓ i).finrank_range_add_finrank_ker
    have hb := (LinearMap.range (ℓ i)).finrank_le
    rw [finrank_self] at hb
    have hp := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.ker (ℓ i))
    have hu := (P ⊔ LinearMap.ker (ℓ i)).finrank_le
    omega

lemma restricted (ℓ : ι → Dual k V) (A : ι → T →ₗ[K] L)
    (h : ∀ x : V, x ≠ 0 → ∃ t : T, (∃ i, A i t ≠ 0) ∧
      ∀ i, ℓ i x = 0 → A i t = 0) (i : ι) :
    finrank k V + finrank K (LinearMap.range (A i)) ≤ finrank K T + 1 := by
  let P := LinearMap.ker (ℓ i)
  let Q := LinearMap.ker (A i)
  have hlo : finrank k P ≤ finrank K Q := by
    apply weak (fun j => (ℓ j).domRestrict P) (fun j => (A j).domRestrict Q)
    intro x hx
    obtain ⟨t, ht, he⟩ := h x.val (fun he => hx (Subtype.ext he))
    exact ⟨⟨t,he i x.property⟩,ht,fun j => he j⟩
  have hr := (ℓ i).finrank_range_add_finrank_ker
  have hb := (LinearMap.range (ℓ i)).finrank_le
  rw [finrank_self] at hb
  have hq := (A i).finrank_range_add_finrank_ker
  unfold P Q at hlo
  omega

theorem strict [Finite ι] [Infinite k] [Nontrivial V]
    (ℓ : ι → Dual k V) (A : ι → T →ₗ[K] V →ₗ[k] B)
    (h : ∀ x : V, x ≠ 0 → ∃ t : T, (∃ i, A i t ≠ 0) ∧
      (∀ i, ℓ i x = 0 → A i t = 0) ∧ ∀ i, A i t x = 0) :
    finrank k V < finrank K T := by
  classical
  let I := {i : ι // ∃ t : T, A i t ≠ 0}
  let a (i : I) := A i.val i.property.choose
  have ha (i : I) : a i ≠ 0 := i.property.choose_spec
  obtain ⟨x,hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top
    (fun i : I => LinearMap.ker (a i)) (fun i => mt ker_eq_top.mp (ha i))
  have hne : x ≠ 0 := by
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    obtain ⟨t,⟨i,hi⟩,_⟩ := h v hv
    exact fun e => hx ⟨i,t,hi⟩ (e.symm ▸ zero_mem _)
  obtain ⟨t,⟨i,hi⟩,_,he⟩ := h x hne
  let R := LinearMap.range (A i)
  let ev : R →ₗ[K] B := {
    toFun := fun f => f.val x
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }
  let j : I := ⟨i,t,hi⟩
  have ha' : ev ⟨a j, j.property.choose, rfl⟩ ≠ 0 := hx j
  have hker : 0 < finrank K (LinearMap.ker ev) := by
    refine (finrank_pos_iff (R := K) (M := ↥(LinearMap.ker ev))).mpr ?_
    refine ⟨⟨⟨⟨A i t,t,rfl⟩,he i⟩,0,fun h => hi ?_⟩⟩
    exact congrArg (fun z : LinearMap.ker ev => z.val.val) h
  have hr := positive_range ha'
  have heq := ev.finrank_range_add_finrank_ker
  have hb := restricted ℓ A (fun y hy => by
    obtain ⟨s,hs,hd,_⟩ := h y hy
    exact ⟨s,hs,hd⟩) i
  change finrank k V + finrank K R ≤ finrank K T + 1 at hb
  omega

end Gromov.Conormal
end
