module

public import Gromov.Physics.Projected.Taylor
public import Mathlib.Tactic.Abel

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected
open Finset

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {k : ℕ}

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def Completes (A : X →L[ℝ] Y) (B : Z →L[ℝ] Y) : Prop :=
  ∀ y, ∃ x z, A x + B z = y

def diagonal (k : ℕ) (B : Z →L[ℝ] Y) : Jet k Z →L[ℝ] Jet k Y :=
  ContinuousLinearMap.pi fun i => B.comp (ContinuousLinearMap.proj i)

theorem diagonal_apply (B : Z →L[ℝ] Y) (v : Jet k Z) (i : Fin (k+1)) :
    diagonal k B v i = B (v i) := rfl

theorem Completes.block {A : ℕ → X →L[ℝ] Y} {B : Z →L[ℝ] Y}
    (h : Completes (A 0) B) (k : ℕ) : Completes (block k A) (diagonal k B) := by
  intro w
  suffices hs : ∀ n : ℕ, n ≤ k+1 → ∃ (u : Jet k X) (v : Jet k Z), ∀ i : Fin (k+1), i.val < n →
      Projected.block k A u i + B (v i) = w i by
    obtain ⟨u, v, hu⟩ := hs (k+1) le_rfl
    exact ⟨u, v, funext fun i => hu i i.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, 0, fun i hi => by omega⟩
  | succ n ih =>
    intro hn
    obtain ⟨u, v, hu⟩ := ih (by omega)
    let j : Fin (k+1) := ⟨n, by omega⟩
    obtain ⟨x, z, he⟩ := h (w j - (Projected.block k A u j + B (v j)))
    refine ⟨u + slot j x, v + slot j z, ?_⟩
    intro i hi
    rw [map_add, Pi.add_apply, Pi.add_apply, map_add, block_slot, slot_apply]
    by_cases hij : i = j
    · subst i
      rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self]
      have hh := he.symm
      rw [sub_eq_iff_eq_add.mp hh]
      abel
    · have hlt : i < j := lt_of_le_of_ne (show i.val ≤ n from Nat.le_of_lt_succ hi) hij
      rw [ite_eq_right (not_le.mpr hlt), ite_eq_right hij, map_zero, add_zero, add_zero]
      exact hu i hlt

theorem Completes.closed [CompleteSpace X] [CompleteSpace Y] [FiniteDimensional ℝ Z]
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} (h : Completes A B) : IsClosed (Set.range A) := by
  let T := A.coprod B
  have ht : Function.Surjective T := by
    intro y
    obtain ⟨x, z, e⟩ := h y
    exact ⟨(x, z), e⟩
  let F := (LinearMap.range A.toLinearMap).comap B.toLinearMap
  have hf : IsClosed (F : Set Z) := F.isClosed_of_finiteDimensional
  have he : T ⁻¹' (Set.range A) = Prod.snd ⁻¹' (F : Set Z) := by
    ext x
    change (∃ u, A u = A x.1 + B x.2) ↔ ∃ u, A u = B x.2
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨u - x.1, by rw [map_sub, hu]; abel⟩
    · rintro ⟨u, hu⟩
      exact ⟨x.1 + u, by rw [map_add, hu]⟩
  rw [← (T.isQuotientMap ht).isClosed_preimage, he]
  exact hf.preimage continuous_snd

theorem range_estimate [CompleteSpace X] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (h : IsClosed (Set.range T)) :
    ∃ C > (0 : ℝ), ∀ y ∈ Set.range T, ∃ x, T x = y ∧ ‖x‖ ≤ C * ‖y‖ := by
  let : CompleteSpace (LinearMap.range T.toLinearMap) := h.completeSpace_coe
  let R : X →L[ℝ] LinearMap.range T.toLinearMap :=
    T.codRestrict _ fun x => ⟨x, rfl⟩
  have hs : Function.Surjective R := T.toLinearMap.surjective_rangeRestrict
  obtain ⟨C, hc, hp⟩ := R.exists_preimage_norm_le hs
  refine ⟨C, hc, fun y hy => ?_⟩
  obtain ⟨x, hx, hn⟩ := hp ⟨y, hy⟩
  exact ⟨x, congrArg Subtype.val hx, hn⟩

end Gromov.Physics.Projected
