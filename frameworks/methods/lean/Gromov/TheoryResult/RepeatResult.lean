module

public import Gromov.TheoryResult.Columns

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Theory
open Gromov.Jets

open Matrix LinearMap Module
variable {R J L T K : Type} [Field K] [CharZero K] [Fintype R] [Fintype J] [Fintype L]
    {M : Matrix R J K} {P : (L → K) →ₗ[K] (R → K)}
    {δ : (R → K) →ₗ[K] Diff K} {y : R → K} {z : J → K} {w : L → K}

lemma infinite_value [Infinite T] {A : Type} {u : T → A} (h : (Set.range u).Finite) :
    ∃ a : A, {t | u t = a}.Infinite := by
  by_contra ht
  have hb : ∀ a ∈ Set.range u, {t | u t = a}.Finite :=
    fun a _ => Classical.byContradiction fun he => ht ⟨a,he⟩
  apply (Set.infinite_univ (α := T))
  exact (h.biUnion hb).subset fun t _ => Set.mem_iUnion₂.mpr ⟨u t,Set.mem_range_self _,rfl⟩

theorem repeated [Infinite T] (hs : Fintype.card J + Fintype.card L < Fintype.card R)
    (hm : Movable M) (A : T → (L → K) →ₗ[K] (R → K)) (hp : ∀ t, Constant (A t))
    (h : ∀ t, ∃ z w, y = M *ᵥ z + A t w) :
    ∃ z, {t | ∃ w, y = M *ᵥ z + A t w}.Infinite := by
  choose u v hv using h
  obtain ⟨z,hz⟩ := infinite_value (finite_coefficients hs hm A hp u v hv)
  exact ⟨z,hz.mono fun t ht => ⟨v t,by rw [← show u t = z from ht]; exact hv t⟩⟩

def onValue (x : K) : Diff K →ₗ[K] K where
  toFun δ := δ x
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

theorem Mobile.movable {n q : ℕ} {x : Stream n q K} (h : Mobile x)
    {t : R → MI n} (ht : Function.Injective t) :
    Movable (Matrix.of fun r j => x j (t r)) := by
  classical
  intro j
  choose δ hδ using fun r => h j (t r)
  refine ⟨Fintype.linearCombination K δ,fun v r l => ?_⟩
  change onValue (x l (t r)) (Fintype.linearCombination K δ v) = _
  rw [Fintype.linearCombination_apply,map_sum]
  have he (r' : R) : onValue (x l (t r)) (δ r') =
      if (l,t r) = (j,t r') then 1 else 0 := hδ r' _ _
  simp [map_smul,he,ht.eq_iff,ite_and,mul_ite,Finset.sum_ite_irrel]

end Gromov.Theory
end
