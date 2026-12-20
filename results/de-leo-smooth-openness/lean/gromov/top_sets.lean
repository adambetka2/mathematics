module

public import gromov.ties

@[expose] public section

/-! Top a weights separated by a strict gap. Patches of the same size are disjoint. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Patching

variable {n q k : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
  {C : Cover n M} {ρ : Partition n M} {p : M}

variable {z : R (n+2)} {A B : Finset ℕ}

def front (ρ : Partition n M) (z : R (n+2)) (A : Finset ℕ) : Set M :=
  {p | ∀ i ∈ A, 0 < score ρ z i p ∧ ∀ j ∉ A, score ρ z j p < score ρ z i p}

lemma score_zero {i : ℕ} (hi : i ∉ ρ.fintsupport p) (z : R (n+2)) :
    score ρ z i p = 0 := by simp [score,(absent hi).eq_of_nhds]

lemma score_cont (ρ : Partition n M) (z : R (n+2)) (i : ℕ) :
    Continuous (score ρ z i) :=
  (ρ i).contMDiff.continuous.mul continuous_const

lemma front_sub (hp : p ∈ front ρ z A) : A ⊆ ρ.fintsupport p := by
  intro i hi
  by_contra hn
  exact (hp i hi).1.ne' (score_zero hn z)

lemma front_open (ρ : Partition n M) (z : R (n+2)) (A : Finset ℕ) :
    IsOpen (front ρ z A) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  have he (i) (hi : i ∈ A) : ∀ᶠ y in 𝓝 p, 0 < score ρ z i y ∧
      ∀ j ∉ A, score ρ z j y < score ρ z i y := by
    have ha := (score_cont ρ z i).continuousAt.eventually (lt_mem_nhds (hp i hi).1)
    have h (j) (_ : j ∈ ρ.fintsupport p) :
        ∀ᶠ y in 𝓝 p, j ∉ A → score ρ z j y < score ρ z i y := by
      by_cases hj : j ∈ A
      · exact Eventually.of_forall fun _ h => (h hj).elim
      filter_upwards [(isOpen_lt (score_cont ρ z j) (score_cont ρ z i)).eventually_mem
        ((hp i hi).2 j hj)] with _ he
      exact fun _ => he
    filter_upwards [ha,(Finset.eventually_all _).mpr h,ρ.eventually_fintsupport_subset p]
      with y h₁ h₂ h₃
    refine ⟨h₁,fun j hj => ?_⟩
    by_cases hj' : j ∈ ρ.fintsupport y
    · exact h₂ j (h₃ hj') hj
    rw [score_zero hj']
    exact h₁
  exact (Finset.eventually_all A).mpr he

lemma front_unique (ha : p ∈ front ρ z A) (hb : p ∈ front ρ z B)
    (hc : A.card = B.card) : A = B := by
  by_contra he
  have hn : ¬ A ⊆ B := fun h => he (Finset.eq_of_subset_of_card_le h hc.ge)
  have hn' : ¬ B ⊆ A := fun h => he (Finset.eq_of_subset_of_card_le h hc.le).symm
  obtain ⟨i,hi,hi'⟩ := Finset.not_subset.mp hn
  obtain ⟨j,hj,hj'⟩ := Finset.not_subset.mp hn'
  exact lt_asymm ((ha i hi).2 j hj') ((hb j hj).2 i hi')

theorem front_cover (ρ : Partition n M) (z : R (n+2))
    (ok : ∀ p : M, ∀ t : ℝ, 0 < t → ∀ a : Pick n, ¬ ∀ b, score ρ z (a b) p = t)
    (p : M) : ∃ A : Finset ℕ, A.Nonempty ∧ A.card ≤ n+1 ∧ p ∈ front ρ z A := by
  obtain ⟨i,hi⟩ := ρ.exists_pos_of_mem (mem_univ p)
  have hip : 0 < score ρ z i p := mul_pos hi (Real.exp_pos _)
  have hii : i ∈ ρ.fintsupport p := by
    by_contra hn
    exact hip.ne' (score_zero hn z)
  let f := fun j => score ρ z j p
  let I := ρ.fintsupport p
  obtain ⟨j,hj,hmax⟩ := I.exists_max_image f ⟨i,hii⟩
  let A := I.filter fun l => f l = f j
  have hpos := hip.trans_le (hmax i hii)
  have eq {l} (hl : l ∈ A) := (Finset.mem_filter.mp hl).2
  refine ⟨A,⟨j,Finset.mem_filter.mpr ⟨hj,rfl⟩⟩,?_,?_⟩
  · by_contra! h
    let a : Pick n := ⟨fun b => (A.equivFin.symm (Fin.castLE (show n+2 ≤ A.card by omega) b)).val,
      fun _ _ he => Fin.ext (congrArg (@Fin.val A.card)
        (A.equivFin.symm.injective (Subtype.ext he)))⟩
    exact ok p (f j) hpos a (fun b => eq (A.equivFin.symm
      (Fin.castLE (show n+2 ≤ A.card by omega) b)).property)
  · intro l hl
    change 0 < f l ∧ ∀ b ∉ A, f b < f l
    rw [eq hl]
    refine ⟨hpos,fun b hb => ?_⟩
    by_cases he : b ∈ I
    · exact lt_of_le_of_ne (hmax b he) (fun h => hb (Finset.mem_filter.mpr ⟨he,h⟩))
    exact (score_zero he z).trans_lt hpos

end Gromov.Patching
end
