module

public import gromov.lifting.bending
public import gromov.lifting.conclusion
public import gromov.flat

@[expose] public section

/-! An open dense class for integration of arbitrary compact families of compactly supported infinitesimal isometries. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

namespace Bending
open Gromov.Compare

variable {n q : ℕ}

def Integrates (U : Set (R n → R q)) : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [CompactSpace P] (K L : Set (R n)),
    IsCompact K → IsCompact L → K ⊆ interior L →
    ∀ X V : P → R n → R q, (∀ p, X p ∈ U) →
      (∀ p x, Family X p x) → (∀ p x, Family V p x) →
      (∀ p, Off K (V p)) → (∀ p, variation (X p) (V p) = 0) →
      ∃ (Y : Time × P → R n → R q) (ε : Time), 0 < ε ∧
        (∀ a x, Family Y a x) ∧ (∀ p, Y (0,p) = X p) ∧
        (∀ a, Off L (Y a - X a.2)) ∧ (∀ a, phi (Y a) = phi (X a.2)) ∧
        (∀ t ≤ ε, ∀ p, Y (t,p) ∈ U) ∧
        ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ t ≤ ε, ∀ p,
          Bound j (Y (t,p) - (X p + t.val • V p)) (C * (Real.sqrt t.val)^3)

theorem generic (hn : 0 < n) (hq : slots n < q) :
    ∃ (k : ℕ) (C : Cover n (R n)) (S : Machine n q k),
      GoodSet n (ClassOf C S) ∧ Lifts C S ∧ Integrates (ClassOf C S) := by
  obtain ⟨k,C,S,hg,_,_,hl⟩ := parametric n q hn hq (R n)
  refine ⟨k,C,S,hg,hl,?_⟩
  intro P tp cp K L hK hL hKL X V hX hx hv ho he
  have good (p : P) (x : R n) : jet k (X p) x ∈ S.domain := by
    obtain ⟨i,hi⟩ := C.covers x
    have h := (hX p).2 i x (interior_subset hi) trivial
    rw [only (C.chart i)] at h
    exact h
  obtain ⟨Y,ε,hε,hY,h₀,h₁,h₂,H⟩ :=
    integrate S hK hL hKL hx hv ho (fun p x _ => good p x) he
  have ev : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L, jet k (Y (t,p)) x ∈ S.domain := by
    apply over_set (B := fun z => jet k (Y z.1) z.2 ∈ S.domain) hL
    intro p x _
    apply ((hY (0,p) x).jets k).eventually
    apply S.isOpen.eventually_mem
    dsimp only
    rw [h₀]
    exact good p x
  obtain ⟨δ,hδ,hr⟩ := interval ev
  refine ⟨Y,min ε δ,lt_min hε hδ,hY,h₀,h₁,h₂,?_,?_⟩
  · intro t ht p
    have hx' (x : R n) : jet k (Y (t,p)) x ∈ S.domain := by
      by_cases h : x ∈ L
      · exact hr t (le_min_iff.mp ht).2 p x h
      have hh : Y (t,p) =ᶠ[𝓝 x] X p :=
        ((h₁ (t,p)).near hL.isClosed h).mono fun _ hz => sub_eq_zero.mp hz
      have hj : jet k (Y (t,p)) x = jet k (X p) x :=
        funext fun _ => (hh.iteratedFDeriv ℝ _).eq_of_nhds
      rw [hj]
      exact good p x
    refine ⟨fun c => ?_,fun i y _ _ => ?_⟩
    · rw [only c]
      exact fun _ _ => (hY _ _).atPt.contDiffWithinAt
    · rw [only (C.chart i)]
      exact hx' y
  · intro j
    obtain ⟨B,hB,h⟩ := H j
    exact ⟨B,hB,fun t ht => h t (le_min_iff.mp ht).1⟩

end Bending

end Gromov.Lifting
end
