module

public import MassGap.WeakCoupling.IsolatedStage

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def place (x : Site4 L T) (ν : Fin 4) : ℕ :=
  match ν with
  | 0 => x.1
  | 1 => x.2.1
  | 2 => x.2.2.1
  | 3 => x.2.2.2

def transverseSum (μ : Fin 4) (x : Site4 L T) : ℕ :=
  ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ), place x ν

def parityStage (L T : ℕ) [NeZero L] [NeZero T] (μ : Fin 4) : Finset (Link4 L T) :=
  Finset.univ.filter fun e => e.2 = μ ∧ Even (transverseSum μ e.1)

lemma succ_parity {n : ℕ} [NeZero n] (hn : Even n) (a : Fin n) :
    (finSuccMod a).val % 2 = (a.val + 1) % 2 :=
  Nat.mod_mod_of_dvd _ hn.two_dvd

lemma transverseSum_step (hL : Even L) (hT : Even T) {μ ν : Fin 4} (h : ν ≠ μ) (x : Site4 L T) :
    Even (transverseSum μ (stepSite4 x ν)) ↔ ¬Even (transverseSum μ x) := by
  have s0 := succ_parity hL x.1
  have s1 := succ_parity hL x.2.1
  have s2 := succ_parity hL x.2.2.1
  have s3 := succ_parity hT x.2.2.2
  rw [Nat.even_iff, Nat.even_iff]
  unfold transverseSum
  rw [Finset.sum_filter, Finset.sum_filter]
  fin_cases μ <;> fin_cases ν <;> first
    | exact absurd rfl h
    | (simp [Fin.sum_univ_four, place, stepSite4]; omega)

theorem parityStage_isolated (hL : Even L) (hT : Even T) (μ : Fin 4) :
    Isolated (parityStage L T μ) := by
  intro x p hp i j hi hj
  have ne : p.1 ≠ p.2 := pair_ne hp
  simp only [parityStage, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have cross : ∀ ν, ν ≠ μ → Even (transverseSum μ x) → ¬Even (transverseSum μ (stepSite4 x ν)) :=
    fun ν h a b => (transverseSum_step hL hT h x).mp b a
  fin_cases i <;> fin_cases j <;> simp only [side] at hi hj <;> first
    | rfl
    | exact absurd (hi.1.trans hj.1.symm) ne
    | exact absurd (hj.1.trans hi.1.symm) ne
    | exact absurd hj.2 (cross p.2 (fun q => ne (hi.1.trans q.symm)) hi.2)
    | exact absurd hi.2 (cross p.2 (fun q => ne (hi.1.trans q.symm)) hj.2)
    | exact absurd hj.2 (cross p.1 (fun q => ne (q.trans hi.1.symm)) hi.2)
    | exact absurd hi.2 (cross p.1 (fun q => ne (q.trans hi.1.symm)) hj.2)

theorem parityStage_card (hL : Even L) (hT : Even T) (μ : Fin 4) :
    8 * (parityStage L T μ).card = Fintype.card (Link4 L T) := by
  obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ≠ μ := exists_ne μ
  have shape : parityStage L T μ =
      (Finset.univ.filter fun x : Site4 L T => Even (transverseSum μ x)) ×ˢ {μ} := by
    ext e
    simp only [parityStage, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
      Finset.mem_singleton]
    exact and_comm
  have flip : (Finset.univ.filter fun x : Site4 L T => Even (transverseSum μ x)).card =
      (Finset.univ.filter fun x : Site4 L T => ¬Even (transverseSum μ x)).card := by
    refine Finset.card_equiv (stepEquiv ν) fun x => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change _ ↔ ¬Even (transverseSum μ (stepSite4 x ν))
    rw [transverseSum_step hL hT hν, not_not]
  have halves := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Site4 L T)))
    fun x => Even (transverseSum μ x)
  rw [← flip, Finset.card_univ] at halves
  rw [shape, Finset.card_product, Finset.card_singleton, Fintype.card_prod, Fintype.card_fin,
    ← halves]
  ring

theorem parity_stage_variance (hL : Even L) (hT : Even T) (μ : Fin 4) {β : ℝ} (hβ : 0 ≤ β)
    (U : Config4 L T) {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    stageMean β (parityStage L T μ) U
        (fun V => (F V - stageMean β (parityStage L T μ) U F) ^ 2) ≤
      2 * stageMean β (parityStage L T μ) U
        fun V => ∑ e ∈ parityStage L T μ, ∑ a, XF e a V ^ 2 :=
  isolated_stage_uniform_variance (parityStage_isolated hL hT μ) hβ U hF

end YMMassGap.WeakCoupling
