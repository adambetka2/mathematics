import DPUndecidability

namespace DPThresholdBridge

open DPUndecidability Finset
open scoped Classical
noncomputable section

def eqThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) : ℕ∞ :=
  if h : EventuallyEqChrom G then (Nat.find h : ℕ∞) else ⊤

def polyThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) : ℕ∞ :=
  if h : ∃ Q₀ : ℕ, ∃ P : Polynomial ℝ, ∀ q, Q₀ ≤ q → (dpMin G q : ℝ) = P.eval (q : ℝ) then
    (Nat.find h : ℕ∞)
  else ⊤

def ltThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) : ℕ∞ :=
  if h : EventuallyLtChrom G then (Nat.find h : ℕ∞) else ⊤

def firstDropAfter {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) (Q₀ : ℕ) : ℕ∞ :=
  if h : ∃ q : ℕ, Q₀ ≤ q ∧ dpMin G q < chromCount G q then (Nat.find h : ℕ∞) else ⊤

theorem eqThreshold_lt_top_iff {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) :
    eqThreshold G < ⊤ ↔ EventuallyEqChrom G := by
  unfold eqThreshold
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => WithTop.coe_lt_top _⟩
  · exact ⟨fun hlt => False.elim (lt_irrefl _ hlt), fun he => False.elim (h he)⟩

theorem eqThreshold_eq_top_iff {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) :
    eqThreshold G = ⊤ ↔ ¬ EventuallyEqChrom G := by
  rw [← not_iff_not, not_not]
  change eqThreshold G ≠ ⊤ ↔ EventuallyEqChrom G
  rw [← lt_top_iff_ne_top]
  exact eqThreshold_lt_top_iff G

theorem eqThreshold_le_of_forall {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    (Q₀ : ℕ) (hQ : ∀ q, Q₀ ≤ q → dpMin G q = chromCount G q) :
    eqThreshold G ≤ (Q₀ : ℕ∞) := by
  have h : EventuallyEqChrom G := ⟨Q₀, hQ⟩
  unfold eqThreshold
  simp only [h, ↓reduceDIte]
  exact_mod_cast Nat.find_min' h hQ

theorem dpMin_eq_chrom_of_eqThreshold_le {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {q : ℕ} (hq : eqThreshold G ≤ (q : ℕ∞)) :
    dpMin G q = chromCount G q := by
  have hfin : EventuallyEqChrom G := by
    rw [← eqThreshold_lt_top_iff]
    exact lt_of_le_of_lt hq (WithTop.coe_lt_top q)
  unfold eqThreshold at hq
  simp only [hfin, ↓reduceDIte] at hq
  have hle : Nat.find hfin ≤ q := by exact_mod_cast hq
  exact Nat.find_spec hfin q hle

theorem polyThreshold_lt_top_iff {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) :
    polyThreshold G < ⊤ ↔ EventuallyPolynomial (dpMin G) := by
  have heq : (∃ Q₀ : ℕ, ∃ P : Polynomial ℝ, ∀ q, Q₀ ≤ q → (dpMin G q : ℝ) = P.eval (q : ℝ)) ↔
      EventuallyPolynomial (dpMin G) :=
    ⟨fun ⟨Q₀, P, h⟩ => ⟨P, Q₀, h⟩, fun ⟨P, Q₀, h⟩ => ⟨Q₀, P, h⟩⟩
  unfold polyThreshold
  split_ifs with h
  · exact ⟨fun _ => heq.mp h, fun _ => WithTop.coe_lt_top _⟩
  · exact ⟨fun hlt => False.elim (lt_irrefl _ hlt), fun hp => False.elim (h (heq.mpr hp))⟩

theorem ltThreshold_lt_top_iff {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) :
    ltThreshold G < ⊤ ↔ EventuallyLtChrom G := by
  unfold ltThreshold
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => WithTop.coe_lt_top _⟩
  · exact ⟨fun hlt => False.elim (lt_irrefl _ hlt), fun hl => False.elim (h hl)⟩

theorem dpMin_lt_chrom_of_ltThreshold_le {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    {q : ℕ} (hq : ltThreshold G ≤ (q : ℕ∞)) :
    dpMin G q < chromCount G q := by
  have hfin : EventuallyLtChrom G := by
    rw [← ltThreshold_lt_top_iff]
    exact lt_of_le_of_lt hq (WithTop.coe_lt_top q)
  unfold ltThreshold at hq
  simp only [hfin, ↓reduceDIte] at hq
  have hle : Nat.find hfin ≤ q := by exact_mod_cast hq
  exact Nat.find_spec hfin q hle

theorem firstDropAfter_le_ltThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    (Q₀ : ℕ) (h : EventuallyLtChrom G) :
    firstDropAfter G Q₀ ≤ max (ltThreshold G) (Q₀ : ℕ∞) := by
  unfold ltThreshold
  simp only [h, ↓reduceDIte]
  let q₁ := max (Nat.find h) Q₀
  have hex : ∃ q : ℕ, Q₀ ≤ q ∧ dpMin G q < chromCount G q :=
    ⟨q₁, le_max_right _ _, Nat.find_spec h q₁ (le_max_left _ _)⟩
  unfold firstDropAfter
  simp only [hex, ↓reduceDIte]
  have hle : Nat.find hex ≤ q₁ := Nat.find_min' hex ⟨le_max_right _ _, Nat.find_spec h q₁ (le_max_left _ _)⟩
  have hmax : (q₁ : ℕ∞) = max (Nat.find h : ℕ∞) (Q₀ : ℕ∞) := by
    exact_mod_cast rfl
  rw [← hmax]
  exact_mod_cast hle

theorem eqThreshold_lt_top_iff_not_seeing_gen (R : RawPres) (g : Fin R.numGens) :
    eqThreshold (presGraph (extendPres R g)) < ⊤ ↔ ¬ HasFinActionSeeingGen R g := by
  rw [eqThreshold_lt_top_iff]
  have h := (dong_yang_problem2_reduction R g).2.2.2
  tauto

theorem polyThreshold_lt_top_iff_not_seeing_gen (R : RawPres) (g : Fin R.numGens) :
    polyThreshold (presGraph (extendPres R g)) < ⊤ ↔ ¬ HasFinActionSeeingGen R g := by
  rw [polyThreshold_lt_top_iff]
  have h := (dong_yang_problem2_reduction R g).1
  tauto

theorem ltThreshold_lt_top_iff_seeing_gen (R : RawPres) (g : Fin R.numGens) :
    ltThreshold (presGraph (extendPres R g)) < ⊤ ↔ HasFinActionSeeingGen R g := by
  rw [ltThreshold_lt_top_iff]
  exact (dong_yang_problem2_reduction R g).2.2.1.symm

def branch2Bound (R : RawPres) (g : Fin R.numGens) : ℕ :=
  let P := extendPres R g
  let G := presGraph P
  let n := Fintype.card (PresV P)
  let E := (edges G).card
  let T1 := 3 * 2 ^ E
  let T2 := 2 ^ E * (E * (2 * n + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r))
  max T1 T2 + 1

theorem dpMin_eq_chrom_of_branch2Bound (R : RawPres) (g : Fin R.numGens)
    (hnot : ¬ HasFinActionSeeingGen R g) {q : ℕ} (hq : branch2Bound R g ≤ q) :
    dpMin (presGraph (extendPres R g)) q = chromCount (presGraph (extendPres R g)) q := by
  let P := extendPres R g
  let G := presGraph P
  let n := Fintype.card (PresV P)
  let E := (edges G).card
  have hn10 : 10 ≤ n := by
    change 10 ≤ Fintype.card (PresV P)
    rw [card_presV]
    have hlong : 1 ≤ P.numLong := by simp [P, extendPres]
    omega
  have hn4 : 4 ≤ n := by omega
  have hn8 : 8 ≤ n := by omega
  apply le_antisymm
  · exact dpMin_le (canonicalCover G q)
  · obtain ⟨σ, hσ_eq⟩ := exists_minimizer G q
    rw [← hσ_eq]
    by_cases hfl : IsFlat G σ
    · obtain ⟨hact, _⟩ := gauge_eq_coverOfAction P σ hfl
      let ρ := actionOfCover P σ
      have hz1 : ρ none = 1 := by
        by_contra hne
        exact hnot ((exists_action_seeing_z_iff R g).mp ⟨q, ρ, hact, hne⟩)
      rw [dpCount_eq_coverOfAction P σ hfl]
      by_cases hall : ∀ i : Fin P.numLong, ρ (some i) = 1
      · have hρ1 : ρ = fun _ => 1 := by
          funext s
          cases s with
          | none => exact hz1
          | some i => exact hall i
        change chromCount G q ≤ dpCount (coverOfAction P ρ)
        rw [hρ1, coverOfAction_one_eq_canonical]
      · push Not at hall
        have hq_gt : 2 ^ (edges (presGraph P)).card *
            ((edges (presGraph P)).card * (2 * Fintype.card (PresV P) + 1) *
              (1 + ∑ r : Fin P.numRels, P.walkLen r)) < q := by
          change 2 ^ E * (E * (2 * n + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r)) < q
          have hb : branch2Bound R g =
              max (3 * 2 ^ E) (2 ^ E * (E * (2 * n + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r))) + 1 := rfl
          omega
        exact (branch2_of_rho_z_one P hn8 hact hz1 hall hq_gt).le
    · have hq_gt : 3 * 2 ^ (edges G).card < q := by
        change 3 * 2 ^ E < q
        have hb : branch2Bound R g =
            max (3 * 2 ^ E) (2 ^ E * (E * (2 * n + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r))) + 1 := rfl
        omega
      exact (uniform_nonflat_exclusion G (presGraph_isK4Free P) hn4
        (presGraph_chordlessSquares_card_le_one P) σ hfl hq_gt).le

theorem eqThreshold_branch2_le (R : RawPres) (g : Fin R.numGens)
    (hnot : ¬ HasFinActionSeeingGen R g) :
    eqThreshold (presGraph (extendPres R g)) ≤ (branch2Bound R g : ℕ∞) :=
  eqThreshold_le_of_forall _ _ (fun _ hq => dpMin_eq_chrom_of_branch2Bound R g hnot hq)

theorem ltThreshold_bound_decides_finAction (B : ℕ → ℕ)
    (hB : ∀ (R : RawPres) (g : Fin R.numGens),
      EventuallyLtChrom (presGraph (extendPres R g)) →
      ltThreshold (presGraph (extendPres R g)) ≤ (B (Fintype.card (PresV (extendPres R g))) : ℕ∞)) :
    ∀ (R : RawPres) (g : Fin R.numGens),
      let G := presGraph (extendPres R g)
      let qStar := max (B (Fintype.card (PresV (extendPres R g)))) (branch2Bound R g)
      HasFinActionSeeingGen R g ↔ dpMin G qStar < chromCount G qStar := by
  intro R g G qStar
  constructor
  · intro hsee
    have hlt : EventuallyLtChrom G := (dong_yang_problem2_reduction R g).2.2.1.mp hsee
    have hle : ltThreshold G ≤ (qStar : ℕ∞) := by
      calc ltThreshold G
          ≤ (B (Fintype.card (PresV (extendPres R g))) : ℕ∞) := hB R g hlt
        _ ≤ (qStar : ℕ∞) := by exact_mod_cast le_max_left _ _
    exact dpMin_lt_chrom_of_ltThreshold_le G hle
  · intro hdrop
    by_contra hnot
    have heq := dpMin_eq_chrom_of_branch2Bound R g hnot (q := qStar) (le_max_right _ _)
    exact (ne_of_lt hdrop) heq

theorem firstDrop_bound_decides_finAction (B : ℕ → ℕ)
    (hB : ∀ (R : RawPres) (g : Fin R.numGens),
      EventuallyLtChrom (presGraph (extendPres R g)) →
      firstDropAfter (presGraph (extendPres R g)) (branch2Bound R g) ≤
        (B (Fintype.card (PresV (extendPres R g))) : ℕ∞)) :
    ∀ (R : RawPres) (g : Fin R.numGens),
      let G := presGraph (extendPres R g)
      let Q₀ := branch2Bound R g
      let N₀ := B (Fintype.card (PresV (extendPres R g)))
      eqThreshold G < ⊤ ↔ ∀ q, Q₀ ≤ q → q ≤ N₀ → dpMin G q = chromCount G q := by
  intro R g G Q₀ N₀
  rw [eqThreshold_lt_top_iff_not_seeing_gen]
  constructor
  · intro hnot q hq _
    exact dpMin_eq_chrom_of_branch2Bound R g hnot hq
  · intro hall hsee
    have hlt : EventuallyLtChrom G := (dong_yang_problem2_reduction R g).2.2.1.mp hsee
    have hbound := hB R g hlt
    have hex : ∃ q : ℕ, Q₀ ≤ q ∧ dpMin G q < chromCount G q := by
      obtain ⟨M, hM⟩ := hlt
      exact ⟨max M Q₀, le_max_right _ _, hM _ (le_max_left _ _)⟩
    unfold firstDropAfter at hbound
    change (if h : ∃ q : ℕ, Q₀ ≤ q ∧ dpMin G q < chromCount G q then (Nat.find h : ℕ∞) else ⊤) ≤ (N₀ : ℕ∞) at hbound
    simp only [hex, ↓reduceDIte] at hbound
    have hle : Nat.find hex ≤ N₀ := by exact_mod_cast hbound
    obtain ⟨hq0, hdrop⟩ := Nat.find_spec hex
    exact (ne_of_lt hdrop) (hall (Nat.find hex) hq0 hle)

end
end DPThresholdBridge
