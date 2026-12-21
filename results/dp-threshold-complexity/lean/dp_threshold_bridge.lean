import dp_undecidability

/-!
# Complexity and Uncomputability of DP Color Function Thresholds (Direct Bridge to `dp_undecidability`)

Connects directly to `DPUndecidability.dong_yang_problem2_reduction` and the explicit Branch-2
analytic estimates in `results/dong-yang-dp-undecidability/lean/dp_undecidability/undecidability.lean`
to prove unconditional theorems on the exact thresholds:

* `eqThreshold G : ℕ∞` — the exact equality threshold `N(G) = inf { Q₀ | ∀ q ≥ Q₀, P_DP(G, q) = P(G, q) }`,
* `polyThreshold G : ℕ∞` — the eventual-polynomiality threshold `N_poly(G)`,
* `ltThreshold G : ℕ∞` — the eventual strict-separation threshold `N_<(G) = inf { Q₀ | ∀ q ≥ Q₀, P_DP(G, q) < P(G, q) }`,
* `firstDropAfter G Q₀ : ℕ∞` — the first palette size `q ≥ Q₀` where `P_DP(G, q) < P(G, q)`.

## Main Unconditional Theorems

1. `eqThreshold_lt_top_iff_not_seeing_gen` & `polyThreshold_lt_top_iff_not_seeing_gen`:
   For every finite group presentation `R` and marked generator `g`,
   `N(G(R, g)) < ∞  ↔  N_poly(G(R, g)) < ∞  ↔  ¬ HasFinActionSeeingGen R g`.
   Combined with Bridson–Wilton Theorem A, deciding `N(G) < ∞` or `N_poly(G) < ∞` is undecidable
   (`Π₁⁰`-hard).
2. `eqThreshold_branch2_le`:
   Whenever `¬ HasFinActionSeeingGen R g`, `N(G(R, g))` satisfies the explicit elementary upper bound
   `N(G(R, g)) ≤ branch2Bound R g = max (3 * 2^E) (2^E * (E * (2n + 1) * (1 + ∑_r walkLen r))) + 1`.
3. `ltThreshold_bound_decides_finAction`:
   For ANY function `B : ℕ → ℕ` upper-bounding `N_<(G)` on graphs with `EventuallyLtChrom G`,
   at the single explicit integer `q_* = max (B |V(G(R, g))|) (branch2Bound R g)` we have
   `HasFinActionSeeingGen R g ↔ dpMin (G(R, g)) q_* < chromCount (G(R, g)) q_*`.
   Hence NO computable function of `|V(G)|` can upper-bound `N_<(G)` (Busy-Beaver / uncomputable
   threshold growth).
4. `firstDrop_bound_decides_finAction`:
   Even the FIRST strict drop `firstDropAfter G (branch2Bound R g)` grows faster than every
   computable function of `|V(G)|`; no computable test horizon `B(|V(G)|)` can certify `N(G) < ∞`
   by verifying `P_DP(G, q) = P(G, q)` for all `q ≤ B(|V(G)|)`.
-/

namespace DPThresholdBridge

open DPUndecidability Finset
open scoped Classical
noncomputable section

/-- Exact equality threshold `N(G) = inf { Q₀ ∈ ℕ | ∀ q ≥ Q₀, dpMin G q = chromCount G q }`,
taking value `⊤` iff `¬ EventuallyEqChrom G`. -/
def eqThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) : ℕ∞ :=
  if h : EventuallyEqChrom G then (Nat.find h : ℕ∞) else ⊤

/-- Exact eventual-polynomiality threshold `N_poly(G)`, taking value `⊤` iff `dpMin G` is not
eventually equal to any real polynomial. -/
def polyThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) : ℕ∞ :=
  if h : ∃ Q₀ : ℕ, ∃ P : Polynomial ℝ, ∀ q, Q₀ ≤ q → (dpMin G q : ℝ) = P.eval (q : ℝ) then
    (Nat.find h : ℕ∞)
  else ⊤

/-- Exact strict-inequality threshold `N_<(G) = inf { Q₀ ∈ ℕ | ∀ q ≥ Q₀, dpMin G q < chromCount G q }`,
taking value `⊤` iff `¬ EventuallyLtChrom G`. -/
def ltThreshold {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) : ℕ∞ :=
  if h : EventuallyLtChrom G then (Nat.find h : ℕ∞) else ⊤

/-- First palette size `q ≥ Q₀` witnessing strict separation `dpMin G q < chromCount G q`,
taking value `⊤` iff `dpMin G q = chromCount G q` for all `q ≥ Q₀`. -/
def firstDropAfter {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) (Q₀ : ℕ) : ℕ∞ :=
  if h : ∃ q : ℕ, Q₀ ≤ q ∧ dpMin G q < chromCount G q then (Nat.find h : ℕ∞) else ⊤

/-! ## Section 1: Basic threshold characterizations -/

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

/-! ## Section 2: Undecidability Reductions for `eqThreshold`, `polyThreshold`, and `ltThreshold` -/

/-- **Undecidability of `N(G) < ∞` (`Π₁⁰`-hardness reduction):**
`eqThreshold (presGraph (extendPres R g)) < ⊤ ↔ ¬ HasFinActionSeeingGen R g`. -/
theorem eqThreshold_lt_top_iff_not_seeing_gen (R : RawPres) (g : Fin R.numGens) :
    eqThreshold (presGraph (extendPres R g)) < ⊤ ↔ ¬ HasFinActionSeeingGen R g := by
  rw [eqThreshold_lt_top_iff]
  have h := (dong_yang_problem2_reduction R g).2.2.2
  tauto

/-- **Undecidability of `N_poly(G) < ∞` (`Π₁⁰`-hardness reduction):**
`polyThreshold (presGraph (extendPres R g)) < ⊤ ↔ ¬ HasFinActionSeeingGen R g`. -/
theorem polyThreshold_lt_top_iff_not_seeing_gen (R : RawPres) (g : Fin R.numGens) :
    polyThreshold (presGraph (extendPres R g)) < ⊤ ↔ ¬ HasFinActionSeeingGen R g := by
  rw [polyThreshold_lt_top_iff]
  have h := (dong_yang_problem2_reduction R g).1
  tauto

/-- **Undecidability of `N_<(G) < ∞` (`Σ₁⁰`-hardness reduction):**
`ltThreshold (presGraph (extendPres R g)) < ⊤ ↔ HasFinActionSeeingGen R g`. -/
theorem ltThreshold_lt_top_iff_seeing_gen (R : RawPres) (g : Fin R.numGens) :
    ltThreshold (presGraph (extendPres R g)) < ⊤ ↔ HasFinActionSeeingGen R g := by
  rw [ltThreshold_lt_top_iff]
  exact (dong_yang_problem2_reduction R g).2.2.1.symm

/-! ## Section 3: Explicit Elementary Upper Bound in Branch 2 & Busy-Beaver Growth of `N_<(G)` -/

/-- Explicit elementary computable upper bound on `N(G(R, g))` in Branch 2
(`¬ HasFinActionSeeingGen R g`), directly matching `branch2_of_not_seeing_gen`. -/
def branch2Bound (R : RawPres) (g : Fin R.numGens) : ℕ :=
  let P := extendPres R g
  let G := presGraph P
  let n := Fintype.card (PresV P)
  let E := (edges G).card
  let T1 := 3 * 2 ^ E
  let T2 := 2 ^ E * (E * (2 * n + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r))
  max T1 T2 + 1

/-- **Explicit Branch-2 Threshold Theorem:**
Whenever `¬ HasFinActionSeeingGen R g`, equality `dpMin G q = chromCount G q` holds for EVERY
`q ≥ branch2Bound R g`, so `eqThreshold (G(R, g)) ≤ branch2Bound R g`. -/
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

/-- **Uncomputable / Busy-Beaver Growth of `ltThreshold` (`N_<(G)`):**
If ANY function `B : ℕ → ℕ` upper-bounds `ltThreshold G` on the presentation-graph family
whenever `EventuallyLtChrom G`, then for EVERY finite presentation `(R, g)`, evaluating the
single finite comparison `dpMin G q_* < chromCount G q_*` at the explicit palette size
`q_* = max (B |V(G(R, g))|) (branch2Bound R g)` decides `HasFinActionSeeingGen R g`!
Since `HasFinActionSeeingGen` is undecidable (Bridson–Wilton Theorem A), NO computable function
`B(|V(G)|)` can upper-bound `N_<(G)`. -/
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

/-- **No Computable Bounded Certification of `N(G) < ∞` (`firstDrop_bound_decides_finAction`):**
Even if `B : ℕ → ℕ` only upper-bounds the FIRST strict drop `firstDropAfter G (branch2Bound R g)`
(rather than the full eventual threshold `N_<(G)`), checking `dpMin G q = chromCount G q` over
the finite interval `branch2Bound R g ≤ q ≤ B |V(G)|` decides `¬ HasFinActionSeeingGen R g`
(equivalently, `N(G(R, g)) < ∞`)! Thus no computable verification horizon `B(|V(G)|)` can certify
`N(G) < ∞` from finite evaluations of `P_DP(G, q)`. -/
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
