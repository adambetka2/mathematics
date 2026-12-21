import km_extremal

/-!
# Audit: Kaul–Mudrock Extremal DP-Covers Package

Asserts the clean public types of all main theorems and prints the foundational axioms of every
exported theorem in `km_extremal.lean`. Every exported theorem depends strictly on Lean 4's
standard logical foundations (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace KMExtremalAudit

open KMExtremal Finset

-- 1. Core Extremal-Cover & Gauge-Frame Engine
example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) (q : ℕ) :
    dpMinPartial G q = dpMin G q :=
  dpMinPartial_eq_dpMin G q

example {V : Type*} [Fintype V] {G : FinGraph V} {q : ℕ}
    (σ : Cover G q) (g : V → Equiv.Perm (Lab q)) :
    dpCount (gaugeTransform σ g) = dpCount σ :=
  dpCount_gaugeTransform σ g

example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) {q : ℕ} (σ : Cover G q) :
    (dpCount σ : ℝ) =
      ∑ A ∈ (edges G).powerset, (-1 : ℝ) ^ A.card * (N G σ A : ℝ) :=
  dpCount_eq_sum_powerset G σ

example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) (q : ℕ) :
    (chromCount G q : ℝ) =
      ∑ A ∈ (edges G).powerset, (-1 : ℝ) ^ A.card * (q : ℝ) ^ (comps A).card :=
  chromCount_eq_sum_powerset G q

-- 2. Kaul–Mudrock v1 Q8 / v2 Q9 & Sharp Girth-`g` Asymptotics
example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V)
    (hn : 3 ≤ Fintype.card V) {q : ℕ} (hq : 1 ≤ q) :
    (chromCount G q : ℝ) - (dpMin G q : ℝ) ≤
      (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - 3) :=
  kaul_mudrock_q9_asymptotic_bound G hn hq

example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) {g : ℕ}
    (hodd : Odd g) (hg3 : 3 ≤ g) (hgn : g ≤ Fintype.card V)
    (hg : HasNoCycleLt G g) {q : ℕ} (hq : 1 ≤ q) :
    (chromCount G q : ℝ) - (dpMin G q : ℝ) ≤
      (2 : ℝ) ^ (edges G).card * (q : ℝ) ^ (Fintype.card V - g) :=
  odd_girth_asymptotic_bound G hodd hg3 hgn hg hq

example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) {g : ℕ}
    (heven : Even g) (hg4 : 4 ≤ g) (hgn : g ≤ Fintype.card V)
    (hg : HasNoCycleLt G g) {cyc : Fin g → V} (hcyc : IsCycle G g cyc) {q : ℕ}
    (hq : 2 ^ (edges G).card < q) :
    dpMin G q < chromCount G q :=
  even_girth_dpMin_lt_chromCount G heven hg4 hgn hg hcyc hq

-- 3. Kaul–Mudrock v1 Q11 / v2 Q12: Cone Join Exactness & Unique Extremal Cover Rigidity
example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) {q : ℕ}
    (hq : 2 ^ (Fintype.card V + (edges G).card) ≤ q) :
    dpMin (coneJoin G) q = chromCount (coneJoin G) q :=
  kaul_mudrock_q12_cone_join_exact G hq

example {V : Type*} [Fintype V] [LinearOrder V] (G : FinGraph V) {q : ℕ}
    (hq : 2 ^ (Fintype.card V + (edges G).card) ≤ q)
    (σ : Cover (coneJoin G) q) (hnot : ¬ GaugeEquiv σ (canonicalCover (coneJoin G) q)) :
    chromCount (coneJoin G) q < dpCount σ :=
  kaul_mudrock_q12_unique_extremal G hq σ hnot

-- 4. Kaul–Mudrock v2 Q15: Disproof of Chromatic-Adherence via `G₁₀ = Θ(2, 3, 3, 4)`
example :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V) (G : FinGraph V) (m₀ : ℕ),
      0 < chromCount G m₀ ∧
      dpMin G m₀ = chromCount G m₀ ∧
      ∀ m ≥ m₀ + 1, dpMin G m < chromCount G m :=
  kaul_mudrock_q15_disproof

end KMExtremalAudit

-- 1. Core Extremal-Cover & Gauge-Frame Engine
#print axioms KMExtremal.dpMinPartial_eq_dpMin
#print axioms KMExtremal.dpCount_gaugeTransform
#print axioms KMExtremal.dpCount_eq_sum_powerset
#print axioms KMExtremal.chromCount_eq_sum_powerset
#print axioms KMExtremal.N_forest
#print axioms KMExtremal.N_triangle
#print axioms KMExtremal.pow_comps_sub_N_le_sum_edge_moved
#print axioms KMExtremal.pow_comps_sub_N_le_sum_tree_loops

-- 2. Kaul–Mudrock v1 Q8 / v2 Q9 & Sharp Girth-`g` Asymptotics
#print axioms KMExtremal.kaul_mudrock_q9_asymptotic_bound
#print axioms KMExtremal.odd_girth_asymptotic_bound
#print axioms KMExtremal.even_girth_strict_separation
#print axioms KMExtremal.even_girth_dpMin_lt_chromCount

-- 3. Kaul–Mudrock v1 Q11 / v2 Q12: Cone Join Exactness & Unique Extremal Cover Rigidity
#print axioms KMExtremal.coneJoin_dpCount_rigidity
#print axioms KMExtremal.kaul_mudrock_q12_cone_join_exact
#print axioms KMExtremal.kaul_mudrock_q12_unique_extremal
#print axioms KMExtremal.kaul_mudrock_q12_cone_join_gt_bound

-- 4. Kaul–Mudrock v2 Q15: Generalized Theta & Disproof of Chromatic-Adherence
#print axioms KMExtremal.pathDO_closed_int
#print axioms KMExtremal.card_pathProper
#print axioms KMExtremal.dpCount_theta4Cover
#print axioms KMExtremal.theta4_gauge_normalize
#print axioms KMExtremal.theta4_dpMin_eq
#print axioms KMExtremal.thetaF_2334_shift_lt
#print axioms KMExtremal.card_G10V
#print axioms KMExtremal.G10_has_five_cycle
#print axioms KMExtremal.chromCount_G10_two
#print axioms KMExtremal.chromCount_G10_three
#print axioms KMExtremal.dpMin_G10_three
#print axioms KMExtremal.chromCount_G10_four
#print axioms KMExtremal.dpMin_G10_four_le
#print axioms KMExtremal.dpMin_G10_lt_chromCount_of_ge_four
#print axioms KMExtremal.kaul_mudrock_q15_not_chromatic_adherent
#print axioms KMExtremal.kaul_mudrock_q15_disproof
#print axioms KMExtremal.G10_connected
#print axioms KMExtremal.kaul_mudrock_q15_disproof_connected
