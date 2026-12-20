import ym_mass_gap.holonomy

noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology YMMassGap YMMassGap.Holonomy
open YMMassGap.SU2
namespace HolonomyAudit

/-- On a unit physical torus, count elementary 01 faces close to -I. -/
def badCount {n : ℕ} [NeZero n] (δ : ℝ) (U : Config4 n n) : ℝ :=
  ∑ x ∈ slice n (0 : Fin n), if |normTrace (plaquetteHol4 U x 0 1) - (-1)| < δ then 1 else 0

def side (n : ℕ) := n+3

instance (n : ℕ) : NeZero (side n) := ⟨by unfold side; omega⟩

theorem mono : StrictMono side := fun _ _ h => Nat.add_lt_add_right h _

example (δ d : ℝ) (hδ : 0 < δ) (hd : 0 < d) :
    Tendsto (fun n => wilsonExpect4 (side n) (side n) (11/(3*π^2)*log (side n : ℝ)) (fun U =>
      if wilsonAction4 1 U ≤ 6*(Fintype.card (Site4 (side n) (side n)):ℝ)*(1-d) ∨
        badCount δ U ≤ exp (1/50*log (side n:ℝ)) then 1 else 0))
      atTop (𝓝 0) :=
  coexistence (L:=side) (T:=side) mono (b:=fun n => slope*log (side n:ℝ)) example_run
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => by unfold side; omega)
    (fun _ => 0) (fun _ => opp 1) hδ hd (by norm_num : (0:ℝ) < 1/50) concrete_exponent

/-- Physical growth and support are stated without holonomy predicates. -/
example {D : ℕ → ℕ} (hm : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 (11/(3*π^2)))) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], D n ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (F G : Config4 L T → ℝ),
      (Measurable F ∧ ∃ q : ℝ, ∀ U, |F U| ≤ q) →
      (Measurable G ∧ ∃ q : ℝ, ∀ U, |G U| ≤ q) →
      (∀ U, (∃ x ∈ slice L t, normTrace (plaquetteHol4 U x 0 1) < 0) → F U = 0) →
      (∀ U V, (∀ e : Link4 L T, e.1.2.2.2 ≠ t → U e = V e) → G U = G V) →
      wilsonCov4 L T (b n) F G ^ 2 ≤ exp (-exp (1/50*log (D n:ℝ))) *
        wilsonCov4 L T (b n) F F * wilsonCov4 L T (b n) G G :=
  positive_only hm run

example (p : Cover →+ (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3)) (hp : Function.Surjective p) :
    Nat.card {u : Links _ (ZMod 2) // Flat p u} * Nat.card (ZMod 2) =
      Nat.card (ZMod 2) ^ Nat.card (ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3) * Nat.card (ZMod 2) ^ 4 :=
  flat_card hp

example {q : ℝ} (hn : 0 ≤ q) {t : ℕ} (ht : 0 < t) :
    |ThermalBridge.defect (signTable q) t - 3*log 2| ≤ 5184*(t:ℝ)^4*q :=
  defect_error hn ht

example : 8*(11/(3*π^2))+1/50 < 3 := concrete_exponent

example {D : ℕ → ℕ} (hm : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 (11/(3*π^2)))) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], D n ≤ L → 2 ≤ T →
      exp (1/50*log (D n:ℝ)) ≤
        (log (wilsonPartition4 L T (b n)) -
          log (∫ U in {V : Config4 L T | ∀ x : Site4 L T, ∀ i j : Fin 4,
              i < j → 0 ≤ normTrace (plaquetteHol4 V x i j)},
            wilsonWeight4 (b n) U ∂configHaar4 L T)) / T :=
  restriction_cost hm run

end HolonomyAudit
