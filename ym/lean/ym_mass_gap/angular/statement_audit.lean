import ym_mass_gap.angular

noncomputable section
set_option autoImplicit false
open MeasureTheory Real Filter Topology YMMassGap YMMassGap.SU2
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.Holonomy YMMassGap.Angular
namespace AngularAudit

/-- Arbitrary weights and an arbitrary measurable bounded predictor.
Spell out the active links, actual traces, square and normalization. -/
example {D : ℕ → ℕ} (hm : StrictMono D) {b : ℕ → ℝ}
    (run : Tendsto (fun n => b n / log (D n:ℝ)) atTop (𝓝 (11/(3*π^2))))
    (M : ℝ) :
    ∀ᶠ n in atTop, ∀ {L T : ℕ} [NeZero L] [NeZero T], 3 ≤ L → 2 ≤ T →
      ∀ (t : Fin T) (C : Site4 L T → Config4 L T → ℝ) (G : Config4 L T → ℝ),
      (∀ x ∈ slice L t, Measurable (C x) ∧ ∃ q, ∀ U, |C x U| ≤ q) →
      (∀ x ∈ slice L t, ∀ y : Site4 L T, y.2.2.2 = t →
        ∀ g U, C x (singleLinkMul (y,0) g U) = C x U) →
      (Measurable G ∧ ∃ q, ∀ U, |G U| ≤ q) →
      (∀ U V, (∀ e : Link4 L T, e.1.2.2.2 ≠ t → U e = V e) → G U = G V) →
      1 ≤ ∑ x ∈ slice L t, wilsonExpect4 L T (b n) (fun U => (C x U)^2) →
      M < (D n:ℝ) * wilsonExpect4 L T (b n)
        (fun U => ((∑ x ∈ slice L t, C x U * normTrace (plaquetteHol4 U x 0 1)) - G U)^2) := by
  filter_upwards [plane_obstruction hm run M] with n p
  intro L T _ _ hL hT t C G obs blind hg out H
  simp only [sq] at H
  refine p hL hT t C G obs ?_ hg ?_ H
  · intro x hx e he
    obtain ⟨y,u⟩ := e
    obtain ⟨h,rfl⟩ := (Finset.mem_filter.mp he).2
    exact blind x hx y h
  · intro e he
    apply off_time
    rw [(Finset.mem_filter.mp he).2.1]
    exact out

/-- Degree-free test on the full Wilson path space. -/
example {L T : ℕ} [NeZero L] [NeZero T] (hL : 2 ≤ L) (hT : 2 ≤ T)
    {s : Finset (Link4 L T)} (hs : Separate s) {g : Link4 L T → SU2}
    {a b : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hc : ∀ e ∈ s, 2 * (1 - normTrace (g e)) ≤ a^2)
    {F G : Config4 L T → ℝ} (hf : Observable F) (hg : Observable G)
    (out : ∀ e ∈ s, Blind e G) :
    total b s g F ^ 2 ≤ wilsonExpect4 L T b (fun U => (F U - G U)^2) *
      (4 * exp (6*a*b) * total b s g F +
        ∑ e ∈ s, ∑ j ∈ s.erase e,
          wilsonExpect4 L T b (fun U =>
           ((F (singleLinkMul e (g e) (singleLinkMul j (g j) U)) - F (singleLinkMul j (g j) U))
             - (F (singleLinkMul e (g e) U) - F U))^2)) :=
  hs.mixed_bound hL hT hb ha hc hf hg out

end AngularAudit
