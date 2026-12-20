module

public import ym_mass_gap.derived.finite_probes
public import ym_mass_gap.derived.root_limit

/-! Extract the exact sharp mass from the roots of finite weighted sums.
Neither a known spectral edge nor a genericity assumption enters the data. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Set YMMassGap.ContinuumTarget
namespace YMMassGap.ContinuumBridge

variable {g : Gauge} {R : Reference g} (Q : Theory R) (v : ℕ → Q.H)
  (ht : Dense (Submodule.span ℂ (range v) : Set Q.H))
  {k : ℕ → ℕ} (hk : Tendsto k atTop atTop)

include ht hk

/-- The gapless value of the limit is one. The result holds for every
total list, every ordering and arbitrarily slow growth of prefix length. -/
theorem reading_limit :
    ∃ m : ℝ, (m = 0 ∧ ¬ Q.Massive ∨ Final.AtMass Q m) ∧
      Tendsto (fun n : ℕ => reading Q.sector.U Q.sector.Ω v (k n) n ^ (n : ℝ)⁻¹)
        atTop (𝓝 (Real.exp (-m))) := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 0 ∧ ¬ Q.Massive ∨ Final.AtMass Q m := by
    by_cases h : Q.Massive
    · obtain ⟨m,hm,_⟩ := (Final.unique_mass Q).mp h
      exact ⟨m, Or.inr hm⟩
    exact ⟨0, Or.inl ⟨rfl,h⟩⟩
  have hedge : m = 0 ∨ Q.sector.HasGap m :=
    hm.imp And.left (fun h => Q.sector.gap_iff_open.mpr ⟨h.1,h.2.1⟩)
  refine ⟨m, hm, root_limit _ (fun n => reading_nonneg Q.sector v _ n) m
    (fun n => reading_le Q.sector v hedge _ n) ?_⟩
  intro d hd
  have pos := (hedge.elim (fun h => h.ge) (fun h => h.1.le)).trans_lt hd
  have no : ¬ Q.sector.HasGap d := by
    intro h
    rcases hm with hm | hm
    · exact hm.2 (Q.massive_iff.mpr ⟨_,h⟩)
    exact hd.not_ge (((Final.sharp_iff Q).mp hm).2.1 (Q.sector.gap_iff_open.mp h))
  simpa only [gap_iff_reading Q.sector v ht hk pos, not_frequently, not_le] using no

theorem atMass_iff_reading {m : ℝ} (hm : 0 < m) :
    Final.AtMass Q m ↔
      Tendsto (fun n : ℕ => reading Q.sector.U Q.sector.Ω v (k n) n ^ (n : ℝ)⁻¹)
        atTop (𝓝 (Real.exp (-m))) := by
  obtain ⟨a, ha, lim⟩ := reading_limit Q v ht hk
  constructor
  · intro h
    have mass := (Final.unique_mass Q).mp (Q.massive_iff.mpr
      ⟨m,Q.sector.gap_iff_open.mpr ⟨hm,h.2.1⟩⟩)
    have h' := ha.resolve_left fun z => z.2 ((Final.unique_mass Q).mpr mass)
    rwa [mass.unique h h']
  · intro h
    have eq : a = m := neg_injective (Real.exp_injective (tendsto_nhds_unique lim h))
    subst a
    exact ha.resolve_left fun z => hm.ne' z.1

theorem massive_iff_reading :
    Q.Massive ↔ ¬ Tendsto (fun n : ℕ =>
      reading Q.sector.U Q.sector.Ω v (k n) n ^ (n : ℝ)⁻¹) atTop (𝓝 1) := by
  obtain ⟨a, ha, lim⟩ := reading_limit Q v ht hk
  rcases ha with ⟨rfl,h⟩ | h
  · simp [h] at lim ⊢
    exact lim
  · refine iff_of_true (Q.massive_iff.mpr ⟨a,Q.sector.gap_iff_open.mpr ⟨h.1,h.2.1⟩⟩) ?_
    exact fun h1 => (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr h.1)).ne
      (tendsto_nhds_unique lim h1)

end YMMassGap.ContinuumBridge
