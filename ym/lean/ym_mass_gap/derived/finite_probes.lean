module

public import ym_mass_gap.derived.ratio
public import ym_mass_gap.derived.compact_samples

/-! A single scalar sequence built from finite lists of compact probes.
At time n take any prefix of length k(n) tending to infinity. Even sparse
upper bounds for this sum control the entire sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology Set YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- Every sample has positive weight. Normalization uses only the vacuum
and the norm, including when a centered word vanishes. -/
def weight (Ω : H) (v : ℕ → H) (j : ℕ) : ℝ :=
  (1/2 : ℝ)^j / (2 * (1 + ‖v j - inner ℂ Ω (v j) • Ω‖^2))

def reading (U : X → H ≃ₗᵢ[ℂ] H) (Ω : H) (v : ℕ → H) (k n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, weight Ω v j * signal U Ω (v j) n

variable (S : Sector H) (v : ℕ → H) {d : ℝ}

theorem signal_inner (x : H) (n : ℕ) :
    signal S.U S.Ω x n = (inner ℂ (S.center x) (S.T n (S.center x))).re := by
  rw [Translations.reconstruction _ cauchy_char S (Nat.cast_nonneg n)]
  rfl

private theorem term_nonneg (j n : ℕ) : 0 ≤ weight S.Ω v j * signal S.U S.Ω (v j) n := by
  rw [signal_inner S]
  exact mul_nonneg (by unfold weight; positivity) (S.nonneg _ (Nat.cast_nonneg _))

theorem reading_nonneg (k n : ℕ) : 0 ≤ reading S.U S.Ω v k n :=
  Finset.sum_nonneg fun j _ => term_nonneg S v j n

/-- All prefix lengths have the same upper bound. -/
theorem reading_le (h : d = 0 ∨ S.HasGap d) (k n : ℕ) :
    reading S.U S.Ω v k n ≤ Real.exp (-d * n) := by
  let a := Real.exp (-d * n)
  have ha : 0 < a := Real.exp_pos _
  have bound (j : ℕ) : signal S.U S.Ω (v j) n ≤ a * ‖S.center (v j)‖^2 := by
    rw [signal_inner S]
    apply S.decay_of_support _ (Nat.cast_nonneg _)
    rcases h with rfl | h
    · exact (S.cone _).mono fun _ hp => hp.1
    · exact h.2 _ (S.centered _)
  have term (j : ℕ) : weight S.Ω v j * signal S.U S.Ω (v j) n ≤ (1/2 : ℝ)^j * (a/2) := by
    refine (mul_le_mul_of_nonneg_left (bound j) (by unfold weight; positivity)).trans ?_
    change (1/2 : ℝ)^j / (2 * (1 + ‖S.center (v j)‖^2)) * _ ≤ _
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [show 0 ≤ (1/2 : ℝ)^j * a by positivity]
  refine (Finset.sum_le_sum (s := Finset.range k) fun j _ => term j).trans ?_
  rw [← Finset.sum_mul]
  exact (mul_le_mul_of_nonneg_right (sum_geometric_two_le k)
    (by positivity : 0 ≤ a/2)).trans_eq (by unfold a; ring)

variable {k : ℕ → ℕ} (ht : Dense (Submodule.span ℂ (range v) : Set H))
  (hk : Tendsto k atTop atTop)

include ht hk in
/-- Each fixed sample eventually occurs in every prefix. Positivity gives
it an individual decay bound with prefactor equal to its inverse weight. -/
theorem gap_iff_reading (hd : 0 < d) :
    S.HasGap d ↔ ∃ᶠ n : ℕ in atTop, reading S.U S.Ω v (k n) n ≤ Real.exp (-d * n) := by
  refine ⟨fun h => (Eventually.of_forall fun _ => reading_le S v (.inr h) _ _).frequently, ?_⟩
  intro small
  refine (S.gap_iff_total ht).mpr ⟨hd, ?_⟩
  rintro _ ⟨j,rfl⟩
  refine ⟨(weight S.Ω v j)⁻¹, fun R => ?_⟩
  obtain ⟨n, hn, hj, hR⟩ := (small.and_eventually ((hk.eventually (eventually_gt_atTop j)).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)))).exists
  refine ⟨n, hR, ?_⟩
  have hw : 0 < weight S.Ω v j := by unfold weight; positivity
  rw [← signal_inner, ← div_eq_mul_inv, le_div_iff₀ hw, mul_comm]
  exact (Finset.single_le_sum (f := fun i => weight S.Ω v i * signal S.U S.Ω (v i) n)
    (fun i _ => term_nonneg S v i n) (Finset.mem_range.mpr hj)).trans hn

end YMMassGap.ContinuumBridge
