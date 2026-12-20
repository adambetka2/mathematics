module

public import gromov.curved.convergence.entries

@[expose] public section

/-! On a real coordinate space the image of the weighted series ring in
function germs is exactly the subring of real analytic germs. -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPowerSeries

namespace Gromov.Curved.Convergence

open Filter Topology

variable {n k d : ℕ} {a b : Multi n} {f g : Series n} {c : ℝ} {x y : Space n}

open scoped NNReal ENNReal

theorem recover_converges {p : Expansion n} (hp : 0 < p.radius) :
    Converges (recoverSeries p) := by
  obtain ⟨r,hr,hlt⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hr' : 0 < (r : ℝ) := NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hr)
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one
    (show (0 : ℝ) < r / (n + 1 : ℝ) by positivity) (show (2 : ℝ)⁻¹ < 1 by norm_num)
  have he : n * (2 : ℝ)⁻¹^k ≤ r := by
    have := (lt_div_iff₀ (by positivity)).mp hk
    nlinarith [show 0 ≤ (2 : ℝ)⁻¹^k by positivity]
  have hs := p.summable_norm_mul_pow hlt
  refine ⟨k,∑' d, ‖p d‖ * (r : ℝ)^d,?_⟩
  intro s
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ a ∈ s, Finsupp.degree a ∈ s.image Finsupp.degree from
      fun _ h => Finset.mem_image_of_mem _ h)]
  refine le_trans (Finset.sum_le_sum ?_) (hs.sum_le_tsum (s.image Finsupp.degree)
    (fun _ _ => by positivity))
  intro d _
  refine le_trans ?_ (group_bound p d he)
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun a ha => in_group.mpr (Finset.mem_filter.mp ha).2) (fun _ _ _ => mass_nonneg _ _ _)

theorem mem_of_analytic {u : Space n → ℝ} (h : AnalyticAt ℝ u x) :
    (↑u : Local x) ∈ (evaluate x).range := by
  obtain ⟨p,r,hr⟩ := h
  have hc := recover_converges (p := p) (hr.r_pos.trans_le hr.r_le)
  refine ⟨⟨recoverSeries p,hc⟩,Filter.Germ.coe_eq.mpr ?_⟩
  have ha : ∀ᶠ z in 𝓝 x, z-x ∈ Metric.eball 0 r := by
    have ht : Tendsto (fun z => z-x) (𝓝 x) (𝓝 0) := by
      have ht := ((continuousAt_id (x := x)).sub (continuousAt_const (y := x))).tendsto
      rw [Pi.sub_apply,id_eq,sub_self] at ht
      exact ht
    exact ht.eventually (Metric.eball_mem_nhds _ hr.r_pos)
  filter_upwards [abs_near hc x, ha] with z hz h'
  have hs := read_grouped hz.of_norm
  simp_rw [recover_group] at hs
  have hh := hr.hasSum h'
  rw [add_sub_cancel] at hh
  exact hs.unique hh

theorem analytic_iff {u : Space n → ℝ} :
    AnalyticAt ℝ u x ↔ (↑u : Local x) ∈ (evaluate x).range :=
  ⟨mem_of_analytic,analytic_of_mem⟩

/-- The subring consists of germs which have an analytic representative. -/
def analyticRing (x : Space n) : Subring (Local x) := (evaluate x).range

theorem mem_analyticRing {u : Local x} : u ∈ analyticRing x ↔
    ∃ f : Space n → ℝ, AnalyticAt ℝ f x ∧ ↑f = u := by
  constructor
  · intro h
    obtain ⟨f,rfl⟩ := (show u ∈ (evaluate x).range from h)
    exact ⟨_,analytic_read f.property x,rfl⟩
  · rintro ⟨f,h,rfl⟩
    exact mem_of_analytic h

instance analytic_noetherian (x : Space n) : IsNoetherianRing (analyticRing x) :=
  range_noetherian x

end Gromov.Curved.Convergence
