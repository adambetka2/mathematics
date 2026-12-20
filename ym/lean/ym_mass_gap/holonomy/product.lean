module

public import ym_mass_gap.holonomy.wilson
public import ym_mass_gap.torus.couplings

/-! The same lattice law can retain all moments of one factor while the
thermal test fails on every bounded physical scale. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open YMMassGap.Torus YMMassGap.ThermalBridge
open MeasureTheory Real Filter Topology
namespace YMMassGap.Holonomy

variable {G K : Type} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]

def product (a : Action G) (b : Action K) : Action (G × K) where
  E g := a.E g.1 + b.E g.2
  cont := (a.cont.comp continuous_fst).add (b.cont.comp continuous_snd)
  cyc x y := by simp only [Prod.fst_mul, Prod.snd_mul, a.cyc x.1 y.1, b.cyc x.2 y.2]
  inv x := by simp [a.inv, b.inv]
  one := by simp [a.one, b.one]
  link g := a.link g.1 + b.link g.2
  link_cont := (a.link_cont.comp continuous_fst).add (b.link_cont.comp continuous_snd)
  link_inv x := by simp [a.link_inv, b.link_inv]

variable {W : Type} [Fintype W] (a : Action G) (b : Action K)
    (u : Axis → W → W)

theorem energy_product (U : W × Axis → G × K) :
    energy (product a b) u U =
      energy a u (Prod.fst ∘ U) + energy b u (Prod.snd ∘ U) := by
  simp only [energy, product, hol, Function.comp_apply, Prod.fst_mul, Prod.snd_mul,
    Prod.fst_inv, Prod.snd_inv, Finset.sum_add_distrib]
  ring

variable [MeasurableSpace G] [MeasurableSpace K] (ν : Measure G) (μ : Measure K)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]

theorem weighted_product (F : (W × Axis → G) → ℝ) :
    (∫ U, F (Prod.fst ∘ U) * exp (-energy (product a b) u U)
      ∂links (ν.prod μ) (W × Axis)) =
    (∫ V, F V * exp (-energy a u V) ∂links ν (W × Axis)) * part b μ u := by
  let f := fun V => F V * exp (-energy a u V)
  let g := fun Y => exp (-energy b u Y)
  let h := measurePreserving_arrowProdEquivProdArrow G K (W × Axis)
    (fun _ => ν) (fun _ => μ)
  calc
    _ = ∫ U, f (Prod.fst ∘ U) * g (Prod.snd ∘ U) ∂links (ν.prod μ) (W × Axis) := by
      apply integral_congr_ae
      filter_upwards with U
      rw [energy_product, neg_add, exp_add, ← mul_assoc]
    _ = ∫ z, f z.1 * g z.2 ∂(links ν (W × Axis)).prod (links μ (W × Axis)) :=
      h.integral_comp' (fun z => f z.1 * g z.2)
    _ = _ := integral_prod_mul f g

theorem part_product :
    part (product a b) (ν.prod μ) u = part a ν u * part b μ u := by
  simpa only [one_mul, part] using weighted_product a b u ν μ (fun _ => 1)

/-- No limit, volume estimate or translation symmetry is needed.
All normalized observables of the original links are unchanged. -/
theorem observable (F : (W × Axis → G) → ℝ) (hb : part b μ u ≠ 0) :
    (∫ U, F (Prod.fst ∘ U) * exp (-energy (product a b) u U)
      ∂links (ν.prod μ) (W × Axis)) / part (product a b) (ν.prod μ) u =
    (∫ V, F V * exp (-energy a u V) ∂links ν (W × Axis)) / part a ν u := by
  rw [weighted_product, part_product, mul_div_mul_right _ _ hb]

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G] [BorelSpace G]

theorem table_factor (r : ℝ) {i j k t : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (ht : 0 < t) :
    table (product a (bitAction r)) (ν.prod fair) i j k t =
      (table a ν + signTable (exp (-r))) i j k t := by
  have pos : 0 < torus (bitAction r) fair (2*i) (2*j) (2*k) (2*t) := by
    let _ : NeZero (2*i) := ⟨by omega⟩
    let _ : NeZero (2*j) := ⟨by omega⟩
    let _ : NeZero (2*k) := ⟨by omega⟩
    let _ : NeZero (2*t) := ⟨by omega⟩
    rw [torus_sign]
    exact lt_of_lt_of_le (by unfold flatZ; positivity)
      (sign_bounds (box_surj (2*i) (2*j) (2*k) (2*t)) (exp_pos _).le).1
  have hp := torus_pos (ν:=ν) a (2*i) (2*j) (2*k) (2*t)
  simp only [Pi.add_apply, ← table_sign r hi hj hk ht, table, torus]
  rw [part_product]
  exact log_mul hp.ne' pos.ne'

variable [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

/-- Every base action in the compact lattice library is allowed. -/
theorem no_product_thermal {D : ℕ → ℕ} (a : ℕ → ℕ → Action G) (b : ℕ → ℕ → ℝ)
    (small : ∀ p, Tendsto (fun n => (D n:ℝ)^4 * exp (-b p n)) atTop (𝓝 0)) :
    thermal D (fun p n => table (product (a p n) (bitAction (b p n))) (ν.prod fair)) = ∅ := by
  let Z : Run := fun p n => table (a p n) ν
  let w := fun p n => exp (-b p n)
  have law : Transfer Z := Eventually.of_forall fun _ => Eventually.of_forall fun _ =>
    exists_tori _
  have bad := no_thermal (D:=D) (w:=w) law (fun _ _ => (exp_pos _).le) small
  apply Set.eq_empty_of_forall_notMem
  rintro h ⟨hh,hpass⟩
  suffices h ∈ thermal D (withSign Z w) by rw [bad] at this; exact this
  refine ⟨hh, ?_⟩
  filter_upwards [hpass] with p hp
  apply hp.mono
  rintro n ⟨t,ht,hu,test⟩
  refine ⟨t,ht,hu,?_⟩
  have h3 : 0 < 3*t := by omega
  unfold defect at test
  rw [table_factor _ ν _ h3 h3 h3 (show 0 < t by omega),
      table_factor _ ν _ h3 h3 h3 (show 0 < 2*t by omega)] at test
  exact test

end YMMassGap.Holonomy
