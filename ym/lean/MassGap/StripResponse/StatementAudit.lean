import MassGap.StripResponse

noncomputable section
set_option autoImplicit false
open MeasureTheory Set Filter Topology Metric
open YMMassGap YMMassGap.Torus YMMassGap.StripResponse

section Abstract

example (T : Readings) : (∀ k, Continuous (T.r k)) ∧ (∀ k, T.r k 0 < 3/2000) ∧
    ∀ k b, T.r k b ≤ 3/2000 → T.r (k+1) b ≤ 1/2000 := ⟨T.cont,T.low,T.next⟩

example (T : Readings) {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (div : ¬ Summable fun k => 1/ρ k)
    (resp : ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
      (∀ z ∈ Icc x y, 1/2000 ≤ T.r k z ∧ T.r k z ≤ 3/2000) →
        T.r k y - T.r k x ≤ ρ k * (y-x))
    {b : ℝ} (hb : b ∈ Icc 0 B) : ∃ k, T.r k b ≤ 3/2000 := T.no_soft pos div resp hb

example (T : Readings) {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (resp : ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
      (∀ z ∈ Icc x y, 1/2000 ≤ T.r k z ∧ T.r k z ≤ 3/2000) →
        T.r k y - T.r k x ≤ ρ k * (y-x))
    (m : ℕ) (c : ℝ) (hc : 0 ≤ c) (hB : c ≤ B) (fail : 3/2000 ≤ T.r m c) :
    ∑ k ∈ Finset.range m, 1/ρ (k+1) ≤ 1000 * c := T.cost pos resp m c hc hB fail

example (T : Readings) {B : ℝ} : (∀ b ∈ Icc 0 B, ∃ k, T.r k b ≤ 3/2000) ↔
    ∃ Δ : ℕ → ℝ, (∀ k, 0 ≤ Δ k) ∧ (¬ Summable Δ) ∧
      ∀ k b δ, 0 ≤ b → 0 ≤ δ → δ ≤ Δ k → b + δ ≤ B → T.r k b ≤ 3/2000 →
        T.r (k+1) (b+δ) ≤ 3/2000 := T.absorbs_iff

example (T : Readings) {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (resp : ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
      (∀ z ∈ Icc x y, 1/2000 ≤ T.r k z ∧ T.r k z ≤ 3/2000) →
        T.r k y - T.r k x ≤ ρ k * (y-x))
    (k : ℕ) (b δ : ℝ) (hb : 0 ≤ b) (hδ : 0 ≤ δ) (small : δ ≤ 1/(1000 * ρ (k+1)))
    (hB : b + δ ≤ B) (pass : T.r k b ≤ 3/2000) : T.r (k+1) (b+δ) ≤ 3/2000 :=
  Readings.Corridor.absorbs T pos resp k b δ hb hδ small hB pass

example (T : Readings) {B : ℝ}
    (lip : ∀ k, ∃ C : ℝ, ∀ x y, 0 ≤ x → x ≤ y → y ≤ B → T.r k y - T.r k x ≤ C * (y-x)) :
    (∀ b ∈ Icc 0 B, ∃ k, T.r k b ≤ 3/2000) ↔
      ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
        ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
          (∀ z ∈ Icc x y, 1/2000 ≤ T.r k z ∧ T.r k z ≤ 3/2000) →
            T.r k y - T.r k x ≤ ρ k * (y-x) := T.corridor_iff lip

example (ρ : ℕ → ℝ) (pos : ∀ k, 0 < ρ k) (sum : Summable fun k => 1/ρ k) :
    ∃ T : Readings, ∃ c : ℝ, 0 < c ∧ (∀ k, 3/2000 < T.r k c) ∧
      (∀ k x y, x ≤ y → T.r k y - T.r k x ≤ ρ k * (y-x)) ∧
      ∀ b, 0 ≤ b → b < c → ∃ k, T.r k b ≤ 3/2000 :=
  let ⟨c,c0,soft,_,pass⟩ := sharp ρ pos sum
  ⟨ramp ρ pos,c,c0,soft,fun k _ _ h => ramp_response ρ pos k h,pass⟩

example (T : Readings) {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < T.r k c) :
    ∃ β, 0 < β ∧ β ≤ c ∧ (∀ k, 3/2000 < T.r k β) ∧
      ∀ b, 0 ≤ b → b < β → ∃ k, T.r k b ≤ 3/2000 := T.critical hc soft

example (T : Readings) {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < T.r k c) :
    ∃ x y : ℕ → ℝ, (∀ k, 0 < x k ∧ x k < y k ∧ y k ≤ x (k+1) ∧ y k ≤ c) ∧
      (∀ k, T.r (k+1) (x k) = 1/2000 ∧ T.r (k+1) (y k) = 3/2000) ∧
      (∀ k, ∀ z ∈ Icc (x k) (y k), 1/2000 ≤ T.r (k+1) z ∧ T.r (k+1) z ≤ 3/2000) ∧
      ∀ m, ∑ k ∈ Finset.range m, (y k - x k) ≤ c := T.crossings hc soft

end Abstract

section General
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

example (k : ℕ) (b : ℝ) : reading A ν k b =
    81 * Real.log (torus (A.at b) ν (2*(3*3^k)) (2*(3*3^k)) (2*(3*3^k)) (2*(3*3^k))) -
      Real.log (torus (A.at b) ν (2*(3*(3*3^k))) (2*(3*(3*3^k))) (2*(3*(3*3^k)))
        (2*(3*(3*3^k)))) := rfl

example (b : ℝ) {W ι : Type} [Fintype W] [Fintype ι] (u : ι → W → W) (U : W × ι → G) :
    energy (A.at b) u U = b * energy A u U := energy_at A b u U

example (k : ℕ) (b : ℝ) : (ofAction A ν).r k b = reading A ν k b := rfl

example (b : ℝ) : (∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t) ↔
    ∃ k, reading A ν k b ≤ 3/2000 := passes_iff A b

example {B : ℝ} : (∀ b ∈ Icc 0 B, ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t) ↔
    ∃ Δ : ℕ → ℝ, (∀ k, 0 ≤ Δ k) ∧ (¬ Summable Δ) ∧
      ∀ k b δ, 0 ≤ b → 0 ≤ δ → δ ≤ Δ k → b + δ ≤ B → reading A ν k b ≤ 3/2000 →
        reading A ν (k+1) (b+δ) ≤ 3/2000 := gauge_absorbs_iff A

example {B : ℝ} : (∀ b ∈ Icc 0 B, ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t) ↔
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
      ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
        (∀ z ∈ Icc x y, 1/2000 ≤ reading A ν k z ∧ reading A ν k z ≤ 3/2000) →
          reading A ν k y - reading A ν k x ≤ ρ k * (y-x) := gauge_corridor_iff A

example {M : ℝ} (hM : (∀ g, |A.E g| ≤ M) ∧ ∀ g, |A.link g| ≤ M) (k : ℕ) (x y : ℝ) :
    |reading A ν k x - reading A ν k y| ≤
      2 * (12 * M * ((2*(3*3^(k+1)) : ℕ):ℝ)^4) * |x-y| := reading_lipschitz A hM k x y

example (n : ℕ) (b : ℝ) : meanEnergy A ν n b =
    (∫ U, energy A (shift (2*n) (2*n) (2*n) (2*n)) U *
      Real.exp (-(b * energy A (shift (2*n) (2*n) (2*n) (2*n)) U)) ∂links ν _) /
      torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) := rfl

example (k : ℕ) (b : ℝ) : HasDerivAt (reading A ν k)
    (meanEnergy A ν (3*3^(k+1)) b - 81 * meanEnergy A ν (3*3^k) b) b := reading_deriv A k b

example {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k) (div : ¬ Summable fun k => 1/ρ k)
    (marginal : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (3*3^(k+1)) z - 81 * meanEnergy A ν (3*3^k) z ≤ ρ k)
    {b : ℝ} (hb : b ∈ Icc 0 B) : ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t :=
  energy_no_soft A pos div marginal hb

example {B : ℝ} : (∀ b ∈ Icc 0 B, ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t) ↔
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
      ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z → reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (3*3^(k+1)) z - 81 * meanEnergy A ν (3*3^k) z ≤ ρ k :=
  gauge_energy_iff A

example {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < reading A ν k c) :
    ∃ z : ℕ → ℝ, (∀ k, 0 < z k ∧ z k < z (k+1) ∧ z k < c) ∧
      (∀ k, 1/2000 ≤ reading A ν (k+1) (z k) ∧ reading A ν (k+1) (z k) ≤ 3/2000) ∧
      (∀ k, 0 < meanEnergy A ν (3*3^(k+2)) (z k) - 81 * meanEnergy A ν (3*3^(k+1)) (z k)) ∧
      ∀ m, ∑ k ∈ Finset.range m,
        1/(meanEnergy A ν (3*3^(k+2)) (z k) - 81 * meanEnergy A ν (3*3^(k+1)) (z k)) ≤
          1000 * c := soft_response A hc soft

example (n : ℕ) (z : ℂ) : partition (Action.none G) A ν n z =
    ∫ U, Complex.exp (-((energy (Action.none G) (shift (2*n) (2*n) (2*n) (2*n)) U : ℂ) +
      z * (energy A (shift (2*n) (2*n) (2*n) (2*n)) U : ℂ))) ∂links ν _ := rfl

example {W ι : Type} [Fintype W] [Fintype ι] (u : ι → W → W) (U : W × ι → G) :
    energy (Action.none G) u U = 0 := energy_none u U

example (n : ℕ) (z : ℂ) : ‖partition (Action.none G) A ν n z‖ ≤
    torus (A.at z.re) ν (2*n) (2*n) (2*n) (2*n) := partition_le_real A n z

example {k : ℕ} {b ρ a : ℝ} (hρ : 0 < ρ) (h₀ : 0 ≤ reading A ν k b)
    (free : ∀ z ∈ closedBall (b:ℂ) ρ, partition (Action.none G) A ν (3*3^(k+1)) z ≠ 0)
    (bound : ∀ z ∈ closedBall (b:ℂ) ρ, ‖partition (Action.none G) A ν (3*3^k) z‖^81 ≤
      a * ‖partition (Action.none G) A ν (3*3^(k+1)) z‖) :
    ∃ s, HasDerivAt (reading A ν k) s b ∧ s ≤ a/ρ := reading_slope A hρ h₀ free bound

example {B r a : ℝ} (hr : 0 < r) (ha : 0 < a)
    (h : ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (r/(k+1)),
        partition (Action.none G) A ν (3*3^(k+1)) z ≠ 0 ∧
          ‖partition (Action.none G) A ν (3*3^k) z‖^81 ≤
            a * ‖partition (Action.none G) A ν (3*3^(k+1)) z‖)
    {b : ℝ} (hb : b ∈ Icc 0 B) : ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t :=
  guarded_log A hr ha h hb

example {B δ : ℝ} {ρ : ℕ → ℝ} (f : ℂ → ℂ) (hδ : δ < 1)
    (h : ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (ρ k),
        ‖partition (Action.none G) A ν (3*3^k) z *
          Complex.exp (-(f z * ((3*3^k : ℕ):ℂ)^4)) - 1‖ ≤ δ ∧
        ‖partition (Action.none G) A ν (3*3^(k+1)) z *
          Complex.exp (-(f z * ((3*3^(k+1) : ℕ):ℂ)^4)) - 1‖ ≤ δ) :
    ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (ρ k),
        partition (Action.none G) A ν (3*3^(k+1)) z ≠ 0 ∧
          ‖partition (Action.none G) A ν (3*3^k) z‖^81 ≤
            (1+δ)^81/(1-δ) * ‖partition (Action.none G) A ν (3*3^(k+1)) z‖ :=
  guarded_of_normalized A f hδ h

example {M : ℝ} (M0 : 0 < M) (hM : (∀ g, |A.E g| ≤ M) ∧ ∀ g, |A.link g| ≤ M) (B : ℝ) :
    ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (1/(200 * (12 * M * ((2*(3*3^(k+1)) : ℕ):ℝ)^4))),
        partition (Action.none G) A ν (3*3^(k+1)) z ≠ 0 ∧
          ‖partition (Action.none G) A ν (3*3^k) z‖^81 ≤
            2 * ‖partition (Action.none G) A ν (3*3^(k+1)) z‖ := guarded_trivial A M0 hM B

example {B : ℝ} : (∀ b ∈ Icc 0 B, ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table (A.at b) ν) t) ↔
    ∃ ρ a : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (∀ k, 0 < a k) ∧ (¬ Summable fun k => ρ k / a k) ∧
      ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
        ∀ z ∈ closedBall (b:ℂ) (ρ k),
          partition (Action.none G) A ν (3*3^(k+1)) z ≠ 0 ∧
            ‖partition (Action.none G) A ν (3*3^k) z‖^81 ≤
              a k * ‖partition (Action.none G) A ν (3*3^(k+1)) z‖ := gauge_guard_iff A

end General

open ThermalBridge.Wilson in
example {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, 1/2000 < P (2*(3*3^k)) z → P (2*(3*3^k)) z ≤ 3/2000 →
      response (2*(3*3^k)) z ≤ C*(k+1)) {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ RigidityStep.Test (table ((su2 1).at b) su2Haar) t :=
  passes_gauge (su2 1) ((ofAction (su2 1) su2Haar).no_soft_log hC
    (su2_corridor (fun k => mul_nonneg hC.le (by positivity)) marginal) hb)

open ThermalBridge.Wilson in
example (k : ℕ) (z : ℝ) : 486 * ((2*(3*3^k) : ℕ):ℝ)^4 *
    (mean (2*(3*3^k)) z - mean (3*(2*(3*3^k))) z) =
    meanEnergy (su2 1) su2Haar (3*3^(k+1)) z - 81 * meanEnergy (su2 1) su2Haar (3*3^k) z :=
  su2_response k z

section Benchmark
open YMMassGap.StripResponse.Benchmark

example {c₀ Λ b M : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) (hb : 0 < b) (hM : 0 < M) :
    c₀ * Real.log (1 + Λ^2/M) = b ↔ M = Λ^2 / (Real.exp (b/c₀) - 1) := gap_iff hc hΛ hb hM

example {c₀ : ℝ} (hc : 0 < c₀) (Λ : ℝ) :
    Tendsto (fun b => Λ^2 / (Real.exp (b/c₀) - 1) * Real.exp (b/c₀)) atTop (𝓝 (Λ^2)) :=
  rate hc Λ

example (Λ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun c₀ => Λ^2 / (Real.exp (b/c₀) - 1)) (𝓝[>] 0) (𝓝 0) := flat_limit Λ hb

example {c₀ Λ : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) {b : ℂ} (hre : 0 < b.re)
    (him : |b.im| < Real.pi * c₀) :
    (Λ:ℂ)^2 / (Complex.exp (b/c₀) - 1) ∈ Complex.slitPlane := strip hc hΛ hre him

example {c₀ : ℝ} (hc : 0 < c₀) (Λ x : ℝ) :
    (Λ:ℂ)^2 / (Complex.exp (((x:ℂ) + ((Real.pi*c₀ : ℝ):ℂ) * Complex.I)/c₀) - 1) =
      ((-(Λ^2 / (Real.exp (x/c₀) + 1)) : ℝ) : ℂ) := edge hc Λ x

example : Real.pi * (1/(4*Real.pi)) = 1/4 := sphere_width

example (cA : ℝ) : 0 < Real.pi * (11 * cA / (48 * Real.pi^2)) ↔ 0 < cA := width_pos_iff cA

example : 4 * (Real.pi * (11 * 2 / (48 * Real.pi^2))) = 11 / (6*Real.pi) := su2_width

example {Λ b : ℝ} (hΛ : 0 < Λ) (hb : Λ^2 ≤ b) {M : ℝ} (hM : 0 < M) :
    Λ^2 - M * Real.log (1 + Λ^2/M) ≠ b := four_critical hΛ hb hM

example {C : ℝ} (hC : 1 ≤ C) {R : ℂ} (h : C * Real.log (2 + ‖R‖) ≤ R.re) :
    ‖1/(1 - Complex.exp (-R)) - 1‖ ≤ 2 * Real.exp (-R.re) := free_zone hC h

example : ¬ ∃ (K : ℝ) (m : ℕ), ∀ R : ℂ, 0 < R.re →
    ‖1/(1 - Complex.exp (-R)) - 1‖ ≤ K * (1 + ‖R‖)^m := free_edge

example (c₀ : ℝ) (k : ℕ) (b : ℝ) : (model c₀).r k b =
    3/2000 * Real.exp (1 - 3^(k+1) * Real.exp (-(b/(2*c₀)))) := rfl

example {c₀ : ℝ} (hc : 0 < c₀) (B : ℝ) : ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
    (∀ z ∈ Icc x y, 1/2000 ≤ (model c₀).r k z ∧ (model c₀).r k z ≤ 3/2000) →
      (model c₀).r k y - (model c₀).r k x ≤ 3/(4000*c₀) * (y-x) := model_corridor hc B

example {c₀ : ℝ} (hc : 0 < c₀) {b : ℝ} (hb : 0 ≤ b) {m : ℕ} (hm : 3*b/(4*c₀) < m) :
    (model c₀).r m b ≤ 3/2000 := model_passes hc hb hm

example (c₀ : ℝ) (k : ℕ) (b : ℝ) :
    (model c₀).r k b ≤ 3/2000 ↔ b/(2*c₀) ≤ (k+1) * Real.log 3 := model_exact c₀ k b

example {c₀ : ℝ} (hc : 0 < c₀) (B : ℝ) : ∀ k b δ, 0 ≤ b → 0 ≤ δ → δ ≤ 2 * c₀ * Real.log 3 →
    b + δ ≤ B → (model c₀).r k b ≤ 3/2000 → (model c₀).r (k+1) (b+δ) ≤ 3/2000 :=
  model_absorbs hc B

example (c₀ : ℝ) (k : ℕ) (z : ℂ) :
    ((((3:ℝ)^(k+1) : ℝ) : ℂ) * Complex.exp (-(z / ((2*c₀ : ℝ) : ℂ)))).re =
      3^(k+1) * Real.exp (-(z.re/(2*c₀))) * Real.cos (z.im/(2*c₀)) := csize_re c₀ k z

end Benchmark

section Endpoints
open YMMassGap.ContinuumTarget
attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group
  Final.borelGauge Final.borelSpace

variable (g : Gauge) {A : Torus.Action g.G}

example : Reached g A ↔ ∃ C : Torus.Calibration A (Torus.haar g.G),
    Tendsto C.b atTop atTop ∧
    (∀ c, 0 ≤ c → ∃ k, Torus.reading A (Torus.haar g.G) k c ≤ 3/2000) ∧
    ∀ {R : Reference g} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
      (hn : ∀ k, 3*Torus.rung k ≤ n k) {s τ : ℝ},
      Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
      ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125/98) / τ ≤ m := Iff.rfl

example (H : Torus.Sized A (Torus.haar g.G)) {Δ : ℝ → ℕ → ℝ} (nonneg : ∀ B k, 0 ≤ Δ B k)
    (div : ∀ B, ¬ Summable (Δ B))
    (h : ∀ B k b δ, 0 ≤ b → 0 ≤ δ → δ ≤ Δ B k → b + δ ≤ B →
      Torus.reading A (Torus.haar g.G) k b ≤ 3/2000 →
        Torus.reading A (Torus.haar g.G) (k+1) (b+δ) ≤ 3/2000) : Reached g A :=
  from_absorbs g H nonneg div h

example (H : Torus.Sized A (Torus.haar g.G)) {ρ : ℝ → ℕ → ℝ} (pos : ∀ B k, 0 < ρ B k)
    (div : ∀ B, ¬ Summable fun k => 1/ρ B k)
    (resp : ∀ B k x y, 0 ≤ x → x ≤ y → y ≤ B →
      (∀ z ∈ Icc x y, 1/2000 ≤ Torus.reading A (Torus.haar g.G) k z ∧
        Torus.reading A (Torus.haar g.G) k z ≤ 3/2000) →
      Torus.reading A (Torus.haar g.G) k y - Torus.reading A (Torus.haar g.G) k x ≤
        ρ B k * (y-x)) : Reached g A :=
  from_corridor g H pos div resp

example (H : Torus.Sized A (Torus.haar g.G)) {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (marginal : ∀ B k (z : ℝ), 0 ≤ z → z ≤ B →
      1/2000 < Torus.reading A (Torus.haar g.G) k z →
      Torus.reading A (Torus.haar g.G) k z ≤ 3/2000 →
        meanEnergy A (Torus.haar g.G) (3*3^(k+1)) z -
          81 * meanEnergy A (Torus.haar g.G) (3*3^k) z ≤ C B * (k+1)) : Reached g A :=
  from_energy g H hC marginal

example (H : Torus.Sized A (Torus.haar g.G)) {r a : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (ha : ∀ B, 0 < a B)
    (h : ∀ B k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < Torus.reading A (Torus.haar g.G) k b →
      Torus.reading A (Torus.haar g.G) k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (r B/(k+1)),
        Torus.partition (Torus.Action.none g.G) A (Torus.haar g.G) (3*3^(k+1)) z ≠ 0 ∧
          ‖Torus.partition (Torus.Action.none g.G) A (Torus.haar g.G) (3*3^k) z‖^81 ≤
            a B * ‖Torus.partition (Torus.Action.none g.G) A (Torus.haar g.G) (3*3^(k+1)) z‖) :
    Reached g A :=
  from_guard g H hr ha h

end Endpoints
