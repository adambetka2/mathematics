> Historical integration record. Use the [current catalogue](../../../ym/README.md) and [check registry](../../../checks/targets.tsv) for active paths and commands.

# strip-response: PR contract

Agent 1 of the parallel campaign. Base commit `2ff9a74`.

## Status

Nothing in this module proves a mass gap for a non-abelian gauge theory, and
nothing in it proves the Clay problem. The estimate which the ladder argument
needs is still open. What the module does:

1. It replaces the open estimate by four statements and proves that each of
   them is **equivalent** to a gap at every coupling of an interval `[0,B]`,
   for every compact gauge group and every action. So none of the four hides
   an assumption and none is stronger than necessary. Proving one of them for
   every `B` is exactly the statement that the calibrated couplings tend to
   infinity.
2. It proves the full implication from each of the four down to
   `∀ c ≥ 0, ∃ k, reading A ν k c ≤ 3/2000`, and to an endpoint of the shape of
   `Final.from_calibration` in which the calibrated couplings tend to infinity.
3. It proves what holds without any input: the response is a difference of
   mean energies, it is at most of the order of the volume, and the partition
   function is controlled in discs whose radius is the inverse volume.
4. It proves what a failure must look like. A soft coupling has a least one
   below it, and it carries one crossing of the corridor for every block, with
   summable lengths.
5. It fixes the calibration on a solvable model and on two model controls.

Every statement in items 1 to 4 holds for abelian groups as well. This is
deliberate. See "Where the group has to enter".

## Files

Only these files were created. No existing file was edited.

| File | Content |
|---|---|
| `ym/lean/ym_mass_gap/strip_response.lean` | root module |
| `strip_response/corridor.lean` | `Readings`, the corridor criterion, the comparison of two scales, sharpness |
| `strip_response/energy.lean` | the response as a difference of mean energies, SU(2) |
| `strip_response/critical.lean` | exactness of the criteria, the least soft coupling, corridor crossings |
| `strip_response/guard.lean` | complex couplings: Cauchy estimate, guard, bounds without input |
| `strip_response/benchmark.lean` | solvable gap equation: strip, edge, rate, controls |
| `strip_response/control.lean` | positive control built on the benchmark, strip and sizes |
| `strip_response/endpoint.lean` | endpoints in the shape of `Final.from_calibration` |
| `strip_response/audit.lean` | 86 theorem roots |
| `strip_response/statement_audit.lean` | the main statements with definitions unfolded |

## Verification

```sh
./checks/run.sh ym_mass_gap.strip_response ym/lean/ym_mass_gap/strip_response here
```

Result on the final tree: exit 0. The build has no warning from this module.
`statement_audit.lean` and `audit.lean` pass with `-DwarningAsError=true`. All
86 theorem roots depend on `propext`, `Classical.choice` and `Quot.sound`
only. The export has 57236 declarations and all 4 kernels of `lake check
--paranoid` accept it (Lean paranoid, con-leche, con-ron, Lean default).

Line for `checks/targets.tsv` (tab separated, not added by this agent):

```
strip-response	ym_mass_gap.strip_response	ym/lean/ym_mass_gap/strip_response	here
```

There is no `sorry`, `admit`, `axiom`, `native_decide` or `unsafe` in the
module, and no option other than `autoImplicit false`.

## Notation

`rung k = 3·3^k`. `reading A ν k b` is the pressure
`81 log Z(L) - log Z(3L)` of the action `b·A` on the symmetric tori with
`L = 2·rung k` and `3L` links per side (`Torus.reading`). A block **passes** at
`b` if `reading A ν k b ≤ 3/2000`. A coupling is **soft** if no block passes.
The **corridor** of block `k` is the set of couplings with
`1/2000 ≤ reading ≤ 3/2000`.

`Readings` (in `corridor.lean`) keeps the three facts which the repository
already proves for every compact group:

```lean
structure Readings where
  r : ℕ → ℝ → ℝ
  cont : ∀ k, Continuous (r k)
  low : ∀ k, r k 0 < 3/2000
  next : ∀ k b, r k b ≤ 3/2000 → r (k+1) b ≤ 1/2000

def ofAction (A : Action G) (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant]
    [ν.IsOpenPosMeasure] : Readings          -- r := reading A ν
```

All names below are in the namespace `YMMassGap.StripResponse`. Hypotheses and
conclusions are copied from the sources. Implicit binders such as `{B : ℝ}`,
`{ρ a Δ : ℕ → ℝ}` and `{C r M δ : ℝ}` are omitted in the shorter listings. The
gauge statements are in a section with the variables

```lean
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)
```

`statement_audit.lean` restates the main ones with all definitions unfolded.

## The four forms of the open estimate

```lean
-- (1) Comparison of two scales. No derivative, no regularity.
def Readings.Absorbs (B : ℝ) (Δ : ℕ → ℝ) : Prop :=
  ∀ k b δ, 0 ≤ b → 0 ≤ δ → δ ≤ Δ k → b + δ ≤ B → T.r k b ≤ 3/2000 →
    T.r (k+1) (b+δ) ≤ 3/2000

-- (2) Response in the corridor.
def Readings.Corridor (B : ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ k x y, 0 ≤ x → x ≤ y → y ≤ B →
    (∀ z ∈ Icc x y, 1/2000 ≤ T.r k z ∧ T.r k z ≤ 3/2000) →
      T.r k y - T.r k x ≤ ρ k * (y-x)

-- (3) Mean energies, strictly inside the corridor.
--     meanEnergy A ν n b is the Gibbs mean of the total energy on the torus
--     with 2n links per side.
∀ k z, 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z → reading A ν k z ≤ 3/2000 →
  meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k

-- (4) Complex couplings.
def Guarded (A : Action G) (ν : Measure G) (B : ℝ) (ρ a : ℕ → ℝ) : Prop :=
  ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
    ∀ z ∈ closedBall (b:ℂ) (ρ k),
      partition (Action.none G) A ν (rung (k+1)) z ≠ 0 ∧
        ‖partition (Action.none G) A ν (rung k) z‖^81 ≤
          a k * ‖partition (Action.none G) A ν (rung (k+1)) z‖
```

Exactness, for every compact group `G`, every action `A` and every `B`:

```lean
theorem gauge_absorbs_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ Δ : ℕ → ℝ, (∀ k, 0 ≤ Δ k) ∧ (¬ Summable Δ) ∧ (ofAction A ν).Absorbs B Δ

theorem gauge_corridor_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
      (ofAction A ν).Corridor B ρ

theorem gauge_energy_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ ρ : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (¬ Summable fun k => 1/ρ k) ∧
      ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z → reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k

theorem gauge_guard_iff {B : ℝ} : (∀ b ∈ Icc 0 B, b ∈ Torus.Passes A ν) ↔
    ∃ ρ a : ℕ → ℝ, (∀ k, 0 < ρ k) ∧ (∀ k, 0 < a k) ∧ (¬ Summable fun k => ρ k / a k) ∧
      Guarded A ν B ρ a

theorem passes_iff (b : ℝ) : b ∈ Torus.Passes A ν ↔ (ofAction A ν).Passes b
```

The direction from the estimate to the gap is the content. The other
direction is soft: on a compact interval of couplings which all pass, only
finitely many blocks have a corridor (`Readings.uniform`). It is included so
that nobody mistakes one of the four for a weaker problem.

Relations between them, as proved:

```lean
theorem Readings.Corridor.absorbs (pos : ∀ k, 0 < ρ k) (resp : T.Corridor B ρ) :
    T.Absorbs B fun k => 1/(1000 * ρ (k+1))
theorem corridor_of_response {B : ℝ} {ρ : ℕ → ℝ} (h : Torus.Response A ν B ρ) :
    (ofAction A ν).Corridor B ρ
theorem corridor_of_energy {B : ℝ} {ρ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ ρ k)
    (marginal : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k) :
    (ofAction A ν).Corridor B ρ
theorem corridor_of_slopes {B : ℝ} {ρ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ ρ k)
    (slope : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 → ∃ s, HasDerivAt (reading A ν k) s z ∧ s ≤ ρ k) :
    (ofAction A ν).Corridor B ρ
theorem Guarded.corridor {B : ℝ} {ρ a : ℕ → ℝ} (hρ : ∀ k, 0 < ρ k) (ha : ∀ k, 0 ≤ a k)
    (h : Guarded A ν B ρ a) : (ofAction A ν).Corridor B fun k => a k / ρ k
```

`corridor_of_response` shows that the hypothesis of `Torus.no_soft` implies
the corridor form. The older hypothesis asked the bound on all cold boxes.

## Implications down to the readings

```lean
theorem Readings.no_soft (pos : ∀ k, 0 < ρ k) (div : ¬ Summable fun k => 1/ρ k)
    (resp : T.Corridor B ρ) {b : ℝ} (hb : b ∈ Icc 0 B) : T.Passes b
theorem Readings.cost (pos : ∀ k, 0 < ρ k) (resp : T.Corridor B ρ) (m : ℕ) :
    ∀ c, 0 ≤ c → c ≤ B → 3/2000 ≤ T.r m c → ∑ k ∈ Finset.range m, 1/ρ (k+1) ≤ 1000 * c
theorem Readings.no_soft_log (hC : 0 < C) (resp : T.Corridor B fun k => C*(k+1))
    {b : ℝ} (hb : b ∈ Icc 0 B) : T.Passes b
theorem Readings.length_bound (hC : 0 < C) (resp : T.Corridor B fun _ => C)
    {b : ℝ} (hb : b ∈ Icc 0 B) {m : ℕ} (hm : 1000 * b * C < m) : T.r m b ≤ 3/2000
theorem Readings.absorbs_pass (nonneg : ∀ k, 0 ≤ Δ k) (div : ¬ Summable Δ)
    (h : T.Absorbs B Δ) {b : ℝ} (hb : b ∈ Icc 0 B) : T.Passes b

theorem every_coupling {ρ : ℝ → ℕ → ℝ} (pos : ∀ B k, 0 < ρ B k)
    (div : ∀ B, ¬ Summable fun k => 1/ρ B k)
    (resp : ∀ B, (ofAction A ν).Corridor B (ρ B)) :
    ∀ c, 0 ≤ c → ∃ k, reading A ν k c ≤ 3/2000
theorem gauge_no_soft {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (div : ¬ Summable fun k => 1/ρ k) (resp : (ofAction A ν).Corridor B ρ) {b : ℝ}
    (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν
theorem gauge_absorbs {B : ℝ} {Δ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ Δ k) (div : ¬ Summable Δ)
    (h : (ofAction A ν).Absorbs B Δ) {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν
theorem energy_no_soft {B : ℝ} {ρ : ℕ → ℝ} (pos : ∀ k, 0 < ρ k)
    (div : ¬ Summable fun k => 1/ρ k)
    (marginal : ∀ k (z : ℝ), 0 ≤ z → z ≤ B → 1/2000 < reading A ν k z →
      reading A ν k z ≤ 3/2000 →
        meanEnergy A ν (rung (k+1)) z - 81 * meanEnergy A ν (rung k) z ≤ ρ k)
    {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν
theorem calibration_of_passes [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] {A : Action G}
    (C : Calibration A ν) (all : ∀ c, 0 ≤ c → (ofAction A ν).Passes c) :
    Tendsto C.b atTop atTop
theorem guarded_no_soft (hρ : ∀ k, 0 < ρ k) (ha : ∀ k, 0 < a k)
    (div : ¬ Summable fun k => ρ k / a k) (h : Guarded A ν B ρ a)
    {b : ℝ} (hb : b ∈ Icc 0 B) : b ∈ Torus.Passes A ν
theorem guarded_log (hr : 0 < r) (ha : 0 < a)
    (h : Guarded A ν B (fun k => r/(k+1)) fun _ => a) {b : ℝ} (hb : b ∈ Icc 0 B) :
    b ∈ Torus.Passes A ν
```

`b ∈ Torus.Passes A ν` gives the gap, uniform in the volume, by `Torus.Rigid.gap`.

For SU(2) with the Wilson action, `L = 2·3^(k+1)`:

```lean
theorem su2_response (k : ℕ) (z : ℝ) : response (2*rung k) z =
    meanEnergy (su2 1) su2Haar (rung (k+1)) z - 81 * meanEnergy (su2 1) su2Haar (rung k) z
theorem su2_lukewarm {B C : ℝ} (hC : 0 < C)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, 1/2000 < P (2*rung k) z → P (2*rung k) z ≤ 3/2000 →
      response (2*rung k) z ≤ C*(k+1)) {b : ℝ} (hb : b ∈ Icc 0 B) :
    ∃ t : ℕ, 3 ≤ t ∧ ∀ n : ℕ, 3*t ≤ n →
      ∃ w L, Level (links su2Haar (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) w L ∧
        ∀ u, Continuous u → Gromov.Quantum.ThermalScale.dot (links su2Haar _) w u = 0 →
          Growth (signal (links su2Haar _)
            (slab ((su2 1).at b) su2Haar (shift₃ (2*n) (2*n) (2*n)) (2*t)) L u) gain
theorem su2_corridor {B : ℝ} {ρ : ℕ → ℝ} (nonneg : ∀ k, 0 ≤ ρ k)
    (marginal : ∀ k : ℕ, ∀ z ∈ Icc 0 B, 1/2000 < P (2*rung k) z → P (2*rung k) z ≤ 3/2000 →
      response (2*rung k) z ≤ ρ k) :
    (ofAction (su2 1) su2Haar).Corridor B ρ
```

`P`, `response` and `mean` are those of `ThermalBridge.Wilson`. The conclusion
of `su2_lukewarm` is the conclusion of `Torus.su2_no_soft`.

Here `response n z = 486 n⁴ (mean n z - mean (3n) z)` is the quantity of
`Torus.su2_no_soft`. The new statement asks the bound only where the pressure
of the box is above `1/2000` and at most `3/2000`.

## What holds without input

```lean
theorem reading_deriv (k : ℕ) (b : ℝ) : HasDerivAt (reading A ν k)
    (meanEnergy A ν (rung (k+1)) b - 81 * meanEnergy A ν (rung k) b) b
theorem meanEnergy_abs (hM : A.Bound M) (n : ℕ) (b : ℝ) : |meanEnergy A ν n b| ≤ load M n
theorem reading_lipschitz (hM : A.Bound M) (k : ℕ) (x y : ℝ) :
    |reading A ν k x - reading A ν k y| ≤ 2 * load M (rung (k+1)) * |x-y|

theorem partition_le_real (n : ℕ) (z : ℂ) :
    ‖partition (Action.none G) A ν n z‖ ≤ torus (A.at z.re) ν (2*n) (2*n) (2*n) (2*n)
theorem partition_near (hM : A.Bound M) (n : ℕ) {b ρ : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (b:ℂ) ρ) (small : ρ * load M n ≤ 1) :
    ‖partition (Action.none G) A ν n z - (torus (A.at b) ν (2*n) (2*n) (2*n) (2*n) : ℝ)‖ ≤
      2 * (ρ * load M n) * torus (A.at b) ν (2*n) (2*n) (2*n) (2*n)
theorem guarded_trivial (M0 : 0 < M) (hM : A.Bound M) (B : ℝ) :
    Guarded A ν B (fun k => 1/(200 * load M (rung (k+1)))) fun _ => 2
theorem reading_slope (hρ : 0 < ρ) (h₀ : 0 ≤ reading A ν k b)
    (free : ∀ z ∈ closedBall (b:ℂ) ρ, partition (Action.none G) A ν (rung (k+1)) z ≠ 0)
    (bound : ∀ z ∈ closedBall (b:ℂ) ρ, ‖partition (Action.none G) A ν (rung k) z‖^81 ≤
      a * ‖partition (Action.none G) A ν (rung (k+1)) z‖) :
    ∃ s, HasDerivAt (reading A ν k) s b ∧ s ≤ a/ρ
theorem quotient_normalized (f : ℂ → ℂ) (k : ℕ) (z : ℂ) : quotient A ν k z =
    (partition (Action.none G) A ν (rung k) z * Complex.exp (-(f z * (rung k:ℂ)^4)))^81 /
      (partition (Action.none G) A ν (rung (k+1)) z * Complex.exp (-(f z * (rung (k+1):ℂ)^4)))
theorem guarded_of_normalized {B δ : ℝ} {ρ : ℕ → ℝ} (f : ℂ → ℂ) (hδ : δ < 1)
    (h : ∀ k (b : ℝ), 0 ≤ b → b ≤ B → 1/2000 < reading A ν k b → reading A ν k b ≤ 3/2000 →
      ∀ z ∈ closedBall (b:ℂ) (ρ k),
        ‖partition (Action.none G) A ν (rung k) z *
          Complex.exp (-(f z * (rung k:ℂ)^4)) - 1‖ ≤ δ ∧
        ‖partition (Action.none G) A ν (rung (k+1)) z *
          Complex.exp (-(f z * (rung (k+1):ℂ)^4)) - 1‖ ≤ δ) :
    Guarded A ν B ρ fun _ => (1+δ)^81/(1-δ)
```

`load M n = 12 M (2n)⁴`. So the response is known to be at most
`2 load M (rung (k+1))`, which grows like `81^k`, and the guard is known for
discs of radius `1/(200 load)`. The estimate needs a response with divergent
inverse sum, for example `C (k+1)`, or discs of radius `r/(k+1)`. That is the
whole distance between what is proved and what is needed: from the volume to
its logarithm.

`partition_le_real` is the only upper bound at complex coupling which holds
without input. It is not the bound `|Z_n(z)| ≤ C |R|^d |exp(f(z) n⁴)|` of
Track B. It exceeds it by a factor which is exponential in the volume, because
the real part of the vacuum energy decreases off the real axis.

## What a soft coupling carries

```lean
theorem Readings.critical {c : ℝ} (hc : 0 ≤ c) (soft : T.Soft c) :
    ∃ β, 0 < β ∧ β ≤ c ∧ T.Soft β ∧ ∀ b, 0 ≤ b → b < β → T.Passes b
theorem Readings.crossings {c : ℝ} (hc : 0 ≤ c) (soft : T.Soft c) :
    ∃ x y : ℕ → ℝ, (∀ k, 0 < x k ∧ x k < y k ∧ y k ≤ x (k+1) ∧ y k ≤ c) ∧
      (∀ k, T.r (k+1) (x k) = 1/2000 ∧ T.r (k+1) (y k) = 3/2000) ∧
      (∀ k, ∀ z ∈ Icc (x k) (y k), 1/2000 ≤ T.r (k+1) z ∧ T.r (k+1) z ≤ 3/2000) ∧
      ∀ m, ∑ k ∈ Finset.range m, (y k - x k) ≤ c
theorem soft_response {c : ℝ} (hc : 0 ≤ c) (soft : ∀ k, 3/2000 < reading A ν k c) :
    ∃ z : ℕ → ℝ, (∀ k, 0 < z k ∧ z k < z (k+1) ∧ z k < c) ∧
      (∀ k, 1/2000 ≤ reading A ν (k+1) (z k) ∧ reading A ν (k+1) (z k) ≤ 3/2000) ∧
      (∀ k, 0 < meanEnergy A ν (rung (k+2)) (z k) - 81 * meanEnergy A ν (rung (k+1)) (z k)) ∧
      ∀ m, ∑ k ∈ Finset.range m,
        1/(meanEnergy A ν (rung (k+2)) (z k) - 81 * meanEnergy A ν (rung (k+1)) (z k)) ≤
          1000 * c
```

This is the critical element. A proof of the gap for a given group has to
show that this object does not exist.

## Obstructions and controls (falsification first)

```lean
theorem sharp (ρ : ℕ → ℝ) (pos : ∀ k, 0 < ρ k) (sum : Summable fun k => 1/ρ k) :
    ∃ c : ℝ, 0 < c ∧ (ramp ρ pos).Soft c ∧ (∀ B, (ramp ρ pos).Corridor B ρ) ∧
      ∀ b, 0 ≤ b → b < c → (ramp ρ pos).Passes b
theorem ramp_response (ρ : ℕ → ℝ) (pos : ∀ k, 0 < ρ k) (k : ℕ) {x y : ℝ} (h : x ≤ y) :
    (ramp ρ pos).r k y - (ramp ρ pos).r k x ≤ ρ k * (y-x)
```

`(ramp ρ pos).r k b = ρ k * max 0 (b - 3/2000 * ∑ j ∈ Finset.range k, 1/ρ j)`.

`sharp`: for every summable sequence of inverse responses there are readings
with the three structural facts, a response bounded by `ρ k` at **all**
couplings, and a critical coupling. So the divergence condition cannot be
weakened, and the structural facts alone cannot exclude a critical point.

The solvable benchmark is the gap equation `b = c₀ log (1 + Λ²/M)` of the O(N)
model at infinite N in two dimensions **with a sharp momentum cutoff**. It has
the one-loop coefficient `c₀ = 1/(4π)` of `ym/experiments/strip/large_n.py`,
but it is not the lattice formula of that script (which uses an
arithmetic-geometric mean and the constant 32).

```lean
-- namespace YMMassGap.StripResponse.Benchmark
def mass2 (c₀ Λ b : ℝ) : ℝ := Λ^2 / (exp (b/c₀) - 1)
def cmass2 (c₀ Λ : ℝ) (b : ℂ) : ℂ := (Λ:ℂ)^2 / (Complex.exp (b/c₀) - 1)
def width (c₀ : ℝ) : ℝ := π * c₀
def oneLoop (cA : ℝ) : ℝ := 11 * cA / (48 * π^2)
def four (Λ M : ℝ) : ℝ := Λ^2 - M * log (1 + Λ^2/M)
def freeRemainder (R : ℂ) : ℂ := 1/(1 - Complex.exp (-R)) - 1

theorem gap_iff {c₀ Λ b M : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) (hb : 0 < b) (hM : 0 < M) :
    c₀ * log (1 + Λ^2/M) = b ↔ M = mass2 c₀ Λ b
theorem mass2_ge {c₀ Λ b : ℝ} (hc : 0 < c₀) (hb : 0 < b) :
    Λ^2 / exp (b/c₀) ≤ mass2 c₀ Λ b
theorem mass2_le {c₀ Λ b : ℝ} (hc : 0 < c₀) (hb : c₀ * log 2 ≤ b) :
    mass2 c₀ Λ b ≤ 2 * Λ^2 / exp (b/c₀)
theorem rate {c₀ : ℝ} (hc : 0 < c₀) (Λ : ℝ) :
    Tendsto (fun b => mass2 c₀ Λ b * exp (b/c₀)) atTop (𝓝 (Λ^2))
theorem flat_limit (Λ : ℝ) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun c₀ => mass2 c₀ Λ b) (𝓝[>] 0) (𝓝 0)
theorem strip {c₀ Λ : ℝ} (hc : 0 < c₀) (hΛ : 0 < Λ) {b : ℂ} (hre : 0 < b.re)
    (him : |b.im| < π * c₀) : cmass2 c₀ Λ b ∈ Complex.slitPlane
theorem edge {c₀ : ℝ} (hc : 0 < c₀) (Λ x : ℝ) :
    cmass2 c₀ Λ ((x:ℂ) + ((π*c₀ : ℝ):ℂ) * Complex.I) =
      ((-(Λ^2 / (exp (x/c₀) + 1)) : ℝ) : ℂ)
theorem rate_of_width {c₀ : ℝ} (hc : 0 < c₀) : π / (2 * width c₀) = 1 / (2*c₀)
theorem sphere_width : width (1/(4*π)) = 1/4
theorem sphere_rate : π / (2 * width (1/(4*π))) = 2*π
theorem width_pos_iff (cA : ℝ) : 0 < width (oneLoop cA) ↔ 0 < cA
theorem abelian_width : width (oneLoop 0) = 0
theorem su2_width : 4 * width (oneLoop 2) = 11 / (6*π)
theorem four_critical {Λ b : ℝ} (hΛ : 0 < Λ) (hb : Λ^2 ≤ b) {M : ℝ} (hM : 0 < M) :
    four Λ M ≠ b
theorem free_zone {C : ℝ} (hC : 1 ≤ C) {R : ℂ} (h : C * log (2 + ‖R‖) ≤ R.re) :
    ‖freeRemainder R‖ ≤ 2 * exp (-R.re)
theorem free_edge : ¬ ∃ (K : ℝ) (m : ℕ), ∀ R : ℂ, 0 < R.re →
    ‖freeRemainder R‖ ≤ K * (1 + ‖R‖)^m
```

The positive control takes the mass `exp(-b/(2c₀))` and the pressure
`(3/2000) exp(1 - R)` of a block of physical size `R`:

```lean
-- namespace YMMassGap.StripResponse.Benchmark
def size (c₀ : ℝ) (k : ℕ) (b : ℝ) : ℝ := 3^(k+1) * exp (-(b/(2*c₀)))
def model (c₀ : ℝ) : Readings          -- r k b := 3/2000 * exp (1 - size c₀ k b)
def csize (c₀ : ℝ) (k : ℕ) (z : ℂ) : ℂ :=
  (((3:ℝ)^(k+1) : ℝ) : ℂ) * Complex.exp (-(z / ((2*c₀ : ℝ) : ℂ)))

theorem model_corridor {c₀ : ℝ} (hc : 0 < c₀) (B : ℝ) :
    (model c₀).Corridor B fun _ => 3/(4000*c₀)
theorem model_absorbs {c₀ : ℝ} (hc : 0 < c₀) (B : ℝ) :
    (model c₀).Absorbs B fun _ => 2 * c₀ * log 3
theorem model_passes {c₀ : ℝ} (hc : 0 < c₀) {b : ℝ} (hb : 0 ≤ b) {m : ℕ}
    (hm : 3*b/(4*c₀) < m) : (model c₀).r m b ≤ 3/2000
theorem model_exact (c₀ : ℝ) (k : ℕ) (b : ℝ) :
    (model c₀).r k b ≤ 3/2000 ↔ b/(2*c₀) ≤ (k+1) * log 3
theorem model_flat {c₀ b : ℝ} (hc : 0 < c₀) (k : ℕ) (h : 2 * c₀ * ((k+1) * log 3) < b) :
    3/2000 < (model c₀).r k b
theorem csize_norm (c₀ : ℝ) (k : ℕ) (z : ℂ) : ‖csize c₀ k z‖ = size c₀ k z.re
theorem csize_re (c₀ : ℝ) (k : ℕ) (z : ℂ) :
    (csize c₀ k z).re = size c₀ k z.re * cos (z.im/(2*c₀))
theorem csize_strip {c₀ : ℝ} (hc : 0 < c₀) (k : ℕ) {z : ℂ} (h : |z.im| < width c₀) :
    0 < (csize c₀ k z).re
theorem csize_edge {c₀ : ℝ} (hc : 0 < c₀) (k : ℕ) {z : ℂ} (h : z.im = width c₀) :
    (csize c₀ k z).re = 0
```

How the facts named in the mission fit:

- **U(1).** Every theorem of items 1 to 4 holds for U(1). That compact U(1)
  has no gap at weak coupling is taken from the literature (Guth, Fröhlich
  and Spencer), as in the campaign brief. It is not formalized here. By the
  exactness theorems the four forms are then false for U(1) on every interval
  which contains a soft coupling, and `soft_response` describes what is found
  instead. So no argument which treats the group as a black box can prove any
  of the four.
- **Zeros of SU(2) inside `|Im b| < 0.58`.** `su2_width` gives `11/(6π)`, about
  `0.58`, as the half width of the benchmark strip in the Wilson coupling.
  No theorem here states that this strip is free of zeros at finite size. The
  guard asks for discs around the couplings of the corridor only, and the
  discs may shrink like `1/(k+1)`. `free_edge` shows that even one free mode
  admits no bound in the whole half plane of sizes, and `free_zone` that the
  bound holds in the zone of `Torus.Family.Stable`.
- **Bulk transitions (SU(N ≥ 5) Wilson, SO(3) adjoint).** At a coupling where
  two phases coexist the theory is expected to be soft, and then the four
  forms fail for that action. The endpoints are therefore stated for an
  arbitrary sized action. `adjoint_corridor` is correct as an implication,
  but for the adjoint action of SO(3) its hypothesis may be false.
  `four_critical` is the same phenomenon in the benchmark: when the gap
  integral converges at zero mass there is a critical coupling.

## Endpoints

```lean
def Reached (g : Gauge) (A : Torus.Action g.G) : Prop :=
  ∃ C : Torus.Calibration A (Torus.haar g.G),
    Tendsto C.b atTop atTop ∧
    (∀ c, 0 ≤ c → ∃ k, Torus.reading A (Torus.haar g.G) k c ≤ 3/2000) ∧
    ∀ {R : Reference g} (Q : Theory R) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
      (hn : ∀ k, 3*Torus.rung k ≤ n k) {s τ : ℝ},
      Torus.Match Q.sector (Final.tests Q) (C.cutoff hℓ n hn) s τ →
      ∃ m : ℝ, Final.AtMass Q m ∧ Real.log (125/98) / τ ≤ m

theorem reached (H : Torus.Sized A (Torus.haar g.G))
    (all : ∀ c, 0 ≤ c → (ofAction A (Torus.haar g.G)).Passes c) : Reached g A
theorem from_absorbs (H : Torus.Sized A (Torus.haar g.G)) {Δ : ℝ → ℕ → ℝ}
    (nonneg : ∀ B k, 0 ≤ Δ B k) (div : ∀ B, ¬ Summable (Δ B))
    (h : ∀ B, (ofAction A (Torus.haar g.G)).Absorbs B (Δ B)) : Reached g A
theorem from_corridor (H : Torus.Sized A (Torus.haar g.G)) {ρ : ℝ → ℕ → ℝ}
    (pos : ∀ B k, 0 < ρ B k) (div : ∀ B, ¬ Summable fun k => 1/ρ B k)
    (resp : ∀ B, (ofAction A (Torus.haar g.G)).Corridor B (ρ B)) : Reached g A
theorem from_energy (H : Torus.Sized A (Torus.haar g.G)) {C : ℝ → ℝ} (hC : ∀ B, 0 < C B)
    (marginal : ∀ B k (z : ℝ), 0 ≤ z → z ≤ B →
      1/2000 < Torus.reading A (Torus.haar g.G) k z →
      Torus.reading A (Torus.haar g.G) k z ≤ 3/2000 →
        meanEnergy A (Torus.haar g.G) (Torus.rung (k+1)) z -
          81 * meanEnergy A (Torus.haar g.G) (Torus.rung k) z ≤ C B * (k+1)) : Reached g A
theorem from_guard (H : Torus.Sized A (Torus.haar g.G)) {r a : ℝ → ℝ} (hr : ∀ B, 0 < r B)
    (ha : ∀ B, 0 < a B)
    (h : ∀ B, Guarded A (Torus.haar g.G) B (fun k => r B/(k+1)) fun _ => a B) : Reached g A
theorem adjoint_corridor {ρ : ℝ → ℕ → ℝ} (pos : ∀ B k, 0 < ρ B k)
    (div : ∀ B, ¬ Summable fun k => 1/ρ B k)
    (resp : ∀ B, (ofAction (Torus.Lie.adjoint g) (Torus.haar g.G)).Corridor B (ρ B)) :
    Reached g (Torus.Lie.adjoint g)
```

The endpoints are in a section with `variable (g : Gauge) {A : Torus.Action g.G}`
and the local instances of `final/boxes.lean` for `g.G`, including
`Final.borelGauge` and `Final.borelSpace`.

How they plug in:

- **`Final.from_calibration`.** `Reached g A` has the same calibration object
  `Torus.Calibration A (Torus.haar g.G)` and the same clause for matched
  continuum theories, proved by the same `Final.from_boxes`. It adds
  `Tendsto C.b atTop atTop` and a passing block at every coupling. With
  `A := Torus.Lie.adjoint g` it is the strengthening of `from_calibration`
  which that theorem's comment calls open. The mass of a matched theory does
  not use the estimate. The estimate is used for the couplings alone.
- **`Final.from_strip`.** It needs `Torus.Family.Stable`: bounds for the
  normalized partition functions in a zone of complex sizes, for all blocks.
  Nothing here proves `Stable`. `guarded_of_normalized` takes the same
  normalized partition functions `Z_n(z) exp(-f(z) n⁴)`, which are `S.F k + 1`
  for `Torus.running (Action.none G) A f id …`, and asks that they stay within
  `δ < 1` of one on discs around the couplings of the corridor, at two sizes.
  The volume term `f` is arbitrary. This is a local requirement. It neither
  implies `Stable` nor follows from it as stated.
- **`Final.from_paths`.** It needs `Torus.Blocked`: no zeros within a fixed
  distance of a path, at two sizes. `Guarded` is the version in which the
  distance may shrink like `1/(k+1)` and only the corridor is tested, at the
  price of a bound on the quotient. `guarded_trivial` shows the radius which
  is free.

## The remaining open inequalities

For a sized action `A` on a compact simple group and every `B`, prove one of
the following. They are equivalent to each other and to the absence of a soft
coupling in `[0,B]`.

1. **Comparison of two scales.** There are `Δ k ≥ 0` with divergent sum such
   that `reading k b ≤ 3/2000` implies `reading (k+1) (b+δ) ≤ 3/2000` for
   `0 ≤ δ ≤ Δ k`, `b + δ ≤ B`. One tripling of the block absorbs an increase
   `Δ k` of the coupling. The positive control absorbs `2 c₀ log 3` at every
   scale (`model_absorbs`). With the one-loop coefficient of SU(2) in the
   Wilson coupling, `c₀ = 11/(6π²)`, this would be about `0.41`. Any
   non-summable sequence suffices, for example `Δ k = c/(k+1)`.
2. **Response in the corridor.** `reading k y - reading k x ≤ ρ k (y - x)` on
   segments inside the corridor, with `∑ 1/ρ k = ∞`.
3. **Mean energies.** `E(3L) - 81 E(L) ≤ ρ k` strictly inside the corridor,
   with `L = 2·3^(k+1)`. For SU(2) Wilson this is
   `486 L⁴ (⟨p⟩_L - ⟨p⟩_{3L}) ≤ C (k+1)`.
4. **Complex couplings.** Around every coupling strictly inside the corridor
   of block `k`, `Z_{3L}` has no zero within `ρ k`, and
   `|Z_L|^81 ≤ a k |Z_{3L}|` there, with `∑ ρ k / a k = ∞`.

Known without input: `ρ k = 24 M (2·3^(k+2))⁴` in 2 and 3, radius
`1/(200·12 M (2·3^(k+2))⁴)` with `a k = 2` in 4, and `Δ k = 1/(1000 ρ (k+1))`
in 1.

Not done in this module: no estimate which uses the group, no polymer or
Mayer expansion, no extension of `Torus.zero_free_disc`, no proof of
`Torus.Family.Stable` or `Torus.Blocked`.

## Where the group has to enter

No theorem of this module uses a property of the gauge group beyond
compactness. The four forms are equivalent to the gap for U(1) as well, where
the gap fails at weak coupling. So the single place where a non-abelian
property can and must enter is the proof of one of the four inequalities.

The benchmark says what that property is expected to be. The width of the
strip is `π c₀` and one tripling absorbs `2 c₀ log 3`, where `c₀` is the
one-loop coefficient. In units of `1/g²` it is `11 C_A/(48π²)`
(`Benchmark.oneLoop`). It is positive exactly for a positive adjoint Casimir
(`width_pos_iff`) and zero for an abelian group (`abelian_width`), and at
`c₀ → 0` every block of the control fails (`model_flat`, `flat_limit`). This
is calibration on models. It is not a derivation for a gauge theory.

One reading of form 3 which is not formalized: up to exponentially small
terms the pressure of a box is a thermal sum over the spectrum of the transfer
operator, so the response in the corridor is the length of the box times the
rate at which the finite-volume mass decreases with the coupling. A bound
`C (k+1)` on the response says that the mass decreases at most like
`m log(1/m)`. This is the form in which a renormalization group argument
would have to deliver it.
