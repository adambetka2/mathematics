module

public import MassGap.Torus.Limit

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {ν : Measure G} [IsProbabilityMeasure ν]

def number (A : Action G) (ν : Measure G) (t : ℕ) : ℝ := ThermalBridge.defect (table A ν) t

structure Refinement (ν : Measure G) where
  A : ℕ → Action G
  t : ℕ
  ht : 3 ≤ t
  ε : ℕ → ℝ
  compare : ∀ k, number (A (k+1)) ν (2^(k+1)*t) ≤ number (A k) ν (2^k*t) + ε k
  budget : ∀ m, number (A 0) ν t + ∑ k ∈ Finset.range m, ε k ≤ 1/1000

namespace Refinement
variable (R : Refinement ν)

theorem number_le (k : ℕ) :
    number (R.A k) ν (2^k*R.t) ≤ number (R.A 0) ν R.t + ∑ j ∈ Finset.range k, R.ε j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    linarith only [R.compare k, ih]

theorem test (k : ℕ) : Test (table (R.A k) ν) (2^k*R.t) :=
  (R.number_le k).trans (R.budget k)

theorem long (k : ℕ) : 3 ≤ 2^k*R.t :=
  R.ht.trans (Nat.le_mul_of_pos_left _ (by positivity))

variable [ν.IsInvInvariant] [ν.IsOpenPosMeasure]

def cutoff (a : ℝ) (ha : 0 < a) (n : ℕ → ℕ) (hn : ∀ k, 3*(2^k*R.t) ≤ n k) (k : ℕ) : Cutoff ν where
  A := R.A k
  t := 2^k*R.t
  n := n k
  a := a/2^k
  ha := by positivity
  ht := R.long k
  hn := hn k
  test := R.test k

theorem duration (a : ℝ) (ha : 0 < a) (n : ℕ → ℕ) (hn : ∀ k, 3*(2^k*R.t) ≤ n k) (k : ℕ) :
    (R.cutoff a ha n hn k).a * (2*(R.cutoff a ha n hn k).t) = 2*a*R.t := by
  change a/2^k * (2*((2^k*R.t : ℕ) : ℝ)) = _
  push_cast
  field_simp

theorem all_meshes (k n : ℕ) (hn : 3*(2^k*R.t) ≤ n) :
    ∃ w L, Level (links ν (Cube (2*n) (2*n) (2*n) × Fin 3))
        (slab (R.A k) ν (shift₃ (2*n) (2*n) (2*n)) (2*(2^k*R.t))) w L ∧
      ∀ u, Continuous u → dot (links ν _) w u = 0 →
        Growth (signal (links ν _)
          (slab (R.A k) ν (shift₃ (2*n) (2*n) (2*n)) (2*(2^k*R.t))) L u) gain :=
  one_box (R.A k) (R.long k) hn (R.test k)

end Refinement

theorem tests_of_limit {A : ℕ → Action G} {t : ℕ → ℕ} {L : ℝ}
    (h : Tendsto (fun k => number (A k) ν (t k)) atTop (𝓝 L)) (small : L < 1/1000) :
    ∀ᶠ k in atTop, Test (table (A k) ν) (t k) :=
  (h.eventually (gt_mem_nhds small)).mono fun _ hk => hk.le

theorem certified {A : ℕ → Action G} {t : ℕ → ℕ} {L e : ℝ} {k : ℕ}
    (error : |number (A k) ν (t k) - L| ≤ e) (value : number (A k) ν (t k) + e < 1/1000) :
    L < 1/1000 := by
  have := (abs_le.mp error).1
  linarith only [this,value]

end YMMassGap.Torus
