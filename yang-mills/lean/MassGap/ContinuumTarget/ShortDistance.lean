module

public import MassGap.ContinuumTarget.TraceResult
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Topology Filter
open scoped ContDiff
open Gromov.Physics Gromov.Physics.YangMills

namespace YMMassGap.ContinuumTarget

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {g : Gauge} {S : Sector H}

def couplingSq (g : Gauge) (r : ℝ) : ℝ :=
  (2 * (11 * g.ca / (48 * Real.pi^2)) * Real.log r⁻¹)⁻¹

structure Series where
  power : ℕ → ℝ
  ordered : StrictMono power
  unbounded : Tendsto power atTop atTop
  degree : ℕ → ℕ
  coeff : ℕ → ℕ → ℂ

def Series.trunc (P : Series) (N : ℕ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), (u ^ P.power n : ℝ) *
    ∑ k ∈ Finset.range (P.degree n + 1), P.coeff n k * (Real.log u : ℂ)^k

def Series.Matches (P : Series) (g : Gauge) (A : ℝ → ℂ) : Prop :=
  ∀ N, Tendsto (fun r => (A r - P.trunc N (couplingSq g r)) /
    ((couplingSq g r ^ P.power N : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)

structure Reference (g : Gauge) where
  count : ℕ → ℕ
  output : (d : ℕ) → Fin (count d) → g.Label
  dimension : ∀ d j, (output d j).dim = d
  span : ∀ (A : g.Label), ∃ c : (d : ℕ) → Fin (count d) → ℝ,
    ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x, A.val (g.jet P x) =
      ∑ d ∈ Finset.range (A.dim + 1), ∑ j, c d j * (output d j).val (g.jet P x)
  correlation : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) → Series
  wilson : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) →
    (d : ℕ) → Fin (count d) → Series

def dimension {n : ℕ} (B : Fin n → g.Label) : ℕ := ∑ i, (B i).dim

def UVMatch (R : Reference g) (F : Fields g S) : Prop :=
  ∀ (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test), (∀ i, HasCompactSupport (f i)) →
    (R.correlation n B f).Matches g (fun r =>
      (r:ℂ) ^ dimension B * F.W n B (fun i => shrink 0 r (f i)))

def cluster (F : Fields g S) {n : ℕ} (B : Fin n → g.Label) (f : Fin n → Test)
    (v w : F.D) (h : Test) (r : ℝ) (y : X) : ℂ :=
  h y * inner ℂ (v : H) (word F.Φ n B (fun i => shrink y r (f i)) w : H)

def OPE (R : Reference g) (F : Fields g S) : Prop :=
  ∀ (n : ℕ), 2 ≤ n → ∀ (B : Fin n → g.Label) (f : Fin n → Test),
    (∀ i, HasCompactSupport (f i)) →
    ∃ C : (d : ℕ) → Fin (R.count d) → ℝ → ℂ,
      (∀ d j, (R.wilson n B f d j).Matches g
        (fun r => (r:ℂ) ^ dimension B * C d j r / (r:ℂ)^d)) ∧
      ∀ (v w : F.D) (h : Test), HasCompactSupport h →
        (∀ r : ℝ, 0 < r → Integrable (cluster F B f v w h r)) ∧
        ∀ (N : ℕ) (ε : ℝ), 0 < ε →
          Tendsto (fun r : ℝ => (r:ℂ) ^ dimension B *
            ((∫ y, cluster F B f v w h r y) -
              ∑ d ∈ Finset.range (N+1), ∑ j, C d j r *
                inner ℂ (v : H) (F.Φ (R.output d j) h w : H)) /
            ((r ^ ((N:ℝ) - ε) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)

end YMMassGap.ContinuumTarget
