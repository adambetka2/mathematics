import spectral_graphs.controls_laplacian
import spectral_graphs.primary

open Finset Matrix SimpleGraph Real
open SpectralGraphs

/-!
# End-to-End Audit of the Duhamel–Cazenave Spectral Graph Corpus Formalization

Every theorem below is restated directly in terms of Mathlib's `SimpleGraph V`,
`G.adjMatrix ℝ`, `G.lapMatrix ℝ`, `Matrix.rank`, `Matrix.IsHermitian.eigenvalues₀`,
`Real.sqrt`, `Real.log`, and `Real.rpow`, with `#print axioms` verified on every
single one of the 13 primary inequalities, all 18 control inequalities, and the
key supporting structural theorems.
-/

section ExpandedStatements

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

-- Key structural theorems (expanded)

/-- Spectral radius equals `max_k |λ_k(A)|`. -/
example [Nonempty V] :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : V => |(G.isHermitian_adjMatrix ℝ).eigenvalues k|) := by
  simpa [SpectralGraphs.spectralRadius, Fintype.card_pos] using SpectralGraphs.spectralRadius_eq_sup_abs_eigenvalues G

/-- Laplacian rank equals `n - 1` for connected graphs. -/
example (hconn : G.Connected) :
    (G.lapMatrix ℝ).rank = Fintype.card V - 1 :=
  lapMatrix_rank_eq G hconn

/-- Bollobás–Erdős lower bound: `√(n - 1) ≤ R(G)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Real.sqrt ((Fintype.card V : ℝ) - 1) ≤
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 :=
  randicIndex_ge_sqrt_order_sub_one G hconn hn

/-- Perron simplicity: `λ₁(A) < λ₀(A)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ <
      (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ := by
  simpa [SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using perron_simple G hconn hn

-- ============================================================================
-- Primary Inequalities (13 / 13)
-- ============================================================================

/-- Primary 1 — Corpus ID `200454`: `r ≤ R (1 + √ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (1 + Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_200454 G hconn hn

/-- Primary 2 — Corpus ID `160534`: `r ≤ 2 R √ρ`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160534 G hconn hn

/-- Primary 3 — Corpus ID `201641`: `r ≤ R (2 + √ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (2 + Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_201641 G hconn hn

/-- Primary 4 — Corpus ID `201661`: `r ≤ R · 2^(√ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (2 : ℝ) ^ Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_201661 G hconn hn

/-- Primary 5 — Corpus ID `34473`: `r ≤ R · 2^ρ`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (2 : ℝ) ^ ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_34473 G hconn hn

/-- Primary 6 — Corpus ID `160526`: `r ≤ 2^(R + √ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 : ℝ) ^ (((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) +
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160526 G hconn hn

/-- Primary 7 — Corpus ID `234593`: `r ≤ (2 R)^(√ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0)) ^
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_234593 G hconn hn

/-- Primary 8 — Corpus ID `235128`: `r ≤ √ρ · 2^R`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) *
        (2 : ℝ) ^ ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_235128 G hconn hn

/-- Primary 9 — Corpus ID `160551`: `r ≤ 2^(R + log ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 : ℝ) ^ (((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) +
        Real.log ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160551 G hconn hn

/-- Primary 10 — Corpus ID `160544`: `r ≤ 2 R^(√ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ^
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160544 G hconn hn

/-- Primary 11 — Corpus ID `253880`: `r ≤ (1 + √ρ)^R`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (1 + Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) ^
        ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_253880 G hconn hn

/-- Primary 12 — Corpus ID `245156`: `r ≤ 2^(ρ √R)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 : ℝ) ^ (((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) *
        Real.sqrt ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_245156 G hconn hn

/-- Primary 13 — Corpus ID `234048`: `r ≤ (2 + R)^(√ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ^
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_234048 G hconn hn

-- ============================================================================
-- Control Inequalities (18 / 18)
-- ============================================================================

/-- Control 1 — Corpus ID `79107`: `R ≤ ρ^(r / 2)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (((G.adjMatrix ℝ).rank : ℝ) / 2) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_79107 G hconn hn

/-- Control 2 — Corpus ID `465723`: `R ≤ ρ^(2 log r)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (2 * Real.log ((G.adjMatrix ℝ).rank : ℝ)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_465723 G hconn hn

/-- Control 3 — Corpus ID `465030`: `R ≤ ρ^(r^(log 2))`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (((G.adjMatrix ℝ).rank : ℝ) ^ Real.log 2) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_465030 G hconn hn

/-- Control 4 — Corpus ID `465563`: `R ≤ ρ^(√(2 r))`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        Real.sqrt (2 * ((G.adjMatrix ℝ).rank : ℝ)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_465563 G hconn hn

/-- Control 5 — Corpus ID `438821`: `R ≤ r^(ρ^(log 2))`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        (((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^ Real.log 2) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_438821 G hconn hn

/-- Control 6 — Corpus ID `442149`: `R ≤ r^((log 2) ρ)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        (Real.log 2 * ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_442149 G hconn hn

/-- Control 7 — Corpus ID `468264`: `R ≤ r^(√T / 2)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^ (Real.sqrt (G.lapMatrix ℝ).trace / 2) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_468264 G hconn hn

/-- Control 8 — Corpus ID `443648`: `R ≤ r^(T^(1/4))`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^ ((G.lapMatrix ℝ).trace ^ (1 / 4 : ℝ)) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_443648 G hconn hn

/-- Control 9 — Corpus ID `495459`: `R ≤ T^(√r / 2)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.lapMatrix ℝ).trace) ^ (Real.sqrt ((G.adjMatrix ℝ).rank : ℝ) / 2) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_495459 G hconn hn

/-- Control 10 — Corpus ID `508536`: `R ≤ T^(r / 4)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.lapMatrix ℝ).trace) ^ (((G.adjMatrix ℝ).rank : ℝ) / 4) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_508536 G hconn hn

/-- Control 11 — Corpus ID `18224`: `rank(L) = n - 1 ≤ ρ^r`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        ((G.adjMatrix ℝ).rank : ℝ) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_18224 G hconn hn

/-- Control 12 — Corpus ID `127429`: `ν ≤ ρ^r`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        ((G.adjMatrix ℝ).rank : ℝ) := by
  simpa [adjRank, lapSecondEig, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega,
    show 1 < Fintype.card V by omega] using corpus_127429 G hconn hn

/-- Control 13 — Corpus ID `127243`: `ν ≤ r^ρ`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, lapSecondEig, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega,
    show 1 < Fintype.card V by omega] using corpus_127243 G hconn hn

/-- Control 14 — Corpus ID `634812`: `rank(L) = n - 1 ≤ (r + 1)^ρ`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      (((G.adjMatrix ℝ).rank : ℝ) + 1) ^
        ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_634812 G hconn hn

/-- Control 15 — Corpus ID `636141`: `rank(L) = n - 1 ≤ μ^(√r)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        Real.sqrt ((G.adjMatrix ℝ).rank : ℝ) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_636141 G hconn hn

/-- Control 16 — Corpus ID `638684`: `rank(L) = n - 1 ≤ μ^(r / 2)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (((G.adjMatrix ℝ).rank : ℝ) / 2) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_638684 G hconn hn

/-- Control 17 — Corpus ID `633353`: `rank(L) = n - 1 ≤ r^(μ / 2)`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        (((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) / 2) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_633353 G hconn hn

/-- Control 18 — Corpus ID `504714`: `R ≤ (μ / 2)^r`. -/
example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      (((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) / 2) ^
        ((G.adjMatrix ℝ).rank : ℝ) := by
  simpa [adjRank, randicIndex, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_504714 G hconn hn

end ExpandedStatements

-- ============================================================================
-- Axiom Checks (Key Structural + All 13 Primary + All 18 Controls)
-- ============================================================================

#print axioms SpectralGraphs.spectralRadius_eq_sup_abs_eigenvalues
#print axioms SpectralGraphs.lapMatrix_rank_eq
#print axioms SpectralGraphs.randicIndex_ge_sqrt_order_sub_one
#print axioms SpectralGraphs.adjRank_le_randicIndex_mul_one_add_sqrt_rayleigh
#print axioms SpectralGraphs.perron_simple

-- 13 Primary inequalities
#print axioms SpectralGraphs.corpus_200454
#print axioms SpectralGraphs.corpus_160534
#print axioms SpectralGraphs.corpus_201641
#print axioms SpectralGraphs.corpus_201661
#print axioms SpectralGraphs.corpus_34473
#print axioms SpectralGraphs.corpus_160526
#print axioms SpectralGraphs.corpus_234593
#print axioms SpectralGraphs.corpus_235128
#print axioms SpectralGraphs.corpus_160551
#print axioms SpectralGraphs.corpus_160544
#print axioms SpectralGraphs.corpus_253880
#print axioms SpectralGraphs.corpus_245156
#print axioms SpectralGraphs.corpus_234048

-- 18 Control inequalities
#print axioms SpectralGraphs.corpus_79107
#print axioms SpectralGraphs.corpus_465723
#print axioms SpectralGraphs.corpus_465030
#print axioms SpectralGraphs.corpus_465563
#print axioms SpectralGraphs.corpus_438821
#print axioms SpectralGraphs.corpus_442149
#print axioms SpectralGraphs.corpus_468264
#print axioms SpectralGraphs.corpus_443648
#print axioms SpectralGraphs.corpus_495459
#print axioms SpectralGraphs.corpus_508536
#print axioms SpectralGraphs.corpus_18224
#print axioms SpectralGraphs.corpus_127429
#print axioms SpectralGraphs.corpus_127243
#print axioms SpectralGraphs.corpus_634812
#print axioms SpectralGraphs.corpus_636141
#print axioms SpectralGraphs.corpus_638684
#print axioms SpectralGraphs.corpus_633353
#print axioms SpectralGraphs.corpus_504714
