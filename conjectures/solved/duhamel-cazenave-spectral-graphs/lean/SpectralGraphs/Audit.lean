import SpectralGraphs.ControlsLaplacian
import SpectralGraphs.Primary

open Finset Matrix SimpleGraph Real
open SpectralGraphs

section ExpandedStatements

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

example [Nonempty V] :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, Fintype.card_pos⟩ =
      Finset.univ.sup' Finset.univ_nonempty
        (fun k : V => |(G.isHermitian_adjMatrix ℝ).eigenvalues k|) := by
  simpa [SpectralGraphs.spectralRadius, Fintype.card_pos] using SpectralGraphs.spectralRadius_eq_sup_abs_eigenvalues G

example (hconn : G.Connected) :
    (G.lapMatrix ℝ).rank = Fintype.card V - 1 :=
  lapMatrix_rank_eq G hconn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    Real.sqrt ((Fintype.card V : ℝ) - 1) ≤
      (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0 :=
  randicIndex_ge_sqrt_order_sub_one G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ <
      (G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩ := by
  simpa [SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using perron_simple G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (1 + Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_200454 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160534 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (2 + Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_201641 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (2 : ℝ) ^ Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_201661 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) *
        (2 : ℝ) ^ ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_34473 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 : ℝ) ^ (((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) +
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160526 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0)) ^
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_234593 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) *
        (2 : ℝ) ^ ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_235128 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 : ℝ) ^ (((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) +
        Real.log ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160551 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      2 * ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ^
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_160544 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (1 + Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) ^
        ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_253880 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 : ℝ) ^ (((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) *
        Real.sqrt ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_245156 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.adjMatrix ℝ).rank : ℝ) ≤
      (2 + (1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
          if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ^
        Real.sqrt ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_234048 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (((G.adjMatrix ℝ).rank : ℝ) / 2) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_79107 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (2 * Real.log ((G.adjMatrix ℝ).rank : ℝ)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_465723 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (((G.adjMatrix ℝ).rank : ℝ) ^ Real.log 2) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_465030 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        Real.sqrt (2 * ((G.adjMatrix ℝ).rank : ℝ)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_465563 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        (((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^ Real.log 2) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_438821 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        (Real.log 2 * ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩)) := by
  simpa [adjRank, randicIndex, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_442149 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^ (Real.sqrt (G.lapMatrix ℝ).trace / 2) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_468264 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^ ((G.lapMatrix ℝ).trace ^ (1 / 4 : ℝ)) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_443648 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.lapMatrix ℝ).trace) ^ (Real.sqrt ((G.adjMatrix ℝ).rank : ℝ) / 2) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_495459 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      ((G.lapMatrix ℝ).trace) ^ (((G.adjMatrix ℝ).rank : ℝ) / 4) := by
  simpa [adjRank, randicIndex, lapTrace] using corpus_508536 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        ((G.adjMatrix ℝ).rank : ℝ) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_18224 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ ≤
      ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        ((G.adjMatrix ℝ).rank : ℝ) := by
  simpa [adjRank, lapSecondEig, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega,
    show 1 < Fintype.card V by omega] using corpus_127429 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨1, by omega⟩ ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  simpa [adjRank, lapSecondEig, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega,
    show 1 < Fintype.card V by omega] using corpus_127243 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      (((G.adjMatrix ℝ).rank : ℝ) + 1) ^
        ((G.isHermitian_adjMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, SpectralGraphs.spectralRadius, show 0 < Fintype.card V by omega] using
    corpus_634812 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        Real.sqrt ((G.adjMatrix ℝ).rank : ℝ) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_636141 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) ^
        (((G.adjMatrix ℝ).rank : ℝ) / 2) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_638684 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((G.lapMatrix ℝ).rank : ℝ) ≤
      ((G.adjMatrix ℝ).rank : ℝ) ^
        (((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) / 2) := by
  rw [lapMatrix_rank_eq G hconn, Nat.cast_sub (by omega : 1 ≤ Fintype.card V), Nat.cast_one]
  simpa [adjRank, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_633353 G hconn hn

example (hconn : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ((1 / 2 : ℝ) * ∑ i : V, ∑ j : V,
        if G.Adj i j then (Real.sqrt ((G.degree i : ℝ) * G.degree j))⁻¹ else 0) ≤
      (((G.isHermitian_lapMatrix ℝ).eigenvalues₀ ⟨0, by omega⟩) / 2) ^
        ((G.adjMatrix ℝ).rank : ℝ) := by
  simpa [adjRank, randicIndex, lapMaxEig, show 0 < Fintype.card V by omega] using
    corpus_504714 G hconn hn

end ExpandedStatements

#print axioms SpectralGraphs.spectralRadius_eq_sup_abs_eigenvalues
#print axioms SpectralGraphs.lapMatrix_rank_eq
#print axioms SpectralGraphs.randicIndex_ge_sqrt_order_sub_one
#print axioms SpectralGraphs.adjRank_le_randicIndex_mul_one_add_sqrt_rayleigh
#print axioms SpectralGraphs.perron_simple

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
