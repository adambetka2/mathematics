import Gromov.Quantum.LatticeCone

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open Gromov.Quantum Gromov.Quantum.Transfer Filter Topology

example (x : ℤ × ℤ) :
    Tendsto (fun N => Green.visits N x / Green.visits N 0) atTop (𝓝 1) :=
  Green.cutoff_limit x

example (s : ℕ → Finset (ℤ × ℤ)) :
    Tendsto (fun N => ∑ x ∈ s N, |Green.laplacian (Green.cutoff N) x|) atTop (𝓝 0) :=
  Green.laplacian_limit s

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {T : H →L[ℝ] H} {Ω : H} {S : H →ₗᵢ[ℝ] H}
  {D : K →L[ℝ] K} {ω : K}

example (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S)
    (x : H) (s : ℕ) (M : ℝ)
    (obs : ∀ᶠ k in atTop, ∀ j : ℕ, ∃ u v : K, ‖u‖*‖v‖ ≤ M ∧ ∀ i : ℕ,
      ⟪S^[k] x,T^[(2*s+2)*k+i+j] (S^[i] x)⟫ = ⟪u,D^[s*k+i] v⟫) :
    ‖S (T^[s+2] x) - T^[s+2] x‖^2 ≤ 8/((s:ℝ)+1) * ‖x‖^2 :=
  Cone.Tilt.filtered_le ⟨M,obs⟩ B E h

example (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S)
    {x : H} (obs : Cone.Tilt T S D x 7) (hx : 2*‖x‖^2 ≤ ‖S x - x‖^2) :
    ‖x - (x - T^[9] x)‖^2 ≤ (3/4:ℝ)*‖x‖^2 := by
  simpa only [show (1-(2-8/((↑(7:ℕ):ℝ)+1))/4) = 3/4 by norm_num] using
    obs.repair B E h hx

example {p q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hp : |p| ≤ Real.pi)
    (h : ∀ L : ℕ, 0 < L → (2 - 2*Real.cos (L*p)) * q^(18*L) ≤ 1) :
    Real.log 2 / (18 * Real.pi) * |p| ≤ -Real.log q :=
  Cone.Symbols.energy h hq hu hp

example {p q : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hp : |p| ≤ Real.pi)
    (h : ∀ L : ℕ, 0 < L → (2 - 2*Real.cos (L*p)) * q^(18*L) ≤ 1) (n : ℕ) :
    Real.sqrt (2-2*Real.cos p) * (∑ j ∈ Finset.range n, q^j) ≤ 36*Real.pi ∧
    Real.sqrt (2-2*Real.cos p) * q^n ≤ 36*Real.pi / ((n:ℝ)+1) :=
  Cone.Symbols.correction h hq hu hp n

example (B : Block T Ω) (s : ℕ) (x : H) :
    ‖Cone.step T s x‖ ≤ ((s : ℝ)^s / ((s : ℝ) + 1)^(s + 1)) * ‖x‖ :=
  Cone.step_norm_sharp B s x

example (B : Block T Ω) (E : Block D ω) (h : Function.Commute T S)
    {x : H} (obs : Cone.Tilt T S D x 3) (hx : 2 * ‖x‖^2 ≤ ‖S x - x‖^2) :
    ‖x - (x - T^[5] x)‖^2 ≤ (91 / 128 : ℝ) * ‖x‖^2 :=
  obs.repair_s3 B E h hx

example {p q : ℝ} (hq : 0 < q) (hu : q ≤ 1) (hp : |p| ≤ Real.pi)
    (h : Cone.SymbolsAt 5 p q) :
    Real.log (11664 / 3125) / (14 * Real.pi) * |p| ≤ -Real.log q :=
  h.energy_opt hq hu hp

example {b : ℕ} (hb : 0 < b) {S : ℝ} (hS : 0 ≤ S) :
    ∃ (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (Ω f : EuclideanSpace ℝ (Fin 3)),
      Block T Ω ∧ ⟪f, Ω⟫ = 0 ∧ ‖f‖ = 1 ∧
      Susceptibility.Integrated T f (1 + S) ∧ ‖T^[b] f‖^2 = Susceptibility.sharpBound b S :=
  Susceptibility.same_support_sharp_exact hb hS
