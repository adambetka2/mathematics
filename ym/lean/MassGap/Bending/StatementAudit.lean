import MassGap.Bending

set_option autoImplicit false
open YMMassGap.Bending Filter Real Topology MeasureTheory
open scoped RealInnerProductSpace
noncomputable section

section
open Gromov.Targets
example (a ω d : ℝ) (ha : a ≠ 0) (hw : ω ≠ 0)
    (w : R 4 → ℝ) (x : R 4) (hx : DifferentiableAt ℝ w x) (i j : Fin 4) :
    variation (Helix.X a ω d) (Helix.Y (Helix.lift a ω w) ω) x i j =
      w x * basisVector i 1 * basisVector j 1 := Helix.right_inverse d ha hw hx i j
end

section
open Gromov.Physics.Einstein.FlatCorrection
example (q : L2B ℝ) :
    (∃ h : H02 Sym2Tensor, weakLinH h = zeroExt q) ↔ ∀ i, momentH i q = 0 :=
  Correction.range_iff q
end

variable {m M t b h p : ℝ} {S : Spectrum} {X : Type*} [MeasurableSpace X]

example (hm : 0 ≤ m) : Ward.Packets m M ↔ M ≤ 2*m := Ward.exact_range hm

example (hm : 0 ≤ m) (hyp : Orders.Germ X m M) : M ≤ 2*m :=
  Ward.threshold hm (Orders.germ hyp)

example (hm : 0 ≤ m) (hyp : Orders.Data X m M) : M ≤ 2*m := Orders.threshold hm hyp

example (S : Spectrum) :
    Tendsto (fun u => S.N u/S.D u) atTop (𝓝 S.edge) := S.mean_limit

example (S : Spectrum) (B : ℝ → ℝ) (hb : ∀ᶠ u in atTop, 0 < B u) :
    Tendsto (fun u => Ball.readout S (B u) u) atTop (𝓝 S.edge) := Ball.limit S hb

example (S : Spectrum) (hb : 0 < b) :
    Tendsto (Momentum.fraction S b) atTop
      (𝓝 (if S.edge = 0 then 0 else exp (-(b^2)/(2*S.edge)))) :=
  Momentum.tends S hb

example (S : Spectrum) (hb : 0 ≤ b) :
    Tendsto (fun u => Square.contrast S u (b*u)) atTop
      (𝓝 ((1-exp (-(b*S.edge/2)))^2)) := Square.calibration S hb

example (S : Spectrum) (hx : S.Excited) (ht : S.cut < t) (hp : 0 < p) (hu : p < 1) :
    ∃! u, 0 < u ∧ Square.contrast S t u = p := Square.unique_side S hx ht hp hu

example (ν : Measure Radius.Factor) [IsProbabilityMeasure ν] (hx : S.Excited)
    (U : ℝ → ℝ) (hb : 0 < b) (hφ : Radius.mix ν Radius.phi b = p)
    (hU : ∀ᶠ s in atTop, 0 < U s ∧ Radius.mix ν (Radius.profile S s) (U s) = p) :
    Tendsto (fun s => s/U s) atTop (𝓝 (S.edge/b)) := Radius.inverse ν S hx hb hφ hU

example (ht : S.cut < t) (hh : 0 ≤ h) (A : ℝ) :
    ∃ i : ℕ, i ≤ 4 ∧ 1/6000 < |S.D (Square.r t ((i:ℝ)*h))/S.D t -
      exp (-1)^i*(1+A*i+(1/11)*(i:ℝ)^2)| :=
  Hankel.shear_error (Hankel.allowed S ht hh) A

example (hx : S.Excited) (ht : S.cut < t) (hh : 0 < h) (k : ℕ) (hk : k ≠ 0) :
    liminf (fun j => Relative.score S h k (2^j*t)) atTop = (1-exp (-h*S.edge))^k :=
  Relative.exact_edge hx hh ht hk

example (hx : S.Excited) (ht : S.cut < t) (hh : 0 < h) (hp : 0 < p)
    (hr : ∀ i : ℕ, let u := 2^i*t; p*Difference.D S h 4 (2*u) ≤ u^4*Difference.D S h 4 u ^ 2) :
    0 < S.edge := Return.edge_pos hx hh (by decide : 4 ≠ (0:ℕ)) ht hp hr

example (hx : S.Excited) (ht : S.cut < t) (hh : 0 < h) :
    Tendsto (fun u => Square.contrast S u (2*h*u)) atTop
      (𝓝 (liminf (fun i => Relative.score S h 2 (2^i*t)) atTop)) :=
  consistency hx hh ht

example (n k : ℕ) (hh : 0 < h) :
    Tendsto (fun u => u^k * Power.diff h (fun t => (t^(n+1))⁻¹) k u ^ 2 /
      Power.diff h (fun t => (t^(n+1))⁻¹) k (2*u)) atTop (𝓝 0) :=
  Power.fades n k hh

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Q : H →ₗ[ℝ] H →ₗ[ℝ] ℝ} {F : ℝ → H}

example (HC : Price.Cooled S Q F m) (hp : 0 ≤ p) (hu : p < 1) :
    Tendsto (fun s => (Price.price Q (F s) p-p*S.M s)/(1-p)) atTop (𝓝 m) :=
  Price.recover HC hp hu

example (hQ : Price.Bottom Q m) (f : H) (hu : ‖f‖ = 1) (hp : 0 ≤ p) (hh : p < 1) :
    Price.price Q f p ≤ p*Q f f+(1-p)*m := Price.ceiling hQ hu hp hh

example (hm : 0 ≤ m) (hw : Ward.Packets m S.edge) (hb : 0 < b) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ s in atTop, ∃ (G : Square.Grid H S s (b*s)) (y : H),
      y ≠ 0 ∧ 4*p*S.D s*‖y‖^2 ≤ ⟪G.a-G.b-G.c+G.d,y⟫^2) :
    -log (1-√p)/b ≤ m := Square.trial_gap hm hw hb hp hu hs
end

section
variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {J : Jet V} {L : ℝ → Submodule ℝ V}

example (P : Probe X S m J L) : S.edge/2 ≤ m ∧ m ≤ S.edge := P.interval

example (P : Probe X S m J L) (hh : 0 < h) (ht : S.cut < t) :
    0 < m ↔ 0 < liminf (fun i => Relative.score S h 2 (2^i*t)) atTop :=
  P.detection hh ht

example (P : Probe X S m J L) (ρ K : ℝ) (hr : 0 ≤ ρ) (hK : 0 < K)
    (hB : ∃ᶠ l in 𝓝[>] (0:ℝ), ∃ᶠ s in atTop, Current.Block (S.D s) (S.D (s+l)) l ρ K) :
    ρ^2/(2*K) ≤ m := P.current hr hK hB
end

section
open YMMassGap.Bending.YM
example : (249:ℝ)/1000 < 6*√(Fifth.disc (1/5)) := Fifth.endpoint

example (x : ℝ) (hx : 0 ≤ x) (hh : x ≤ 2003/10000) :
    0 < 1-2/3*Fifth.mass x ∧ 0 < Fifth.disc x := Fifth.positive hx hh

example (a b : ℕ) :
    ∑ i ∈ Finset.range (a+1), Spin.dim b i*|Spin.drift a b i|/Spin.mass a b ≤
      Spin.price a * Spin.price (a+(b:ℝ))/3 := Spin.weighted a b
end
