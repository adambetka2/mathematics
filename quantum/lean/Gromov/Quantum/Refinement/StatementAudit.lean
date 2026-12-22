import Gromov.Quantum.Refinement

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open Gromov.Quantum YMMassGap

open Transfer in
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω f h : H} (B : Block T Ω)
    {a C ε r p : ℝ} {n : ℕ} (ha : 0 < a) (hc : 0 ≤ C) (he : 0 ≤ ε) (hr : ε < r)
    (ht : C*(1-r) < a*n*(r-ε)^2)
    (hu : ∀ g, ⟪h,g⟫^2 ≤ p * (‖g‖^2 - ‖T g‖^2))
    (hp : 0 ≤ p) (hb : 2*a*p ≤ C * ‖f‖^2) (hf : ‖f-h‖ ≤ ε*‖f‖) :
    ⟪f,T^[n] f⟫ ≤ r*‖f‖^2 :=
  B.correlation ha hc he hr ht ⟨h,p,hu,hp,hb,hf⟩

example (S : ContinuousOSSystem) (A : ℕ → DiscreteOSSystem) {ε C : ℝ}
    (hc : 0 < C) (he : ε < 1) (h : ∀ t > 0, Transfer.Tested S A t C ε) :
    HasContinuousGap (osContSemigroup S) (osContVac S) ((1-ε)^2/C) :=
  Transfer.continuous_of_currents hc he h

open Polarization in
example {α : Type*} (p : Six α → ℝ) (h : Polarized p) (a b c d e f : α) :
    p (a,b,c,d,e,f) ≤
      (p (a,a,a,a,a,a) + p (b,b,b,b,b,b) + p (c,c,c,c,c,c) +
       p (d,d,d,d,d,d) + p (e,e,e,e,e,e) + p (f,f,f,f,f,f)) / 6 :=
  pressure h a b c d e f

open Polarization in
example (E : Edge4 → Prop) :
    (∀ (α : Type) (p : Six α → ℝ), PolarizedOn E p → ∀ x, p x ≤ mean p x) ↔ Connected4 E :=
  polarization_iff_connected E

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : H →L[ℝ] H} {Ω f : H} (B : Transfer.Block T Ω)
    {b : ℕ} {M C : ℝ} (hb : 0 < b) (hc : 0 ≤ C) (hm : M-1 ≤ C*b)
    (h : ∀ n, ∑ k ∈ Finset.range n, ⟪f,T^[k] f⟫ ≤ M * ‖f‖^2) :
    ‖f - (f - T^[b] f)‖ ≤ Real.sqrt (C / (C+2)) * ‖f‖ :=
  Susceptibility.same_support B h hb hc hm

example {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Thermal.Tori Z)
    {t n : ℕ} (ht : 3 ≤ t) (hn : 3*t ≤ n)
    (hs : 2 * Z (3*t) (3*t) (3*t) t - Z (3*t) (3*t) (3*t) (2*t) ≤ 1/1000) :
    ∀ i, (H.r n n n i)^t ≤ 98/125 :=
  (H.criterion ht hn hs).1

open WilsonLocal in
example {β : ℝ} (hβ : 0 < β ∧ β < 1/72) (F : PosLocalGaugeObs4) (b N : ℕ) :
    let T := osTransfer (wilson4DInfiniteOS β hβ)
    let x := embed hβ (centered hβ F)
    let y := embed hβ (repair hβ F b N)
    (1-(1/4:ℝ)^b) * ‖y‖ ≤ (1-(1/4:ℝ)^(b*N)) * ‖x‖ ∧
      ‖x - (y - T^[b] y)‖ ≤ (1/4:ℝ)^(b*N) * ‖x‖ :=
  estimate hβ F b N

open Transfer in
example {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {T : H →L[ℝ] H} {Ω j : H} (B : Block T Ω) (W : ℕ → K)
    (hu : ∀ n, ‖W n‖ = ‖W 0‖)
    (hc : ∀ i k, i < k → ⟪W i,W k⟫ = -⟪j,T^[2*(k-i-1)] j⟫) :
    ∀ g, ⟪j,g⟫^2 ≤ ‖W 0‖^2/2 * (‖g‖^2 - ‖T g‖^2) :=
  B.odd (W := W) ⟨hu,hc⟩
