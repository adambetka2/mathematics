import ym_mass_gap.entropy

noncomputable section
set_option autoImplicit false
open MeasureTheory Real YMMassGap YMMassGap.Torus YMMassGap.LinkRotation

example : ∃ B > 0, ∃ c > 0, ∃ C > 0, ∀ n : ℕ, 3 ≤ n → ∀ b : ℝ, B ≤ b → log b ≤ n →
    c ≤ b*(1 - ThermalBridge.Wilson.mean (2*n) b) ∧
    b*(1 - ThermalBridge.Wilson.mean (2*n) b) ≤ C := wilson_energy_window

variable {L T : ℕ} [NeZero L] [NeZero T]
  (hL : 2 ≤ L) (hT : 2 ≤ T) {b : ℝ} (hb : 0 ≤ b) (x : Site4 L T)
include hL hT hb

example : 12 ≤ (1 + 3*(1+6*b)*(2+4*exp 1))^2 *
    wilsonExpect4 L T b (fun U =>
      let p := plaquetteHol4 U x 0 1
      let q := plaquetteHol4 U x 2 3
      1 - SU2.normTrace (p*q*p⁻¹*q⁻¹)) :=
  plaquette_floor hL hT hb x

example (v a : Config4 L T → Fin 4 → ℝ) (cv : Continuous v) (ca : Continuous a)
    (blind : ∀ (h : SU2) (U : Config4 L T),
      a (fun e => if e = (x,0) then h * U e else U e) = a U) :
    wilsonExpect4 L T b (fun U => v U 1 ^ 2 + v U 2 ^ 2 + v U 3 ^ 2) ≤
      wilsonExpect4 L T b (fun U =>
        let p := (plaquetteHol4 U x 0 1).1
        let r := v U
        let d := 1 + 3*(1+6*b)*(2+4*exp 1)
        2*d*((p 1*r 2-p 2*r 1)^2+(p 2*r 3-p 3*r 2)^2+(p 3*r 1-p 1*r 3)^2) +
        (2*d+2)*((r 1-a U 1)^2+(r 2-a U 2)^2+(r 3-a U 3)^2)) :=
  prediction hL hT hb x v a cv ca blind

example (e : Link4 L T) (p q : Config4 L T → SU2)
    (cp : Continuous p) (cq : Continuous q)
    (hp : ∀ (h : SU2) (U : Config4 L T), p (fun k => if k = e then h*U k else U k) = p U)
    (hq : ∀ (h : SU2) (U : Config4 L T), q (fun k => if k = e then h*U k else U k) = q U) :
    wilsonExpect4 L T b (fun U => 4*(1 - SU2.normTrace (p U) * SU2.normTrace (q U))) ≤
      (1+3*(1+6*b)*(2+4*exp 1)) * wilsonExpect4 L T b (fun U =>
        1 - SU2.normTrace (U e * q U * (U e)⁻¹ * (p U)⁻¹)) :=
  adjoint_step hL hT hb e p q cp cq hp hq

example (F H : Config4 L T → ℝ) (cf : Continuous F) (ch : Continuous H)
    (he : ∀ (h : SU2) (U : Config4 L T), H (fun k => if k = (x,0) then h*U k else U k) = H U)
    (hf : ∀ (h : SU2) (U : Config4 L T), H (fun k => if k = (x,2) then h*U k else U k) = H U) :
    6 * wilsonExpect4 L T b (fun U => H U ^ 2) ≤ (1+3*(1+6*b)*(2+4*exp 1))^2 *
      wilsonExpect4 L T b (fun U =>
        let p := plaquetteHol4 U x 0 1
        let q := plaquetteHol4 U x 2 1
        (1 - SU2.normTrace (p*q*p⁻¹*q⁻¹))*F U^2 + 2*(H U-F U)^2) :=
  spatial_form hL hT hb x F H cf ch he hf

open YMMassGap.ContinuumTarget YMMassGap.AxisContinuum in
omit hL hT hb in
example {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {g : Gauge} {S : Sector K} (F : Fields g S) (y : K)
    (a : F.V (boost (3/4)) y = y) (c : F.V (boost (-3/4)) y = y) :
    y = inner ℂ S.Ω y • S.Ω := point_vacuum F a c
