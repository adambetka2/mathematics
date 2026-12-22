import Gromov.Quantum.LocalSweep

set_option autoImplicit false
noncomputable section
open scoped RealInnerProductSpace
open Gromov.Quantum.Transfer Gromov.Quantum.LocalSweep

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {Q : W →L[ℝ] W} {Ω : W}

example (B : Block Q Ω) (N : ℕ) {L u v : W} {b w a : ℝ}
    (ha : 0 < a) (hu : ‖u‖^2 ≤ b) (hv : ‖v‖^2 ≤ b) (hc : ⟪u,v⟫ = w)
    (hl : ⟪L,u⟫ = b) (hr : ⟪L,v⟫ = b)
    (he : (N:ℝ) * (‖(2:ℝ)⁻¹ • (u+v)‖^2 -
      ⟪(2:ℝ)⁻¹ • (u+v), Q ((2:ℝ)⁻¹ • (u+v))⟫) ≤ a * ((b-w)/2)) :
    ‖L‖^2 - ⟪L,Q^[N] L⟫ ≤ (1+a) * (‖L‖^2-b) :=
  two_sided B N ha hu hv hc hl hr he

example {L V Z : W} {b w price : ℝ} (hb : ⟪L,V⟫ = b)
    (hv : ‖V‖^2 + (b-w)/2 ≤ b) (hp : 0 ≤ price) (hw : w ≤ b)
    (hc : ⟪Z,V⟫^2 ≤ price * ((b-w)/2)) :
    b ≤ ‖L-Z‖^2 + price :=
  local_correction hb hv hp hw hc

example {v x y δ : ℝ} (hd : 0 ≤ δ) (hx : 0 ≤ x) (hxv : x ≤ v) (hy : 0 ≤ y)
    (h : x * (v - y) ≤ Real.exp δ ^ 2 * (y * (v - x))) :
    x - y ≤ Real.tanh (δ / 2) * v :=
  odds_bound_tanh hd hx hxv hy h

example {d : ℝ} (hd : 0 ≤ d) :
    let e := Real.exp (d / 2)
    let p : Bool → ℝ := fun b => if b then e / (1 + e) else 1 / (1 + e)
    let q : Bool → ℝ := fun b => if b then 1 / (1 + e) else e / (1 + e)
    let f : Bool → ℝ := fun b => if b then 1 else 0
    (∀ b, 0 ≤ p b) ∧ (∀ b, 0 ≤ q b) ∧
    (∑ b : Bool, p b = 1) ∧ (∑ b : Bool, q b = 1) ∧
    (∀ b₁ b₂ : Bool, p b₁ * q b₂ ≤ Real.exp d * (p b₂ * q b₁)) ∧
    |(∑ b : Bool, f b * p b) - (∑ b : Bool, f b * q b)| = Real.tanh (d / 4) :=
  tv_tanh_sharp hd

example (k : ℝ) {w w' : ℝ → ℝ}
    (hw : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt w (w' θ) θ)
    (hc : ContinuousOn w' (Set.uIcc (0 : ℝ) Real.pi)) :
    let v : ℝ → ℝ := fun θ => Real.sin θ * w θ
    let v' : ℝ → ℝ := fun θ => Real.cos θ * w θ + Real.sin θ * w' θ
    let I : ℝ := ∫ θ in (0 : ℝ)..Real.pi, v θ ^ 2 * s3Weight 2 k θ
    max 3 (k + 1 / 2) * I ≤
      ∫ θ in (0 : ℝ)..Real.pi, (v' θ ^ 2 + 2 * w θ ^ 2) * s3Weight 2 k θ ∧
    max 3 (k + 1 / 2) * I ≤
      ∫ θ in (0 : ℝ)..Real.pi, (v' θ ^ 2 + 2 * w θ ^ 2 + k * Real.cos θ * v θ ^ 2) * s3Weight 2 k θ :=
  s3_one_link_gap k hw hc
