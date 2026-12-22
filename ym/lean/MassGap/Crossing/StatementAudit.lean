import MassGap.Crossing

noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory YMMassGap.Bending YMMassGap.Response
open YMMassGap.Crossing
open scoped RealInnerProductSpace

section Local
variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {l : X → ℝ} {d : X → E} {T : X → E →L[ℝ] E} (J : Jet l d T)

include J

example (y : X) (h : d y ≠ 0) :
    ∃ x, 0 < ‖d x‖^2 ∧ T x (d x) = 0 ∧ ∀ z, ‖d z‖^2 ≤ ‖d x‖^2 :=
  zero_peak J y h

example (y : X) {s w : ℝ} (osc : ∀ x, |l x-l y| ≤ w) (budget : |s| * w < ‖d y‖^2) :
    ∃ x, 0 < ‖d x‖^2 ∧ T x (d x) = s • d x ∧
      ∀ z, ‖d z‖^2+s*l z ≤ ‖d x‖^2+s*l x :=
  peak J y osc budget

example (y : X) {L b E₀ s : ℝ} (hl : 0 < L) (hb : 16 ≤ b)
    (trial : E₀ ≤ L*(3/20 + b*(1-(2/5)^4)))
    (vac : b*L-E₀ ≤ ‖d y‖^2)
    (diam : ∀ x, |l x-l y| ≤ 2*π*√L*‖d y‖)
    (hs : |s| < √b/(16*π)) :
    ∃ x, 0 < ‖d x‖^2 ∧ T x (d x) = s • d x :=
  wilson_peak J y hl hb trial vac diam hs

omit J in
example [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    {η : X → ℝ} {a : X → E} {ε : ℝ}
    (hr : Continuous T) (hl : Continuous l) (hd : Continuous d)
    (ha : Continuous a) (hη : Continuous η)
    (h : ∀ x, η x ≠ 0 → 0 < ε^2*‖d x‖^2-‖T x (d x)‖^2-(0:ℝ)^2)
    (h₀ : ∃ x, η x ≠ 0) :
    ∃ k : ℝ, 0 < k ∧
      ((0 < ∫ x, margin (T x) ε (rotC (a x) (d x) (k*η x) (k*l x)) (η x*cos (k*l x)) ∂μ) ∨
       (0 < ∫ x, margin (T x) ε (rotS (a x) (d x) (k*η x) (k*l x)) (η x*sin (k*l x)) ∂μ)) :=
  packet μ hr hl hd ha hη h h₀
end Local

section Mix
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {N J V : LinearMap.BilinForm ℝ E}

example {n : ℕ} (C : E →ₗ[ℝ] (Fin n → ℝ)) (sym : V.IsSymm)
    (hp : Blocks V (n+1)) (hn : Blocks (-V) (n+1)) :
    ∃ x y, C x = 0 ∧ C y = 0 ∧ V x x = 0 ∧ 0 < V x y ∧ x ≠ 0 :=
  constrained C sym hp hn

example (hn : N.IsSymm) (hj : J.IsSymm) (hv : V.IsSymm)
    (pos : ∀ z, 0 ≤ N z z) (cost : ∀ z, 0 ≤ J z z) {r : ℝ} (hr : 0 < r)
    (blocks : Blocks (V-r • J) 4) {x : E} (hx : V x x < 0) :
    ∃ z, V z z = 0 ∧ N x x ≤ N z z ∧ J z z ≤ J x x - V x x/r :=
  repair hn hj hv pos cost hr blocks hx

example (hn : N.IsSymm) (hj : J.IsSymm) (hv : V.IsSymm)
    (pos : ∀ z, 0 ≤ N z z) (cost : ∀ z, 0 ≤ J z z)
    {b L : ℝ} (hb : 16 ≤ b)
    (blocks : Blocks (V-(√b/(32*π)) • J) 4)
    {x : E} (unit : N x x = 1) (hx : V x x < 0)
    (bound : -(7*b*L)*J x x ≤ V x x) :
    ∃ z, V z z = 0 ∧ 1 ≤ N z z ∧ J z z ≤ (1+224*π*L*√b)*J x x :=
  wilson_repair hn hj hv pos cost hb blocks unit hx bound
end Mix

section Spectral
variable {S : Spectrum} {V : ℝ → ℝ} {a t δ : ℝ}

example (hx : S.Excited) :
    Tendsto (fun u => (∫ E, E*(E*exp (-u*E)) ∂S.μ)/S.N u) atTop (𝓝 S.edge) :=
  edge_limit hx

example (hx : S.Excited) {κ : ℝ} (hk : 0 < κ)
    (geo : ∀ u, S.cut < u → ∃ A F Q D : ℝ, 0 ≤ D ∧ S.N u = κ*Q ∧
      Q / 3 + 2 * D / 5 ≤ A ∧ A ≤ 6 * F ∧ second S u = κ^2*(D+A+F+Q/2)+V u) :
    Balance S (8*κ/9) V := gauss_balance hx hk geo

example (B : Balance S a V) (hs : ∃ᶠ u in atTop, V u = 0) : a ≤ S.edge :=
  recurrent_zero B hs

example (B : Balance S a V) (hs : S.edge < a) :
    ∀ᶠ u in atTop, V u < 0 := eventual_negative B hs

example (B : Balance S a V) (ht : S.cut < t) (hz : V t = 0) :
    (a-S.M t)*S.M t ≤ -deriv S.M t := cancellation_price B ht hz

example (B : Balance S a V) (ht : S.cut < t) (hz : V t = 0)
    (st : deriv S.M t = 0) : a ≤ S.M t := stationary B ht hz st

example (B : Balance S a V) (hs : ∃ᶠ u in atTop, -δ*S.N u ≤ V u) :
    a-δ ≤ S.edge := persistent B hs

example {A : ℕ → Spectrum} {κ : ℕ → ℝ} {W : ℕ → ℝ → ℝ} (R : Refinement A S)
    (h : ∀ n, Balance (A n) (8*κ n/9) (W n))
    (ht : S.cut < t) (hm : 0 < S.M t) (hk : Tendsto κ atTop atTop)
    {c : ℝ} (hc : c < 8/9) :
    ∀ᶠ n in atTop, W n t < -c*κ n*(A n).N t := refinement_deficit R h ht hm hk hc
end Spectral

example {b p g vp vg : ℝ} (hb : 2 ≤ b) (hp : 0 < p) (hg : 0 < g)
    (neg : -(24/b^3)*p ≤ vp) (hn : vp < 0) (pos : b*g ≤ vg) :
    ∃ α : ℝ, 0 < α ∧ vp+α^2*vg = 0 ∧ p+α^2*g ≤ (1+24/b^4)*p :=
  rotor_mix hb hp hg neg hn pos

example {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {T w : X → ℝ} {a c : ℝ} (hw : Integrable w μ)
    (ht : Integrable (fun x => T x*w x) μ)
    (h₂ : Integrable (fun x => T x^2*w x) μ)
    (range : ∀ᵐ x ∂μ, 0 ≤ w x ∧ (w x ≠ 0 → -a ≤ T x ∧ T x ≤ c))
    (cancel : (∫ x, T x*w x ∂μ) = 0) :
    (∫ x, T x^2*w x ∂μ) ≤ a*c*∫ x, w x ∂μ :=
  residual μ hw ht h₂ range cancel

section Density
open YMMassGap
variable {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N V : LinearMap.BilinForm ℝ E} {i : E →ₗ[ℝ] H}

example (P : Rich i N V) :
    closure {z : H | ∃ x, V x x = 0 ∧ i x = z} = closure (range i) :=
  same_closure P

example (S : ContinuousOSSystem) {j : E →ₗ[ℝ] OSContHilbert S}
    (P : Rich j N V) (dense : closure (range j) = {x | ⟪x,osContVac S⟫ = 0})
    {m h : ℝ} (hm : 0 < m) (hh : 0 < h) :
    (∀ x u, V x x = 0 → ⟪u,osContVac S⟫ = 0 →
      ((1-exp (-m*h)^2)/(1+exp (-m*h)^2)) * ‖j x‖^2 ≤
        loss (osContSemigroup S h) (j x) u) ↔
      HasContinuousGap (osContSemigroup S) (osContVac S) m :=
  gap_test S P dense hm hh
end Density
