import MassGap.SelfRotor

noncomputable section
set_option autoImplicit false
open Set Real Filter Topology MeasureTheory
open YMMassGap Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget YMMassGap.SelfRotor
open scoped RealInnerProductSpace Matrix

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {r q x y d : ℝ}

example (z : Vec 3) {u : Fin 3 → Fin 6 → Vec 3}
    (h : SiteLaw su2 z u) : (z ⬝ᵥ z)/3 ≤ price u := two z h

example (z : Vec 8) {u : Fin 8 → Fin 6 → Vec 8}
    (h : SiteLaw su3 z u) : (z ⬝ᵥ z)/2 ≤ price u := three z h

example (g : Gauge) (z : Vec g.d) {u : Fin g.d → Fin 6 → Vec g.d}
    (h : SiteLaw g.alg z u) : g.ca/6 * (z ⬝ᵥ z) ≤ price u := gauge g z h

example (hr : 0 ≤ r) {v : ℝ → H} {E : ℝ → ℝ}
    (hc : ContinuousOn v (Icc 0 r))
    (hf : ∀ s ∈ Ioo 0 r, HasDerivAt (fun t => ‖v t‖^2) (-2*E s) s)
    (hg : ∀ s ∈ Ioo 0 r, ‖v s‖^2 / 3 ≤ E s) :
    ‖v r‖ ≤ exp (-(r/3))*‖v 0‖ := color_decay hr hc hf hg

example [CompleteSpace H] (hr : 0 ≤ r)
    {Y F : ℝ → H} (hc : ContinuousOn Y (Icc 0 r))
    (hd : ∀ s ∈ Ioo 0 r, HasDerivAt Y (-F s) s)
    (hi : IntervalIntegrable F volume 0 r)
    (hb : ‖Y r‖ ≤ exp (-(r/3))*q) :
    ‖Y 0 - ∫ s in (0:ℝ)..r, F s‖ ≤ exp (-(r/3))*q :=
  duhamel hr hc hd hi hb

example (a b c e : H) (h : ⟪a,e⟫+⟪b,c⟫ = 3*x) :
    ⟪a,c⟫-x = ⟪a-(1/3:ℝ) • b,c-(1/3:ℝ) • e⟫ - ⟪b,e⟫/9 :=
  energy a b c e x h

example {a b c e f g : H} (ha : Leg a b c q d) (hb : Leg e f g q d)
    (hd : d ≤ 1) :
    |pair a c e g - pair b c f g| ≤ 5*q^2*d := pair_error ha hb hd

example {K : ℕ → ℝ} (h : Matches K x) :
    Tendsto K atTop (𝓝 x) := cumulant_limit h

example {A : Type*} [Finite A] (lost count : A → ℝ) (step : A → A → Prop)
    (mirror : ∀ a b, step a b → ∃ c, count b + count c = 2*count a ∧
      2*lost a ≤ lost b + lost c)
    (spread : ∀ a, ∃ t, Relation.ReflTransGen step a t ∧ lost t ≤ d*count t)
    (z : A) : lost z ≤ d*count z := SelfRotor.reflect lost count step d mirror spread z

example {G C n E m : ℝ} (hG : 0 < G)
    {z v : ℝ → ℝ} (hc : ContinuousOn z (Icc 0 (1/G)))
    (hd : ∀ s ∈ Ioo 0 (1/G), HasDerivAt z (v s) s)
    (hr : ∀ s ∈ Ioo 0 (1/G), v s ≤ 2*(C*G*n)*z s)
    (hi : z 0 ≤ exp (2*E/G)) (hm : exp (G*d*n/2)*m ≤ z (1/G)) :
    m ≤ exp (2*E/G + (2*C-G*d/2)*n) := defects hG hc hd hr hi hm

example {S D : H →L[ℝ] H} (hr : 0 ≤ r) (hq : 0 < q)
    (bridge : ∀ a b : H, ‖a‖ = 1 → ‖b‖ = 1 → ∃ z,
      Nonempty (Overlap r q z ⟪b,S a⟫) ∧ Nonempty (Overlap r q z ⟪b,D a⟫)) :
    ‖S-D‖ ≤ 6*(1+r)*q := heat_norm hr hq bridge

example (hu : x < 1) (hp : 1-x ≤ y) (hp' : y ≤ 1) (hq : 0 ≤ q)
    (hl : q ≤ y) (ha : |q-r| ≤ x) : |q/y-r| ≤ 2*x :=
  normalized hu hp hp' hq hl ha

example {C τ : ℝ} {G κ D : ℕ → ℝ} (hτ : 0 ≤ τ)
    (hg : Tendsto G atTop atTop)
    (hk : ∀ᶠ n in atTop, κ n ≤ exp (G n / 4))
    (h : ∀ᶠ n in atTop, 1-(1+4*κ n*τ)*exp (2*C-3*G n/8) ≤ D n ∧ D n ≤ 1) :
    Tendsto D atTop (𝓝 1) := persistence hτ hg hk h

example (h : OddTest x y r q) : |x-y| ≤ q*exp (-r) := odd_error h

example [CompleteSpace H] {S : ContinuousOSSystem}
    (F : Axis.Family S H) {p : ℕ → ℝ} (hd : ∀ j, 0 ≤ p j)
    (test : ∀ j, ∀ a b : H, ‖a‖ = 1 → ‖b‖ = 1 →
      ∃ z : ℕ → ℝ, Seen z ⟪b,F.K j a⟫ ∧ ∃ᶠ n in atTop, |z n| ≤ p j)
    (mean : ∃ᶠ n in atTop, ∑ j ∈ Finset.range n, p j ≤ (n:ℝ)/10^25) :
    ∃ᶠ j : ℕ in atTop,
      HasContinuousGap (osContSemigroup S) (osContVac S) (F.s₀ / 2^j / 2) :=
  axis_gap F hd test mean

example {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Sector V) {P : Set V} (total : Dense (Submodule.span ℂ P : Set V))
    {K : V → ℝ → ℕ → ℝ}
    (hm : ∀ z ∈ P, ∀ t > 0, Matches (K z t) (diag S (S.center z) t))
    (hd : 0 < d) (hz : ∀ z ∈ P, ∃ h > 0, ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop,
      K z (t+h) n ≤ exp (-d*h)*K z t n) : S.HasGap d :=
  SelfRotor.gap S total hm hd hz

example {g : Gauge} {R : Reference g} (Q : Theory R) {E : Type*} [TopologicalSpace E]
    {A : E → Q.H} (hc : Continuous A) (ht : LocallyTotal A)
    {K : E → ℝ → ℕ → ℝ} {U : Set E} (hu : ¬ IsMeagre U)
    (hm : ∀ u ∈ U, ∀ t > 0, Matches (K u t) (diag Q.sector (Q.sector.center (A u)) t))
    (hr : ∀ u ∈ U, ∃ δ > 0, Drops (K u) δ) : Q.Massive :=
  massive_of_returns Q hc ht hu hm hr

example (w v Ω : H) (hΩ : ‖Ω‖ = 1) (hv : ⟪v,Ω⟫ = 0)
    (hq : 0 ≤ q) (hl : q < 1) (hp : 0 ≤ d)
    (vac : |⟪Ω,w⟫| ≤ q*‖w‖) (packet : |⟪v,w⟫| ≤ d*‖w‖) :
    |⟪v,w-⟪Ω,w⟫ • Ω⟫| ≤ d / √(1-q^2) * ‖w-⟪Ω,w⟫ • Ω‖ :=
  rare w v Ω hΩ hv hq hl hp vac packet

example {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : X → ℝ) (ν : Measure X) {ε δ t L : ℝ}
    (hm : Measurable h) (hi : Integrable h μ) (hi₂ : Integrable (fun z => (h z)^2) μ)
    (hL : 0 ≤ L) (patch : ∫ z, |h z| ∂μ ≤ ε)
    (conditional : ∀ A : Set X, MeasurableSet A → (∫ z in A, (h z)^2 ∂μ) ≤ ν.real A)
    (compare : ∀ A : Set X, MeasurableSet A → ν.real A ≤ t + L*(μ.real A + δ)) :
    ∫ z, (h z)^2 ∂μ ≤ ε + t + L*(ε+δ) := upgrade h ν hm hi hi₂ hL patch conditional compare

example {m : ℝ} (v z : H) (hv : ⟪v,z⟫ = ‖v‖^2)
    (he : ∀ u : H, ‖u‖ = 1 → (∃ c : ℝ, u = c • v) → |⟪u,z⟫|^2 ≤ m)
    (hm : 0 ≤ m) : ‖v‖^2 ≤ m := leakage v z hv he hm
