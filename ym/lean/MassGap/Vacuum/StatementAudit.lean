import MassGap.Vacuum

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.Vacuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] (S : Sector H) {x : H}

example (h : S.center x ≠ 0) :
    (detector S h).μ = (S.law (S.center x)).map (fun p => p 0) := rfl

example (h : S.center x ≠ 0) :
    ∀ᵐ e ∂(detector S h).μ, 0 < e := excited S h

example (h : S.center x ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    (detector S h).D t = (inner ℂ (S.center x) (S.T t (S.center x))).re :=
  correlation S h ht

example {P : Set H} (hd : Dense (Submodule.span ℂ P : Set H)) (δ : ℝ) :
    S.HasGap δ ↔ 0 < δ ∧ ∀ y ∈ P, ∀ hy : S.center y ≠ 0, δ ≤ (detector S hy).edge :=
  gap_iff S hd

variable {s : Bending.Spectrum} (E : Experiment s) (G : Geometry E) {t δ : ℝ}

example (live : s.Excited) :
    (∀ r : ℝ, r < δ → ∃ᶠ u in atTop, ∃ᶠ n in atTop,
      r * (E.cutoff n).M u ≤ E.split.bend n u + E.κ n/2 * (E.cutoff n).M u +
        E.split.vacuum n u) ↔ δ ≤ s.edge := E.survives_iff live

example (live : s.Excited) (ht : s.cut < t) :
    Tendsto (fun n => E.net n t / (E.cutoff n).M t) atTop
      (𝓝 (Response.second s t / s.N t)) := E.price_limit live ht

example (n : ℕ) (ht : s.cut < t) :
    8 * E.κ n / 9 * (E.cutoff n).M t + 22/15 * E.κ n ^ 2 * G.diagonal n t +
      E.split.vacuum n t ≤ E.net n t := G.lower n ht

example (n : ℕ) (ht : s.cut < t) :
    E.net n t = G.reduced n t + G.discarded n t := G.accounting n ht

example (ht : s.cut < t) (h : Tendsto (fun n => G.discarded n t) atTop atTop) :
    ∀ᶠ n in atTop, G.reduced n t < δ * (E.cutoff n).M t := G.obstruction ht h

example (F : Family S) :
    S.HasGap δ ↔ 0 < δ ∧ ∀ y, ∀ hy : y ∈ F.probes, ∀ h : S.center y ≠ 0,
      (F.read y hy h).Survives δ := F.gap_iff

example (F : Family S) (B : F.Blocks) (hd : 0 < δ)
    (test : ∀ y hy h, ∃ᶠ u in atTop, ∃ᶠ n in atTop,
      δ * ((F.read y hy h).cutoff n).M u ≤ (B y hy h).reduced n u) :
    S.HasGap δ := F.gauss_gap B hd test

example (F : Family S) (hk : Tendsto F.κ atTop atTop) (hx : x ∈ F.probes)
    (h : S.center x ≠ 0) (ht : 0 < t) :
    Tendsto (fun n => ((F.read x hx h).split.bend n t +
      (F.read x hx h).split.vacuum n t) / F.κ n) atTop
      (𝓝 (-(detector S h).M t / 2)) := F.compensation hk hx h ht

example (p : Prediction s t) (ht : s.cut < t) :
    Tendsto p.rate (𝓝[>] (0:ℝ)) (𝓝 (s.M t)) := p.slope ht

example (p : Prediction s t) (ht : s.cut < t) {h : ℝ} (hh : 0 < h) :
    Response.loss (p.U h) p.x (p.fit h) / h ≤ s.M t := p.rate_le ht hh

example (p : Prediction s t) {h : ℝ} (hh : 0 < h) (y : p.H) :
    p.rate h ≤ Response.loss (p.U h) p.x y / h := p.minimum hh y

example (F : Family S) (p : F.Predictions) {spacing : ℕ → ℝ}
    (test : F.PredictionTest p spacing δ) :
    F.Survives δ := F.of_prediction p test

example (p : Prediction s t) (ht : s.cut < t) {h c : ℝ} (hh : 0 < h) (hc : 0 ≤ c) :
    h^2 * (c^2*s.M t - 2/3*c^3*(1+h*s.M t)) ≤ s.M t - p.rate h :=
  p.penalty ht hh hc

example (F : Family S) (p : F.Predictions) {u : ℕ → ℝ} {a : ℝ}
    (hd : 0 < δ) (ok : F.PredictionTest p u δ) (hu : Tendsto u atTop (𝓝 0))
    (ha : ∀ b : ℝ, b < a → ∀ᶠ n in atTop, b ≤ F.κ n * u n ^ 2)
    (hx : x ∈ F.probes) (h : S.center x ≠ 0) :
    δ + a * (detector S h).edge ^ 2 / 6 ≤ (detector S h).edge :=
  F.edge_penalty p hd ok hu ha hx h

variable {g : Gauge} {R : Reference g} (Q : Theory R)

example (F : Family Q.sector) (p : F.Predictions) {u : ℕ → ℝ} {a : ℝ}
    (hd : 0 < δ) (ha : 0 ≤ a) (ok : F.PredictionTest p u δ)
    (hu : Tendsto u atTop (𝓝 0))
    (hs : ∀ b : ℝ, b < a → ∀ᶠ n in atTop, b ≤ F.κ n * u n ^ 2) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ + a*m^2/6 ≤ m ∧ 2*a*δ ≤ 3 :=
  Final.from_spacing Q F p hd ha ok hu hs

example (F : Family Q.sector) (p : F.Predictions) {u : ℕ → ℝ}
    (hd : 0 < δ) (ok : F.PredictionTest p u δ) (hu : Tendsto u atTop (𝓝 0)) :
    ∀ a : ℝ, 3 < 2*a*δ → ∃ᶠ n in atTop, F.κ n * u n ^ 2 < a :=
  Final.spacing_ceiling Q F p hd ok hu

example (p : Prediction s t) (coh : ∀ a b : ℝ, 0 < a → 0 < b →
    p.U a (p.U b p.x) = p.U (a+b) p.x) (c : ℝ) (ht : s.cut < t-2)
    {h : ℝ} (hh : 0 < h) :
    s.M t - p.rate h ≤ h^2 * ((((c-1)*Response.second s t +
      Real.exp (-c)*Response.second s (t-1))/3 + h/2 * Response.second s (t-2)) / s.D t) :=
  p.recovery coh c ht hh

example (F : Family S) (p : F.Predictions) (ok : F.Coherent p)
    {u : ℕ → ℝ} {a : ℝ} (hd : 0 < δ) (ha : 0 ≤ a)
    (allowed : ∀ᶠ n in atTop, 0 < u n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto u atTop (𝓝 0))
    (below : ∀ b : ℝ, b < a → ∀ᶠ n in atTop, b ≤ F.κ n * u n ^ 2)
    (often : ∀ b : ℝ, a < b → ∃ᶠ n in atTop, F.κ n * u n ^ 2 < b) :
    (∀ r : ℝ, 0 < r → r < δ → F.PredictionTest p u r) ↔
      ∀ y ∈ F.probes, ∀ h : S.center y ≠ 0,
        δ + a * (detector S h).edge^2/6 ≤ (detector S h).edge :=
  F.tests_iff p ok hd ha allowed small below often

example (F : Family S) (p : F.Predictions) (ok : F.Coherent p)
    {u : ℕ → ℝ} (hd : 0 < δ) (ha : ∀ᶠ n in atTop, 0 < u n ∧ δ ≤ F.κ n / 2)
    (small : Tendsto u atTop (𝓝 0))
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * u n ^ 2 < ε) :
    S.OpenGap δ ↔ ∀ r : ℝ, 0 < r → r < δ → F.PredictionTest p u r :=
  F.subcritical_iff p ok hd ha small cheap

example (F : Family Q.sector) (p : F.Predictions) (ok : F.Coherent p)
    {u : ℕ → ℝ} (pos : ∀ᶠ n in atTop, 0 < u n)
    (grow : Tendsto F.κ atTop atTop)
    (small : Tendsto u atTop (𝓝 0))
    (cheap : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * u n ^ 2 < ε) :
    (∃! m : ℝ, Final.AtMass Q m) ↔ ∃ r > 0, F.PredictionTest p u r :=
  (Final.unique_mass Q).symm.trans (Final.massive_iff_flexibility Q F p ok pos grow small cheap)

section
open YMMassGap.Vacuum.Magnetic
variable {ι A : Type} [Fintype ι] [CommRing A] [Algebra ℝ A]
  (C : Magnetic.Core ι A) (f : A) (i : ι)

example : C.H (C.X i C.ℓ) = -C.X i C.V := C.source i

example : C.avg (grad C.X (C.X i C.ℓ) (C.X i C.ℓ)) =
    -C.avg (C.X i (C.force i))/2 := C.contact i

example : C.avg (C.H f * C.H f) = ∑ i, (C.raw f i -
    2*C.avg (C.X i f * grad C.X (C.X i C.ℓ) f)) := C.bochner f

example (a : ι → ℝ) (ha : ∀ i, 0 < a i) (u : ι → A) :
    ∑ i, (C.raw f i + 2*C.avg (C.force i * u i) - a i*C.contactCost i -
      C.square f i (u i)/a i) ≤ C.avg (C.H f * C.H f) := C.measured f a ha u

example (hd : ∀ i, 0 < C.stiffness i) :
    ∑ i, (C.raw f i - 2*((C.power i * C.coupling f i +
        Real.sqrt (C.defect i * C.spread f i)) / C.stiffness i)) ≤
      C.avg (C.H f * C.H f) := C.certified f hd

example {B : Magnetic.Box} (y : Probe B) (ht : y.law.cut < t) :
    Response.second y.law t / y.law.D t =
      y.bend t + B.κ/2*y.law.M t + y.vacuum t := y.split ht

example {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Magnetic.Box}
    (read : ∀ y ∈ P, ∀ h : Q.sector.center y ≠ 0, Magnetic.Match B (detector Q.sector h))
    (hd : 0 < δ)
    (test : ∀ y hy h, ∀ r : ℝ, r < δ → ∃ᶠ u : ℝ in atTop, ∃ᶠ n in atTop,
      ((read y hy h).probe n).Pass u r) :
    ∃ m : ℝ, Final.AtMass Q m ∧ δ ≤ m := Final.from_magnetic Q total read hd test

example (p : Prediction s t) (ht : s.cut < t) {h : ℝ} (hh : 0 < h) :
    (1 - 2 * (s.D (t + h) / s.D t) ^ 2 * (s.D (t + 2 * h) / s.D t) /
      ((s.D (t + h) / s.D t) ^ 2 + (s.D (t + 2 * h) / s.D t) ^ 2)) / h ≤ p.rate h :=
  p.incoherent_lower ht hh

example (ht : s.cut < t) {h : ℝ} (hh : 0 < h) :
    (Prediction.extremal s t ht).rate h =
      (1 - 2 * (s.D (t + h) / s.D t) ^ 2 * (s.D (t + 2 * h) / s.D t) /
        ((s.D (t + h) / s.D t) ^ 2 + (s.D (t + 2 * h) / s.D t) ^ 2)) / h :=
  Prediction.extremal_rate s ht hh

example (F : Family Q.sector) (p : F.Predictions)
    {u : ℕ → ℝ} (pos : ∀ᶠ n in atTop, 0 < u n)
    (grow : Tendsto F.κ atTop atTop)
    (small : Tendsto u atTop (𝓝 0))
    (linear : ∃ B : ℝ, ∃ᶠ n in atTop, F.κ n * u n ≤ B) :
    (∃! m : ℝ, Final.AtMass Q m) ↔ ∃ r > 0, F.PredictionTest p u r :=
  (Final.unique_mass Q).symm.trans (Final.incoherent_massive_iff Q F p pos grow small linear)

example :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (S : Sector H) (F : Family S) (p : F.Predictions) (u : ℕ → ℝ),
      S.OpenGap 1 ∧
      (∀ᶠ n in atTop, 0 < u n ∧ 1 ≤ F.κ n / 2) ∧
      Tendsto F.κ atTop atTop ∧
      Tendsto u atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, F.κ n * u n ^ 2 < ε) ∧
      ∀ r : ℝ, 0 < r → ¬ F.PredictionTest p u r :=
  incoherent_subcritical_false

example [DecidableEq ι] (S : ι → Finset ι) (hd : ∀ i, 0 < C.localStiff i (S i)) :
    C.localFloor S f ≤ C.avg (C.H f * C.H f) := C.local_certified S f hd

example :
    let C := coupledGaussianCore 1 4 zero_lt_one (by norm_num)
    let f : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0
    (∀ i, 0 < C.stiffness i) ∧
    C.avg (grad C.X f f) = 1 ∧
    C.avg (C.H f * C.H f) = 2 ∧
    C.floor f = -254 / 257 ∧
    C.floor f < 0 := coupledGaussian_floor_neg
end
