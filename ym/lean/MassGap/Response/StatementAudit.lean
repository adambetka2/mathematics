import MassGap.Response

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology Real YMMassGap YMMassGap.Bending YMMassGap.Response
open Gromov.Quantum.Transfer
open scoped RealInnerProductSpace

section Hilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {T Q : H →L[ℝ] H} {Ω : H} (B : Block T Ω)
include B

example (x u : H) :
    ‖x‖^2 - ⟪x,T x⟫ ≤ ‖x‖^2 - 4*⟪T x,u⟫ + 2*‖u‖^2 + 2*‖T u‖^2 :=
  Response.lower B x u

example {q : ℝ} (hq : 0 < q) :
    (∀ x u, ⟪x,Ω⟫ = 0 → ⟪u,Ω⟫ = 0 →
       ((1-q^2)/(1+q^2))*‖x‖^2 ≤ loss T x u) ↔
       ∀ x, ⟪x,Ω⟫ = 0 → ‖T x‖ ≤ q*‖x‖ := floor_iff_norm B hq

example [CompleteSpace H] :
    ∃ Q U : H →L[ℝ] H, ∀ x, U x + T (T (U x)) = T x ∧
      Q x + T (T (Q x)) = x - T (T x) ∧
      loss T x (U x) = ⟪x,Q x⟫ ∧
      ∀ v, loss T x v = ⟪x,Q x⟫ + 2*‖v-U x‖^2 + 2*‖T (v-U x)‖^2 := realization B

example (hq : ∀ x, Q x + T (T (Q x)) = x - T (T x))
    (S : Spectrum) {h : ℝ} (hh : 0 < h) (x : ℝ → H)
    (hy : ∀ᶠ t in atTop, ‖x t‖ = 1 ∧ ⟪x t,T (T (x t))⟫ = S.D (t+2*h)/S.D t ∧
      ‖T (T (x t))‖^2 = S.D (t+4*h)/S.D t) :
    Tendsto (fun t => ⟪x t,Q (x t)⟫) atTop (𝓝 (fraction (exp (-h*S.edge)))) :=
  readout B hq S hh x hy

example (hq : ∀ x, Q x + T (T (Q x)) = x - T (T x))
    (S : Spectrum) {h : ℝ} (hh : 0 < h) (x : ℝ → H)
    (hy : ∀ᶠ t in atTop, ‖x t‖ = 1 ∧ ⟪x t,T (T (x t))⟫ = S.D (t+2*h)/S.D t ∧
      ‖T (T (x t))‖^2 = S.D (t+4*h)/S.D t) :
    Tendsto (fun t => ⟪x t,Q (x t)⟫ - fraction (1-√(scan S h t))) atTop (𝓝 0) :=
  quantum_calibration S B hq hh x hy

omit B in
example {U : ℝ → H →L[ℝ] H} (x : H) (u : ℝ → H) (c : ℝ → ℝ) {E : ℝ}
    (h₀ : c 0 = ‖x‖^2) (hd : Tendsto (fun h => (c 0-c h)/h) (𝓝[>] (0:ℝ)) (𝓝 E))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ), Block (U h) Ω ∧ u h + U h (U h (u h)) = U h x ∧
      c h = ⟪x,U h x⟫ ∧ c (2*h) = ⟪x,U h (U h x)⟫) :
    Tendsto (fun h => loss (U h) x (u h)/h) (𝓝[>] (0:ℝ)) (𝓝 E) :=
  quantum_slope x u c h₀ hd hs
end Hilbert

example (S : ContinuousOSSystem) {m h : ℝ} (hm : 0 < m) (hh : 0 < h) :
    Response.Floor (osContSemigroup S h) (osContVac S) (fraction (exp (-m*h))) ↔
      HasContinuousGap (osContSemigroup S) (osContVac S) m := physical_iff S hm hh

example {g2 L m h : ℝ} (hg : 0 < g2) (hl : 0 < L) (hm : 0 < m) (hh : 0 < h) :
    Response.Floor (osContSemigroup (ym2DCylinderOS g2 L hg hl) h)
      (osContVac (ym2DCylinderOS g2 L hg hl)) (fraction (exp (-m*h))) ↔
      m ≤ (3/8 : ℝ)*g2*L := cylinder hg hl hm hh

example {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) :
    Response.Floor (osTransfer (wilson4DInfiniteOS b hb)) (osVac (wilson4DInfiniteOS b hb))
      (fraction (exp (-Feedback.rate b))) := wilson hb

example {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {l g q : X → ℝ} (P : Profile l g q) :
    (∃ x, q x < 0) ∧ (∃ x, 0 < q x) := opposite_signs P

example {G : Type*} [Group G] (x u v : G) :
    x*(x*u)⁻¹*(x*u*v) = x*v ∧ (x*u*v)*(x*u)⁻¹*x = x*(u*v*u⁻¹) :=
  two_orders x u v

example {c S A : ℝ → ℝ} {a b κ H R L : ℝ}
    (hc : Tendsto (fun h => (c h - (c 0 - h*a + h^2*b/2))/h^2) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hs : Tendsto (fun h => S h/(4*h^2)) (𝓝[>] (0:ℝ)) (𝓝 (κ^2*H)))
    (ha : Tendsto (fun h => A h/(4*h^2)) (𝓝[>] (0:ℝ)) (𝓝 (κ^2*R)))
    (bochner : b = κ^2*(H+R-2*L)) :
    Tendsto (fun h => (c 0-2*c h+c (2*h)-(S h+A h)/4)/h^2) (𝓝[>] (0:ℝ)) (𝓝 (-2*κ^2*L)) :=
  measured_curvature hc hs ha bochner

section Stress
variable {S : Spectrum} {X : ℝ → ℝ} (W : Stress S X) {t h : ℝ}

example : Tendsto (fun t => second S t / S.D t) atTop (𝓝 (S.edge^2)) := second_limit S

example (hh : 0 < h) : Tendsto (scan S h) atTop (𝓝 ((1-exp (-h*S.edge))^2)) :=
  scan_limit S hh

include W
example (ht : S.cut < t) (hh : 0 < h) :
    5/3*h^2*X (Square.r t (4*h*t))/(t^2*S.D t) ≤ scan S h t := dominates W ht hh

example (hh : 0 < h) (hz : S.edge = 0) :
    Tendsto (traceSignal S X h) atTop (𝓝 0) := trace_collapse W hh hz

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m g β p : ℝ} (G : ℝ → ℝ) (hg : 0 < g)
    (ha : ∀ t, S.cut < t → X t = (-β/(2*g^3))^2*G t)
    (hh : 0 < h) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, p ≤ traceSignal S (fun u => (-β/(2*g^3))^2*G u) h t)
    (packets : Descent.Completion.HasPackets V m S.edge) :
    0 < -log (1-√p)/(2*h) ∧ -log (1-√p)/(2*h) ≤ m :=
  anomaly_sector W G hg ha hh hp hu hs packets

example (ht : S.cut < t) :
    (5/3*X t+W.shear t)/(t^2*S.D t) = second S t / S.D t - 11*S.M t/t + 24/t^2 :=
  stress_identity W ht

variable {A : ℕ → Spectrum} {κ : ℕ → ℝ} (R : Refinement A S) (B : Response.Split A κ)
include R B

example :
    (∀ t, S.cut < t → Tendsto (fun n => B.corrected n t) atTop (𝓝 (W.total t))) ∧
    Tendsto W.total atTop (𝓝 (S.edge^2)) := iterated_limit W R B

omit W in
example (ht : S.cut < t) (hk : Tendsto κ atTop atTop) :
    Tendsto (fun n => (B.bend n t+B.vacuum n t)/κ n) atTop (𝓝 (-S.M t/2)) :=
  compensation R B ht hk

omit W in
example (ht : S.cut < t) (hm : 0 < S.M t) (hk : Tendsto κ atTop atTop) :
    ∀ᶠ n in atTop, B.vacuum n t < -(κ n*S.M t)/4 := vacuum_negative R B ht hm hk
end Stress

section Envelope
variable {S : Spectrum} {X : ℝ → ℝ} (W : Stress S X) {h p : ℝ}
include W

example (hh : 0 < h) :
    Tendsto (W.endpoint h) atTop (𝓝 ((h*S.edge/exp (h*S.edge))^2)) :=
  endpoint_limit W hh

example (hh : 0 < h) (hs : ∃ᶠ t in atTop, p ≤ traceSignal S X h t) :
    p ≤ (h*S.edge/exp (h*S.edge))^2 ∧ p ≤ (1/exp 1)^2 :=
  ⟨trace_envelope W hh hs,scalar_cap W hh hs⟩

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m : ℝ} (hh : 0 < h) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, p ≤ traceSignal S X h t)
    (packets : Descent.Completion.HasPackets V m S.edge) :
    √p/(2*h*(1-√p)) ≤ m := sector_floor W hh hp hu hs packets

end Envelope
