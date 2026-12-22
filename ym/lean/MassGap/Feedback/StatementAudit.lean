import MassGap.Feedback

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Topology YMMassGap YMMassGap.Feedback YMMassGap.Bending
open scoped RealInnerProductSpace

section Lattice

example {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) :
    HasTransferGap (osTransfer (wilson4DInfiniteOS b hb))
      (osVac (wilson4DInfiniteOS b hb))
      (gap ((1-18*b)*(1-2*b)/(b*(1+6*b)))) :=
  (wilson_gap hb).1

example {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) (n : ℕ)
    (x : OSHilbert (wilson4DInfiniteOS b hb))
    (hx : ⟪x,osVac (wilson4DInfiniteOS b hb)⟫ = 0) :
    ‖(osTransfer (wilson4DInfiniteOS b hb))^[n] x‖ ≤ Real.exp (-rate b)^n * ‖x‖ ∧
    Real.exp (-rate b) < 2*b := wilson_norm hb n hx

example {L T : ℕ} [NeZero L] [NeZero T] {b : ℝ} (hp : 0 < b) (hu : b < 1/18)
    (e : Link4 L T) :
    ∑ f, wilson4DMatrix (b/4) e f * weight b f ≤ weight b e :=
  harmonic ⟨hp,hu⟩ e

example {r : ℝ} (hp : 0 < r) : gap (r*(4+r)) = 2*gap r := double_rate hp
end Lattice

section Projections
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (K : Submodule ℝ H) [K.HasOrthogonalProjection]

example (x : H) (u : H →ₗᵢ[ℝ] H) (hu : ∀ p ∈ K, u p = p) :
    ‖u x - x‖^2 ≤ 4 * ‖x-K.starProjection x‖^2 := resample K u hu x

example {l y r : H} {d a b : ℝ} (hl : l ∈ K) (hr : r ∈ K)
    (nl : ‖l‖^2 = d) (ny : ‖y‖^2 = d) (nr : ‖r‖^2 = d)
    (hy : ⟪l,y⟫ = a) (hz : ⟪r,y⟫ = a) (hb : ⟪l,r⟫ = b) :
    ‖y-K.starProjection y‖^2 + ‖K.starProjection ((2:ℝ) • y - (l+r))‖^2/4 =
       3*d/2 - 2*a + b/2 := Feedback.midpoint K hl hr nl ny nr hy hz hb

example {S : Spectrum} {h η : ℝ} (B : Path S K h) (hh : 0 < h) (hf : Retains B η)
    (hi : 0 < η) (hl : η < 1) :
    Real.log ((1+η)/(1-η))/(2*h) ≤ S.edge := detector B hh hf hi hl

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {S : Spectrum} {h η m : ℝ} (B : Path S K h) (hh : 0 < h) (hf : Retains B η)
    (hi : 0 < η) (hl : η < 1) (hp : Descent.Completion.HasPackets V m S.edge) :
    Real.log ((1+η)/(1-η))/(4*h) ≤ m := (sector B hh hf hi hl hp).2
end Projections

section Windows
variable {S : DiscreteOSSystem} {Ω : Type*} {B : MeasurableSpace Ω}
  [m : MeasurableSpace Ω] {μ : Measure Ω} [hm : Fact (B ≤ m)] (W : Window S Ω B μ)

example (x : Lp ℝ 2 μ) :
    residual B x = ‖x-(condExpL2 ℝ ℝ hm.out x : Lp ℝ 2 μ)‖^2 := rfl

example {η : ℝ} (hf : ∀ x, ⟪x,osVac S⟫ = 0 → η * ‖x‖^2 ≤ residual B (W.mid x))
    (hi : 0 < η) (hl : η < 1) :
    HasTransferGap (osTransfer S) (osVac S) (Real.log ((1+η)/(1-η))/2) := W.gap hf hi hl

example {η : ℝ} (hf : W.Flexible η) (hi : 0 < η) (hl : η < 1)
    (x : OSHilbert S) (hx : ⟪x,osVac S⟫ = 0) :
    ‖osTransfer S x‖^2 ≤ ((1-η)/(1+η))*‖x‖^2 := W.contraction hf hi hl x hx

example {D : Spectrum} {h : ℝ} (P : Path D (lpMeas ℝ ℝ B 2 μ) h) (hh : 0 < h)
    (hz : D.edge = 0) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ ht : D.cut < t, residual B (P t ht).mid < ε :=
  zero_limit P hh hz he
end Windows

example {C : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a η : ℕ → ℝ}
    {Ω : ℕ → Type*} {B : ∀ i, MeasurableSpace (Ω i)} [m : ∀ i, MeasurableSpace (Ω i)]
    {μ : ∀ i, Measure (Ω i)} [∀ i, Fact (B i ≤ m i)]
    (h : Survival.Scaling C D a)
    (W : ∀ i, Window (D i) (Ω i) (B i) (μ i))
    (hf : ∀ i, (W i).Flexible (η i)) (hp : ∀ i, 0 < η i) (hl : ∀ i, η i < 1)
    {δ : ℝ} (hd : 0 < δ) (ht : ∃ᶠ i in atTop, δ * a i ≤ η i) :
    HasContinuousGap (osContSemigroup C) (osContVac C) δ :=
  physical_gap h W hf hp hl hd ht

example {G : Type*} [Group G] {p : G → ℝ} (hc : ∀ a g, p (g⁻¹*a*g) = p a) (x z y : G) :
    p (x⁻¹*(x*y⁻¹*z))*p ((x*y⁻¹*z)⁻¹*z) = p (x⁻¹*y)*p (y⁻¹*z) :=
  heat_exchange hc x z y

example {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {τ : X → X} (hm : MeasurePreserving τ μ μ) (he : MeasurableEmbedding τ)
    {W f g : X → ℝ} (hw : ∀ x, 0 ≤ W x) (hg : ∀ x, g (τ x) = g x)
    (hi : Integrable (fun x => W x * (f x - g x)^2) μ)
    (hj : Integrable (fun x => min (W x) (W (τ x)) * (f (τ x) - f x)^2) μ) :
    (∫ x, min (W x) (W (τ x)) * (f (τ x) - f x)^2 ∂μ) ≤
      4 * ∫ x, W x * (f x - g x)^2 ∂μ := overlap hm he hw hg hi hj

example {c F J α R : ℝ → ℝ} {E : ℝ}
    (hd : Tendsto (fun h => (c 0-c h)/h) (𝓝[>] (0:ℝ)) (𝓝 E))
    (ha : Tendsto α (𝓝[>] 0) (𝓝 1))
    (hr : Tendsto (fun h => R h/h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hs : ∀ᶠ h in 𝓝[>] (0:ℝ),
      4*α h*(3*c 0/2-2*c h+c (2*h)/2) ≤ J h+R h ∧ J h ≤ 4*F h ∧
      F h ≤ 3*c 0/2-2*c h+c (2*h)/2) :
    Tendsto (fun h => J h/(4*h)) (𝓝[>] (0:ℝ)) (𝓝 E) ∧
    Tendsto (fun h => F h/h) (𝓝[>] (0:ℝ)) (𝓝 E) :=
  saturation hd ha hr hs

section Energy
variable (S : Spectrum)

example {t h : ℝ} (ht : S.cut < t) (hh : 0 < h) :
    3/2 - 2*S.D (t+h)/S.D t + S.D (t+2*h)/S.D t/2 ≤ h*S.M t := by
  rw [mul_div_assoc]
  exact trial_upper S ht hh

example {ε : ℝ} (hz : S.edge = 0) (he : 0 < ε) :
    ∀ᶠ t in atTop, ∀ h > 0, trial S t h < ε*h := uniform_collapse S hz he

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Submodule ℝ H} [K.HasOrthogonalProjection] {m δ : ℝ}
    (hp : Descent.Completion.HasPackets V m S.edge)
    (test : ∃ᶠ t in atTop, ∃ h > 0, ∃ B : Slice H K (corr S h t) (corr S (2*h) t),
      δ*h ≤ flexibility K B.mid) :
    δ ≤ S.edge ∧ δ/2 ≤ m := adaptive_sector S hp test

example {F J α R : ℝ → ℝ → ℝ}
    (hu : ∀ t, S.cut < t → ∀ h > 0, J t h ≤ 4*F t h ∧ F t h ≤ trial S t h)
    (ha : ∀ t, S.cut < t → Tendsto (α t) (𝓝[>] 0) (𝓝 1))
    (hr : ∀ t, S.cut < t → Tendsto (fun h => R t h/h) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hl : ∀ t, S.cut < t → ∀ᶠ h in 𝓝[>] (0:ℝ), 4*α t h*trial S t h ≤ J t h+R t h) :
    IsGLB ((fun t => sSup ((fun h => F t h/h) '' Set.Ioi (0:ℝ))) '' Set.Ioi S.cut) S.edge ∧
    IsGLB ((fun t => sSup ((fun h => J t h/4/h) '' Set.Ioi (0:ℝ))) '' Set.Ioi S.cut) S.edge :=
  exchange_formula S hu ha hr hl
end Energy

section Local
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {K : Submodule ℝ H} [K.HasOrthogonalProjection] {ι : Type*} {S : Spectrum}

example (f : H) (s : Finset ι) (g : ι → H)
    (hz : ∀ i ∈ s, ∀ b ∈ K, ⟪b,g i⟫ = 0)
    (ho : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ⟪g i,g j⟫ = 0)
    (hp : ∀ i ∈ s, ⟪f,g i⟫ = ‖g i‖^2) :
    ∑ i ∈ s, ‖g i‖^2 ≤ ‖f-K.starProjection f‖^2 := sum_innovations K f s g hz ho hp

example {G : Type*} [Group G] {p : G → ℝ} (hc : ∀ a g, p (g⁻¹*a*g) = p a)
    {x z : G} {s h w : ℝ} (hh : 0 ≤ h) (hw : 0 ≤ w)
    {W : G → ℝ} (hn : ∀ y, 0 ≤ W y)
    (bounds : ∀ y, Real.exp (-(2*h*w))*reference p s x z y ≤ W y ∧
                   W y ≤ reference p s x z y) (y : G) :
    Real.exp (-(2*h*w))*W y ≤ W (x*y⁻¹*z) :=
  ((local_share hc hh hw hn bounds y).1).trans (min_le_right _ _)

example {δ : ℝ}
    (ht : ∃ᶠ t in atTop, ∃ h > 0, ∃ B : Blocks K ι S t h, 4*δ*h ≤ B.signal) :
    δ ≤ S.edge := from_blocks ht

example {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] {m δ : ℝ} (hp : Descent.Completion.HasPackets V m S.edge)
    (ht : ∃ᶠ t in atTop, ∃ h > 0, ∃ B : Blocks K ι S t h, 4*δ*h ≤ B.signal) :
    δ/2 ≤ m := from_blocks_sector hp ht
end Local
