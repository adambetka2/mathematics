import MassGap.Lattice.Slab

set_option autoImplicit false
noncomputable section
open YMMassGap YMMassGap.Excitation YMMassGap.Slab
open scoped RealInnerProductSpace

example (U : ConfigZ4) (x y z t : ℤ) :
    decimate U ((x,y,z,t),0) = U ((x,y,z,2*t),0) ∧
    decimate U ((x,y,z,t),3) = U ((x,y,z,2*t),3) * U ((x,y,z,2*t+1),3) ∧
    spatialPlaqObs U = SU2.normTrace (plaquetteHolZ4 U (0,0,0,0) 0 1) ∧
    temporal U = SU2.normTrace (plaquetteHolZ4 U (0,0,0,0) 0 3) := by
  exact ⟨rfl,rfl,rfl,rfl⟩

example {b : ℝ} (hb : 0 < b ∧ b < 1 / 72) (n : ℕ) :
    let E := wilson4DInfExpect b hb
    let P : ConfigZ4 → ℝ := fun U => SU2.normTrace (plaquetteHolZ4 U (0,0,0,0) 0 1)
    0 < E (fun U => P U ^ 2) - (E P)^2 ∧
      signal b n = (E (fun U => P U * P (timeShiftZ4 (n : ℤ) U)) - (E P)^2) /
        (E (fun U => P U^2) - (E P)^2) := by
  have he : covariance b 0 = wilson4DInfExpect b hb (fun U => spatialPlaqObs U^2) -
      (wilson4DInfExpect b hb spatialPlaqObs)^2 := by
    rw [variance_eq hb,plaqExcitedVec_norm_sq_eq hb]
  refine ⟨he ▸ variance_pos hb,?_⟩
  rw [signal,he,covariance,mean_eq _ hb,mean_eq _ hb]
  rfl

example {d : ℝ} (hd : 0 < d ∧ d < 1/72) (n : ℕ) (F G : PosLocalGaugeObs4) :
    (blockedOS d hd).osForm F G =
      wilson4DInfExpect d hd (fun U => F.1 (thetaSiteZ4 (decimate U)) * G.1 (decimate U)) ∧
    OSConnectedTwoPoint (blockedOS d hd) F G n =
      OSConnectedTwoPoint (wilson4DInfiniteOS d hd) (lift F) (lift G) (2*n) ∧
    retained d hd n = signal d (2*n) := by
  refine ⟨?_,blocked_connected hd F G n,retained_eq hd n⟩
  rw [blocked_form hd,blocked,mean_eq _ hd]
  rfl

example {b c : ℝ} (hc : 0 < c) (hs : c < betaStar) (hb : 0 < b)
    (hu : b ≤ min (c/2) ((c^4/4096)^2/18)) {n : ℕ} (hn : 0 < n) :
    ∃ d, ∃ hd : 0 < d ∧ d < 1/72, b < d ∧ d ≤ c ∧
      0 < signal b n ∧ signal d (2*n) = signal b n ∧
      ∀ v : OSHilbert (wilson4DInfiniteOS d hd), ⟪v,osVac (wilson4DInfiniteOS d hd)⟫ = 0 →
        ‖(osTransfer (wilson4DInfiniteOS d hd))^[2*n] v‖ ≤ (18*c)^(2*n) * ‖v‖ :=
  one_step hc hs hb hu hn

example (n : ℕ) (hn : 0 < n) :
    ∃ d : ℝ, 1/10^281 < d ∧ d ≤ 1/10^34 ∧ 0 < signal (1/10^281) n ∧
      signal d (2*n) = signal (1/10^281) n :=
  numerical_step (by positivity) le_rfl hn

example {d : ℝ} (hd : 0 < d ∧ d < 1/72) (hs : d ≤ 1/120) :
    |wilson4DInfExpect d hd (fun U => SU2.normTrace
      (U ((0,0,0,0),0) * (U ((1,0,0,0),3) * U ((1,0,0,1),3)) *
       (U ((0,0,0,2),0))⁻¹ * (U ((0,0,0,0),3) * U ((0,0,0,1),3))⁻¹)) - d^2/16| ≤
        60000*d^3 := by
  have hh := rectangle_response hd hs
  rw [blocked,mean_eq _ hd] at hh
  change |wilson4DInfExpect d hd rectangle - d^2/16| ≤ _ at hh
  rw [show rectangle = _ from funext rectangle_product] at hh
  exact hh

example (K : ℕ) (d : ℝ) (F : ConfigZ4 → ℝ) :
    Fit.trial K d (d^2/4) F =
      gibbsExpect (fun W => ∑ q ∈ cubePlaqSet K,
        (if q.2.2 = 3 then d^2/4 else d) * cubePlaqVal K q W)
        (fun W => F (extendCubeConfig K W)) := rfl

example {d b : ℝ} (hd : 0 < d ∧ d < 1/72) (hs : d ≤ 1/16384)
    (hb : 0 < b ∧ b < 1/72) (ht : b ≤ 1/8192) {K : ℕ} (hK : 1 ≤ K) :
    let E := Fit.trial K d (d^2/4)
    let B := fun F : ConfigZ4 → ℝ => wilson4DInfExpect d hd (F ∘ decimate)
    max |B spatialPlaqObs - E spatialPlaqObs| |B temporal - E temporal| <
      max |B spatialPlaqObs - wilson4DInfExpect b hb spatialPlaqObs|
          |B temporal - wilson4DInfExpect b hb temporal| := by
  have hh := Fit.strict_improvement hd hs hK hb ht
  simp only [Fit.error,blocked,mean_eq _ hd,mean_eq _ hb] at hh
  exact hh

example {b : ℝ} (hb : 0 < b ∧ b < 1/72) :
    HasTransferGap (osTransfer (wilson4DInfiniteOS b hb))
      (osVac (wilson4DInfiniteOS b hb)) (-Real.log (18*b)) := (wilson_gap hb).1

example {C : ContinuousOSSystem} {β a : ℕ → ℝ}
    (hb : ∀ j, 0 < β j ∧ β j < 1/72)
    (h : Survival.Scaling C (fun j => wilson4DInfiniteOS (β j) (hb j)) a)
    (x : OSContHilbert C) (hx : ⟪x,osContVac C⟫ = 0)
    {t : ℝ} (ht : 0 < t) : ¬ 0 < ⟪x,osContSemigroup C t x⟫ :=
  fun hp => no_survival hb h ⟨x,t,hx,ht,hp⟩

example {C : ContinuousOSSystem} {D : ℕ → DiscreteOSSystem} {a : ℕ → ℝ}
    {n : ℕ → ℕ} {L q Q : ℝ} {e ρ η s : ℕ → ℝ}
    (h : Survival.Scaling C D a)
    (hL : 0 < L) (hn : ∀ j, 0 < n j) (align : ∀ j, (n j : ℝ) * a j = L)
    (seed : Contracts (D 0) (n 0) q)
    (test : ∀ i, Comparison (D i) (D (i+1)) (n i) (n (i+1)) (e i) (ρ i) (η i))
    (he : ∀ i, 0 ≤ e i) (hs : ∀ i, 0 < s i) (hρ : ∀ i, ρ i + s i ≤ q)
    (hQ : 0 < Q) (hQ' : Q < 1)
    (budget : ∀ j, q + ∑ i ∈ Finset.range j, (e i + (η i)^2 / s i) ≤ Q)
    (F : C.Obs) {loss : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (step : ∀ j, reading h n F j ≤ reading h n F (j+1) + loss j)
    (reserve : ∀ j, r + ∑ i ∈ Finset.range j, loss i ≤ reading h n F 0) :
    HasContinuousGap (osContSemigroup C) (osContVac C) (-Real.log Q/L) ∧
      ∃ (x : OSContHilbert C) (t : ℝ), ⟪x,osContVac C⟫ = 0 ∧ 0 < t ∧
        0 < ⟪x,osContSemigroup C t x⟫ :=
  physical_limit h hL hn align seed test he hs hρ hQ hQ' budget F hr step reserve

example (K : ℕ) (d : ℝ) (G : ConfigZ4 → ℝ) :
    Eliminate.slices K d G = gibbsExpect
      (fun W => ∑ q ∈ cubePlaqSet K,
        (if q.2.2.val < 3 ∧ (cubeToZ4 K q.1).2.2.2 % 2 = 0 then d else 0) * cubePlaqVal K q W)
      (fun W => G (decimate (extendCubeConfig K W))) := rfl

example {R : ℕ} (hr : 1 ≤ R) {d : ℝ} (hd : 0 < d ∧ d < 1/72) (hs : d ≤ 1/1920000) :
    let E := fun G : ConfigZ4 → ℝ => wilson4DInfExpect d hd (G ∘ decimate)
    let X := {G : ConfigZ4 → ℝ | Measurable G ∧ (∀ U, |G U| ≤ 1) ∧
      ∀ U V, (∀ e : LinkZ4, siteZ4Norm e.1 ≤ R → U e = V e) → G U = G V}
    let δ := sSup ((fun G => |E G - Eliminate.slices (2*R+3) d G|) '' X)
    d^2/32 ≤ δ ∧ δ ≤ Eliminate.localCost R * d^2 := by
  have hh := Eliminate.sharp hr hd hs
  unfold Eliminate.discrepancy blocked at hh
  simp only [mean_eq _ hd] at hh
  exact hh

end
