import ym_mass_gap.opposite

noncomputable section
set_option autoImplicit false
open MeasureTheory Real YMMassGap YMMassGap.Torus YMMassGap.Opposite
open YMMassGap.RigidityStep Gromov.Quantum.Thermal

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G]
  {ν : Measure G} [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  {A : Action G} {t : ℕ}

example (ht : 2000 ≤ t) (h : loss A ν t ≤ 101/100000) :
    ThermalBridge.pressure (table A ν) (6*t) ≤ 1/2000 ∧ Test (table A ν) (6*t) :=
  calibrated ht h

example (ht : 3 ≤ t) (he : Even t)
    {I : Type} [Fintype I] (M : Mesh A (shiftAt t) I (log (65/64)/4))
    (d : I → ℝ) (nn : ∀ i, 0 ≤ d i) (sum : ∑ i, d i ≤ 1/64)
    (diag : ∀ i, let u := M.obs.mask i
                 let K := slab A ν (shiftAt t) t
                 let m := mean (links ν _) K u
                 moment (links ν _) K u u - m*m ≤ d i * m) :
    2 * table A ν (3*t) (3*t) (3*t) t - table A ν (3*t) (3*t) (3*t) (2*t) ≤ 1/1000 :=
  test_of_pass ht ⟨he,I,inferInstance,M,d,nn,sum,diag⟩

variable [ν.IsMulLeftInvariant]

example (ht : 3 ≤ t) (I : Type) [Fintype I] (M : Fine A t I)
    (b : macroScore M.obs ν (slab A ν (shiftAt t) t) ≤ 1/4096) :
    2 * table A ν (3*t) (3*t) (3*t) t - table A ν (3*t) (3*t) (3*t) (2*t) ≤ 1/1000 :=
  test_of_resolved ht ⟨I,inferInstance,M,b⟩

example (D : ℕ → ℕ) (R : ℕ → ℕ → Action G) :
    (∃ L : ℕ, 0 < L ∧ 6 ∣ L ∧ ∀ p₀, ∃ p ≥ p₀, ∀ n₀, ∃ n ≥ n₀,
      2000 ≤ L*D n ∧ ThermalBridge.pressure (table (R p n) ν) (L*D n) ≤ 3/2000) ↔
    (∃ L : ℕ, 0 < L ∧ 6 ∣ L ∧ ∀ p₀, ∃ p ≥ p₀, ∀ n₀, ∃ n ≥ n₀,
      2000 ≤ L*D n ∧ Resolved (R p n) ν (L*D n)) :=
  physical_iff D R

open Gromov.Quantum.ThermalScale

example {b : ℝ} (hb : 0 < b) (hu : b < 1/18) (ht : 0 < t)
    (I : Type) [Fintype I] (M : Observation (Slice SU2 (space t)) I) :
    macroScore M su2Haar (slab (su2 b) su2Haar (shiftAt t) t) ≤
      2592 * (Feedback.load b + 2) * (t:ℝ)^3 * exp (-(Feedback.rate b * ((t:ℝ)-1))) := by
  rw [← budget_eq]
  exact uniform_score ⟨hb,hu⟩ ht I M

example {b : ℝ} (lo : 1/72 ≤ b) (hi : b ≤ 1/20) :
    2 * table (su2 b) su2Haar 144 144 144 48 -
      table (su2 b) su2Haar 144 144 144 96 ≤ 1/1000 :=
  (interval_pass lo hi).2

example {b : ℝ} (ht : 3 ≤ t) [NeZero (Opposite.side t)] [NeZero (2*t)]
    {I : Type} [Fintype I] (M : Fine (su2 b) t I)
    (A : Finset (Link4 (Opposite.side t) (2*t)))
    (ha : ∀ e ∈ A, e ∉ sliceLinks (Opposite.side t) (middleAt t (by omega)))
    (f : I → Link4 (Opposite.side t) (2*t) → Config4 (Opposite.side t) (2*t) → ℝ)
    (hf : ∀ i e, Regular (f i e))
    (small : ∑ i, wilsonExpect4 (Opposite.side t) (2*t) b (fun U =>
      |remainder (wilsonAction4 b) (fun W => M.obs.mask i (readAt 0 W)) A (f i) U|) ≤ 1/4096) :
    2 * table (su2 b) su2Haar (3*t) (3*t) (3*t) t -
      table (su2 b) su2Haar (3*t) (3*t) (3*t) (2*t) ≤ 1/1000 :=
  test_of_resolved ht ⟨I,inferInstance,M,(wilson_trial b (by omega : 0 < t) M.obs A ha f hf).trans small⟩

open MasterAssembly.SU2SchwingerDyson

example {I : Type} [Fintype I] (M : Observation SU2 I) (v w : Fin 4 → ℝ) :
    (∑ i, (√(Opposite.Field.reading M v i) - √(Opposite.Field.reading M w i))^2) ≤
      min 2 (7/2*qnormSq (v-w) / max 14 (max (√(qnormSq v)) (√(qnormSq w)))) :=
  Opposite.Field.price_bound M v w

example (b : ℝ) (ht : 2000 ≤ t) [NeZero (Opposite.side t)] [NeZero (2*t)]
    {I : Type} [Fintype I] (M : Fine (su2 b) t I)
    {r : ℝ} (p : Reveal.Tree (I × I)
      (fun i => wilsonExpect4 (Opposite.side t) (2*t) b (fun U =>
        M.obs.mask i.1 (readAt 0 U) * M.obs.mask i.2 (readAt (middleAt t (by omega)) U)))
      (fun i => wilsonExpect4 (Opposite.side t) (2*t) b (fun U => M.obs.mask i.1 (readAt 0 U)) *
        wilsonExpect4 (Opposite.side t) (2*t) b
          (fun U => M.obs.mask i.2 (readAt (middleAt t (by omega)) U))) r)
    (small : r ≤ 1/600) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
      2 * table (su2 b) su2Haar (3*(6*t)) (3*(6*t)) (3*(6*t)) (6*t) -
        table (su2 b) su2Haar (3*(6*t)) (3*(6*t)) (3*(6*t)) (2*(6*t)) ≤ 1/1000 :=
  Reveal.calibrate b ht M p small

open YMMassGap.QuantumRigidity.StrippedContinuumCore

example {S : StrippedSpectralCore} {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ PassAngles (b p k) (A*D k)))
    (link : Moments.PeriodicMatch S A D (Moments.wilson b)) :
    S.proj (Set.Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 :=
  Moments.periodic_transfer a (Moments.ready_recurrent cal) link

example {m n : ℕ} {b : ℝ} (ht : 2000 ≤ t) (hn : 3*t ≤ n)
    (hmn : t*m ≤ n) (pass : PassAngles b t) (H : Tori (table (su2 b) su2Haar)) :
    (∑' i, (H.r n n n i)^n) ≤ (1/5:ℝ)^m :=
  Moments.tail ht hn hmn (Moments.ready_angles ht pass) H

example (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Schedule.Affordable (b p k) (A*D k)))
    (train : Moments.TrainMatch C A D (Moments.wilson b))
    (link : Subsingleton C.Character → Moments.PeriodicMatch C.spec A D (Moments.wilson b)) :
    Subsingleton C.Character ∧
      C.spec.proj (Set.Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Set.Ioo 0 d) = 0} m ∧
          C.spec.proj (Set.Ioo 0 m) = 0 :=
  Schedule.scheduled_transfer C a cal train link

example {S : StrippedSpectralCore} {A : ℕ} {D : ℕ → ℕ} {Z : ℕ → ℕ → RigidityStep.Table}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      81 * Z p k (A*D k) (A*D k) (A*D k) (A*D k) -
        Z p k (3*(A*D k)) (3*(A*D k)) (3*(A*D k)) (3*(A*D k)) ≤ 151/100000))
    (link : Moments.PeriodicMatch S A D Z) :
    S.proj (Set.Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 :=
  Moments.periodic_transfer a (Moments.ready_pressure cal) link

example {L T : ℕ} [NeZero L] [NeZero T] {I : Type} [Fintype I] (M : Observation SU2 I)
    (b : ℝ) (e : Link4 L T) (hL : 2 ≤ L) (hT : 2 ≤ T) (sp : e.2 ≠ 3) (hb : 3 ≤ |b|)
    {F : Config4 L T → ℝ} (cf : Continuous F) (nn : ∀ U, 0 ≤ F U)
    (fixed : ∀ U, F (singleLinkMul (e.1,3) SU2.negOne U) = F U)
    (off : ∀ U u, F (Function.update U e u) = F U) :
    ∃ p ∈ convexHull ℝ (Set.range fun a =>
      Opposite.Field.reading M (Opposite.Field.axis (6*|b|) a)), ∀ i,
      wilsonExpect4 L T b (fun U => M.mask i (U e)*F U) =
        wilsonExpect4 L T b F * ((1-exp (-(36*|b|))/2)*p i +
          exp (-(36*|b|))/2*Opposite.Field.reading M 0 i) :=
  Opposite.Field.fresh_reserve M b e hL hT sp hb cf nn fixed off

example {A B C : ℝ} (hc : 0 ≤ C) :
    (∀ p : Mixed.fractions, 2*p.val.1*p.val.2*C ≤ p.val.1^2*A+p.val.2^2*B) ↔
      0 ≤ A ∧ 0 ≤ B ∧ C^2 ≤ A*B :=
  Mixed.determinant hc

example {b : ℝ} (ht : 2000 ≤ t) (h : Mixed.Pass b t) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
      Test (table (su2 b) su2Haar) (6*t) :=
  Mixed.calibrate ht h

example (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧ Mixed.Pass (b p k) (A*D k)))
    (train : Moments.TrainMatch C A D (Moments.wilson b))
    (link : Subsingleton C.Character → Moments.PeriodicMatch C.spec A D (Moments.wilson b)) :
    Subsingleton C.Character ∧
      C.spec.proj (Set.Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Set.Ioo 0 d) = 0} m ∧
          C.spec.proj (Set.Ioo 0 m) = 0 :=
  Mixed.transfer C a cal train link

example {b : ℝ} (ht : 2000 ≤ t) (h : Bath.Pass b t) :
    ThermalBridge.pressure (table (su2 b) su2Haar) (6*t) ≤ 1/2000 ∧
      Test (table (su2 b) su2Haar) (6*t) :=
  Bath.calibrate ht h

example {L : ℕ} [NeZero L] [NeZero (2*t)] {I : Type} [Fintype I] (b : ℝ) (ht : 0 < t)
    (M : Observation (Spatial L) I) (l : I → List (Link4 L (2*t)))
    (away : ∀ i e, e ∈ l i → e ∉ sliceLinks L (middleAt t ht)) :
    macroScore M su2Haar (fullSlab L t b) ≤ Bath.residual b M l :=
  Bath.wilson b ht M l away

example (C : StrippedContinuum) {A : ℕ} {D : ℕ → ℕ} {b : ℕ → ℕ → ℝ}
    (a : 0 < A) (cal : Recurrent (fun p k => 2000 ≤ A*D k ∧
      (Mixed.Pass (b p k) (A*D k) ∨ Bath.Pass (b p k) (A*D k))))
    (train : Moments.TrainMatch C A D (Moments.wilson b))
    (link : Subsingleton C.Character → Moments.PeriodicMatch C.spec A D (Moments.wilson b)) :
    Subsingleton C.Character ∧
      C.spec.proj (Set.Ioo 0 (log 5 / (2*(A:ℝ)))) = 0 ∧
      ∃! m : ℝ, 0 < m ∧ log 5 / (2*(A:ℝ)) ≤ m ∧
        IsLUB {d : ℝ | 0 < d ∧ C.spec.proj (Set.Ioo 0 d) = 0} m ∧
          C.spec.proj (Set.Ioo 0 m) = 0 :=
  Bath.transfer C a cal train link
