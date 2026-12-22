module

public import MassGap.Final
public import MassGap.ContinuumTarget.Foundations

@[expose] public section
noncomputable section
set_option autoImplicit false

open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.MasterAssembly

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie Torus.gauge_second Torus.gauge_group

local instance borelGauge (g : Gauge) : MeasurableSpace g.G := borel g.G
local instance borelSpace (g : Gauge) : BorelSpace g.G := ⟨rfl⟩

theorem gauge_nonempty : Nonempty Gauge := ⟨ContinuumTarget.su2Gauge⟩

theorem unique_atMass_of_exists {g : Gauge} {R : Reference g} (Q : Theory R)
    (h : ∃ m : ℝ, Final.AtMass Q m) : ∃! m : ℝ, Final.AtMass Q m := by
  obtain ⟨m, hm⟩ := h
  exact ⟨m, hm, fun _ hm' => ((Final.sharp_iff Q).mp hm').2.unique ((Final.sharp_iff Q).mp hm).2⟩

structure Route1StripContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  S : Torus.Family (Torus.haar g.G)
  stable : S.Stable
  ℓ : ℝ
  hℓ : 0 < ℓ
  match_large :
    ∀ R₀ > 0, ∃ (r : ℝ) (hr : 0 < r), R₀ ≤ r ∧
      ∀ (k₀ : ℕ)
        (test : ∀ k, RigidityStep.Test
          (Torus.table (S.A (Real.log (Torus.rung (k + k₀) / r))) (Torus.haar g.G))
          (Torus.rung (k + k₀))),
        ∃ (n : ℕ → ℕ) (hn : ∀ k, 3 * Torus.rung (k + k₀) ≤ n k) (s : ℝ),
          Nonempty (Torus.Match Q.sector (Final.tests Q) (S.cutoff hr hℓ k₀ test n hn) s (2 * ℓ * r))

theorem Route1StripContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1StripContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  obtain ⟨R₀, hR₀, htests⟩ := Final.from_strip C.Q C.S C.stable C.hℓ
  obtain ⟨r, hr, hRr, hmatch⟩ := C.match_large R₀ hR₀
  obtain ⟨k₀, test, hbox⟩ := htests r hr hRr
  obtain ⟨n, hn, s, ⟨M⟩⟩ := hmatch k₀ test
  obtain ⟨m, hm, _⟩ := hbox n hn s M
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route1PathsContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  r : ℝ
  a : ℝ
  K : ℝ
  ℓ : ℝ
  t₀ : ℕ
  hr : 0 < r
  ha : 0 < a
  ha' : a ≤ 1
  hK : 0 < K
  ht₀ : 3 ≤ t₀
  D : Torus.Blocked (Torus.haar g.G) r a K ℓ t₀
  match_blocked :
    ∀ (t : ℕ) (ht : 3 ≤ t)
      (test : ∀ i, RigidityStep.Test (Torus.table (D.A i) (Torus.haar g.G)) (D.m i * t)),
      ∃ (n : ℕ → ℕ) (hn : ∀ i, 3 * (D.m i * t) ≤ n i) (s : ℝ),
        Nonempty (Torus.Match Q.sector (Final.tests Q) (D.cutoff ht test n hn) s (2 * ℓ * t))

theorem Route1PathsContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1PathsContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  obtain ⟨t, ht, hpaths⟩ := Final.from_paths C.Q (ℓ := C.ℓ) C.hr C.ha C.ha' C.hK C.ht₀
  obtain ⟨test, hbox⟩ := hpaths C.D
  obtain ⟨n, hn, s, ⟨M⟩⟩ := C.match_blocked t ht test
  obtain ⟨m, hm, _⟩ := hbox n hn s M
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route1OneBoxContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : Torus.Refinement (Torus.haar g.G)
  a : ℝ
  s : ℝ
  ha : 0 < a
  n : ℕ → ℕ
  hn : ∀ k, 3 * (2 ^ k * F.t) ≤ n k
  M : Torus.Match Q.sector (Final.tests Q) (F.cutoff a ha n hn) s (2 * a * F.t)

theorem Route1OneBoxContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route1OneBoxContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / (2 * C.a * C.F.t) ≤ m :=
  Final.from_one_box C.Q C.F C.M

theorem Route1OneBoxContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1OneBoxContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route1BoxesContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  cutoffs : ℕ → Torus.Cutoff (Torus.haar g.G)
  s : ℝ
  τ : ℝ
  M : Torus.Match Q.sector (Final.tests Q) cutoffs s τ

theorem Route1BoxesContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route1BoxesContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / C.τ ≤ m :=
  Final.from_boxes C.Q C.M

theorem Route1BoxesContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1BoxesContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route1CubesContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  s : ℝ
  h : ℝ
  hs : 0 ≤ s
  hh : 0 < h
  data : ∀ y ∈ Final.tests Q,
    Nonempty (Torus.Cubes (Torus.haar g.G)
      (Periods.loss Q.sector y h s) (Periods.loss Q.sector y h (s + h)))

theorem Route1CubesContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route1CubesContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ Real.log (125 / 98) / C.h ≤ m :=
  Final.from_cubes C.Q C.hs C.hh C.data

theorem Route1CubesContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route1CubesContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route2ShearContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : AxisContinuum.Family Q
  d : ℕ → ℝ
  hd : ∀ j, 0 ≤ d j
  test : ∀ j, ∀ x y : Q.H, ‖x‖ = 1 → ‖y‖ = 1 →
    ∃ a : ℕ → ℝ, SelfRotor.Seen a ⟪y, F.K j x⟫ ∧ ∃ᶠ n in atTop, |a n| ≤ d j
  mean : Axis.SmallMean d

theorem Route2ShearContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2ShearContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  have hfreq := Final.from_shear C.Q C.F C.hd C.test C.mean
  obtain ⟨_, m, hm, _⟩ := hfreq.exists
  exact unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route2FlexibilityContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : Vacuum.Family Q.sector
  p : F.Predictions
  spacing : ℕ → ℝ
  δ : ℝ
  hδ : 0 < δ
  test : F.PredictionTest p spacing δ

theorem Route2FlexibilityContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route2FlexibilityContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ C.δ ≤ m :=
  Final.from_flexibility C.Q C.F C.p C.hδ C.test

theorem Route2FlexibilityContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2FlexibilityContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route2VacuumContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  F : Vacuum.Family Q.sector
  δ : ℝ
  hδ : 0 < δ
  survives : F.Survives δ

theorem Route2VacuumContract.mass_lower_bound {g : Gauge} {R : Reference g}
    (C : Route2VacuumContract g R) :
    ∃ m : ℝ, Final.AtMass C.Q m ∧ C.δ ≤ m :=
  Final.from_vacuum C.Q C.F C.hδ C.survives

theorem Route2VacuumContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2VacuumContract g R) : ∃! m : ℝ, Final.AtMass C.Q m :=
  let ⟨m, hm, _⟩ := C.mass_lower_bound
  unique_atMass_of_exists C.Q ⟨m, hm⟩

structure Route2ReturnsContract (g : Gauge) (R : Reference g) where
  Q : Theory R
  E : Type
  instTop : TopologicalSpace E
  A : E → Q.H
  hc : let _ := instTop; Continuous A
  ht : let _ := instTop; LocallyTotal A
  K : E → ℝ → ℕ → ℝ
  U : Set E
  hu : let _ := instTop; ¬ IsMeagre U
  hm : ∀ u ∈ U, ∀ t > 0, SelfRotor.Matches (K u t) (SelfRotor.diag Q.sector (Q.sector.center (A u)) t)
  hr : ∀ u ∈ U, ∃ d > 0, SelfRotor.Drops (K u) d

theorem Route2ReturnsContract.has_unique_mass {g : Gauge} {R : Reference g}
    (C : Route2ReturnsContract g R) : ∃! m : ℝ, Final.AtMass C.Q m := by
  let _ : TopologicalSpace C.E := C.instTop
  exact Final.from_returns C.Q C.hc C.ht C.hu C.hm C.hr

inductive MasterClayRoute (g : Gauge) (R : Reference g) : Type 1 where
  | route1_strip (c : Route1StripContract g R)
  | route1_paths (c : Route1PathsContract g R)
  | route1_one_box (c : Route1OneBoxContract g R)
  | route1_boxes (c : Route1BoxesContract g R)
  | route1_cubes (c : Route1CubesContract g R)
  | route2_shear (c : Route2ShearContract g R)
  | route2_flexibility (c : Route2FlexibilityContract g R)
  | route2_vacuum (c : Route2VacuumContract g R)
  | route2_returns (c : Route2ReturnsContract g R)

theorem MasterClayRoute.solves_group {g : Gauge} {R : Reference g}
    (r : MasterClayRoute g R) : ∃ Q : Theory R, ∃! m : ℝ, Final.AtMass Q m := by
  cases r with
  | route1_strip c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_paths c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_one_box c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_boxes c => exact ⟨c.Q, c.has_unique_mass⟩
  | route1_cubes c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_shear c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_flexibility c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_vacuum c => exact ⟨c.Q, c.has_unique_mass⟩
  | route2_returns c => exact ⟨c.Q, c.has_unique_mass⟩

theorem clay_problem_of_any_route (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (MasterClayRoute g (tables g))) :
    Final.Problem tables :=
  ⟨gauge_nonempty, fun g => (routes g).some.solves_group⟩

theorem allGroups_of_any_route (tables : (g : Gauge) → Reference g)
    (routes : ∀ g : Gauge, Nonempty (MasterClayRoute g (tables g))) :
    ContinuumTarget.AllGroups tables :=
  (Final.exact_target tables).mp (clay_problem_of_any_route tables routes)

theorem clay_problem_of_route1_strip (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1StripContract g (tables g))) :
    Final.Problem tables :=
  clay_problem_of_any_route tables fun g => ⟨.route1_strip (h g).some⟩

theorem clay_problem_of_route1_paths (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1PathsContract g (tables g))) :
    Final.Problem tables :=
  clay_problem_of_any_route tables fun g => ⟨.route1_paths (h g).some⟩

theorem clay_problem_of_route1_boxes (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1BoxesContract g (tables g))) :
    Final.Problem tables :=
  clay_problem_of_any_route tables fun g => ⟨.route1_boxes (h g).some⟩

theorem clay_problem_of_route1_cubes (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route1CubesContract g (tables g))) :
    Final.Problem tables :=
  clay_problem_of_any_route tables fun g => ⟨.route1_cubes (h g).some⟩

theorem clay_problem_of_route2_shear (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route2ShearContract g (tables g))) :
    Final.Problem tables :=
  clay_problem_of_any_route tables fun g => ⟨.route2_shear (h g).some⟩

theorem clay_problem_of_route2_flexibility (tables : (g : Gauge) → Reference g)
    (h : ∀ g : Gauge, Nonempty (Route2FlexibilityContract g (tables g))) :
    Final.Problem tables :=
  clay_problem_of_any_route tables fun g => ⟨.route2_flexibility (h g).some⟩

end YMMassGap.MasterAssembly
