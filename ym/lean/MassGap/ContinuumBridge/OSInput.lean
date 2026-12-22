module

public import MassGap.ContinuumBridge.OSSpectral
public import MassGap.ContinuumTarget.Foundations
public import MassGap.ContinuumTarget.Assembly.LabelsStress

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter Topology
open scoped ContDiff
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap.ContinuumTarget

namespace YMMassGap.ContinuumBridge

structure SO4 where
  R : X ≃L[ℝ] X
  ortho : ∀ x y : X, euclInner (R x) (R y) = euclInner x y
  det_one : LinearMap.det R.toLinearEquiv.toLinearMap = 1

instance : TopologicalSpace SO4 :=
  TopologicalSpace.induced (fun g : SO4 => g.R.toContinuousLinearMap) inferInstance

def SO4.id : SO4 where
  R := ContinuousLinearEquiv.refl ℝ X
  ortho _ _ := rfl
  det_one := LinearMap.det_id

def SO4.mul (A B : SO4) : SO4 where
  R := B.R.trans A.R
  ortho x y := (A.ortho (B.R x) (B.R y)).trans (B.ortho x y)
  det_one := by
    change LinearMap.det (A.R.toLinearEquiv.toLinearMap * B.R.toLinearEquiv.toLinearMap) = 1
    rw [map_mul, A.det_one, B.det_one, one_mul]

def canonicalCount (g : Gauge) : ℕ → ℕ :=
  Classical.choose (Assembly.exists_finite_label_span g)

def canonicalOutput (g : Gauge) : (d : ℕ) → Fin (canonicalCount g d) → g.Label :=
  Classical.choose (Classical.choose_spec (Assembly.exists_finite_label_span g))

theorem canonicalOutput_dim (g : Gauge) (d : ℕ) (j : Fin (canonicalCount g d)) :
    (canonicalOutput g d j).dim = d :=
  (Classical.choose_spec (Classical.choose_spec (Assembly.exists_finite_label_span g))).1 d j

theorem canonicalOutput_span (g : Gauge) (A : g.Label) :
    ∃ c : (d : ℕ) → Fin (canonicalCount g d) → ℝ,
      ∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x, A.val (g.jet P x) =
        ∑ d ∈ Finset.range (A.dim + 1),
          ∑ j, c d j * (canonicalOutput g d j).val (g.jet P x) :=
  (Classical.choose_spec (Classical.choose_spec (Assembly.exists_finite_label_span g))).2 A

def mkReference (g : Gauge)
    (correlation : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) → Series)
    (wilson : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) →
      (d : ℕ) → Fin (canonicalCount g d) → Series) : Reference g where
  count := canonicalCount g
  output := canonicalOutput g
  dimension := canonicalOutput_dim g
  span := canonicalOutput_span g
  correlation := correlation
  wilson := wilson

structure OSEuclideanData where
  ℋ : Type
  [normedGroup : NormedAddCommGroup ℋ]
  [innerSpace : InnerProductSpace ℂ ℋ]
  [complete : CompleteSpace ℋ]
  Ω : ℋ
  unit : ‖Ω‖ = 1

  T_E : ℝ → ℋ →L[ℂ] ℋ
  t_zero : T_E 0 = ContinuousLinearMap.id ℂ ℋ
  t_add : ∀ {s t : ℝ}, 0 ≤ s → 0 ≤ t → T_E (s + t) = (T_E s).comp (T_E t)
  t_cont : ∀ x : ℋ, ContinuousOn (fun u => T_E u x) (Ici 0)
  t_vac : ∀ {u : ℝ}, 0 ≤ u → T_E u Ω = Ω
  t_symm : ∀ {u : ℝ}, 0 ≤ u → ∀ x y : ℋ, inner ℂ (T_E u x) y = inner ℂ x (T_E u y)

  t_pos : ∀ x : ℋ, ∀ {u : ℝ}, 0 ≤ u → 0 ≤ (inner ℂ x (T_E u x)).re

  clustering : ∀ x : ℋ,
    Tendsto (fun u : ℝ => (inner ℂ x (T_E u x)).re) atTop (𝓝 (‖inner ℂ Ω x‖ ^ 2))

  R_E : SO4 → ℋ ≃ₗᵢ[ℂ] ℋ
  r_id : ∀ x : ℋ, R_E SO4.id x = x
  r_mul : ∀ A B x, R_E (A.mul B) x = R_E A (R_E B x)
  r_cont : ∀ x : ℋ, Continuous (fun A : SO4 => R_E A x)
  r_vac : ∀ A : SO4, R_E A Ω = Ω

  ham : PreHamiltonianPVM ℋ
  ham_laplace : ∀ x : ℋ, ∀ {u : ℝ}, 0 ≤ u →
    (inner ℂ x (T_E u x)).re = ∫ E, Real.exp (-u * E) ∂ham.law x

  U : X → ℋ ≃ₗᵢ[ℂ] ℋ
  u_zero : ∀ x : ℋ, U 0 x = x
  u_add : ∀ a b x, U (a + b) x = U a (U b x)
  u_cont : ∀ x : ℋ, Continuous (fun a : X => U a x)
  u_vac : ∀ a : X, U a Ω = Ω
  jointLaw : ℋ → Measure X
  joint_finite : ∀ x : ℋ, IsFiniteMeasure (jointLaw x)
  joint_cone : ∀ x : ℋ, ∀ᵐ p ∂jointLaw x, Forward p
  joint_fourier : ∀ x a, inner ℂ x (U a x) =
    ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂jointLaw x

  wick_laplace : ∀ x : ℋ, ∀ {u : ℝ}, 0 ≤ u →
    (inner ℂ x (T_E u x)).re = ∫ p, Real.exp (-p 0 * u) ∂jointLaw x

attribute [instance] OSEuclideanData.normedGroup OSEuclideanData.innerSpace OSEuclideanData.complete

namespace OSEuclideanData

variable (E : OSEuclideanData)

theorem ham_vac_kernel (x : E.ℋ) :
    (E.ham.law x).real {0} = ‖inner ℂ E.Ω x‖ ^ 2 := by
  have := E.ham.finite x
  have h1 : Tendsto (fun u : ℝ => (inner ℂ x (E.T_E u x)).re) atTop (𝓝 ((E.ham.law x).real {0})) := by
    refine (tendsto_laplace_atTop_atom_zero (E.ham.nonneg_spec x)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    exact (E.ham_laplace x hu).symm
  exact tendsto_nhds_unique h1 (E.clustering x)

def toHamiltonianPVM : HamiltonianPVM E.ℋ where
  toPreHamiltonianPVM := E.ham
  Ω := E.Ω
  unit := E.unit
  vac_kernel := E.ham_vac_kernel

theorem energy_law_eq (x : E.ℋ) :
    (E.jointLaw x).map (fun p : X => p 0) = E.ham.law x := by
  have := E.joint_finite x
  have := E.ham.finite x
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  have : IsFiniteMeasure ((E.jointLaw x).map (fun p : X => p 0)) :=
    Measure.isFiniteMeasure_map (E.jointLaw x) (fun p : X => p 0)
  have hnonneg : ∀ᵐ E' ∂((E.jointLaw x).map (fun p : X => p 0)), 0 ≤ E' := by
    rw [ae_map_iff hmeas.aemeasurable measurableSet_Ici]
    filter_upwards [E.joint_cone x] with p hp using hp.1
  refine measure_ext_of_laplace hnonneg (E.ham.nonneg_spec x) fun u hu => ?_
  rw [integral_map hmeas.aemeasurable
    (show Continuous (fun E' : ℝ => Real.exp (-u * E')) by fun_prop).aestronglyMeasurable,
    ← E.ham_laplace x hu, E.wick_laplace x hu]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  congr 1
  ring

theorem joint_atom (x : E.ℋ) :
    (E.jointLaw x).real {p : X | p 0 = 0} = ‖inner ℂ E.Ω x‖ ^ 2 := by
  have hmeas : Measurable (fun p : X => p 0) := (continuous_apply 0).measurable
  have hset : (fun p : X => p 0) ⁻¹' ({0} : Set ℝ) = {p : X | p 0 = 0} := rfl
  have hmap := congrArg (fun μ : Measure ℝ => μ.real {0}) (E.energy_law_eq x)
  rw [Measure.real_def, Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ)), hset] at hmap
  exact hmap.trans (E.ham_vac_kernel x)

def toSector : Sector E.ℋ where
  Ω := E.Ω
  unit := E.unit
  U := E.U
  u_zero := E.u_zero
  u_add := E.u_add
  u_cont := E.u_cont
  u_vac := E.u_vac
  law := E.jointLaw
  finite := E.joint_finite
  cone := E.joint_cone
  atom := E.joint_atom
  fourier := E.joint_fourier
  T := E.T_E
  t_zero := E.t_zero
  t_add := E.t_add
  t_cont := E.t_cont
  t_vac := E.t_vac
  t_symm := E.t_symm
  laplace := E.wick_laplace

theorem clustering_full (x y : E.ℋ) :
    Tendsto (fun u : ℝ => inner ℂ x (E.T_E u y)) atTop
      (𝓝 (inner ℂ x E.Ω * inner ℂ E.Ω y)) := by
  have him_zero (z : E.ℋ) {u : ℝ} (hu : 0 ≤ u) : (inner ℂ z (E.T_E u z)).im = 0 := by
    have hconj : starRingEnd ℂ (inner ℂ z (E.T_E u z)) = inner ℂ z (E.T_E u z) := by
      rw [inner_conj_symm, E.t_symm hu]
    exact Complex.conj_eq_iff_im.mp hconj
  have hdiag (z : E.ℋ) :
      Tendsto (fun u : ℝ => inner ℂ z (E.T_E u z)) atTop
        (𝓝 (((‖inner ℂ E.Ω z‖ ^ 2 : ℝ) : ℂ))) := by
    have hre : Tendsto (fun u : ℝ => ((inner ℂ z (E.T_E u z)).re : ℂ)) atTop
        (𝓝 (((‖inner ℂ E.Ω z‖ ^ 2 : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.tendsto _).comp (E.clustering z)
    refine hre.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
    apply Complex.ext
    · simp
    · simp [him_zero z hu]
  have hpol (u : ℝ) :
      inner ℂ x (E.T_E u y) =
        (4 : ℂ)⁻¹ *
          (inner ℂ (x + y) (E.T_E u (x + y)) -
           inner ℂ (x - y) (E.T_E u (x - y)) -
           Complex.I * inner ℂ (x + Complex.I • y) (E.T_E u (x + Complex.I • y)) +
           Complex.I * inner ℂ (x - Complex.I • y) (E.T_E u (x - Complex.I • y))) := by
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
      inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hpol_lim :
      inner ℂ x E.Ω * inner ℂ E.Ω y =
        (4 : ℂ)⁻¹ *
          ((((‖inner ℂ E.Ω (x + y)‖ ^ 2 : ℝ) : ℂ) -
            ((‖inner ℂ E.Ω (x - y)‖ ^ 2 : ℝ) : ℂ)) -
            Complex.I * ((‖inner ℂ E.Ω (x + Complex.I • y)‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((‖inner ℂ E.Ω (x - Complex.I • y)‖ ^ 2 : ℝ) : ℂ)) := by
    have hsq (z : E.ℋ) :
        ((‖inner ℂ E.Ω z‖ ^ 2 : ℝ) : ℂ) = inner ℂ z E.Ω * inner ℂ E.Ω z := by
      rw [← inner_conj_symm z E.Ω, Complex.conj_mul', Complex.ofReal_pow]
    simp_rw [hsq]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp [Complex.I_sq]
    ring
  have ht :
      Tendsto
        (fun u : ℝ =>
          (4 : ℂ)⁻¹ *
            ((inner ℂ (x + y) (E.T_E u (x + y)) -
              inner ℂ (x - y) (E.T_E u (x - y))) -
             Complex.I * inner ℂ (x + Complex.I • y) (E.T_E u (x + Complex.I • y)) +
             Complex.I * inner ℂ (x - Complex.I • y) (E.T_E u (x - Complex.I • y))))
        atTop
        (𝓝 (inner ℂ x E.Ω * inner ℂ E.Ω y)) := by
    rw [hpol_lim]
    exact (((((hdiag (x + y)).sub (hdiag (x - y))).sub
      ((hdiag (x + Complex.I • y)).const_mul Complex.I)).add
      ((hdiag (x - Complex.I • y)).const_mul Complex.I)).const_mul ((4 : ℂ)⁻¹))
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u _
  exact (hpol u).symm

theorem minkowski_time_evolution (x : E.ℋ) (t : ℝ) :
    inner ℂ x (E.U (YMMassGap.AxisContinuum.time t) x) =
      ∫ E', Complex.exp (Complex.I * ((t * E' : ℝ) : ℂ)) ∂E.ham.law x :=
  minkowski_match_of_euclidean E.toSector E.ham (fun _ hu => E.ham_laplace x hu) t

theorem hamiltonian_spec_iff_openGap {Δ : ℝ} (hΔ : 0 < Δ) :
    E.ham.HasSpecGap Δ ↔ E.toSector.OpenGap Δ := by
  have hdense : Dense (Submodule.span ℂ (range (id : E.ℋ → E.ℋ)) : Set E.ℋ) := by
    rw [range_id, Submodule.span_univ]
    exact dense_univ
  have heq := openGap_iff_hasSpecGap_of_energy_laws E.toSector E.ham id id hdense hdense
    E.energy_law_eq Δ
  exact ⟨fun h => heq.mpr ⟨hΔ, h⟩, fun h => (heq.mp h).2⟩

end OSEuclideanData

structure OSContinuumInput (g : Gauge) extends OSEuclideanData where
  separable : TopologicalSpace.SeparableSpace ℋ
  V : Lorentz → ℋ ≃ₗᵢ[ℂ] ℋ
  v_id : ∀ x, V Lorentz.id x = x
  v_mul : ∀ Λ M x, V (Λ.mul M) x = V Λ (V M x)
  v_cont : ∀ x, Continuous (fun Λ => V Λ x)
  v_vac : ∀ Λ, V Λ Ω = Ω
  semidirect : ∀ Λ a x, V Λ (U a x) = U (Λ.L a) (V Λ x)
  D : Submodule ℂ ℋ
  dense : Dense (D : Set ℋ)
  vac : Ω ∈ D
  invariant : ∀ a Λ (v : D), U a (V Λ v) ∈ D
  Φ : Operators g D
  unit_field : ∀ f (v : D), Φ g.identity f v = (∫ x, f x) • v
  linear : ∀ (A B C : g.Label) (a b : ℝ),
    (∀ (P : YMField 4 g.d), ContDiff ℝ ∞ P → ∀ x, C.val (g.jet P x) =
      a * A.val (g.jet P x) + b * B.val (g.jet P x)) →
    ∀ f (v : D), Φ C f v = (a : ℂ) • Φ A f v + (b : ℂ) • Φ B f v
  adjoint : ∀ (A : g.Label) (f : Test), ∃ h : Test,
    (∀ x, h x = star (f x)) ∧ ∀ v w : D,
      inner ℂ (v : ℋ) (Φ A f w : ℋ) = inner ℂ (Φ A h v : ℋ) (w : ℋ)
  tempered : Tempered Φ
  covariant : ∀ a Λ (A : g.Label) (f : Test), ∃ (B : g.Label) (h : Test),
    B.dim ≤ A.dim ∧ (∀ J, B.val J = A.val (g.pull Λ J)) ∧
    (∀ x, h (Λ.L x + a) = f x) ∧ ∀ v : D,
      U a (V Λ (Φ A f v)) = (Φ B h ⟨_, invariant a Λ v⟩ : ℋ)
  locality : ∀ A B f h, Spacelike f h → ∀ v : D, Φ A f (Φ B h v) = Φ B h (Φ A f v)
  cyclic : Dense (Submodule.span ℂ (states Φ ⟨Ω, vac⟩) : Set ℋ)
  excited : ∃ (i j k l : Index) (f : Test),
    toOSEuclideanData.toSector.center (Φ (g.curvaturePair i j k l) f ⟨Ω, vac⟩ : ℋ) ≠ 0

  stressB : Index → Index → g.Label
  stress_dim : ∀ i j, (stressB i j).dim ≤ 4
  stress_symm : ∀ i j, stressB i j = stressB j i
  stress_tensor : ∀ (Λ : Lorentz) i j J, (stressB i j).val (g.pull Λ J) =
    ∑ k : Index, ∑ l : Index, Λ.L (eVec i) k * Λ.L (eVec j) l * (stressB k l).val J
  stress_conserved : ∀ j (f : Test) (v : D),
    (∑ i, (sign i : ℂ) • Φ (stressB i j) (partialTest i f) v) = 0
  stress_ward : ∀ (χ : Cutoff) j A (f : Test), HasCompactSupport f → ∀ v w : D,
    Tendsto (fun R => Complex.I * inner ℂ (v : ℋ)
      ((Φ (stressB 0 j) (χ.test R) (Φ A f w) -
        Φ A f (Φ (stressB 0 j) (χ.test R) w) : D) : ℋ))
      atTop (𝓝 (-inner ℂ (v : ℋ) (Φ A (partialTest j f) w : ℋ)))
  stress_trace_asymptotic : ∀ f h : Test,
    HasCompactSupport f → HasCompactSupport h → Spacelike f h →
    Tendsto (fun r : ℝ => (r : ℂ) ^ 8 * (Real.log r⁻¹ : ℂ) ^ 2 *
      (inner ℂ Ω ((∑ i, (sign i : ℂ) • Φ (stressB i i) (shrink 0 r f))
          ((∑ i, (sign i : ℂ) • Φ (stressB i i) (shrink 0 r h)) ⟨Ω, vac⟩) : ℋ) -
        inner ℂ Ω ((∑ i, (sign i : ℂ) • Φ (stressB i i) (shrink 0 r f)) ⟨Ω, vac⟩ : ℋ) *
        inner ℂ Ω ((∑ i, (sign i : ℂ) • Φ (stressB i i) (shrink 0 r h)) ⟨Ω, vac⟩ : ℋ)))
      (𝓝[>] 0) (𝓝 (Stress.leading g f h))

  ref : Reference g
  ultraviolet : ∀ (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test),
    (∀ i, HasCompactSupport (f i)) →
    (ref.correlation n B f).Matches g (fun r =>
      (r : ℂ) ^ dimension B * inner ℂ Ω (word Φ n B (fun i => shrink 0 r (f i)) ⟨Ω, vac⟩ : ℋ))
  ope : ∀ (n : ℕ), 2 ≤ n → ∀ (B : Fin n → g.Label) (f : Fin n → Test),
    (∀ i, HasCompactSupport (f i)) →
    ∃ C : (d : ℕ) → Fin (ref.count d) → ℝ → ℂ,
      (∀ d j, (ref.wilson n B f d j).Matches g
        (fun r => (r : ℂ) ^ dimension B * C d j r / (r : ℂ) ^ d)) ∧
      ∀ (v w : D) (h : Test), HasCompactSupport h →
        (∀ r : ℝ, 0 < r → Integrable (fun y : X =>
          h y * inner ℂ (v : ℋ) (word Φ n B (fun i => shrink y r (f i)) w : ℋ))) ∧
        ∀ (N : ℕ) (ε : ℝ), 0 < ε →
          Tendsto (fun r : ℝ => (r : ℂ) ^ dimension B *
            ((∫ y : X, h y * inner ℂ (v : ℋ) (word Φ n B (fun i => shrink y r (f i)) w : ℋ)) -
              ∑ d ∈ Finset.range (N + 1), ∑ j, C d j r *
                inner ℂ (v : ℋ) (Φ (ref.output d j) h w : ℋ)) /
            ((r ^ ((N : ℝ) - ε) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0)

namespace OSContinuumInput

variable {g : Gauge} (I : OSContinuumInput g)

def toReference : Reference g := I.ref

def toFields : Fields g I.toOSEuclideanData.toSector where
  separable := I.separable
  V := I.V
  v_id := I.v_id
  v_mul := I.v_mul
  v_cont := I.v_cont
  v_vac := I.v_vac
  semidirect := I.semidirect
  D := I.D
  dense := I.dense
  vac := I.vac
  invariant := I.invariant
  Φ := I.Φ
  unit := I.unit_field
  linear := I.linear
  adjoint := I.adjoint
  tempered := I.tempered
  covariant := I.covariant
  locality := I.locality
  cyclic := I.cyclic
  excited := I.excited

def toStress : Stress I.toFields where
  B := I.stressB
  dimension := I.stress_dim
  symmetry := I.stress_symm
  tensor := I.stress_tensor
  conserved := I.stress_conserved
  cutoffs := nonempty_cutoff
  ward := I.stress_ward

theorem toTraceLaw : I.toStress.TraceLaw :=
  I.toStress.traceLaw_of_asymptotic fun f h hf hh hsep =>
    I.stress_trace_asymptotic f h hf hh hsep

def toTheory : Theory I.toReference where
  H := I.ℋ
  sector := I.toOSEuclideanData.toSector
  fields := I.toFields
  stress := I.toStress
  trace_law := I.toTraceLaw
  ultraviolet := I.ultraviolet
  expansion := I.ope

def HamiltonianSpecGap (Δ : ℝ) : Prop :=
  I.ham.HasSpecGap Δ

theorem hamiltonian_spec_iff_atMass {Δ : ℝ} (hΔ : 0 < Δ) :
    I.HamiltonianSpecGap Δ ↔ ∃ m : ℝ, Δ ≤ m ∧ YMMassGap.Final.AtMass I.toTheory m := by
  have hdense : Dense (Submodule.span ℂ (range (id : I.ℋ → I.ℋ)) : Set I.ℋ) := by
    rw [range_id, Submodule.span_univ]
    exact dense_univ
  exact atMass_iff_hamiltonian_spec_of_euclidean I.toTheory I.ham id id hdense hdense
    (fun x _ hu => I.ham_laplace x hu) hΔ

theorem atMass_iff_hamiltonian_lub (m : ℝ) :
    YMMassGap.Final.AtMass I.toTheory m ↔
      0 < m ∧ IsLUB {d : ℝ | 0 < d ∧ I.HamiltonianSpecGap d} m := by
  have hdense : Dense (Submodule.span ℂ (range (id : I.ℋ → I.ℋ)) : Set I.ℋ) := by
    rw [range_id, Submodule.span_univ]
    exact dense_univ
  exact atMass_iff_hamiltonian_lub_of_euclidean I.toTheory I.ham id id hdense hdense
    (fun x _ hu => I.ham_laplace x hu) m

theorem problem_of_os_inputs (tables : (g : Gauge) → Reference g)
    (build : ∀ g : Gauge, ∃ (I : OSContinuumInput g) (_ : I.ref = tables g) (Δ : ℝ),
      0 < Δ ∧ I.HamiltonianSpecGap Δ) :
    YMMassGap.Final.Problem tables := by
  refine ⟨nonempty_gauge, fun g => ?_⟩
  obtain ⟨I, href, Δ, hΔ, hgap⟩ := build g
  obtain ⟨m, _, hm⟩ := (I.hamiltonian_spec_iff_atMass hΔ).mp hgap
  have hex : ∃ Q : Theory I.ref, ∃! m : ℝ, YMMassGap.Final.AtMass Q m :=
    ⟨I.toTheory, m, hm, fun a ha =>
      ((YMMassGap.Final.sharp_iff I.toTheory).mp ha).2.unique
        ((YMMassGap.Final.sharp_iff I.toTheory).mp hm).2⟩
  rwa [href] at hex

end OSContinuumInput

theorem belinfante_stress_axioms (g : Gauge) (c : ℝ) :
    (∀ i j, (Assembly.belinfantePlusTrace g c i j).dim ≤ 4) ∧
    (∀ i j, Assembly.belinfantePlusTrace g c i j = Assembly.belinfantePlusTrace g c j i) ∧
    (∀ (Λ : Lorentz) i j J,
      (Assembly.belinfantePlusTrace g c i j).val (g.pull Λ J) =
        ∑ k : Index, ∑ l : Index,
          Λ.L (eVec i) k * Λ.L (eVec j) l * (Assembly.belinfantePlusTrace g c k l).val J) :=
  ⟨Assembly.belinfantePlusTrace_dim g c,
   Assembly.belinfantePlusTrace_symm g c,
   Assembly.belinfantePlusTrace_tensor g c⟩

end YMMassGap.ContinuumBridge
