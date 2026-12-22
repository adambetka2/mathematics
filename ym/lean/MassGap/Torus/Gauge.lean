module

public import MassGap.Torus.Weak
public import MassGap.Torus.Strip
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Prod

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Topology Filter Metric
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open Gromov.Physics Gromov.Physics.YangMills
open scoped ContDiff Manifold Matrix Matrix.Norms.L2Operator

namespace YMMassGap.Torus

attribute [local instance] ContinuumTarget.Gauge.group ContinuumTarget.Gauge.top
  ContinuumTarget.Gauge.hausdorff ContinuumTarget.Gauge.compact ContinuumTarget.Gauge.connected
  ContinuumTarget.Gauge.charts ContinuumTarget.Gauge.lie gauge_second gauge_group

namespace Lie
variable (g : ContinuumTarget.Gauge)

abbrev Mat := Matrix (Fin g.d) (Fin g.d) ℝ

def adj (a : g.G) : Mat g := LinearMap.toMatrix' (g.Ad a).toLinearMap

theorem adj_apply (a : g.G) (i j : Fin g.d) : adj g a i j = g.Ad a (Pi.single j 1) i :=
  LinearMap.toMatrix'_apply _ i j

theorem adj_mul (a b : g.G) : adj g (a*b) = adj g a * adj g b := by
  unfold adj
  rw [← LinearMap.toMatrix'_comp]
  congr 1
  exact LinearMap.ext fun v => g.action a b v

theorem adj_one : adj g 1 = 1 := by
  have e (v : Vec g.d) : g.Ad 1 v = v := by
    have h := g.action 1 1 v
    rw [one_mul] at h
    exact ((g.Ad 1).injective h).symm
  unfold adj
  rw [show (g.Ad 1).toLinearMap = LinearMap.id from LinearMap.ext e, LinearMap.toMatrix'_id]

theorem adj_unitary (a : g.G) : adj g a ∈ unitary (Mat g) := by
  have h : (adj g a)ᵀ * adj g a = 1 := by
    ext i j
    have m := g.metric a (Pi.single i 1) (Pi.single j 1)
    unfold euclInner at m
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply, adj_apply]
    rw [m]
    simp [Pi.single_apply, eq_comm]
  have s : star (adj g a) = (adj g a)ᵀ := by
    ext i j
    simp [Matrix.star_apply]
  refine Unitary.mem_iff.mpr ⟨by rw [s, h],by rw [s]; exact mul_eq_one_comm.mp h⟩

def size (a : g.G) : ℝ := ‖adj g a - 1‖

theorem size_mul (a b : g.G) : size g (a*b) ≤ size g a + size g b := by
  unfold size
  have e : adj g (a*b) - 1 = adj g a * (adj g b - 1) + (adj g a - 1) := by
    rw [adj_mul]
    noncomm_ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [CStarRing.norm_mem_unitary_mul _ (adj_unitary g a), add_comm]

theorem size_one : size g 1 = 0 := by
  unfold size
  rw [adj_one, sub_self, norm_zero]

theorem size_inv (a : g.G) : size g a⁻¹ = size g a := by
  unfold size
  have e : adj g a⁻¹ * (adj g a - 1) = -(adj g a⁻¹ - 1) := by
    rw [mul_sub, ← adj_mul, inv_mul_cancel, adj_one]
    noncomm_ring
  rw [← norm_neg, ← e, CStarRing.norm_mem_unitary_mul _ (adj_unitary g _)]

theorem size_conj (a b : g.G) : size g (b*a*b⁻¹) = size g a := by
  unfold size
  have e : adj g (b*a*b⁻¹) - 1 = adj g b * (adj g a - 1) * adj g b⁻¹ := by
    have one : adj g b * adj g b⁻¹ = 1 := by rw [← adj_mul, mul_inv_cancel, adj_one]
    rw [adj_mul, adj_mul, mul_sub, sub_mul, mul_one, one]
  rw [e, CStarRing.norm_mul_mem_unitary _ (adj_unitary g _),
    CStarRing.norm_mem_unitary_mul _ (adj_unitary g _)]

theorem size_comm (a b : g.G) : size g (a*b*a⁻¹*b⁻¹) ≤ 2*size g a*size g b := by
  have e : adj g (a*b*a⁻¹*b⁻¹) - 1 =
      ((adj g a - 1) * (adj g b - 1) - (adj g b - 1) * (adj g a - 1)) * adj g (a⁻¹*b⁻¹) := by
    have one : adj g (b*a) * adj g (a⁻¹*b⁻¹) = 1 := by
      rw [← adj_mul, show b*a*(a⁻¹*b⁻¹) = 1 by group, adj_one]
    have two : adj g (a*b*a⁻¹*b⁻¹) = adj g (a*b) * adj g (a⁻¹*b⁻¹) := by
      rw [← adj_mul]
      congr 1
      group
    have three : adj g (a*b) * adj g (a⁻¹*b⁻¹) - 1 =
        (adj g (a*b) - adj g (b*a)) * adj g (a⁻¹*b⁻¹) := by rw [sub_mul, one]
    rw [two, three, adj_mul g a b, adj_mul g b a]
    congr 1
    noncomm_ring
  unfold size
  rw [e, CStarRing.norm_mul_mem_unitary _ (adj_unitary g _)]
  have p := norm_mul_le (adj g a - 1) (adj g b - 1)
  have q := norm_mul_le (adj g b - 1) (adj g a - 1)
  refine (norm_sub_le _ _).trans ?_
  linarith only [p,q]

def adL : Vec g.d →L[ℝ] Mat g :=
  LinearMap.toContinuousLinearMap
    { toFun := g.alg.adMat
      map_add' := fun v w => by
        ext i j
        simp [MetricLieAlg.adMat, g.alg.bracket_add_left]
      map_smul' := fun c v => by
        ext i j
        simp [MetricLieAlg.adMat, g.alg.bracket_smul_left] }

theorem adL_apply (v : Vec g.d) : adL g v = g.alg.adMat v := rfl

theorem flow_deriv (v : Vec g.d) (t : ℝ) :
    HasDerivAt (fun s : ℝ => adj g (g.Exp (s • v))) (adj g (g.Exp (t • v)) * adL g v) t := by
  have zero : HasDerivAt (fun s : ℝ => adj g (g.Exp (s • v))) (adL g v) 0 := by
    refine hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => ?_
    have := hasDerivAt_pi.mp (g.tangent v (Pi.single j 1)) i
    have e : adL g v i j = g.alg.bracket v (Pi.single j 1) i := rfl
    rw [e]
    simpa only [adj_apply] using this
  have shift : (fun s : ℝ => adj g (g.Exp (s • v))) =
      fun s => adj g (g.Exp (t • v)) * adj g (g.Exp ((s-t) • v)) := by
    funext s
    rw [← adj_mul, ← g.flow, add_sub_cancel]
  rw [shift]
  have h : HasDerivAt (fun s : ℝ => adj g (g.Exp ((s-t) • v))) (adL g v) t :=
    HasDerivAt.comp_sub_const t t (by rwa [sub_self])
  exact h.const_mul _

theorem adj_exp (v : Vec g.d) : adj g (g.Exp v) = NormedSpace.exp (adL g v) := by
  let A := adL g v
  let z (t : ℝ) : Mat g := adj g (g.Exp (t • v)) * NormedSpace.exp (t • (-A))
  have dz (t : ℝ) : HasDerivAt z 0 t := by
    have h := (flow_deriv g v t).mul (hasDerivAt_exp_smul_const' (𝕂 := ℝ) (-A) t)
    refine h.congr_deriv ?_
    change adj g _ * A * _ + adj g _ * (-A * _) = 0
    noncomm_ring
  have c := is_const_of_deriv_eq_zero (fun t => (dz t).differentiableAt) (fun t => (dz t).deriv) 1 0
  have e₁ : z 1 = adj g (g.Exp v) * NormedSpace.exp (-A) := by
    change adj g (g.Exp ((1:ℝ) • v)) * NormedSpace.exp ((1:ℝ) • (-A)) = _
    rw [one_smul, one_smul]
  have e₀ : z 0 = 1 := by
    change adj g (g.Exp ((0:ℝ) • v)) * NormedSpace.exp ((0:ℝ) • (-A)) = 1
    rw [zero_smul, zero_smul, g.at_zero, adj_one, NormedSpace.exp_zero, one_mul]
  rw [e₁, e₀] at c
  have i : NormedSpace.exp (-A) * NormedSpace.exp A = 1 := by
    let _ : NormedAlgebra ℚ (Mat g) := NormedAlgebra.restrictScalars ℚ ℝ (Mat g)
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_left rfl), neg_add_cancel,
      NormedSpace.exp_zero]
  calc
    _ = adj g (g.Exp v) * (NormedSpace.exp (-A) * NormedSpace.exp A) := by rw [i, mul_one]
    _ = _ := by rw [← mul_assoc, c, one_mul]

theorem exp_strict : HasStrictFDerivAt (fun v => adj g (g.Exp v)) (adL g) 0 := by
  have e : (fun v => adj g (g.Exp v)) = NormedSpace.exp ∘ adL g := funext (adj_exp g)
  rw [e]
  have h : HasStrictFDerivAt (NormedSpace.exp : Mat g → Mat g) (1 : Mat g →L[ℝ] Mat g)
      (adL g 0) := by
    rw [map_zero]
    exact hasStrictFDerivAt_exp_zero
  exact h.comp 0 (adL g).hasStrictFDerivAt

theorem adL_inj : Function.Injective (adL g) := by
  refine (injective_iff_map_eq_zero (adL g)).mpr fun v hv => ?_
  have flip (a : Fin g.d) : g.alg.adMat (eVec a) *ᵥ v = 0 := by
    rw [g.alg.adMat_mulVec, g.alg.bracket_antisymm]
    have : g.alg.bracket v (eVec a) = adL g v *ᵥ eVec a := (g.alg.adMat_mulVec _ _).symm
    rw [this, hv, Matrix.zero_mulVec, neg_zero]
  have c : (∑ a : Fin g.d, (g.alg.adMat (eVec a))ᵀ * g.alg.adMat (eVec a)) =
      g.ca • (1 : Matrix (Fin g.d) (Fin g.d) ℝ) := g.casimir
  have h := congrArg (fun M => M *ᵥ v) c
  simp only [Matrix.sum_mulVec, ← Matrix.mulVec_mulVec, flip, Matrix.mulVec_zero,
    Finset.sum_const_zero, Matrix.smul_mulVec, Matrix.one_mulVec] at h
  exact (smul_eq_zero.mp h.symm).resolve_left g.positive.ne'

theorem compare : ∃ ρ > 0, ∃ k > 0, ∃ K > 0, ∀ u ∈ ball (0 : Vec g.d) ρ, ∀ v ∈ ball (0 : Vec g.d) ρ,
    k * ‖u-v‖ ≤ size g ((g.Exp v)⁻¹ * g.Exp u) ∧ size g ((g.Exp v)⁻¹ * g.Exp u) ≤ K * ‖u-v‖ := by
  obtain ⟨κ,κ0,anti⟩ := (adL g).toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (adL_inj g))
  have κ0 : (0:ℝ) < κ := by exact_mod_cast κ0
  have low (w : Vec g.d) : ‖w‖ ≤ κ * ‖adL g w‖ := by
    have := anti.le_mul_dist w 0
    simpa using this
  have small := (exp_strict g).isLittleO.def (show 0 < (2*(κ:ℝ))⁻¹ by positivity)
  obtain ⟨ρ,ρ0,hρ⟩ := Metric.eventually_nhds_iff_ball.mp small
  refine ⟨ρ,ρ0,(2*(κ:ℝ))⁻¹,by positivity,‖adL g‖ + (2*(κ:ℝ))⁻¹,by positivity,fun u hu v hv => ?_⟩
  have e : size g ((g.Exp v)⁻¹ * g.Exp u) = ‖adj g (g.Exp u) - adj g (g.Exp v)‖ := by
    unfold size
    have : adj g ((g.Exp v)⁻¹ * g.Exp u) - 1 =
        adj g (g.Exp v)⁻¹ * (adj g (g.Exp u) - adj g (g.Exp v)) := by
      rw [mul_sub, ← adj_mul, ← adj_mul, inv_mul_cancel, adj_one]
    rw [this, CStarRing.norm_mem_unitary_mul _ (adj_unitary g _)]
  have h := hρ (u,v) (by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hu hv)
  dsimp only at h
  rw [e]
  have a := norm_sub_norm_le (adL g (u-v)) (adL g (u-v) - (adj g (g.Exp u) - adj g (g.Exp v)))
  rw [sub_sub_cancel, norm_sub_rev (adL g (u-v))] at a
  have b := norm_le_norm_add_norm_sub' (adj g (g.Exp u) - adj g (g.Exp v)) (adL g (u-v))
  have c := low (u-v)
  have d := (adL g).le_opNorm (u-v)
  constructor
  · have c' : (κ:ℝ)⁻¹ * ‖u-v‖ ≤ ‖adL g (u-v)‖ := by
      rw [inv_mul_le_iff₀ κ0]
      exact c
    have : (κ:ℝ)⁻¹ = (2*(κ:ℝ))⁻¹ + (2*(κ:ℝ))⁻¹ := by
      field_simp
      norm_num
    rw [this] at c'
    linarith only [a,h,c']
  · linarith only [b,h,d]

theorem exp_open {s : Set (Vec g.d)} (hs : s ∈ 𝓝 0) : g.Exp '' s ∈ 𝓝 (1 : g.G) := by
  let φ := extChartAt 𝓘(ℝ, Vec g.d) (g.Exp 0)
  have cont : ContinuousAt g.Exp 0 := g.smooth.continuous.continuousAt
  have diff : MDifferentiableAt 𝓘(ℝ, Vec g.d) 𝓘(ℝ, Vec g.d) g.Exp 0 :=
    (g.smooth 0).mdifferentiableAt (by simp)
  have cd : ContDiffAt ℝ ∞ (φ ∘ g.Exp) 0 := by
    have h := (contMDiffAt_iff.mp (g.smooth 0)).2
    simpa [extChartAt_model_space_eq_id, contDiffWithinAt_univ, φ] using h
  have st : HasStrictFDerivAt (φ ∘ g.Exp) (fderiv ℝ (φ ∘ g.Exp) 0) 0 :=
    cd.hasStrictFDerivAt_fderiv (by simp)
  have surj : (fderiv ℝ (φ ∘ g.Exp) 0).range = ⊤ := by
    refine LinearMap.range_eq_top.mpr fun y => ?_
    obtain ⟨v,hv⟩ := g.regular.2 ((tangentSpaceCastModel 𝓘(ℝ, Vec g.d) (g.Exp 0)).symm y)
    rw [diff.mfderiv] at hv
    refine ⟨tangentSpaceCastModel 𝓘(ℝ, Vec g.d) 0 v,?_⟩
    simpa [writtenInExtChartAt, φ] using hv
  have m := st.map_nhds_eq_of_surj surj
  let s' := s ∩ g.Exp ⁻¹' φ.source
  have hs' : s' ∈ 𝓝 0 := inter_mem hs (cont.preimage_mem_nhds (extChartAt_source_mem_nhds _))
  have im : (φ ∘ g.Exp) '' s' ∈ 𝓝 (φ (g.Exp 0)) := by
    change _ ∈ 𝓝 ((φ ∘ g.Exp) 0)
    rw [← m]
    exact image_mem_map hs'
  have back : φ.source ∩ φ ⁻¹' ((φ ∘ g.Exp) '' s') ∈ 𝓝 (g.Exp 0) :=
    inter_mem (extChartAt_source_mem_nhds _) ((continuousAt_extChartAt _).preimage_mem_nhds im)
  rw [← g.at_zero]
  refine mem_of_superset back ?_
  rintro y ⟨hy,v,hv,e⟩
  exact ⟨v,hv.1,φ.injOn hv.2 hy e⟩

theorem adj_cont : Continuous (adj g) := by
  have at_one : ContinuousAt (adj g) 1 := by
    refine Metric.continuousAt_iff'.mpr fun ε hε => ?_
    have c := Metric.continuousAt_iff'.mp (exp_strict g).continuousAt ε hε
    filter_upwards [exp_open g c] with y hy
    obtain ⟨v,hv,rfl⟩ := hy
    rw [← g.at_zero]
    exact hv
  refine continuous_iff_continuousAt.mpr fun a => ?_
  have e : adj g = fun b => adj g (b*a⁻¹) * adj g a := by
    funext b
    rw [← adj_mul, inv_mul_cancel_right]
  rw [e]
  have shift : ContinuousAt (fun b : g.G => b*a⁻¹) a := (continuous_mul_const _).continuousAt
  have h : ContinuousAt (fun b : g.G => adj g (b*a⁻¹)) a := by
    refine ContinuousAt.comp (g := adj g) ?_ shift
    rwa [mul_inv_cancel]
  exact h.mul continuousAt_const

theorem size_cont : Continuous (size g) := ((adj_cont g).sub continuous_const).norm

local instance : MeasurableSpace g.G := borel g.G
local instance : BorelSpace g.G := ⟨rfl⟩

theorem haar_upper : ∃ C > 0, ∀ r > 0, (haar g.G).real {x | size g x ≤ r} ≤ C * r^g.d := by
  obtain ⟨ρ,ρ0,k,k0,K,_,comp⟩ := compare g
  refine ⟨(6/(k*ρ))^g.d,by positivity,fun r hr => ?_⟩
  rw [← mul_pow]
  let s := 3*r/k
  have s0 : 0 < s := by positivity
  rcases lt_or_ge ρ s with big|small
  · refine measureReal_le_one.trans (one_le_pow₀ ?_)
    have : ρ*k < 3*r := (lt_div_iff₀ k0).mp big
    rw [div_mul_eq_mul_div, one_le_div (by positivity)]
    linarith only [this,hr]
  let n := ⌊ρ/s⌋₊
  have n1 : 1 ≤ n := Nat.one_le_floor_iff _ |>.mpr ((one_le_div s0).mpr small)
  have nle : (n:ℝ)*s ≤ ρ := (le_div_iff₀ s0).mp (Nat.floor_le (by positivity))
  have nge : ρ ≤ 2*n*s := by
    have a := Nat.lt_floor_add_one (ρ/s)
    rw [div_lt_iff₀ s0] at a
    have b : (1:ℝ) ≤ n := by exact_mod_cast n1
    have c := mul_le_mul_of_nonneg_right b s0.le
    change ρ < ((n:ℝ)+1)*s at a
    linarith only [a,c]
  let v (m : Fin g.d → Fin n) : Vec g.d := fun i => s * (m i : ℕ)
  have hv (m : Fin g.d → Fin n) : v m ∈ ball (0 : Vec g.d) ρ := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff ρ0]
    intro i
    have a : ((m i : ℕ):ℝ) + 1 ≤ n := by exact_mod_cast (m i).isLt
    have b := mul_le_mul_of_nonneg_right a s0.le
    change |s * ((m i : ℕ):ℝ)| < ρ
    rw [abs_of_nonneg (by positivity)]
    linarith only [b,nle,s0]
  let B : Set g.G := {x | size g x ≤ r}
  have hB : MeasurableSet B := (isClosed_le (size_cont g) continuous_const).measurableSet
  let T (m : Fin g.d → Fin n) : Set g.G := (fun x => (g.Exp (v m))⁻¹ * x) ⁻¹' B
  have hT (m : Fin g.d → Fin n) : MeasurableSet (T m) := measurable_const_mul _ hB
  have disj : Pairwise (Function.onFun Disjoint T) := by
    intro m m' ne
    refine Set.disjoint_left.mpr fun x hx hx' => ?_
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    have far : s ≤ ‖v m - v m'‖ := by
      refine le_trans ?_ (norm_le_pi_norm (v m - v m') i)
      change s ≤ |s * ((m i : ℕ):ℝ) - s * ((m' i : ℕ):ℝ)|
      rw [← mul_sub, abs_mul, abs_of_pos s0]
      refine le_mul_of_one_le_right s0.le ?_
      have z : ((m i : ℕ):ℤ) - ((m' i : ℕ):ℤ) ≠ 0 := by
        intro z
        exact hi (Fin.ext (by omega))
      have := Int.one_le_abs z
      exact_mod_cast this
    have a := (comp _ (hv m) _ (hv m')).1
    have e : (g.Exp (v m'))⁻¹ * g.Exp (v m) =
        ((g.Exp (v m'))⁻¹ * x) * ((g.Exp (v m))⁻¹ * x)⁻¹ := by group
    rw [e] at a
    have b := size_mul g ((g.Exp (v m'))⁻¹ * x) ((g.Exp (v m))⁻¹ * x)⁻¹
    rw [size_inv] at b
    have c := mul_le_mul_of_nonneg_left far k0.le
    have d : k*s = 3*r := by
      unfold s
      field_simp
    change size g _ ≤ r at hx hx'
    linarith only [a,b,c,d,hx,hx',hr]
  have total : (n:ℝ)^g.d * (haar g.G).real B ≤ 1 := by
    have u := measureReal_iUnion_fintype disj hT (μ := haar g.G)
    have e (m : Fin g.d → Fin n) : (haar g.G).real (T m) = (haar g.G).real B := by
      unfold T
      rw [measureReal_def, measure_preimage_mul, ← measureReal_def]
    simp_rw [e] at u
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul] at u
    push_cast at u
    rw [← u]
    exact measureReal_le_one
  have q : 1/(n:ℝ) ≤ 6/(k*ρ)*r := by
    have n0 : (0:ℝ) < n := by exact_mod_cast n1
    rw [div_mul_eq_mul_div, div_le_div_iff₀ n0 (by positivity)]
    have e : 2*(n:ℝ)*s*k = 6*r*n := by
      unfold s
      field_simp
      ring
    have := mul_le_mul_of_nonneg_right nge k0.le
    linarith only [this,e]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) q _)
  have n0 : (0:ℝ) < n := by exact_mod_cast n1
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  linarith only [total]

def nearby (K r : ℝ) : Set g.G := g.Exp '' closedBall 0 (r/K) ∩ {x | size g x ≤ r}

theorem nearby_closed (K r : ℝ) : IsClosed (nearby g K r) :=
  ((isCompact_closedBall _ _).image g.smooth.continuous).isClosed.inter
    (isClosed_le (size_cont g) continuous_const)

theorem nearby_one {K r : ℝ} (hK : 0 < K) (hr : 0 ≤ r) : 1 ∈ nearby g K r := by
  refine ⟨⟨0,?_,g.at_zero⟩,?_⟩
  · rw [mem_closedBall, dist_self]
    positivity
  · change size g 1 ≤ r
    rwa [size_one]

structure Chart (ρ k K : ℝ) : Prop where
  ρ0 : 0 < ρ
  k0 : 0 < k
  K0 : 0 < K
  comp : ∀ u ∈ ball (0 : Vec g.d) ρ, ∀ v ∈ ball (0 : Vec g.d) ρ,
    k * ‖u-v‖ ≤ size g ((g.Exp v)⁻¹ * g.Exp u) ∧ size g ((g.Exp v)⁻¹ * g.Exp u) ≤ K * ‖u-v‖

theorem exists_chart : ∃ ρ k K : ℝ, Chart g ρ k K := by
  obtain ⟨ρ,ρ0,k,k0,K,K0,h⟩ := compare g
  exact ⟨ρ,k,K,ρ0,k0,K0,h⟩

variable {g}

theorem Chart.at {ρ k K : ℝ} (H : Chart g ρ k K) {v : Vec g.d} (hv : v ∈ ball 0 ρ) :
    k * ‖v‖ ≤ size g (g.Exp v) ∧ size g (g.Exp v) ≤ K * ‖v‖ := by
  have h := H.comp v hv 0 (mem_ball_self H.ρ0)
  rwa [g.at_zero, inv_one, one_mul, sub_zero] at h

theorem Chart.nearby {ρ k K : ℝ} (H : Chart g ρ k K) {x : g.G} (hx : x ∈ g.Exp '' ball 0 ρ)
    {r : ℝ} (h : K * size g x ≤ k*r) : x ∈ nearby g K r := by
  obtain ⟨w,hw,rfl⟩ := hx
  obtain ⟨a,b⟩ := H.at hw
  have k0 := H.k0
  have K0 := H.K0
  have n : ‖w‖ ≤ r/K := by
    rw [le_div_iff₀ K0]
    have := mul_le_mul_of_nonneg_left a K0.le
    refine le_of_mul_le_mul_left ?_ k0
    linarith only [this,h]
  refine ⟨⟨w,mem_closedBall_zero_iff.mpr n,rfl⟩,b.trans ?_⟩
  have := mul_le_mul_of_nonneg_left n K0.le
  rwa [mul_div_cancel₀ _ K0.ne'] at this

theorem Chart.haar_lower {ρ k K : ℝ} (H : Chart g ρ k K) : ∃ c > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
    c * r^g.d ≤ (haar g.G).real (Lie.nearby g K r) := by
  have ρ0 := H.ρ0
  have k0 := H.k0
  have K0 := H.K0

  have quot : Continuous fun p : Vec g.d × Vec g.d => (g.Exp p.2)⁻¹ * g.Exp p.1 := by
    have := g.smooth.continuous
    fun_prop
  have near : ∀ᶠ p : Vec g.d × Vec g.d in 𝓝 (0,0),
      (g.Exp p.2)⁻¹ * g.Exp p.1 ∈ g.Exp '' ball 0 ρ := by
    refine quot.continuousAt.eventually_mem ?_
    dsimp only
    rw [g.at_zero, inv_one, one_mul]
    exact exp_open g (ball_mem_nhds _ ρ0)
  obtain ⟨ρ₁,h₁,hρ₁⟩ := Metric.eventually_nhds_iff_ball.mp near
  let ρ₂ := min ρ ρ₁
  have h₂ : 0 < ρ₂ := lt_min ρ0 h₁
  let W : Set g.G := g.Exp '' closedBall 0 (ρ₂/2)
  have hW : 0 < (haar g.G).real W := by
    have := Measure.measure_pos_of_mem_nhds (haar g.G)
      (exp_open g (closedBall_mem_nhds _ (half_pos h₂)))
    exact ENNReal.toReal_pos this.ne' (measure_ne_top _ _)
  let q := k/(4*ρ₂*K^2)
  have q0 : 0 < q := by positivity
  refine ⟨(haar g.G).real W * q^g.d,by positivity,K^2*ρ₂/(2*k),by positivity,fun r hr small => ?_⟩
  let s := k*r/K^2
  have s0 : 0 < s := by positivity
  have s1 : s ≤ ρ₂/2 := by
    unfold s
    rw [div_le_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at small
    linarith only [small]
  let n := ⌈ρ₂/(2*s)⌉₊
  have nge : ρ₂/(2*s) ≤ n := Nat.le_ceil _
  have nlt : (n:ℝ) < ρ₂/(2*s) + 1 := Nat.ceil_lt_add_one (by positivity)
  let M := Fintype.piFinset fun _ : Fin g.d => Finset.Icc (-((n:ℤ)+1)) (n+1)
  let v (m : Fin g.d → ℤ) : Vec g.d := fun i => s * m i
  let N := Lie.nearby g K r
  have cover : W ⊆ ⋃ m ∈ M, (fun x => (g.Exp (v m))⁻¹ * x) ⁻¹' N := by
    rintro x ⟨u,hu,rfl⟩
    rw [mem_closedBall_zero_iff] at hu
    let m (i : Fin g.d) : ℤ := round (u i / s)
    have close (i : Fin g.d) : |u i - s * m i| ≤ s/2 := by
      have a := abs_sub_round (u i / s)
      have e : u i - s * m i = s * (u i / s - round (u i / s)) := by
        unfold m
        field_simp
      rw [e, abs_mul, abs_of_pos s0]
      have := mul_le_mul_of_nonneg_left a s0.le
      linarith only [this]
    have dist : ‖u - v m‖ ≤ s := by
      refine (pi_norm_le_iff_of_nonneg s0.le).mpr fun i => ?_
      have := close i
      change |u i - s * m i| ≤ s
      linarith only [this,s0]
    have hm : m ∈ M := by
      refine Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ?_
      have a := abs_le.mp (close i)
      have b := abs_le.mp ((norm_le_pi_norm u i).trans hu)
      have c : ρ₂/2 ≤ n*s := by
        rw [div_le_iff₀ (by positivity)] at nge
        linarith only [nge]
      have up : s * (m i : ℝ) ≤ s * ((n:ℝ)+1) := by linarith only [a.1,b.2,c,s0]
      have lo : s * (-((n:ℝ)+1)) ≤ s * (m i : ℝ) := by linarith only [a.2,b.1,c,s0]
      have up := le_of_mul_le_mul_left up s0
      have lo := le_of_mul_le_mul_left lo s0
      exact ⟨by exact_mod_cast lo,by exact_mod_cast up⟩
    have hu' : u ∈ ball (0 : Vec g.d) ρ₂ := by
      rw [mem_ball_zero_iff]
      linarith only [hu,h₂]
    have hv' : v m ∈ ball (0 : Vec g.d) ρ₂ := by
      rw [mem_ball_zero_iff]
      have : ‖v m‖ ≤ ‖u‖ + s := by
        have := norm_le_norm_add_norm_sub' (v m) u
        rw [norm_sub_rev] at this
        linarith only [this,dist]
      have strict : ‖v m‖ < ρ₂ ∨ ρ₂ ≤ ‖v m‖ := lt_or_ge _ _
      rcases strict with h|h
      · exact h
      ·
        exfalso
        have : ‖v m‖ ≤ ρ₂/2 + s/2 := by
          refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
          have a := abs_le.mp (close i)
          have b := abs_le.mp ((norm_le_pi_norm u i).trans hu)
          change |s * (m i : ℝ)| ≤ _
          rw [abs_le]
          exact ⟨by linarith only [a.2,b.1],by linarith only [a.1,b.2]⟩
        linarith only [this,h,s1,h₂]
    have inside (w : Vec g.d) (h : w ∈ ball 0 ρ₂) : w ∈ ball 0 ρ ∧ w ∈ ball 0 ρ₁ :=
      ⟨ball_subset_ball (min_le_left _ _) h,ball_subset_ball (min_le_right _ _) h⟩
    have chart := hρ₁ (u,v m) (by
      rw [mem_ball, Prod.dist_eq]
      exact max_lt (inside u hu').2 (inside _ hv').2)
    have b := (H.comp u (inside u hu').1 (v m) (inside _ hv').1).2
    refine mem_iUnion₂.mpr ⟨m,hm,H.nearby chart ?_⟩
    have c := mul_le_mul_of_nonneg_left (b.trans (mul_le_mul_of_nonneg_left dist K0.le)) K0.le
    refine c.trans_eq ?_
    unfold s
    field_simp
  have hN : MeasurableSet N := (nearby_closed g K r).measurableSet
  have count : (haar g.G).real W ≤ (2*(n:ℝ)+3)^g.d * (haar g.G).real N := by
    refine (measureReal_mono cover (measure_ne_top _ _)).trans
      ((measureReal_biUnion_finset_le M _).trans ?_)
    have e (m : Fin g.d → ℤ) : (haar g.G).real ((fun x => (g.Exp (v m))⁻¹ * x) ⁻¹' N) =
        (haar g.G).real N := by
      rw [measureReal_def, measure_preimage_mul, ← measureReal_def]
    simp_rw [e]
    rw [Finset.sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_of_eq ?_) measureReal_nonneg
    unfold M
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
    push_cast
    congr 1
    rw [show ((n:ℤ)+1+1-(-((n:ℤ)+1))) = ((2*n+3 : ℕ):ℤ) by push_cast; ring, Int.toNat_natCast]
    push_cast
    ring
  have size_ : (2*(n:ℝ)+3) * (q*r) ≤ 1 := by
    have a : q*r = s/(4*ρ₂) := by
      unfold q s
      field_simp
    have b : 2*(n:ℝ)+3 ≤ ρ₂/s + 5 := by
      have : ρ₂/s = 2*(ρ₂/(2*s)) := by field_simp
      linarith only [nlt,this]
    rw [a]
    refine (mul_le_mul_of_nonneg_right b (by positivity)).trans ?_
    have c : (ρ₂/s+5)*(s/(4*ρ₂)) = 1/4 + 5*s/(4*ρ₂) := by field_simp
    rw [c]
    have d : 5*s/(4*ρ₂) ≤ 5/8 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [s1]
    linarith only [d]
  calc
    _ ≤ ((2*(n:ℝ)+3)^g.d * (haar g.G).real N) * q^g.d * r^g.d := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right count ?_) ?_ <;> positivity
    _ = ((2*(n:ℝ)+3) * (q*r))^g.d * (haar g.G).real N := by
      rw [mul_pow, mul_pow]
      ring
    _ ≤ 1 * (haar g.G).real N := by
      refine mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) size_) measureReal_nonneg
    _ = _ := one_mul _

theorem size_square {x y v₁ v₂ v₃ v₄ : g.G} {p q : ℝ} (hx : size g x ≤ p) (hy : size g y ≤ p)
    (h₁ : size g v₁ ≤ q) (h₂ : size g v₂ ≤ q) (h₃ : size g v₃ ≤ q) (h₄ : size g v₄ ≤ q) :
    size g (x*v₁ * (y*v₂) * (x*v₃)⁻¹ * (y*v₄)⁻¹) ≤ 4*q + 2*p^2 := by
  have e : x*v₁ * (y*v₂) * (x*v₃)⁻¹ * (y*v₄)⁻¹ =
      (x*v₁*x⁻¹) * ((x*y*(v₂*v₃⁻¹)*(x*y)⁻¹) * ((x*y*x⁻¹*y⁻¹) * (y*v₄⁻¹*y⁻¹))) := by group
  rw [e]
  have a := size_mul g (x*v₁*x⁻¹) ((x*y*(v₂*v₃⁻¹)*(x*y)⁻¹) * ((x*y*x⁻¹*y⁻¹) * (y*v₄⁻¹*y⁻¹)))
  have b := size_mul g (x*y*(v₂*v₃⁻¹)*(x*y)⁻¹) ((x*y*x⁻¹*y⁻¹) * (y*v₄⁻¹*y⁻¹))
  have c := size_mul g (x*y*x⁻¹*y⁻¹) (y*v₄⁻¹*y⁻¹)
  have d := size_mul g v₂ v₃⁻¹
  have f := size_comm g x y
  rw [size_conj] at a b c
  rw [size_inv] at c d
  have x0 : 0 ≤ size g x := norm_nonneg _
  have y0 : 0 ≤ size g y := norm_nonneg _
  have m := mul_le_mul hx hy y0 (x0.trans hx)
  linarith only [a,b,c,d,f,m,h₁,h₂,h₃,h₄]

theorem Chart.square {ρ k K : ℝ} (H : Chart g ρ k K) {A : Action g.G} {β b : ℝ} (hβ : 0 ≤ β)
    (hb : 0 < b) (above : ∀ v : Vec g.d, ‖v‖ < b → A.E (g.Exp v) ≤ β * ‖v‖^2) :
    ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ → ∀ x ∈ insert 1 (Lie.nearby g K r),
      ∀ y ∈ insert 1 (Lie.nearby g K r), ∀ v₁ ∈ Lie.nearby g K (r^2), ∀ v₂ ∈ Lie.nearby g K (r^2),
      ∀ v₃ ∈ Lie.nearby g K (r^2), ∀ v₄ ∈ Lie.nearby g K (r^2),
        A.E (x*v₁ * (y*v₂) * (x*v₃)⁻¹ * (y*v₄)⁻¹) ≤ 36*β/k^2 * r^4 := by
  have k0 := H.k0
  have K0 := H.K0
  let Φ (u : Fin 6 → Vec g.d) : g.G := g.Exp (u 0)*g.Exp (u 1) * (g.Exp (u 2)*g.Exp (u 3)) *
    (g.Exp (u 0)*g.Exp (u 4))⁻¹ * (g.Exp (u 2)*g.Exp (u 5))⁻¹
  have hΦ : Continuous Φ := by
    have := g.smooth.continuous
    unfold Φ
    fun_prop
  have near : ∀ᶠ u in 𝓝 (0 : Fin 6 → Vec g.d), Φ u ∈ g.Exp '' ball 0 (min ρ b) := by
    refine hΦ.continuousAt.eventually_mem ?_
    have e : Φ 0 = 1 := by simp [Φ, g.at_zero]
    rw [e]
    exact exp_open g (ball_mem_nhds _ (lt_min H.ρ0 hb))
  obtain ⟨η,η0,hη⟩ := Metric.eventually_nhds_iff_ball.mp near
  refine ⟨min 1 (η*K/2),lt_min one_pos (by positivity),fun r r0 hr x hx y hy v₁ h₁ v₂ h₂ v₃ h₃ v₄ h₄ => ?_⟩
  have r1 := hr.trans (min_le_left _ _)
  have rη := hr.trans (min_le_right _ _)
  have sq : r^2 ≤ r := by
    rw [pow_two]
    exact mul_le_of_le_one_left r0.le r1
  have rK : r/K < η := by
    rw [div_lt_iff₀ K0]
    have := mul_pos η0 K0
    linarith only [rη,this]
  have log_ {z : g.G} {q : ℝ} (hq : q ≤ r) (h : z ∈ Lie.nearby g K q) :
      ∃ u : Vec g.d, ‖u‖ < η ∧ g.Exp u = z := by
    obtain ⟨⟨u,hu,rfl⟩,_⟩ := h
    exact ⟨u,((mem_closedBall_zero_iff.mp hu).trans
      (div_le_div_of_nonneg_right hq K0.le)).trans_lt rK,rfl⟩
  have seam {z : g.G} (h : z ∈ insert 1 (Lie.nearby g K r)) :
      size g z ≤ r ∧ ∃ u : Vec g.d, ‖u‖ < η ∧ g.Exp u = z := by
    rcases h with rfl|h
    · rw [size_one]
      exact ⟨r0.le,0,by rwa [norm_zero],g.at_zero⟩
    · exact ⟨h.2,log_ le_rfl h⟩
  obtain ⟨sx,u₀,n₀,e₀⟩ := seam hx
  obtain ⟨sy,u₂,n₂,e₂⟩ := seam hy
  obtain ⟨u₁,n₁,e₁⟩ := log_ sq h₁
  obtain ⟨u₃,n₃,e₃⟩ := log_ sq h₂
  obtain ⟨u₄,n₄,e₄⟩ := log_ sq h₃
  obtain ⟨u₅,n₅,e₅⟩ := log_ sq h₄
  have mem := hη ![u₀,u₁,u₂,u₃,u₄,u₅] (by
    rw [mem_ball_zero_iff, pi_norm_lt_iff η0]
    intro i
    fin_cases i <;> assumption)
  have e : Φ ![u₀,u₁,u₂,u₃,u₄,u₅] = x*v₁ * (y*v₂) * (x*v₃)⁻¹ * (y*v₄)⁻¹ := by
    rw [← e₀, ← e₁, ← e₂, ← e₃, ← e₄, ← e₅]
    rfl
  rw [e] at mem
  obtain ⟨w,hw,ew⟩ := mem
  have s := size_square sx sy h₁.2 h₂.2 h₃.2 h₄.2
  rw [mem_ball_zero_iff] at hw
  have c := (H.at (mem_ball_zero_iff.mpr (hw.trans_le (min_le_left _ _)))).1
  rw [ew] at c
  have n : ‖w‖ ≤ 6*r^2/k := by
    rw [le_div_iff₀ k0]
    linarith only [c,s]
  have f := above w (hw.trans_le (min_le_right _ _))
  rw [ew] at f
  refine f.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) n 2) hβ).trans_eq ?_)
  field_simp
  ring

variable (g) in
theorem dim_pos : 0 < g.d := by
  refine Nat.pos_of_ne_zero fun h => ?_
  obtain ⟨v,w,ne⟩ := g.nonabelian
  exact ne (funext fun i => by
    have := i.isLt
    omega)

theorem sized (A : Action g.G) (plain : ∀ a, A.link a = 0) {α β b : ℝ} (hα : 0 < α)
    (below : ∀ a, α * size g a^2 ≤ A.E a) (hβ : 0 ≤ β) (hb : 0 < b)
    (above : ∀ v : Vec g.d, ‖v‖ < b → A.E (g.Exp v) ≤ β * ‖v‖^2) :
    Nonempty (Sized A (haar g.G)) := by
  obtain ⟨ρ,k,K,H⟩ := exists_chart g
  obtain ⟨C,hC,upper⟩ := haar_upper g
  obtain ⟨c,hc,r₁,h₁,lower⟩ := H.haar_lower
  obtain ⟨r₂,h₂,square⟩ := H.square hβ hb above
  have k0 := H.k0
  exact ⟨{
    plain := plain
    δ := size g
    cont := size_cont g
    nonneg := fun _ => norm_nonneg _
    mul := size_mul g
    inv := size_inv g
    conj := size_conj g
    one := size_one g
    N := Lie.nearby g K
    closed := nearby_closed g K
    mem := fun _ => nearby_one g H.K0
    near := fun _ _ h => h.2
    d := g.d
    hd := dim_pos g
    c := c
    hc := hc
    C := C
    hC := hC
    r₀ := min 1 (min r₁ r₂)
    h₀ := lt_min one_pos (lt_min h₁ h₂)
    h₁ := min_le_left _ _
    lower := fun r hr h => lower r hr (h.trans ((min_le_right _ _).trans (min_le_left _ _)))
    upper := upper
    α := α
    hα := hα
    below := below
    β := 36*β/k^2
    hβ := by positivity
    square := fun r hr h => square r hr (h.trans ((min_le_right _ _).trans (min_le_right _ _))) }⟩

variable (g) in
theorem trace_sq (a : g.G) : ∑ i, ∑ j, (adj g a - 1) i j ^ 2 = 2*(g.d - (adj g a).trace) := by
  have u : (adj g a)ᵀ * adj g a = 1 := by
    have h := (Unitary.mem_iff.mp (adj_unitary g a)).1
    have s : star (adj g a) = (adj g a)ᵀ := by
      ext i j
      simp [Matrix.star_apply]
    rwa [s] at h
  have e : ((adj g a - 1)ᵀ * (adj g a - 1)).trace = ∑ i, ∑ j, (adj g a - 1) i j ^ 2 := by
    rw [Matrix.trace, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.transpose_apply, sq]
  have m : (adj g a - 1)ᵀ * (adj g a - 1) = 1 - (adj g a)ᵀ - adj g a + 1 := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, mul_sub, u, mul_one, one_mul]
    abel
  rw [← e, m, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_transpose,
    Matrix.trace_one, Fintype.card_fin]
  ring

variable (g) in

def adjoint : Action g.G where
  E a := g.d - (adj g a).trace
  cont := continuous_const.sub (continuous_id.matrix_trace.comp (adj_cont g))
  cyc a b := by rw [adj_mul, adj_mul, Matrix.trace_mul_comm]
  inv a := by
    have h := (Unitary.mem_iff.mp (adj_unitary g a)).1
    have e : adj g a⁻¹ = (adj g a)ᵀ := by
      have s : star (adj g a) = (adj g a)ᵀ := by
        ext i j
        simp [Matrix.star_apply]
      rw [s] at h
      calc
        _ = (adj g a)ᵀ * adj g a * adj g a⁻¹ := by rw [h, one_mul]
        _ = _ := by rw [mul_assoc, ← adj_mul, mul_inv_cancel, adj_one, mul_one]
    rw [e, Matrix.trace_transpose]
  one := by rw [adj_one, Matrix.trace_one, Fintype.card_fin, sub_self]

variable (g) in

theorem adjoint_sized : Nonempty (Sized (adjoint g) (haar g.G)) := by
  obtain ⟨ρ,k,K,H⟩ := exists_chart g
  have K0 := H.K0
  refine sized (adjoint g) (fun _ => rfl) (α := 1/2) (β := g.d^2*K^2/2) (b := ρ) (by norm_num)
    (fun a => ?_) (by positivity) H.ρ0 fun v hv => ?_
  · have f := Matrix.l2_opNorm_le_frobenius_norm (adj g a - 1)
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow] at f
    have n : size g a ≤ √(∑ i, ∑ j, (adj g a - 1) i j ^ 2) := by
      refine f.trans_eq (congrArg _ ?_)
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]
    have q := pow_le_pow_left₀ (norm_nonneg _) n 2
    have nn : 0 ≤ ∑ i, ∑ j, (adj g a - 1) i j ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [Real.sq_sqrt nn, trace_sq] at q
    change size g a^2 ≤ _ at q
    change 1/2 * size g a^2 ≤ g.d - (adj g a).trace
    linarith only [q]
  · have s := (H.at (mem_ball_zero_iff.mpr hv)).2
    have q : ∑ i, ∑ j, (adj g (g.Exp v) - 1) i j ^ 2 ≤ ∑ _i : Fin g.d, ∑ _j : Fin g.d, (K*‖v‖)^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((Matrix.norm_apply_le_l2_opNorm (adj g (g.Exp v) - 1) i j).trans s) 2
    rw [trace_sq, Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul] at q
    change g.d - (adj g (g.Exp v)).trace ≤ _
    have e : (g.d:ℝ)^2*K^2/2*‖v‖^2 = (g.d*(g.d*(K*‖v‖)^2))/2 := by ring
    rw [e]
    linarith only [q]

end Lie

section Calibrated
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [T2Space G] {ν : Measure G}
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] {A : Action G}

structure Calibration (A : Action G) (ν : Measure G) where
  b : ℕ → ℝ
  pos : 0 < b 0
  mono : StrictMono b
  eq : ∀ k, reading A ν k (b k) = 3/2000
  test : ∀ k, Test (table (A.at (b k)) ν) (rung k)

  limit : Tendsto b atTop atTop ↔ ∀ x, 0 ≤ x → x ∈ Passes A ν

theorem Sized.calibration [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant] (H : Sized A ν) :
    Nonempty (Calibration A ν) := by
  obtain ⟨b,pos,mono,eq,test,limit⟩ := H.ladder
  exact ⟨⟨b,pos,mono,eq,fun k => test k (b k) (pos.le.trans (mono.monotone k.zero_le)) le_rfl,
    limit⟩⟩

def Calibration.cutoff (B : Calibration A ν) {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℕ → ℕ)
    (hn : ∀ k, 3*rung k ≤ n k) (k : ℕ) : Cutoff ν where
  A := A.at (B.b k)
  t := rung k
  n := n k
  a := ℓ/rung k
  ha := div_pos hℓ (rung_pos k)
  ht := rung_ge k
  hn := hn k
  test := B.test k

end Calibrated
end YMMassGap.Torus
