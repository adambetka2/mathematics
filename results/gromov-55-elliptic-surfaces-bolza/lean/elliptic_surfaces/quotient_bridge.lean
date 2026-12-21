module
public import elliptic_surfaces.bolza
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
public import Mathlib.Algebra.Order.Round

@[expose] public section
noncomputable section
namespace Wave3.Elliptic
open scoped ComplexConjugate RealInnerProductSpace ContDiff Manifold
open Topology Filter Set

/-! ### 1. Explicit Bolza Möbius generators and quotient space `BolzaSurface` -/

lemma bolzaRadius_pos : 0 < bolzaRadius := by
  unfold bolzaRadius; positivity

lemma bolzaRadius_lt_one : bolzaRadius < 1 := by
  unfold bolzaRadius
  rw [Real.sqrt_lt' (by norm_num), one_pow, Real.sqrt_lt' (by norm_num)]
  norm_num

/-- The four Bolza Möbius side-pairing transformations on the Poincaré disk `Disk`. -/
def bolzaGen (i : Fin 4) : C(Disk, Disk) :=
  pairing bolzaRadius_pos bolzaRadius_lt_one i

/-- The inverse Möbius transformation of `bolzaGen i`, translating in the opposite direction `-ρ^i`. -/
def bolzaGenInv (i : Fin 4) : C(Disk, Disk) :=
  ⟨fun w => ⟨diskMap (shift bolzaRadius) (-(rho ^ i.val)) w, by
    rw [Metric.mem_ball, dist_zero_right]
    have ha := shift_bounds bolzaRadius_pos bolzaRadius_lt_one
    have hr : ‖-(rho ^ i.val)‖ = 1 := by rw [norm_neg, axis i]
    exact diskMap_lt ha.1 ha.2 hr (inside w)⟩,
    by
      apply Continuous.subtype_mk
      unfold diskMap
      have ha := shift_bounds bolzaRadius_pos bolzaRadius_lt_one
      have hr : ‖-(rho ^ i.val)‖ = 1 := by rw [norm_neg, axis i]
      exact Continuous.div (by fun_prop) (by fun_prop) fun w =>
        diskMap_ne ha.1 ha.2 hr (inside w)⟩

lemma diskMap_inv_cancel {a : ℝ} (ha : 0 < a) (ha' : a < 1) {r w : ℂ}
    (hr : ‖r‖ = 1) (hw : ‖w‖ < 1) :
    diskMap a r (diskMap a (-r) w) = w := by
  have hr' : ‖-r‖ = 1 := by rw [norm_neg, hr]
  have hd1 : (1 - (a : ℂ) * conj (-r) * w) ≠ 0 := diskMap_ne ha ha' hr' hw
  have hlt : ‖diskMap a (-r) w‖ < 1 := diskMap_lt ha ha' hr' hw
  have hd2 : (1 - (a : ℂ) * conj r * diskMap a (-r) w) ≠ 0 := diskMap_ne ha ha' hr hlt
  have hrr : conj r * r = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr]; norm_num
  have ha2 : (1 - (a : ℂ) ^ 2) ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.sub_re, Complex.one_re, sq, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    nlinarith
  unfold diskMap at hd2 ⊢
  rw [div_eq_iff hd2]
  have hnum : (w - (a : ℂ) * -r) / (1 - (a : ℂ) * conj (-r) * w) - (a : ℂ) * r =
      (1 - (a : ℂ) ^ 2) * w / (1 - (a : ℂ) * conj (-r) * w) := by
    rw [div_sub' hd1]
    congr 1
    rw [map_neg]
    linear_combination -((a : ℂ) ^ 2 * w) * hrr
  have hden : 1 - (a : ℂ) * conj r * ((w - (a : ℂ) * -r) / (1 - (a : ℂ) * conj (-r) * w)) =
      (1 - (a : ℂ) ^ 2) / (1 - (a : ℂ) * conj (-r) * w) := by
    rw [mul_div_assoc', sub_div' hd1]
    congr 1
    rw [map_neg]
    linear_combination -((a : ℂ) ^ 2) * hrr
  rw [hnum, hden]
  ring

lemma bolzaGen_inv_right (i : Fin 4) (w : Disk) : bolzaGen i (bolzaGenInv i w) = w := by
  apply Subtype.ext
  have ha := shift_bounds bolzaRadius_pos bolzaRadius_lt_one
  exact diskMap_inv_cancel ha.1 ha.2 (axis i) (inside w)

lemma bolzaGen_inv_left (i : Fin 4) (w : Disk) : bolzaGenInv i (bolzaGen i w) = w := by
  apply Subtype.ext
  have ha := shift_bounds bolzaRadius_pos bolzaRadius_lt_one
  have hr : ‖-(rho ^ i.val)‖ = 1 := by rw [norm_neg, axis i]
  have h := diskMap_inv_cancel ha.1 ha.2 hr (inside w)
  simpa [bolzaGenInv, bolzaGen, pairing] using h

/-- Generator relation on `Disk` identifying each point with its image under the four
Bolza side-pairing transformations. -/
def BolzaRel (w w' : Disk) : Prop :=
  ∃ i : Fin 4, bolzaGen i w = w'

/-- The explicit Bolza quotient topological space obtained by identifying points of the
Poincaré disk under the four Bolza Möbius side-pairing transformations. -/
def BolzaSurface : Type := Quot BolzaRel

instance : TopologicalSpace BolzaSurface :=
  inferInstanceAs (TopologicalSpace (Quot BolzaRel))

/-- Canonical quotient projection from the Poincaré disk onto `BolzaSurface`. -/
def bolzaProj : Disk → BolzaSurface := Quot.mk BolzaRel

lemma bolzaProj_continuous : Continuous bolzaProj := continuous_quot_mk

lemma bolzaProj_surjective : Function.Surjective bolzaProj := Quot.mk_surjective

lemma bolzaProj_isQuotientMap : Topology.IsQuotientMap bolzaProj := isQuotientMap_quot_mk

lemma bolzaProj_gen (i : Fin 4) (w : Disk) : bolzaProj (bolzaGen i w) = bolzaProj w :=
  (Quot.sound ⟨i, rfl⟩).symm

lemma bolzaProj_genInv (i : Fin 4) (w : Disk) : bolzaProj (bolzaGenInv i w) = bolzaProj w := by
  have h := bolzaProj_gen i (bolzaGenInv i w)
  rw [bolzaGen_inv_right] at h
  exact h.symm

instance : Nonempty BolzaSurface :=
  ⟨bolzaProj ⟨0, Metric.mem_ball_self one_pos⟩⟩

instance : PathConnectedSpace BolzaSurface :=
  pathConnectedSpace_iff_univ.mpr <| by
    have hsurj : bolzaProj '' (Set.univ : Set Disk) = Set.univ := by
      rw [Set.image_univ, bolzaProj_surjective.range_eq]
    rw [← hsurj]
    exact (isPathConnected_univ (X := Disk)).image bolzaProj_continuous

instance : ConnectedSpace BolzaSurface := inferInstance

/-! ### 2. Universal property: descending invariant maps and lifting to `Plane` -/

namespace BolzaSurface

/-- Universal property of the Bolza quotient: any map on `Disk` invariant under the four
Bolza Möbius generators descends to `BolzaSurface`. -/
def desc {α : Type*} (g : Disk → α) (hg : ∀ i w, g (bolzaGen i w) = g w) :
    BolzaSurface → α :=
  Quot.lift g fun _ _ ⟨i, hi⟩ => hi ▸ (hg i _).symm

@[simp]
lemma desc_proj {α : Type*} (g : Disk → α) (hg : ∀ i w, g (bolzaGen i w) = g w) (w : Disk) :
    desc g hg (bolzaProj w) = g w := rfl

lemma desc_unique {α : Type*} {g : Disk → α} (hg : ∀ i w, g (bolzaGen i w) = g w)
    {G : BolzaSurface → α} (hG : ∀ w, G (bolzaProj w) = g w) :
    G = desc g hg := by
  funext q
  obtain ⟨w, rfl⟩ := bolzaProj_surjective q
  exact hG w

lemma continuous_desc_iff {α : Type*} [TopologicalSpace α]
    {g : Disk → α} (hg : ∀ i w, g (bolzaGen i w) = g w) :
    Continuous (desc g hg) ↔ Continuous g :=
  bolzaProj_isQuotientMap.continuous_iff

/-- Lift a map `F : BolzaSurface → V` back to `Plane` (taking value `0` outside the open disk). -/
def liftPlane (F : BolzaSurface → V) (u : Plane) : V :=
  if hu : ‖point u‖ < 1 then
    F (bolzaProj ⟨point u, by simpa [Metric.mem_ball, dist_zero_right] using hu⟩)
  else 0

lemma liftPlane_coords (F : BolzaSurface → V) (w : Disk) :
    liftPlane F (coords w.1) = F (bolzaProj w) := by
  have hw : ‖point (coords w.1)‖ < 1 := by simpa using inside w
  simp only [liftPlane, hw, ↓reduceDIte]
  rfl

/-- Every map on `BolzaSurface` lifts to a `bolzaRadius`-invariant map on the Poincaré disk. -/
theorem liftPlane_invariant (F : BolzaSurface → V) :
    Invariant bolzaRadius (liftPlane F) := by
  intro i w hw
  let wD : Disk := ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hw⟩
  have h1 : liftPlane F (coords (bolzaGen i wD).1) = F (bolzaProj (bolzaGen i wD)) :=
    liftPlane_coords F (bolzaGen i wD)
  have h2 : liftPlane F (coords wD.1) = F (bolzaProj wD) :=
    liftPlane_coords F wD
  change liftPlane F (coords (bolzaGen i wD).1) = liftPlane F (coords wD.1)
  rw [h1, h2, bolzaProj_gen]

end BolzaSurface

/-! ### 3. Compactness of `BolzaSurface` and the closed Dirichlet octagon -/

/-- The eight Bolza directions `ρ^k` (`k : Fin 8`) cover all angles within `π/8`. -/
private lemma exists_octant_re_ge (w : ℂ) :
    ∃ k : Fin 8, ‖w‖ * Real.cos (Real.pi / 8) ≤ (conj (rho ^ k.val) * w).re := by
  by_cases hw : w = 0
  · subst hw
    exact ⟨0, by simp⟩
  let m : ℤ := round (Complex.arg w / (Real.pi / 4))
  have hm : |Complex.arg w / (Real.pi / 4) - (m : ℝ)| ≤ 1 / 2 := abs_sub_round _
  have hpi4 : 0 < Real.pi / 4 := by linarith [Real.pi_pos]
  have hangle : |Complex.arg w - (m : ℝ) * (Real.pi / 4)| ≤ Real.pi / 8 := by
    have hmul := mul_le_mul_of_nonneg_right hm hpi4.le
    have h1 : |Complex.arg w / (Real.pi / 4) - (m : ℝ)| * (Real.pi / 4) =
        |Complex.arg w - (m : ℝ) * (Real.pi / 4)| := by
      calc |Complex.arg w / (Real.pi / 4) - (m : ℝ)| * (Real.pi / 4)
          = |Complex.arg w / (Real.pi / 4) - (m : ℝ)| * |Real.pi / 4| := by rw [abs_of_pos hpi4]
        _ = |(Complex.arg w / (Real.pi / 4) - (m : ℝ)) * (Real.pi / 4)| := (abs_mul _ _).symm
        _ = |Complex.arg w - (m : ℝ) * (Real.pi / 4)| := by congr 1; field_simp [hpi4.ne']
    linarith
  let rInt : ℤ := m % 8
  have hr0 : 0 ≤ rInt := Int.emod_nonneg m (by norm_num)
  have hr8 : rInt < 8 := Int.emod_lt_of_pos m (by norm_num)
  let k : Fin 8 := ⟨rInt.toNat, by omega⟩
  have hk_cast : (k.val : ℤ) = rInt := Int.toNat_of_nonneg hr0
  have hq : ∃ q : ℤ, m = (k.val : ℤ) + 8 * q := ⟨m / 8, by
    rw [hk_cast]
    have := Int.emod_add_mul_ediv m 8
    omega⟩
  obtain ⟨q, hqm⟩ := hq
  have hrho_k : rho ^ k.val = Complex.exp (↑((m : ℝ) * (Real.pi / 4)) * Complex.I) := by
    unfold rho
    rw [← Complex.exp_natCast_mul]
    have hdiff : (↑((m : ℝ) * (Real.pi / 4)) : ℂ) * Complex.I =
        ((k.val : ℂ) * (↑(Real.pi / 4) * Complex.I)) + (q : ℂ) * (2 * Real.pi * Complex.I) := by
      have hm_real : (m : ℝ) = (k.val : ℝ) + 8 * (q : ℝ) := by exact_mod_cast hqm
      rw [hm_real]
      push_cast
      ring
    rw [hdiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hconj : conj (rho ^ k.val) = Complex.exp (↑(-((m : ℝ) * (Real.pi / 4))) * Complex.I) := by
    rw [hrho_k, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hprod : conj (rho ^ k.val) * w =
      (‖w‖ : ℂ) * Complex.exp (((Complex.arg w - (m : ℝ) * (Real.pi / 4) : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [hconj, mul_left_comm, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hre : (conj (rho ^ k.val) * w).re =
      ‖w‖ * Real.cos (Complex.arg w - (m : ℝ) * (Real.pi / 4)) := by
    rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.exp_ofReal_mul_I_re]
  refine ⟨k, ?_⟩
  rw [hre]
  have hcos : Real.cos (Real.pi / 8) ≤ Real.cos (Complex.arg w - (m : ℝ) * (Real.pi / 4)) := by
    rw [← Real.cos_abs (Complex.arg w - (m : ℝ) * (Real.pi / 4))]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hangle
  exact mul_le_mul_of_nonneg_left hcos (norm_nonneg w)

/-- Each of the eight side-pairing transformations (`bolzaGen` and `bolzaGenInv`) indexed by `Fin 8`. -/
private def octStep (k : Fin 8) (w : Disk) : Disk :=
  if hk : k.val < 4 then bolzaGen ⟨k.val, hk⟩ w
  else bolzaGenInv ⟨k.val - 4, by omega⟩ w

private lemma octStep_val (k : Fin 8) (w : Disk) :
    (octStep k w : ℂ) = diskMap (shift bolzaRadius) (rho ^ k.val) w := by
  unfold octStep
  split_ifs with hk
  · rfl
  · change diskMap (shift bolzaRadius) (-(rho ^ (k.val - 4))) w =
      diskMap (shift bolzaRadius) (rho ^ k.val) w
    have hpow : rho ^ k.val = -(rho ^ (k.val - 4)) := by
      have hk4 : k.val = 4 + (k.val - 4) := by omega
      conv_lhs => rw [hk4, pow_add, rho_four]
      ring
    rw [hpow]

private lemma bolzaProj_octStep (k : Fin 8) (w : Disk) :
    bolzaProj (octStep k w) = bolzaProj w := by
  unfold octStep
  split_ifs with hk
  · exact bolzaProj_gen ⟨k.val, hk⟩ w
  · exact bolzaProj_genInv ⟨k.val - 4, by omega⟩ w

/-- The closed Dirichlet octagon inside `Disk` for the Bolza group. -/
def bolzaDirichletOctagon : Set Disk :=
  {w : Disk | ∀ k : Fin 8,
    2 * (conj (rho ^ k.val) * (w : ℂ)).re ≤ shift bolzaRadius * (1 + ‖(w : ℂ)‖ ^ 2)}

lemma bolzaDirichletOctagon_subset_ball :
    bolzaDirichletOctagon ⊆ {w : Disk | ‖(w : ℂ)‖ ≤ bolzaRadius} := by
  intro w hw
  obtain ⟨k, hk⟩ := exists_octant_re_ge (w : ℂ)
  have hwk := hw k
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have ht := bolzaRadius_pos
  have htu := bolzaRadius_lt_one
  have hshift_eq : shift bolzaRadius =
      2 * (bolzaRadius * Real.cos (Real.pi / 8)) / (1 + bolzaRadius ^ 2) := by
    unfold shift
    rw [Complex.normSq_eq_norm_sq, corner_norm ht]
    have hcre : (corner bolzaRadius).re = bolzaRadius * Real.cos (Real.pi / 8) := by
      rw [corner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hcre]
  have h1t : 0 < 1 + bolzaRadius ^ 2 := by positivity
  have hineq : 2 * (‖(w : ℂ)‖ * Real.cos (Real.pi / 8)) ≤
      (2 * (bolzaRadius * Real.cos (Real.pi / 8)) / (1 + bolzaRadius ^ 2)) *
        (1 + ‖(w : ℂ)‖ ^ 2) := by
    rw [← hshift_eq]; linarith
  have hcleared : 2 * Real.cos (Real.pi / 8) * (‖(w : ℂ)‖ * (1 + bolzaRadius ^ 2) -
      bolzaRadius * (1 + ‖(w : ℂ)‖ ^ 2)) ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_right hineq h1t.le
    rw [mul_right_comm (2 * (bolzaRadius * Real.cos (Real.pi / 8)) / (1 + bolzaRadius ^ 2)),
      div_mul_cancel₀ _ h1t.ne'] at hmul
    linarith
  have hfac : ‖(w : ℂ)‖ * (1 + bolzaRadius ^ 2) - bolzaRadius * (1 + ‖(w : ℂ)‖ ^ 2) =
      (‖(w : ℂ)‖ - bolzaRadius) * (1 - ‖(w : ℂ)‖ * bolzaRadius) := by ring
  rw [hfac] at hcleared
  have hpos2 : 0 < 1 - ‖(w : ℂ)‖ * bolzaRadius := by
    have hw1 := inside w
    have hwn := norm_nonneg (w : ℂ)
    nlinarith
  have hle0 : (‖(w : ℂ)‖ - bolzaRadius) * (1 - ‖(w : ℂ)‖ * bolzaRadius) ≤ 0 := by
    nlinarith
  have hsub0 : ‖(w : ℂ)‖ - bolzaRadius ≤ 0 := by nlinarith
  change ‖(w : ℂ)‖ ≤ bolzaRadius
  linarith

lemma disk_closedBall_isCompact {R : ℝ} (hR : R < 1) :
    IsCompact {w : Disk | ‖(w : ℂ)‖ ≤ R} := by
  let K : Set ℂ := Metric.closedBall (0 : ℂ) R
  have hK : IsCompact K := isCompact_closedBall 0 R
  have hsub : K ⊆ Metric.ball (0 : ℂ) 1 := fun z hz => by
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact lt_of_le_of_lt hz hR
  have hpre : ((Subtype.val : Disk → ℂ) ⁻¹' K) = {w : Disk | ‖(w : ℂ)‖ ≤ R} := by
    ext w; simp [K, Metric.mem_closedBall, dist_zero_right]
  rw [← hpre]
  exact Topology.IsInducing.subtypeVal.isCompact_preimage' hK (by rwa [Subtype.range_coe_subtype])

theorem bolzaDirichletOctagon_isCompact : IsCompact bolzaDirichletOctagon := by
  have hclosed : IsClosed bolzaDirichletOctagon := by
    unfold bolzaDirichletOctagon
    rw [show {w : Disk | ∀ k : Fin 8,
        2 * (conj (rho ^ k.val) * (w : ℂ)).re ≤ shift bolzaRadius * (1 + ‖(w : ℂ)‖ ^ 2)} =
        ⋂ k : Fin 8, {w : Disk |
          2 * (conj (rho ^ k.val) * (w : ℂ)).re ≤ shift bolzaRadius * (1 + ‖(w : ℂ)‖ ^ 2)} by
      ext w; simp]
    exact isClosed_iInter fun k =>
      isClosed_le
        (continuous_const.mul (Complex.continuous_re.comp (continuous_const.mul continuous_subtypeVal)))
        (continuous_const.mul (continuous_const.add ((continuous_norm.comp continuous_subtypeVal).pow 2)))
  exact (disk_closedBall_isCompact bolzaRadius_lt_one).of_isClosed_subset hclosed
    bolzaDirichletOctagon_subset_ball

/-- Constructive descent: every point of the Poincaré disk is equivalent under `BolzaRel`
to a point in the compact closed ball of radius `(bolzaRadius + 1) / 2 < 1`. -/
theorem bolzaProj_surj_on_compact_ball :
    let R := (bolzaRadius + 1) / 2
    bolzaProj '' {w : Disk | ‖(w : ℂ)‖ ≤ R} = Set.univ := by
  dsimp only
  let t := bolzaRadius
  let R := (t + 1) / 2
  have ht : 0 < t := bolzaRadius_pos
  have htu : t < 1 := bolzaRadius_lt_one
  have htR : t < R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  let a := shift t
  have ha := shift_bounds ht htu
  have hcos_pos : 0 < Real.cos (Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hshift_eq : a = 2 * (t * Real.cos (Real.pi / 8)) / (1 + t ^ 2) := by
    dsimp only [a]; unfold shift
    rw [Complex.normSq_eq_norm_sq, corner_norm ht]
    have hcre : (corner t).re = t * Real.cos (Real.pi / 8) := by
      rw [corner, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    rw [hcre]
  let δ : ℝ := (2 * Real.cos (Real.pi / 8) / (1 + t ^ 2)) * ((R - t) * (1 - t))
  have hδ : 0 < δ := by
    dsimp only [δ]
    have h1 : 0 < 1 + t ^ 2 := by positivity
    have h2 : 0 < R - t := by linarith
    have h3 : 0 < 1 - t := by linarith
    positivity
  let lam : ℝ := 1 + a * δ / 4
  have hlam : 1 < lam := by
    dsimp only [lam]
    have : 0 < a * δ / 4 := by have := ha.1; positivity
    linarith
  have hstep : ∀ w : Disk, R < ‖(w : ℂ)‖ →
      ∃ w' : Disk, bolzaProj w' = bolzaProj w ∧
        lam * (1 - ‖(w : ℂ)‖ ^ 2) ≤ 1 - ‖(w' : ℂ)‖ ^ 2 := by
    intro w hwR
    obtain ⟨k, hk⟩ := exists_octant_re_ge (w : ℂ)
    refine ⟨octStep k w, bolzaProj_octStep k w, ?_⟩
    let r : ℂ := rho ^ k.val
    have hr : ‖r‖ = 1 := by rw [norm_pow, rho_unit, one_pow]
    have hw1 : ‖(w : ℂ)‖ < 1 := inside w
    have hwn : 0 ≤ ‖(w : ℂ)‖ := norm_nonneg _
    have hdenom_ne : 1 - (a : ℂ) * conj r * (w : ℂ) ≠ 0 :=
      diskMap_ne ha.1 ha.2 hr hw1
    have hdenom_pos : 0 < ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 :=
      pow_pos (norm_pos_iff.mpr hdenom_ne) 2
    have hdenom_le4 : ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 ≤ 4 := by
      have h1 : ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ≤ 2 := by
        calc ‖1 - (a : ℂ) * conj r * (w : ℂ)‖
            ≤ ‖(1 : ℂ)‖ + ‖(a : ℂ) * conj r * (w : ℂ)‖ := norm_sub_le _ _
          _ = 1 + a * ‖(w : ℂ)‖ := by
            rw [norm_one, norm_mul, norm_mul, Complex.norm_conj, hr, mul_one,
              Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha.1]
          _ ≤ 2 := by nlinarith [ha.2]
      nlinarith [norm_nonneg (1 - (a : ℂ) * conj r * (w : ℂ))]
    have hdenom_expand : ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 =
        1 - 2 * a * (conj r * (w : ℂ)).re + a ^ 2 * ‖(w : ℂ)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
        norm_mul, norm_mul, Complex.norm_conj, hr, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha.1, mul_pow]
      have hmulre : (1 * conj ((a : ℂ) * conj r * (w : ℂ))).re = a * (conj r * (w : ℂ)).re := by
        rw [one_mul, Complex.conj_re, mul_assoc, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
      rw [hmulre]; ring
    have hgap : δ ≤ 2 * ‖(w : ℂ)‖ * Real.cos (Real.pi / 8) - a * (1 + ‖(w : ℂ)‖ ^ 2) := by
      have h1t : (1 + t ^ 2) ≠ 0 := by positivity
      have hid : 2 * ‖(w : ℂ)‖ * Real.cos (Real.pi / 8) - a * (1 + ‖(w : ℂ)‖ ^ 2) =
          (2 * Real.cos (Real.pi / 8) / (1 + t ^ 2)) *
            ((‖(w : ℂ)‖ - t) * (1 - ‖(w : ℂ)‖ * t)) := by
        rw [hshift_eq]
        field_simp [h1t]
        ring
      rw [hid]
      dsimp only [δ]
      have hfac1 : R - t ≤ ‖(w : ℂ)‖ - t := by linarith
      have hfac2 : 1 - t ≤ 1 - ‖(w : ℂ)‖ * t := by nlinarith
      have hprod : (R - t) * (1 - t) ≤ (‖(w : ℂ)‖ - t) * (1 - ‖(w : ℂ)‖ * t) :=
        mul_le_mul hfac1 hfac2 (by linarith) (by linarith)
      exact mul_le_mul_of_nonneg_left hprod (by positivity)
    have hdenom_ub : ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 ≤ (1 - a ^ 2) - a * δ := by
      rw [hdenom_expand]
      have hre_bound : 2 * a * (‖(w : ℂ)‖ * Real.cos (Real.pi / 8)) ≤
          2 * a * (conj r * (w : ℂ)).re :=
        mul_le_mul_of_nonneg_left hk (by linarith [ha.1])
      nlinarith [ha.1, hgap]
    have hratio : lam ≤ (1 - a ^ 2) / ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 := by
      rw [le_div_iff₀ hdenom_pos]
      dsimp only [lam]
      have hmul : a * δ / 4 * ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 ≤ a * δ := by
        have had : 0 < a * δ := mul_pos ha.1 hδ
        nlinarith [hdenom_le4]
      linarith [hdenom_ub]
    have hnorm_eq : 1 - ‖(octStep k w : ℂ)‖ ^ 2 =
        (1 - a ^ 2) / ‖1 - (a : ℂ) * conj r * (w : ℂ)‖ ^ 2 * (1 - ‖(w : ℂ)‖ ^ 2) := by
      rw [octStep_val]
      change 1 - ‖diskMap a r w‖ ^ 2 = _
      rw [diskMap, norm_div, div_pow, one_sub_div hdenom_pos.ne', disk_norm a hr (w : ℂ)]
      ring
    rw [hnorm_eq]
    have hpos_w : 0 ≤ 1 - ‖(w : ℂ)‖ ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hratio hpos_w
  have hiter : ∀ (n : ℕ) (w : Disk),
      ∃ w' : Disk, bolzaProj w' = bolzaProj w ∧
        (‖(w' : ℂ)‖ ≤ R ∨ lam ^ n * (1 - ‖(w : ℂ)‖ ^ 2) ≤ 1 - ‖(w' : ℂ)‖ ^ 2) := by
    intro n
    induction n with
    | zero =>
      intro w
      exact ⟨w, rfl, Or.inr (by simp)⟩
    | succ n ih =>
      intro w
      obtain ⟨w₁, hw₁_proj, hw₁_case⟩ := ih w
      rcases hw₁_case with hle | hgrow
      · exact ⟨w₁, hw₁_proj, Or.inl hle⟩
      · by_cases hw₁R : ‖(w₁ : ℂ)‖ ≤ R
        · exact ⟨w₁, hw₁_proj, Or.inl hw₁R⟩
        · push Not at hw₁R
          obtain ⟨w₂, hw₂_proj, hw₂_grow⟩ := hstep w₁ hw₁R
          refine ⟨w₂, hw₂_proj.trans hw₁_proj, Or.inr ?_⟩
          rw [pow_succ', mul_assoc]
          exact le_trans (mul_le_mul_of_nonneg_left hgrow (by linarith)) hw₂_grow
  apply Set.eq_univ_of_forall
  intro q
  obtain ⟨w, rfl⟩ := bolzaProj_surjective q
  have hpos_w : 0 < 1 - ‖(w : ℂ)‖ ^ 2 := by
    have := inside w; have := norm_nonneg (w : ℂ); nlinarith
  obtain ⟨n, hn⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt hlam).eventually_gt_atTop (1 / (1 - ‖(w : ℂ)‖ ^ 2))).exists
  obtain ⟨w', hw'_proj, hw'_case⟩ := hiter n w
  have hw'R : ‖(w' : ℂ)‖ ≤ R := by
    rcases hw'_case with hle | hgrow
    · exact hle
    · exfalso
      have hgt1 : 1 < lam ^ n * (1 - ‖(w : ℂ)‖ ^ 2) := by
        have := (div_lt_iff₀ hpos_w).mp hn
        linarith
      have hle1 : 1 - ‖(w' : ℂ)‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (w' : ℂ)]
      linarith
  exact ⟨w', hw'R, hw'_proj⟩

/-- The Bolza quotient surface `BolzaSurface` is compact. -/
instance : CompactSpace BolzaSurface := by
  refine isCompact_univ_iff.mp ?_
  rw [← bolzaProj_surj_on_compact_ball]
  have hR : (bolzaRadius + 1) / 2 < 1 := by linarith [bolzaRadius_lt_one]
  exact (disk_closedBall_isCompact hR).image bolzaProj_continuous

/-! ### 4. Smooth manifold quotient bridge to `Wave3.Elliptic.bolza` -/

/-- The open unit disk in `Plane = ℝ × ℝ` as a smooth 2-manifold (`TopologicalSpace.Opens Plane`). -/
def diskOpen : TopologicalSpace.Opens Plane :=
  ⟨{u : Plane | ‖point u‖ < 1}, isOpen_lt
    (by
      have he : point = fun u : Plane => (u.1 : ℂ) + u.2 * Complex.I := by
        funext u; apply Complex.ext <;> simp [point]
      rw [he]; fun_prop)
    continuous_const⟩

/-- Equivalence sending `Disk` to `diskOpen`. -/
def toDiskOpen (w : Disk) : diskOpen :=
  ⟨coords w.1, by simpa [diskOpen] using inside w⟩

/-- Equivalence sending `diskOpen` to `Disk`. -/
def ofDiskOpen (u : diskOpen) : Disk :=
  ⟨point u.1, Metric.mem_ball.mpr (by rw [dist_zero_right]; exact u.2)⟩

@[simp] lemma ofDiskOpen_toDiskOpen (w : Disk) : ofDiskOpen (toDiskOpen w) = w := by
  apply Subtype.ext; rfl

@[simp] lemma toDiskOpen_ofDiskOpen (u : diskOpen) : toDiskOpen (ofDiskOpen u) = u := by
  apply Subtype.ext; rfl

/-- A Riemannian metric on a smooth 2-manifold `S` modeled on `Plane`. -/
abbrev Metric2 (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S] :=
  ∀ p : S, TangentSpace 𝓘(ℝ, Plane) p → TangentSpace 𝓘(ℝ, Plane) p → ℝ

/-- The Poincaré disk metric `4 (dx² + dy²) / (1 - x² - y²)²` on `Plane`,
expressed using `s u = (1 - u.1² - u.2²) / 2` as `(v.1 * w.1 + v.2 * w.2) / (s u)²`. -/
def poincareMetric (u : Plane) (v w : Plane) : ℝ :=
  (v.1 * w.1 + v.2 * w.2) / (s u) ^ 2

/-- The Euclidean differential of a map `F : S → V` at `p : S`, viewed as a continuous
linear map `TangentSpace 𝓘(ℝ, Plane) p →L[ℝ] V` (identifying `T_{F p} V` with `V`). -/
def dVec {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S] (F : S → V) (p : S) :
    TangentSpace 𝓘(ℝ, Plane) p →L[ℝ] V :=
  (tangentSpaceCastModel 𝓘(ℝ, V) (F p)).toContinuousLinearMap.comp
    (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, V) F p)

/-- The differential of a map `π : diskOpen → S` at `u : diskOpen`, viewed as a continuous
linear map `Plane →L[ℝ] TangentSpace 𝓘(ℝ, Plane) (π u)`. -/
def dDisk {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (π : diskOpen → S) (u : diskOpen) :
    Plane →L[ℝ] TangentSpace 𝓘(ℝ, Plane) (π u) :=
  (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) π u).comp
    (tangentSpaceCastModel 𝓘(ℝ, Plane) u).symm.toContinuousLinearMap

/-- A smooth 2-manifold `(S, g)` presented as a hyperbolic quotient under the four Bolza
side-pairing transformations via a `C^∞` local isometry `proj : diskOpen → S`. -/
structure BolzaQuotientManifold (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S] where
  g : Metric2 S
  proj : diskOpen → S
  proj_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ proj
  proj_invariant : ∀ (i : Fin 4) (w : Disk),
    proj (toDiskOpen (bolzaGen i w)) = proj (toDiskOpen w)
  proj_isometry : ∀ (u : diskOpen) (v w : Plane),
    g (proj u) (dDisk proj u v) (dDisk proj u w) = poincareMetric u.1 v w

/-- Every `BolzaQuotientManifold` projection factors uniquely through the explicit quotient
space `BolzaSurface`. -/
def BolzaQuotientManifold.factorThrough {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (Q : BolzaQuotientManifold S) : BolzaSurface → S :=
  BolzaSurface.desc (fun w => Q.proj (toDiskOpen w)) Q.proj_invariant

lemma BolzaQuotientManifold.factorThrough_proj {S : Type*} [TopologicalSpace S]
    [ChartedSpace Plane S] (Q : BolzaQuotientManifold S) (w : Disk) :
    Q.factorThrough (bolzaProj w) = Q.proj (toDiskOpen w) := rfl

/-- A smooth elliptic isometric immersion `(F, ν)` of a Riemannian 2-manifold `(S, g)` into `ℝ⁴`:
- `F : S → V` is `C^∞` and isometric (`⟪dF_p v, dF_p w⟫ = g p v w`),
- `ν : S → V` is differentiable, unit-length (`⟪ν p, ν p⟫ = 1`), normal to `dF_p`,
- and elliptic: the Weingarten / second fundamental form `v ↦ -⟪dν_p v, dF_p v⟫`
  is strictly positive on every nonzero tangent vector `v ∈ T_p S`. -/
structure SmoothEllipticImmersion {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (g : Metric2 S) where
  F : S → V
  ν : S → V
  F_smooth : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ F
  ν_diff : MDifferentiable 𝓘(ℝ, Plane) 𝓘(ℝ, V) ν
  isometric : ∀ (p : S) (v w : TangentSpace 𝓘(ℝ, Plane) p),
    ⟪dVec F p v, dVec F p w⟫ = g p v w
  normal : ∀ (p : S) (v : TangentSpace 𝓘(ℝ, Plane) p),
    ⟪ν p, dVec F p v⟫ = 0
  unit : ∀ p : S, ⟪ν p, ν p⟫ = 1
  elliptic : ∀ (p : S) (v : TangentSpace 𝓘(ℝ, Plane) p),
    v ≠ 0 → 0 < -⟪dVec ν p v, dVec F p v⟫

/-- Extend a function on `diskOpen` by `0` outside the open disk to a map `Plane → V`. -/
private def extDisk (h : diskOpen → V) (u : Plane) : V :=
  open Classical in
  if hu : u ∈ diskOpen then h ⟨u, hu⟩ else 0

private lemma extDisk_val (h : diskOpen → V) (u : diskOpen) : extDisk h u.1 = h u := by
  classical
  simp [extDisk, u.2]

private lemma extDisk_eventuallyEq_written (h : diskOpen → V) (u : diskOpen) :
    extDisk h =ᶠ[𝓝 u.1] writtenInExtChartAt 𝓘(ℝ, Plane) 𝓘(ℝ, V) u h := by
  classical
  have hev := TopologicalSpace.Opens.chartAt_subtypeVal_symm_eventuallyEq (H := Plane) diskOpen (x := u)
  have hmem : (diskOpen : Set Plane) ∈ 𝓝 u.1 := diskOpen.is_open'.mem_nhds u.2
  filter_upwards [hev, hmem] with x hx hxmem
  change extDisk h x = h ((chartAt Plane u).symm x)
  have hx' : x = ((chartAt Plane u).symm x : Plane) := hx
  have hxmem' : x ∈ diskOpen := hxmem
  simp only [extDisk, hxmem', ↓reduceDIte]
  congr 1
  apply Subtype.ext
  exact hx'

private lemma extDisk_contDiffAt {h : diskOpen → V} {u : diskOpen}
    (hh : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ h u) :
    ContDiffAt ℝ ∞ (extDisk h) u.1 := by
  have hcomp : (fun x : diskOpen => extDisk h x.1) = h := funext (extDisk_val h)
  have hm : ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ (extDisk h) u.1 := by
    rw [← contMDiffAt_subtype_iff (U := diskOpen) (x := u), hcomp]
    exact hh
  exact contMDiffAt_iff_contDiffAt.mp hm

private lemma extDisk_hasFDerivAt {h : diskOpen → V} {u : diskOpen}
    (hh : MDifferentiableAt 𝓘(ℝ, Plane) 𝓘(ℝ, V) h u) :
    HasFDerivAt (extDisk h)
      ((dVec h u).comp (tangentSpaceCastModel 𝓘(ℝ, Plane) u).symm.toContinuousLinearMap) u.1 := by
  have hmf : HasMFDerivAt 𝓘(ℝ, Plane) 𝓘(ℝ, V) h u (mfderiv 𝓘(ℝ, Plane) 𝓘(ℝ, V) h u) :=
    hh.hasMFDerivAt
  have h2 := hmf.2
  have hrange : Set.range (𝓘(ℝ, Plane)) = Set.univ := Set.range_id
  rw [hrange, hasFDerivWithinAt_univ] at h2
  have hat : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, Plane) 𝓘(ℝ, V) u h)
      ((dVec h u).comp (tangentSpaceCastModel 𝓘(ℝ, Plane) u).symm.toContinuousLinearMap) u.1 := by
    convert h2 using 1
    · apply ContinuousLinearMap.ext; intro v; rfl
    · rfl
  exact hat.congr_of_eventuallyEq (extDisk_eventuallyEq_written h u)

/-- Pulling back a smooth elliptic isometric immersion from any Bolza quotient manifold
`(S, g)` along its smooth local isometry `proj : diskOpen → S` yields a `BolzaImmersion`,
contradicting `Wave3.Elliptic.bolza`. -/
theorem no_smooth_elliptic_bolza_manifold
    {S : Type*} [TopologicalSpace S] [ChartedSpace Plane S]
    (Q : BolzaQuotientManifold S) :
    IsEmpty (SmoothEllipticImmersion Q.g) := by
  refine ⟨fun E => ?_⟩
  apply bolza
  let f : Plane → V := extDisk (E.F ∘ Q.proj)
  let N : Plane → V := extDisk (E.ν ∘ Q.proj)
  have hf_mdiff : ContMDiff 𝓘(ℝ, Plane) 𝓘(ℝ, V) ∞ (E.F ∘ Q.proj) :=
    E.F_smooth.comp Q.proj_smooth
  have hN_mdiff : MDifferentiable 𝓘(ℝ, Plane) 𝓘(ℝ, V) (E.ν ∘ Q.proj) :=
    E.ν_diff.comp (Q.proj_smooth.mdifferentiable (by simp))
  have hf_smooth : ∀ u : diskOpen, ContDiffAt ℝ ∞ f u.1 := fun u =>
    extDisk_contDiffAt (hf_mdiff u)
  have hN_diff : ∀ u : diskOpen, DifferentiableAt ℝ N u.1 := fun u =>
    (extDisk_hasFDerivAt (hN_mdiff u)).differentiableAt
  have hf_deriv : ∀ (u : diskOpen) (v : Plane),
      fderiv ℝ f u.1 v = dVec E.F (Q.proj u) (dDisk Q.proj u v) := fun u v => by
    rw [(extDisk_hasFDerivAt ((hf_mdiff.mdifferentiable (by simp)) u)).fderiv]
    have hcomp := mfderiv_comp u
      (E.F_smooth.mdifferentiable (by simp) (Q.proj u))
      (Q.proj_smooth.mdifferentiable (by simp) u)
    simp only [dVec, dDisk, ContinuousLinearMap.comp_apply, hcomp]
    rfl
  have hN_deriv : ∀ (u : diskOpen) (v : Plane),
      fderiv ℝ N u.1 v = dVec E.ν (Q.proj u) (dDisk Q.proj u v) := fun u v => by
    rw [(extDisk_hasFDerivAt (hN_mdiff u)).fderiv]
    have hcomp := mfderiv_comp u
      (E.ν_diff (Q.proj u))
      (Q.proj_smooth.mdifferentiable (by simp) u)
    simp only [dVec, dDisk, ContinuousLinearMap.comp_apply, hcomp]
    rfl
  have hs_pos : ∀ u : diskOpen, 0 < s u.1 := fun u => by
    have hlt : ‖point u.1‖ < 1 := u.2
    have hnorm : s u.1 = (1 - ‖point u.1‖ ^ 2) / 2 := by
      simpa [coords_point] using s_coords (point u.1)
    rw [hnorm]
    have := norm_nonneg (point u.1)
    nlinarith
  have htan : ∀ (u : diskOpen) (v : Plane),
      tangent f v u.1 = dVec E.F (Q.proj u) (dDisk Q.proj u (s u.1 • v)) := fun u v => by
    unfold tangent D
    rw [← map_smul, hf_deriv u (s u.1 • v)]
  have hmet : ∀ u : diskOpen,
      let X := tangent f ex u.1
      let Y := tangent f ey u.1
      ⟪X, X⟫ = 1 ∧ ⟪X, Y⟫ = 0 ∧ ⟪Y, Y⟫ = 1 ∧
      ⟪N u.1, X⟫ = 0 ∧ ⟪N u.1, Y⟫ = 0 ∧ ⟪N u.1, N u.1⟫ = 1 := fun u => by
    have hsne : s u.1 ≠ 0 := (hs_pos u).ne'
    have hNu : N u.1 = E.ν (Q.proj u) := extDisk_val (E.ν ∘ Q.proj) u
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · show ⟪tangent f ex u.1, tangent f ex u.1⟫ = 1
      rw [htan u ex, E.isometric, Q.proj_isometry]
      unfold poincareMetric ex
      simp [hsne, sq]
    · show ⟪tangent f ex u.1, tangent f ey u.1⟫ = 0
      rw [htan u ex, htan u ey, E.isometric, Q.proj_isometry]
      unfold poincareMetric ex ey
      simp
    · show ⟪tangent f ey u.1, tangent f ey u.1⟫ = 1
      rw [htan u ey, E.isometric, Q.proj_isometry]
      unfold poincareMetric ey
      simp [hsne, sq]
    · show ⟪N u.1, tangent f ex u.1⟫ = 0
      rw [htan u ex, hNu]
      exact E.normal (Q.proj u) _
    · show ⟪N u.1, tangent f ey u.1⟫ = 0
      rw [htan u ey, hNu]
      exact E.normal (Q.proj u) _
    · rw [hNu]
      exact E.unit (Q.proj u)
  have hpos : PositiveNormal chart f N := by
    refine ⟨?_, fun w => hN_diff (toDiskOpen w), ?_⟩
    · intro w
      filter_upwards [disk_nhds w] with u hu
      exact ⟨hf_smooth ⟨u, hu⟩, hmet ⟨u, hu⟩⟩
    · intro w
      let u₀ : diskOpen := toDiskOpen w
      let X := tangent f ex
      let Y := tangent f ey
      have hX_diff : DifferentiableAt ℝ X u₀.1 :=
        (immersion_smooth (hf_smooth u₀) EventuallyEq.rfl).differentiableAt (by simp)
      have hY_diff : DifferentiableAt ℝ Y u₀.1 :=
        (immersion_smooth (hf_smooth u₀) EventuallyEq.rfl).differentiableAt (by simp)
      have hNX_ev : ∀ᶠ u in 𝓝 u₀.1, ⟪X u, N u⟫ = 0 := by
        filter_upwards [disk_nhds w] with u hu
        rw [real_inner_comm]
        exact (hmet ⟨u, hu⟩).2.2.2.1
      have hNY_ev : ∀ᶠ u in 𝓝 u₀.1, ⟪Y u, N u⟫ = 0 := by
        filter_upwards [disk_nhds w] with u hu
        rw [real_inner_comm]
        exact (hmet ⟨u, hu⟩).2.2.2.2.1
      have hspin_symm : spin ey X N u₀.1 = spin ex Y N u₀.1 := by
        have hmix : spin ey X N u₀.1 - spin ex Y N u₀.1 =
            -u₀.1.2 * ⟪X u₀.1, N u₀.1⟫ + u₀.1.1 * ⟪Y u₀.1, N u₀.1⟫ := by
          have h2X := immersion_second (hf_smooth u₀)
            (show X =ᶠ[𝓝 u₀.1] fun z => s z • D ex f z from EventuallyEq.rfl) ey
          have h2Y := immersion_second (hf_smooth u₀)
            (show Y =ᶠ[𝓝 u₀.1] fun z => s z • D ey f z from EventuallyEq.rfl) ex
          rw [spin, spin, ← real_inner_smul_left, ← real_inner_smul_left, h2X, h2Y,
            (hf_smooth u₀).isSymmSndFDerivAt (by simp) ey ex]
          simp only [inner_add_left, real_inner_smul_left, ex, ey]
          ring
        have h1 : ⟪X u₀.1, N u₀.1⟫ = 0 := by rw [real_inner_comm]; exact (hmet u₀).2.2.2.1
        have h2 : ⟪Y u₀.1, N u₀.1⟫ = 0 := by rw [real_inner_comm]; exact (hmet u₀).2.2.2.2.1
        rw [h1, h2] at hmix
        linarith
      have hW : ∀ (v₁ v₂ : Plane),
          -⟪dVec E.ν (Q.proj u₀) (dDisk Q.proj u₀ (s u₀.1 • v₁)),
            dVec E.F (Q.proj u₀) (dDisk Q.proj u₀ (s u₀.1 • v₂))⟫ =
            -(spin v₁ N (tangent f v₂) u₀.1) := fun v₁ v₂ => by
        rw [← htan u₀ v₂, ← hN_deriv u₀ (s u₀.1 • v₁), map_smul]
        simp only [spin, D, real_inner_smul_left]
      have hA11 : spin ex X N u₀.1 = -(spin ex N X u₀.1) := by
        linarith [tangent_pair hX_diff (hN_diff u₀) hNX_ev ex]
      have hA12 : spin ey X N u₀.1 = -(spin ey N X u₀.1) := by
        linarith [tangent_pair hX_diff (hN_diff u₀) hNX_ev ey]
      have hA21 : spin ex Y N u₀.1 = -(spin ex N Y u₀.1) := by
        linarith [tangent_pair hY_diff (hN_diff u₀) hNY_ev ex]
      have hA22 : spin ey Y N u₀.1 = -(spin ey N Y u₀.1) := by
        linarith [tangent_pair hY_diff (hN_diff u₀) hNY_ev ey]
      have hquad : ∀ α β : ℝ, 0 < α ^ 2 + β ^ 2 →
          0 < α ^ 2 * spin ex X N u₀.1 + 2 * α * β * spin ey X N u₀.1 +
            β ^ 2 * spin ey Y N u₀.1 := by
        intro α β hab
        let v₀ : Plane := α • (s u₀.1 • ex) + β • (s u₀.1 • ey)
        let tv : TangentSpace 𝓘(ℝ, Plane) (Q.proj u₀) := dDisk Q.proj u₀ v₀
        have htv_ne : tv ≠ 0 := by
          intro hzero
          have hg0 : Q.g (Q.proj u₀) tv tv = 0 := by
            rw [← E.isometric, hzero, map_zero, inner_zero_left]
          have hg1 : Q.g (Q.proj u₀) tv tv = α ^ 2 + β ^ 2 := by
            rw [Q.proj_isometry]
            unfold poincareMetric v₀ ex ey
            have hsne : s u₀.1 ≠ 0 := (hs_pos u₀).ne'
            simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
              mul_one, mul_zero, add_zero, zero_add]
            field_simp [hsne]
          linarith
        have hell := E.elliptic (Q.proj u₀) tv htv_ne
        let vx : TangentSpace 𝓘(ℝ, Plane) (Q.proj u₀) := dDisk Q.proj u₀ (s u₀.1 • ex)
        let vy : TangentSpace 𝓘(ℝ, Plane) (Q.proj u₀) := dDisk Q.proj u₀ (s u₀.1 • ey)
        have htv_split : tv = α • vx + β • vy := by
          simp only [tv, v₀, vx, vy, map_add, map_smul]
        rw [htv_split] at hell
        simp only [map_add, map_smul, inner_add_left, inner_add_right,
          real_inner_smul_left, real_inner_smul_right] at hell
        have hxx : ⟪dVec E.ν (Q.proj u₀) vx, dVec E.F (Q.proj u₀) vx⟫ = -(spin ex X N u₀.1) := by
          have := hW ex ex; linarith
        have hxy : ⟪dVec E.ν (Q.proj u₀) vx, dVec E.F (Q.proj u₀) vy⟫ = -(spin ey X N u₀.1) := by
          have := hW ex ey; linarith
        have hyx : ⟪dVec E.ν (Q.proj u₀) vy, dVec E.F (Q.proj u₀) vx⟫ = -(spin ey X N u₀.1) := by
          have := hW ey ex; linarith
        have hyy : ⟪dVec E.ν (Q.proj u₀) vy, dVec E.F (Q.proj u₀) vy⟫ = -(spin ey Y N u₀.1) := by
          have := hW ey ey; linarith
        rw [hxx, hxy, hyx, hyy] at hell
        linarith [show -(α * (α * -spin ex X N u₀.1) + α * (β * -spin ey X N u₀.1) +
            (β * (α * -spin ey X N u₀.1) + β * (β * -spin ey Y N u₀.1))) =
            α ^ 2 * spin ex X N u₀.1 + 2 * α * β * spin ey X N u₀.1 +
            β ^ 2 * spin ey Y N u₀.1 by ring]
      have ha_pos : 0 < spin ex X N u₀.1 := by
        simpa using hquad 1 0 (by norm_num)
      have hdet_pos : 0 < spin ex X N u₀.1 * spin ey Y N u₀.1 - spin ey X N u₀.1 ^ 2 := by
        have hq := hquad (-spin ey X N u₀.1) (spin ex X N u₀.1) (by nlinarith)
        have hfac : (-spin ey X N u₀.1) ^ 2 * spin ex X N u₀.1 +
            2 * -spin ey X N u₀.1 * spin ex X N u₀.1 * spin ey X N u₀.1 +
            spin ex X N u₀.1 ^ 2 * spin ey Y N u₀.1 =
            spin ex X N u₀.1 * (spin ex X N u₀.1 * spin ey Y N u₀.1 - spin ey X N u₀.1 ^ 2) := by
          ring
        rw [hfac] at hq
        nlinarith
      exact ⟨ha_pos, hdet_pos⟩
  have hinv_f : Invariant bolzaRadius f := by
    intro i w hw
    let wD : Disk := ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hw⟩
    change f (coords (bolzaGen i wD).1) = f (coords wD.1)
    have h1 : f (coords (bolzaGen i wD).1) = E.F (Q.proj (toDiskOpen (bolzaGen i wD))) :=
      extDisk_val (E.F ∘ Q.proj) (toDiskOpen (bolzaGen i wD))
    have h2 : f (coords wD.1) = E.F (Q.proj (toDiskOpen wD)) :=
      extDisk_val (E.F ∘ Q.proj) (toDiskOpen wD)
    rw [h1, h2, Q.proj_invariant]
  have hinv_N : Invariant bolzaRadius N := by
    intro i w hw
    let wD : Disk := ⟨w, by simpa [Metric.mem_ball, dist_zero_right] using hw⟩
    change N (coords (bolzaGen i wD).1) = N (coords wD.1)
    have h1 : N (coords (bolzaGen i wD).1) = E.ν (Q.proj (toDiskOpen (bolzaGen i wD))) :=
      extDisk_val (E.ν ∘ Q.proj) (toDiskOpen (bolzaGen i wD))
    have h2 : N (coords wD.1) = E.ν (Q.proj (toDiskOpen wD)) :=
      extDisk_val (E.ν ∘ Q.proj) (toDiskOpen wD)
    rw [h1, h2, Q.proj_invariant]
  exact ⟨f, N, hpos, hinv_f, hinv_N⟩

/-- Direct specialization to the compact quotient space `BolzaSurface`: for ANY smooth
2-manifold atlas and hyperbolic metric on `BolzaSurface` making `bolzaProj ∘ ofDiskOpen`
a smooth local isometry, `BolzaSurface` admits no smooth elliptic isometric immersion into `ℝ⁴`. -/
theorem no_smooth_elliptic_bolzaSurface
    (cs : ChartedSpace Plane BolzaSurface)
    (g : @Metric2 BolzaSurface _ cs)
    (hproj_smooth : @ContMDiff ℝ _ Plane _ _ Plane _ 𝓘(ℝ, Plane) diskOpen _ _
      Plane _ _ Plane _ 𝓘(ℝ, Plane) BolzaSurface _ cs ∞ (bolzaProj ∘ ofDiskOpen))
    (hproj_iso : ∀ (u : diskOpen) (v w : Plane),
      g (bolzaProj (ofDiskOpen u))
        (@dDisk BolzaSurface _ cs (bolzaProj ∘ ofDiskOpen) u v)
        (@dDisk BolzaSurface _ cs (bolzaProj ∘ ofDiskOpen) u w) =
        poincareMetric u.1 v w) :
    IsEmpty (@SmoothEllipticImmersion BolzaSurface _ cs g) := by
  let _ : ChartedSpace Plane BolzaSurface := cs
  exact no_smooth_elliptic_bolza_manifold
    { g := g
      proj := bolzaProj ∘ ofDiskOpen
      proj_smooth := hproj_smooth
      proj_invariant := fun i w => by
        change bolzaProj (ofDiskOpen (toDiskOpen (bolzaGen i w))) =
          bolzaProj (ofDiskOpen (toDiskOpen w))
        rw [ofDiskOpen_toDiskOpen, ofDiskOpen_toDiskOpen, bolzaProj_gen]
      proj_isometry := hproj_iso }

end Wave3.Elliptic
