module

public import Gromov.Physics.NonlinearCost.Measured
public import Gromov.Physics.Projected.UniformPrice

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost

open Finset MeasureTheory Set
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace Topology
open Shrinking WeakConstraint Obstruction Sensors Frames
open Projected Projected.Bridge Projected.Transfer Projected.Channels CostLaw Einstein.SharpCost

def transverseMeans : Y →L[ℝ] (Fin 2 → ℝ) :=
  ContinuousLinearMap.pi
    ![Sensors.measure (fun _ => (0 : ℝ)) (fun _ => (![0, 1, 0] : Vec 3)),
      Sensors.measure (fun _ => (0 : ℝ)) (fun _ => (![0, 0, 1] : Vec 3))]

lemma transverseMeans_zero (f : Y) :
    transverseMeans f 0 = Sensors.measure (fun _ => (0 : ℝ)) (fun _ => (![0, 1, 0] : Vec 3)) f :=
  rfl

lemma transverseMeans_one (f : Y) :
    transverseMeans f 1 = Sensors.measure (fun _ => (0 : ℝ)) (fun _ => (![0, 0, 1] : Vec 3)) f :=
  rfl

theorem transverseMeans_eq_table (f : Y) :
    transverseMeans f 0 = Moments.table f 2 0 ∧
    transverseMeans f 1 = Moments.table f 3 0 := by
  have hmon0 : ∀ x : Vec 3, Moments.mon 0 x = 1 := fun x => by
    simp [Moments.mon, Moments.exponents]
  have hs (k : Fin 4) (hk : k ≠ 0) : Moments.scalarField k 0 = fun _ => (0 : ℝ) := by
    funext x; simp [Moments.scalarField, hk]
  have hv2 : Moments.vectorField 2 0 = fun _ => (![0, 1, 0] : Vec 3) := by
    funext x i; fin_cases i <;> simp [Moments.vectorField, hmon0]
  have hv3 : Moments.vectorField 3 0 = fun _ => (![0, 0, 1] : Vec 3) := by
    funext x i; fin_cases i <;> simp [Moments.vectorField, hmon0]
  constructor
  · change Sensors.measure (fun _ => 0) (fun _ => ![0, 1, 0]) f =
      Sensors.measure (Moments.scalarField 2 0) (Moments.vectorField 2 0) f
    rw [hs 2 (by decide), hv2]
  · change Sensors.measure (fun _ => 0) (fun _ => ![0, 0, 1]) f =
      Sensors.measure (Moments.scalarField 3 0) (Moments.vectorField 3 0) f
    rw [hs 3 (by decide), hv3]

def transverseBump (φ : Bump) : (Fin 2 → ℝ) →L[ℝ] Y :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight (loadV φ 1) +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight (loadV φ 2)

lemma transverseBump_apply (φ : Bump) (z : Fin 2 → ℝ) :
    transverseBump φ z = z 0 • loadV φ 1 + z 1 • loadV φ 2 := rfl

theorem transverseBump_centred {φ : Bump} (hφ : Moments.Centred φ) :
    (∀ z : Fin 2 → ℝ, transverseMeans (transverseBump φ z) = z) ∧
    (∀ z : Fin 2 → ℝ, ∀ (k : Fin 4) (m : Moments.Basis),
      (k ≠ 2 ∨ m ≠ 0) → (k ≠ 3 ∨ m ≠ 0) → Moments.table (transverseBump φ z) k m = 0) := by
  have h1 : Moments.integrate φ 0 = 1 := by
    change Sensors.avg φ (Moments.mon 0) = 1
    rw [hφ 0]; simp [Moments.mon, Moments.exponents]
  have hrest : ∀ m : Moments.Basis, m ≠ 0 → Moments.integrate φ m = 0 := by
    intro m hm
    change Sensors.avg φ (Moments.mon m) = 0
    rw [hφ m]
    fin_cases m
    · exact absurd rfl hm
    all_goals simp [Moments.mon, Moments.exponents]
  have hload1 : loadV φ 1 = Moments.load 2 φ := rfl
  have hload2 : loadV φ 2 = Moments.load 3 φ := rfl
  have htab (z : Fin 2 → ℝ) (k : Fin 4) (m : Moments.Basis) :
      Moments.table (transverseBump φ z) k m =
        z 0 * (if k = 2 then Moments.integrate φ m else 0) +
        z 1 * (if k = 3 then Moments.integrate φ m else 0) := by
    rw [transverseBump_apply, map_add, map_smul, map_smul]
    change z 0 * Moments.table (loadV φ 1) k m + z 1 * Moments.table (loadV φ 2) k m = _
    rw [hload1, hload2, Moments.table_load, Moments.table_load]
  refine ⟨fun z => ?_, fun z k m hk2 hk3 => ?_⟩
  · funext i
    fin_cases i
    · dsimp
      rw [(transverseMeans_eq_table _).1, htab, h1]
      simp
    · dsimp
      rw [(transverseMeans_eq_table _).2, htab, h1]
      simp
  · rw [htab]
    by_cases hm : m = 0
    · subst hm
      have h2 : k ≠ 2 := hk2.resolve_right (not_not.mpr rfl)
      have h3 : k ≠ 3 := hk3.resolve_right (not_not.mpr rfl)
      simp [h2, h3]
    · simp [hrest m hm]

private def remN (F : Expansion) (t r : ℝ) (x : Vec 3) : ℝ :=
  F.n1 t x + r * (F.n2 t x + r * (F.n3 t x + r * F.n4 t x))

private def remV (F : Expansion) (t r : ℝ) (x : Vec 3) : Vec 3 :=
  F.v1 t x + r • (F.v2 t x + r • (F.v3 t x + r • F.v4 t x))

private lemma remN_cont {F : Expansion} (hF : Frames.Regular F) :
    Continuous (fun p : (ℝ × ℝ) × Vec 3 => remN F p.1.1 p.1.2 p.2) := by
  have hp : Continuous (fun p : (ℝ × ℝ) × Vec 3 => (p.1.1, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h1 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.n1 p.1.1 p.2) :=
    hF.n1.continuous.comp hp
  have h2 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.n2 p.1.1 p.2) :=
    hF.n2.continuous.comp hp
  have h3 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.n3 p.1.1 p.2) :=
    hF.n3.continuous.comp hp
  have h4 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.n4 p.1.1 p.2) :=
    hF.n4.continuous.comp hp
  unfold remN
  fun_prop

private lemma remV_cont {F : Expansion} (hF : Frames.Regular F) :
    Continuous (fun p : (ℝ × ℝ) × Vec 3 => toE3 (remV F p.1.1 p.1.2 p.2)) := by
  have hp : Continuous (fun p : (ℝ × ℝ) × Vec 3 => (p.1.1, p.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have h1 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.v1 p.1.1 p.2) :=
    hF.v1.continuous.comp hp
  have h2 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.v2 p.1.1 p.2) :=
    hF.v2.continuous.comp hp
  have h3 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.v3 p.1.1 p.2) :=
    hF.v3.continuous.comp hp
  have h4 : Continuous (fun p : (ℝ × ℝ) × Vec 3 => F.v4 p.1.1 p.2) :=
    hF.v4.continuous.comp hp
  exact toE3.continuous.comp (by unfold remV; fun_prop)

private lemma onB_add_smul {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : Vec 3 → E} (hf : ContinuousOn f ball) (hg : ContinuousOn g ball) (r : ℝ) :
    onB (fun x => f x + r • g x) = onB f + r • onB g := by
  have hfg : ContinuousOn (fun x => f x + r • g x) ball := hf.add (continuousOn_const.smul hg)
  apply Lp.ext
  filter_upwards [onB_ae hfg, onB_ae hf, onB_ae hg,
    Lp.coeFn_add (onB f) (r • onB g), Lp.coeFn_smul r (onB g)] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.add_apply, h2, h5, Pi.smul_apply, h3]

private lemma pairing_split {F : Expansion} (hF : Frames.Regular F) (t r : ℝ) (f : Y) :
    Frames.pairing F t r f =
      Sensors.measure (fun _ => F.n0 t) (fun _ => F.v0 t) f +
        r * Sensors.measure (remN F t r) (remV F t r) f := by
  have hn_c : ContinuousOn (remN F t r) ball :=
    ((remN_cont hF).comp (by fun_prop : Continuous fun x : Vec 3 => ((t, r), x))).continuousOn
  have hv_c : ContinuousOn (fun x => toE3 (remV F t r x)) ball :=
    ((remV_cont hF).comp (by fun_prop : Continuous fun x : Vec 3 => ((t, r), x))).continuousOn
  have hN_eq : Frames.N F t r = fun x => F.n0 t + r • remN F t r x := by
    funext x; simp [Frames.N, remN, smul_eq_mul]
  have hV_eq : (fun x => toE3 (Frames.V F t r x)) =
      fun x => toE3 (F.v0 t) + r • toE3 (remV F t r x) := by
    funext x; simp [Frames.V, remV, map_add, map_smul]
  have h1 : onB (Frames.N F t r) = onB (fun _ => F.n0 t) + r • onB (remN F t r) := by
    rw [hN_eq]; exact onB_add_smul continuousOn_const hn_c r
  have h2 : onB (fun x => toE3 (Frames.V F t r x)) =
      onB (fun _ => toE3 (F.v0 t)) + r • onB (fun x => toE3 (remV F t r x)) := by
    rw [hV_eq]; exact onB_add_smul continuousOn_const hv_c r
  change paired (onB (Frames.N F t r)) (onB (fun x => toE3 (Frames.V F t r x))) f =
    paired (onB (fun _ => F.n0 t)) (onB (fun _ => toE3 (F.v0 t))) f +
      r * paired (onB (remN F t r)) (onB (fun x => toE3 (remV F t r x))) f
  rw [h1, h2, paired_eq, paired_eq, paired_eq, inner_add_right, inner_add_right,
    inner_smul_right, inner_smul_right]
  ring

private lemma measure_rem_bound {F : Expansion} (hF : Frames.Regular F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 ≤ r → r ≤ 1 →
      ∀ f : Y, |Sensors.measure (remN F t r) (remV F t r) f| ≤ M * ‖f‖ := by
  let K : Set ((ℝ × ℝ) × Vec 3) := (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ ball
  have hK : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).prod (closedBallE_isCompact 1)
  obtain ⟨Mn, hMn⟩ := hK.exists_bound_of_continuousOn (remN_cont hF).continuousOn
  obtain ⟨Mv, hMv⟩ := hK.exists_bound_of_continuousOn (remV_cont hF).continuousOn
  let B := max Mn 0 + max Mv 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨volumeFactor * B, mul_nonneg volumeFactor_nonneg hB, fun t r ht hr0 hr1 f => ?_⟩
  have htr : (t, r) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨abs_le.mp ht, hr0, hr1⟩
  have hn_c : ContinuousOn (remN F t r) ball :=
    ((remN_cont hF).comp (by fun_prop : Continuous fun x : Vec 3 => ((t, r), x))).continuousOn
  have hv_c : ContinuousOn (fun x => toE3 (remV F t r x)) ball :=
    ((remV_cont hF).comp (by fun_prop : Continuous fun x : Vec 3 => ((t, r), x))).continuousOn
  have h1 : ‖onB (remN F t r)‖ ≤ volumeFactor * max Mn 0 :=
    onB_bound hn_c (le_max_right _ _) fun x hx => (hMn ((t, r), x) ⟨htr, hx⟩).trans (le_max_left _ _)
  have h2 : ‖onB (fun x => toE3 (remV F t r x))‖ ≤ volumeFactor * max Mv 0 :=
    onB_bound hv_c (le_max_right _ _) fun x hx => (hMv ((t, r), x) ⟨htr, hx⟩).trans (le_max_left _ _)
  refine (paired_bound _ _ f).trans ?_
  have hsum : ‖onB (remN F t r)‖ + ‖onB (fun x => toE3 (remV F t r x))‖ ≤ volumeFactor * B := by
    calc ‖onB (remN F t r)‖ + ‖onB (fun x => toE3 (remV F t r x))‖
        ≤ volumeFactor * max Mn 0 + volumeFactor * max Mv 0 := add_le_add h1 h2
      _ = volumeFactor * B := by unfold B; ring
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg f)

private lemma measure_const_bound {F : Expansion} (hF : Frames.Regular F) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |t| ≤ 1 →
      ∀ f : Y, |Sensors.measure (fun _ => F.n0 t) (fun _ => F.v0 t) f| ≤ M * ‖f‖ := by
  obtain ⟨Mn, hMn⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.n0.continuous.continuousOn
  obtain ⟨Mv, hMv⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (toE3.continuous.comp hF.v0.continuous).continuousOn
  let B := max Mn 0 + max Mv 0
  have hB : 0 ≤ B := add_nonneg (le_max_right _ _) (le_max_right _ _)
  refine ⟨volumeFactor * B, mul_nonneg volumeFactor_nonneg hB, fun t ht f => ?_⟩
  have htI : t ∈ Icc (-1 : ℝ) 1 := abs_le.mp ht
  have h1 : ‖onB (fun _ : Vec 3 => F.n0 t)‖ ≤ volumeFactor * max Mn 0 :=
    onB_bound continuousOn_const (le_max_right _ _) fun _ _ => (hMn t htI).trans (le_max_left _ _)
  have h2 : ‖onB (fun _ : Vec 3 => toE3 (F.v0 t))‖ ≤ volumeFactor * max Mv 0 :=
    onB_bound continuousOn_const (le_max_right _ _) fun _ _ => (hMv t htI).trans (le_max_left _ _)
  refine (paired_bound _ _ f).trans ?_
  have hsum : ‖onB (fun _ : Vec 3 => F.n0 t)‖ + ‖onB (fun _ : Vec 3 => toE3 (F.v0 t))‖ ≤
      volumeFactor * B := by
    calc ‖onB (fun _ : Vec 3 => F.n0 t)‖ + ‖onB (fun _ : Vec 3 => toE3 (F.v0 t))‖
        ≤ volumeFactor * max Mn 0 + volumeFactor * max Mv 0 := add_le_add h1 h2
      _ = volumeFactor * B := by unfold B; ring
  exact mul_le_mul_of_nonneg_right hsum (norm_nonneg f)

private lemma measure_zero_zero (f : Y) :
    Sensors.measure (fun _ => (0 : ℝ)) (fun _ => (![0, 0, 0] : Vec 3)) f = 0 := by
  have hv0 : (![0, 0, 0] : Vec 3) = 0 := by funext i; fin_cases i <;> rfl
  have hv : (fun _ : Vec 3 => toE3 (![0, 0, 0] : Vec 3)) = fun _ => (0 : EuclVec) := by
    funext x; rw [hv0, map_zero]
  have h1 : onB (fun _ : Vec 3 => (0 : ℝ)) = 0 :=
    Lp.ext ((onB_ae continuousOn_const).trans (Lp.coeFn_zero _ _ _).symm)
  have h2 : onB (fun _ : Vec 3 => toE3 (![0, 0, 0] : Vec 3)) = 0 := by
    rw [hv]; exact Lp.ext ((onB_ae continuousOn_const).trans (Lp.coeFn_zero _ _ _).symm)
  change paired (onB (fun _ => (0 : ℝ))) (onB (fun _ => toE3 (![0, 0, 0] : Vec 3))) f = 0
  rw [h1, h2, paired_eq, inner_zero_right, inner_zero_right, add_zero]

theorem frames_leading :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ 1 →
      Leading t r C (Frames.system t r) transverseMeans := by
  choose Mr hMr_nn hMr using fun i : Fin 10 => measure_rem_bound (Frames.regular i)
  choose Mc hMc_nn hMc using fun i : Fin 10 => measure_const_bound (Frames.regular i)
  let C : ℝ := max (max 1 ‖transverseMeans‖) (∑ i : Fin 10, (Mc i + Mr i))
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCM : ‖transverseMeans‖ ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hC_sum : ∀ i : Fin 10, Mc i + Mr i ≤ C := fun i =>
    (Finset.single_le_sum (f := fun j => Mc j + Mr j)
      (fun j _ => add_nonneg (hMc_nn j) (hMr_nn j)) (Finset.mem_univ i)).trans (le_max_right _ _)
  have hC_rem : ∀ i : Fin 10, Mr i ≤ C := fun i =>
    (le_add_of_nonneg_left (hMc_nn i)).trans (hC_sum i)
  refine ⟨C, hC1, fun t r ht hr0 hr1 => ⟨hCM, fun f i => ?_⟩⟩
  change |Frames.pairing (Frames.frame i) t r f| ≤ _
  rw [pairing_split (Frames.regular i) t r f]
  have hrem := hMr i t r ht hr0.le hr1 f
  have hcon := hMc i t ht f
  fin_cases i <;> dsimp at *
  ·
    have hw : Channels.weights t 0 = 1 := rfl
    rw [hw, abs_one]; simp only [Fin.isValue, add_zero]
    calc |Sensors.measure (fun _ => (Frames.frame 0).n0 t) (fun _ => (Frames.frame 0).v0 t) f +
            r * Sensors.measure (remN (Frames.frame 0) t r) (remV (Frames.frame 0) t r) f|
        ≤ |Sensors.measure (fun _ => (Frames.frame 0).n0 t) (fun _ => (Frames.frame 0).v0 t) f| +
            r * |Sensors.measure (remN (Frames.frame 0) t r) (remV (Frames.frame 0) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ Mc 0 * ‖f‖ + 1 * (Mr 0 * ‖f‖) := by gcongr
      _ = (Mc 0 + Mr 0) * ‖f‖ := by ring
      _ ≤ (1 + r) * (C * ‖f‖) := by
          have h1 : Mc 0 + Mr 0 ≤ C := hC_sum 0
          have h2 : C * ‖f‖ ≤ (1 + r) * (C * ‖f‖) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (norm_nonneg f)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans h2
  · have hw : Channels.weights t 1 = 1 := rfl
    rw [hw, abs_one]; simp only [Fin.isValue, add_zero]
    calc |Sensors.measure (fun _ => (Frames.frame 1).n0 t) (fun _ => (Frames.frame 1).v0 t) f +
            r * Sensors.measure (remN (Frames.frame 1) t r) (remV (Frames.frame 1) t r) f|
        ≤ |Sensors.measure (fun _ => (Frames.frame 1).n0 t) (fun _ => (Frames.frame 1).v0 t) f| +
            r * |Sensors.measure (remN (Frames.frame 1) t r) (remV (Frames.frame 1) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ Mc 1 * ‖f‖ + 1 * (Mr 1 * ‖f‖) := by gcongr
      _ = (Mc 1 + Mr 1) * ‖f‖ := by ring
      _ ≤ (1 + r) * (C * ‖f‖) := by
          have h1 : Mc 1 + Mr 1 ≤ C := hC_sum 1
          have h2 : C * ‖f‖ ≤ (1 + r) * (C * ‖f‖) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (norm_nonneg f)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans h2
  · have hw : Channels.weights t 2 = 1 := rfl
    rw [hw, abs_one]; simp only [Fin.isValue, add_zero]
    calc |Sensors.measure (fun _ => (Frames.frame 2).n0 t) (fun _ => (Frames.frame 2).v0 t) f +
            r * Sensors.measure (remN (Frames.frame 2) t r) (remV (Frames.frame 2) t r) f|
        ≤ |Sensors.measure (fun _ => (Frames.frame 2).n0 t) (fun _ => (Frames.frame 2).v0 t) f| +
            r * |Sensors.measure (remN (Frames.frame 2) t r) (remV (Frames.frame 2) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ Mc 2 * ‖f‖ + 1 * (Mr 2 * ‖f‖) := by gcongr
      _ = (Mc 2 + Mr 2) * ‖f‖ := by ring
      _ ≤ (1 + r) * (C * ‖f‖) := by
          have h1 : Mc 2 + Mr 2 ≤ C := hC_sum 2
          have h2 : C * ‖f‖ ≤ (1 + r) * (C * ‖f‖) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (norm_nonneg f)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans h2
  · have hw : Channels.weights t 3 = 1 := rfl
    rw [hw, abs_one]; simp only [Fin.isValue, add_zero]
    calc |Sensors.measure (fun _ => (Frames.frame 3).n0 t) (fun _ => (Frames.frame 3).v0 t) f +
            r * Sensors.measure (remN (Frames.frame 3) t r) (remV (Frames.frame 3) t r) f|
        ≤ |Sensors.measure (fun _ => (Frames.frame 3).n0 t) (fun _ => (Frames.frame 3).v0 t) f| +
            r * |Sensors.measure (remN (Frames.frame 3) t r) (remV (Frames.frame 3) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ Mc 3 * ‖f‖ + 1 * (Mr 3 * ‖f‖) := by gcongr
      _ = (Mc 3 + Mr 3) * ‖f‖ := by ring
      _ ≤ (1 + r) * (C * ‖f‖) := by
          have h1 : Mc 3 + Mr 3 ≤ C := hC_sum 3
          have h2 : C * ‖f‖ ≤ (1 + r) * (C * ‖f‖) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (norm_nonneg f)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans h2
  · have hw : Channels.weights t 4 = 1 := rfl
    rw [hw, abs_one]; simp only [Fin.isValue, add_zero]
    calc |Sensors.measure (fun _ => (Frames.frame 4).n0 t) (fun _ => (Frames.frame 4).v0 t) f +
            r * Sensors.measure (remN (Frames.frame 4) t r) (remV (Frames.frame 4) t r) f|
        ≤ |Sensors.measure (fun _ => (Frames.frame 4).n0 t) (fun _ => (Frames.frame 4).v0 t) f| +
            r * |Sensors.measure (remN (Frames.frame 4) t r) (remV (Frames.frame 4) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ Mc 4 * ‖f‖ + 1 * (Mr 4 * ‖f‖) := by gcongr
      _ = (Mc 4 + Mr 4) * ‖f‖ := by ring
      _ ≤ (1 + r) * (C * ‖f‖) := by
          have h1 : Mc 4 + Mr 4 ≤ C := hC_sum 4
          have h2 : C * ‖f‖ ≤ (1 + r) * (C * ‖f‖) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (norm_nonneg f)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans h2
  · have hw : Channels.weights t 5 = 1 := rfl
    rw [hw, abs_one]; simp only [Fin.isValue, add_zero]
    calc |Sensors.measure (fun _ => (Frames.frame 5).n0 t) (fun _ => (Frames.frame 5).v0 t) f +
            r * Sensors.measure (remN (Frames.frame 5) t r) (remV (Frames.frame 5) t r) f|
        ≤ |Sensors.measure (fun _ => (Frames.frame 5).n0 t) (fun _ => (Frames.frame 5).v0 t) f| +
            r * |Sensors.measure (remN (Frames.frame 5) t r) (remV (Frames.frame 5) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ Mc 5 * ‖f‖ + 1 * (Mr 5 * ‖f‖) := by gcongr
      _ = (Mc 5 + Mr 5) * ‖f‖ := by ring
      _ ≤ (1 + r) * (C * ‖f‖) := by
          have h1 : Mc 5 + Mr 5 ≤ C := hC_sum 5
          have h2 : C * ‖f‖ ≤ (1 + r) * (C * ‖f‖) :=
            le_mul_of_one_le_left (mul_nonneg (by linarith) (norm_nonneg f)) (by linarith)
          exact (mul_le_mul_of_nonneg_right h1 (norm_nonneg f)).trans h2
  ·
    have hw : Channels.weights t 6 = t := rfl
    have hlead : Sensors.measure (fun _ => (Frames.frame 6).n0 t)
        (fun _ => (Frames.frame 6).v0 t) f = transverseMeans f 0 := rfl
    rw [hw, hlead]
    have hm0 : |transverseMeans f 0| ≤ ‖transverseMeans f‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (transverseMeans f) 0
    calc |transverseMeans f 0 +
            r * Sensors.measure (remN (Frames.frame 6) t r) (remV (Frames.frame 6) t r) f|
        ≤ |transverseMeans f 0| +
            r * |Sensors.measure (remN (Frames.frame 6) t r) (remV (Frames.frame 6) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ ‖transverseMeans f‖ + r * (Mr 6 * ‖f‖) := by gcongr
      _ ≤ ‖transverseMeans f‖ + (|t| + r) * (C * ‖f‖) := by
          have h1 : Mr 6 ≤ C := hC_rem 6
          have h2 : r * (Mr 6 * ‖f‖) ≤ (|t| + r) * (C * ‖f‖) := by
            have : Mr 6 * ‖f‖ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
            exact (mul_le_mul_of_nonneg_left this hr0.le).trans
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg t))
                (mul_nonneg (by linarith) (norm_nonneg f)))
          linarith
      _ = (|t| + r) * (C * ‖f‖) + ‖transverseMeans f‖ := add_comm _ _
  ·
    have hw : Channels.weights t 7 = t := rfl
    have hlead : Sensors.measure (fun _ => (Frames.frame 7).n0 t)
        (fun _ => (Frames.frame 7).v0 t) f = transverseMeans f 1 := rfl
    rw [hw, hlead]
    have hm1 : |transverseMeans f 1| ≤ ‖transverseMeans f‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (transverseMeans f) 1
    calc |transverseMeans f 1 +
            r * Sensors.measure (remN (Frames.frame 7) t r) (remV (Frames.frame 7) t r) f|
        ≤ |transverseMeans f 1| +
            r * |Sensors.measure (remN (Frames.frame 7) t r) (remV (Frames.frame 7) t r) f| := by
          exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hr0])
      _ ≤ ‖transverseMeans f‖ + r * (Mr 7 * ‖f‖) := by gcongr
      _ ≤ ‖transverseMeans f‖ + (|t| + r) * (C * ‖f‖) := by
          have h1 : Mr 7 ≤ C := hC_rem 7
          have h2 : r * (Mr 7 * ‖f‖) ≤ (|t| + r) * (C * ‖f‖) := by
            have : Mr 7 * ‖f‖ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg f)
            exact (mul_le_mul_of_nonneg_left this hr0.le).trans
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg t))
                (mul_nonneg (by linarith) (norm_nonneg f)))
          linarith
      _ = (|t| + r) * (C * ‖f‖) + ‖transverseMeans f‖ := add_comm _ _
  ·
    have hw : Channels.weights t 8 = t^2 := rfl
    have hlead : Sensors.measure (fun _ => (Frames.frame 8).n0 t)
        (fun _ => (Frames.frame 8).v0 t) f = 0 := measure_zero_zero f
    rw [hw, hlead, zero_add]; simp only [Fin.isValue, add_zero]
    rw [abs_mul, abs_of_pos hr0]
    have h1 : Mr 8 * ‖f‖ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (hC_rem 8) (norm_nonneg f)
    exact (mul_le_mul_of_nonneg_left (hrem.trans h1) hr0.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
        (mul_nonneg (by linarith) (norm_nonneg f)))
  ·
    have hw : Channels.weights t 9 = t^2 := rfl
    have hlead : Sensors.measure (fun _ => (Frames.frame 9).n0 t)
        (fun _ => (Frames.frame 9).v0 t) f = 0 := measure_zero_zero f
    rw [hw, hlead, zero_add]; simp only [Fin.isValue, add_zero]
    rw [abs_mul, abs_of_pos hr0]
    have h1 : Mr 9 * ‖f‖ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right (hC_rem 9) (norm_nonneg f)
    exact (mul_le_mul_of_nonneg_left (hrem.trans h1) hr0.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _))
        (mul_nonneg (by linarith) (norm_nonneg f)))

theorem transverse_linear_solver :
    ∃ C K η : ℝ, 1 ≤ C ∧ 1 ≤ K ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∃ R : Y →L[ℝ] X,
          Projected.Transfer.Solves (L t r) (CostLaw.Q t r) R C ∧
          rate t r * ‖R‖ ≤ K ∧
          ∀ f : Y, transverseMeans f = 0 → r^3 * ‖R f‖ ≤ K * ‖f‖ := by
  obtain ⟨C₁, hC₁, hlead⟩ := frames_leading
  obtain ⟨C₂, δ, hC₂, hδ, hδ', hinv⟩ := CostLaw.right_inverse
  let C : ℝ := max C₁ C₂
  have hC : 1 ≤ C := hC₁.trans (le_max_left _ _)
  have hC1le : C₁ ≤ C := le_max_left _ _
  have hC2le : C₂ ≤ C := le_max_right _ _
  refine ⟨C, budget C, δ, hC, budget_one hC, hδ, hδ', fun t r ht hr hr' => ?_⟩
  obtain ⟨R, hR⟩ := hinv t r ht hr hr'
  have hR' : Projected.Transfer.Solves (L t r) (CostLaw.Q t r) R C :=
    ⟨hR.right,
     fun f => (hR.upper f).trans (by gcongr),
     fun x => (hR.lower x).trans (by gcongr),
     hR.retract.trans (by gcongr)⟩
  have hL : Leading t r C (Frames.system t r) transverseMeans := by
    have hl := hlead t r ht hr (hr'.trans (hδ'.trans (by norm_num)))
    refine ⟨hl.1.trans hC1le, fun f i => (hl.2 f i).trans ?_⟩
    gcongr
  obtain ⟨hfull, hneut⟩ := hL.solver hC ht hr (hr'.trans (hδ'.trans (by norm_num))) hR'
  exact ⟨R, hR', hfull, hneut⟩

theorem transverse_exact_nonlinear :
    ∃ D K η : ℝ, 0 < D ∧ 0 < K ∧ 0 < η ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∀ f : Y, transverseMeans f = 0 →
          D * Real.sqrt r * ‖f‖ ≤ r^6 * (|t| + r) →
          (∃ x : X, Solves t r (Real.sqrt r) x f ∧ r^3 * ‖x‖ ≤ K * ‖f‖) ∧
          (∀ x : X, Solves t r (Real.sqrt r) x f →
            CostLaw.profile t r f ≤ K * ‖x‖) := by
  obtain ⟨δ, A, hδ, hA, hreg⟩ := WeakConstraint.uniform
  obtain ⟨C, K₀, η, hC, hK₀, hη, hη', hsol⟩ := transverse_linear_solver
  let A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right _ _
  have hF : 1 ≤ factor δ := factor_ge hδ
  let D : ℝ := 8 * A' * factor δ * K₀ ^ 2
  let K : ℝ := max (2 * K₀) (2 * C * (28 * C ^ 4 + 1))
  have hCpos : 0 < C := by linarith
  have hK₀pos : 0 < K₀ := by linarith
  refine ⟨D, K, η, by positivity, by positivity, hη, fun t r ht hr hr' f hf hsmall => ?_⟩
  obtain ⟨R, hR, hfull, hneut⟩ := hsol t r ht hr hr'
  have hr1 : r ≤ 1 := hr'.trans (hη'.trans (by norm_num))
  have hreg_tr : WeakConstraint.Regular t r δ A :=
    hreg t r ht (by rw [abs_of_pos hr]; exact hr'.trans hη')
  have hspos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hquad0 : Projected.Quadratic (nonlinear t r (Real.sqrt r)) A (factor δ * Real.sqrt r) :=
    hreg_tr.quadratic hspos
  have hquad : Projected.Quadratic (nonlinear t r (Real.sqrt r)) A' (factor δ * Real.sqrt r) :=
    ⟨hquad0.1, fun x y hx hy => (hquad0.2 x y hx hy).trans (by
      have := le_max_left A 1
      have h0 : 0 ≤ factor δ * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖ := by positivity
      calc A * (factor δ * Real.sqrt r) * (‖x‖ + ‖y‖) * ‖x - y‖
          = A * (factor δ * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖) := by ring
        _ ≤ A' * (factor δ * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_right (le_max_left A 1) h0
        _ = A' * (factor δ * Real.sqrt r) * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring)⟩
  have hfull' : rate t r * ‖R.comp (ContinuousLinearMap.id ℝ Y)‖ ≤ K₀ := by
    simpa using hfull
  have hs_eq : 8 * A' * (factor δ * Real.sqrt r) * K₀ ^ 2 * ‖f‖ ≤ rate t r * r ^ 3 := by
    have : 8 * A' * (factor δ * Real.sqrt r) * K₀ ^ 2 * ‖f‖ = D * Real.sqrt r * ‖f‖ := by
      unfold D; ring
    rw [this]
    exact hsmall.trans (le_of_eq (by unfold rate; ring))
  obtain ⟨⟨x, hx_eq, hx_bd, hx_dom, _⟩, hnec⟩ :=
    Projected.mixed_scales (L t r) R (ContinuousLinearMap.id ℝ Y) (nonlinear t r (Real.sqrt r)) f
      hA' (by positivity) hK₀ (rate_pos t hr) (rate_le_two ht hr hr1) (pow_pos hr 3)
      hR.right hquad hfull' (hneut f hf) hs_eq
  have hx_lt : ‖Real.sqrt r • x‖ < δ := WeakConstraint.inside hδ hspos (by
    simpa [mul_assoc] using hx_dom)
  have hx_solves : Solves t r (Real.sqrt r) x f := by
    rw [hreg_tr.iff hspos hx_lt, WeakConstraint.split t r hspos]
    exact hx_eq
  refine ⟨⟨x, hx_solves, hx_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f))⟩,
    fun y hy => ?_⟩

  have hprof_Rf : CostLaw.profile t r f ≤ 2 * C * ‖R f‖ := by
    have h1 := hR.lower (R f)
    rw [hR.right f] at h1
    exact h1
  by_cases hbig : ‖R f‖ ≤ ‖y‖
  · have h1 : 2 * C ≤ K := by
      have hge1 : (1 : ℝ) ≤ 28 * C ^ 4 + 1 := by linarith [show (0 : ℝ) ≤ 28 * C ^ 4 by positivity]
      have : 2 * C * 1 ≤ 2 * C * (28 * C ^ 4 + 1) :=
        mul_le_mul_of_nonneg_left hge1 (by positivity)
      linarith [le_max_right (2 * K₀) (2 * C * (28 * C ^ 4 + 1))]
    exact hprof_Rf.trans ((mul_le_mul_of_nonneg_left hbig (by positivity)).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg y)))
  · have hy_le : ‖y‖ ≤ ‖R f‖ := le_of_not_ge hbig
    have hrate1 : rate t r ≤ 1 := by
      unfold rate
      calc r ^ 3 * (|t| + r) ≤ (1 / 2 : ℝ) ^ 3 * (1 + 1 / 2) := by
            have hr_half : r ≤ 1 / 2 := hr'.trans hη'
            gcongr
        _ ≤ 1 := by norm_num
    have hy_dom : factor δ * Real.sqrt r * ‖y‖ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (pow_pos hr 3)
      calc r ^ 3 * (factor δ * Real.sqrt r * ‖y‖)
          ≤ r ^ 3 * (factor δ * Real.sqrt r * ‖R f‖) := by gcongr
        _ = (factor δ * Real.sqrt r) * (r ^ 3 * ‖R f‖) := by ring
        _ ≤ (factor δ * Real.sqrt r) * (K₀ * ‖f‖) :=
            mul_le_mul_of_nonneg_left (hneut f hf) (by positivity)
        _ ≤ 8 * A' * (factor δ * Real.sqrt r) * K₀ ^ 2 * ‖f‖ := by
            have hK2 : K₀ ≤ K₀ ^ 2 := by nlinarith
            have hAK : K₀ ≤ 8 * A' * K₀ ^ 2 := by nlinarith
            have hnn : 0 ≤ (factor δ * Real.sqrt r) * ‖f‖ := by positivity
            calc (factor δ * Real.sqrt r) * (K₀ * ‖f‖)
                = K₀ * ((factor δ * Real.sqrt r) * ‖f‖) := by ring
              _ ≤ (8 * A' * K₀ ^ 2) * ((factor δ * Real.sqrt r) * ‖f‖) :=
                  mul_le_mul_of_nonneg_right hAK hnn
              _ = 8 * A' * (factor δ * Real.sqrt r) * K₀ ^ 2 * ‖f‖ := by ring
        _ ≤ rate t r * r ^ 3 := hs_eq
        _ ≤ 1 * r ^ 3 := mul_le_mul_of_nonneg_right hrate1 (by positivity)
        _ = r ^ 3 * 1 := by ring
    have hy_lt : ‖Real.sqrt r • y‖ < δ := WeakConstraint.inside hδ hspos (by
      simpa [mul_assoc] using hy_dom)
    have hy_eq : L t r y + (ContinuousLinearMap.id ℝ Y) (nonlinear t r (Real.sqrt r) y) = f := by
      rw [hreg_tr.iff hspos hy_lt, WeakConstraint.split t r hspos] at hy
      exact hy
    have hRf_le : ‖R f‖ ≤ (28 * C ^ 4 + 1) * ‖y‖ :=
      (hnec y hy_eq).trans (mul_le_mul_of_nonneg_right (add_le_add hR.retract le_rfl) (norm_nonneg y))
    exact hprof_Rf.trans ((mul_le_mul_of_nonneg_left hRf_le (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg y)))

theorem transverse_adjustable_nonlinear :
    ∃ (B : (Fin 2 → ℝ) →L[ℝ] Y) (D K η : ℝ),
      (∀ z : Fin 2 → ℝ, transverseMeans (B z) = z) ∧
      (∀ z : Fin 2 → ℝ, ∀ (k : Fin 4) (m : Moments.Basis),
        (k ≠ 2 ∨ m ≠ 0) → (k ≠ 3 ∨ m ≠ 0) → Moments.table (B z) k m = 0) ∧
      0 < D ∧ 0 < K ∧ 0 < η ∧
      ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∀ f : Y, transverseMeans f = 0 →
          D * Real.sqrt r * ‖f‖ ≤ r^6 →
          ∃ (x : X) (z : Fin 2 → ℝ),
            Solves t r (Real.sqrt r) x (f + B z) ∧
            transverseMeans (L t r x) = 0 ∧
            r^3 * ‖x‖ ≤ K * ‖f‖ ∧
            r^6 * ‖z‖ ≤ K * Real.sqrt r * ‖f‖^2 := by
  obtain ⟨φ, hφ⟩ := Moments.centred
  let B := transverseBump φ
  obtain ⟨hBM, hBother⟩ := transverseBump_centred hφ
  obtain ⟨δ, A, hδ, hA, hreg⟩ := WeakConstraint.uniform
  obtain ⟨C, K₀, η, hC, hK₀, hη, hη', hsol⟩ := transverse_linear_solver
  let P : Y →L[ℝ] Y := ContinuousLinearMap.id ℝ Y - B.comp transverseMeans
  let G : ℝ := max 1 ‖P‖
  have hG1 : 1 ≤ G := le_max_left _ _
  have hGP : ‖P‖ ≤ G := le_max_right _ _
  let A' : ℝ := max A 1
  have hA' : 1 ≤ A' := le_max_right _ _
  have hF : 1 ≤ factor δ := factor_ge hδ
  let D : ℝ := 8 * A' * factor δ * (K₀ * G) ^ 2
  let K : ℝ := max (2 * (K₀ * G)) (‖transverseMeans‖ * (4 * A' * factor δ * (K₀ * G) ^ 2))
  have hK₀pos : 0 < K₀ := by linarith
  have hGpos : 0 < G := by linarith
  refine ⟨B, D, K, η, hBM, hBother, by positivity, by positivity, hη,
    fun t r ht hr hr' f hf hsmall => ?_⟩
  obtain ⟨R, hR, _, hneut⟩ := hsol t r ht hr hr'
  have hreg_tr : WeakConstraint.Regular t r δ A :=
    hreg t r ht (by rw [abs_of_pos hr]; exact hr'.trans hη')
  have hspos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  have hquad0 : Projected.Quadratic (nonlinear t r (Real.sqrt r)) A (factor δ * Real.sqrt r) :=
    hreg_tr.quadratic hspos
  have hquad : Projected.Quadratic (nonlinear t r (Real.sqrt r)) A' (factor δ * Real.sqrt r) :=
    ⟨hquad0.1, fun x y hx hy => (hquad0.2 x y hx hy).trans (by
      have h0 : 0 ≤ factor δ * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖ := by positivity
      calc A * (factor δ * Real.sqrt r) * (‖x‖ + ‖y‖) * ‖x - y‖
          = A * (factor δ * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖) := by ring
        _ ≤ A' * (factor δ * Real.sqrt r * (‖x‖ + ‖y‖) * ‖x - y‖) :=
            mul_le_mul_of_nonneg_right (le_max_left A 1) h0
        _ = A' * (factor δ * Real.sqrt r) * (‖x‖ + ‖y‖) * ‖x - y‖ := by ring)⟩
  have hP0 (y : Y) : transverseMeans (P y) = 0 := by
    change transverseMeans (y - B (transverseMeans y)) = 0
    rw [map_sub, hBM, sub_self]
  have hRP : r ^ 3 * ‖R.comp P‖ ≤ K₀ * G := by
    rw [mul_comm]
    apply (le_div_iff₀ (pow_pos hr 3)).mp
    apply (R.comp P).opNorm_le_bound (by positivity)
    intro y
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr 3), mul_comm ‖R.comp P y‖, mul_assoc K₀]
    exact (hneut (P y) (hP0 y)).trans (mul_le_mul_of_nonneg_left
      ((P.le_opNorm y).trans (mul_le_mul_of_nonneg_right hGP (norm_nonneg y))) hK₀pos.le)
  have hRf : r ^ 3 * ‖R f‖ ≤ (K₀ * G) * ‖f‖ :=
    (hneut f hf).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK₀pos.le hG1) (norm_nonneg f))
  have hr3_le : r ^ 3 ≤ 2 :=
    (pow_le_one₀ hr.le (hr'.trans (hη'.trans (by norm_num)))).trans (by norm_num)
  have hs_eq : 8 * A' * (factor δ * Real.sqrt r) * (K₀ * G) ^ 2 * ‖f‖ ≤ r ^ 3 * r ^ 3 := by
    have : 8 * A' * (factor δ * Real.sqrt r) * (K₀ * G) ^ 2 * ‖f‖ = D * Real.sqrt r * ‖f‖ := by
      unfold D; ring
    rw [this]
    exact hsmall.trans (le_of_eq (by ring))
  obtain ⟨⟨x, hx_eq, hx_bd, hx_dom, hN_bd⟩, _⟩ :=
    Projected.mixed_scales (L t r) R P (nonlinear t r (Real.sqrt r)) f
      hA' (by positivity) (one_le_mul_of_one_le_of_one_le hK₀ hG1)
      (pow_pos hr 3) hr3_le (pow_pos hr 3) hR.right hquad hRP hRf hs_eq
  obtain ⟨hx_full, hMLx, hz_bd⟩ :=
    Projected.discarded_charge B transverseMeans hBM (L t r) (nonlinear t r (Real.sqrt r)) x f hf hx_eq
  have hx_lt : ‖Real.sqrt r • x‖ < δ := WeakConstraint.inside hδ hspos (by
    simpa [mul_assoc] using hx_dom)
  have hx_solves : Solves t r (Real.sqrt r) x (f + B (transverseMeans (nonlinear t r (Real.sqrt r) x))) := by
    rw [hreg_tr.iff hspos hx_lt, WeakConstraint.split t r hspos]
    exact hx_full
  refine ⟨x, transverseMeans (nonlinear t r (Real.sqrt r) x), hx_solves, hMLx,
    hx_bd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg f)), ?_⟩
  have h1 : r ^ 6 * ‖transverseMeans (nonlinear t r (Real.sqrt r) x)‖ ≤
      ‖transverseMeans‖ * (4 * A' * (factor δ * Real.sqrt r) * (K₀ * G) ^ 2 * ‖f‖ ^ 2) := by
    refine (mul_le_mul_of_nonneg_left hz_bd (pow_pos hr 6).le).trans ?_
    rw [mul_left_comm, show r ^ 6 = (r ^ 3) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hN_bd (norm_nonneg _)
  calc r ^ 6 * ‖transverseMeans (nonlinear t r (Real.sqrt r) x)‖
      ≤ ‖transverseMeans‖ * (4 * A' * factor δ * (K₀ * G) ^ 2) * Real.sqrt r * ‖f‖ ^ 2 := by
        linarith only [h1]
    _ ≤ K * Real.sqrt r * ‖f‖ ^ 2 := by
        gcongr
        exact le_max_right _ _

end Gromov.Physics.NonlinearCost
