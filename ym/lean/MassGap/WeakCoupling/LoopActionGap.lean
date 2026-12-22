module

public import MassGap.Verified.BeckmannW1
public import MassGap.QuantumRigidity.DoubleDecimation4D
public import MassGap.QuantumRigidity.SU2VMFPoincare

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

open scoped BigOperators Topology RealInnerProductSpace
open Set Real Filter Topology Metric MeasureTheory
open YMMassGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.QuantumRigidity.Concrete4DWeakLattice
open YMMassGap.QuantumRigidity.GTGCrossoverSimplification
open YMMassGap.QuantumRigidity.SU2VMFPoincare
open YMMassGap.QuantumRigidity.Exact4DDecimationPush
open YMMassGap.QuantumRigidity.DoublePerfect4DDecimationPush
open YMMassGap.NonabelianRigidity

namespace YMMassGap.WeakCoupling.LoopAction

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma continuous_coord (k : Fin 4) : Continuous fun u : SU2 => u.1 k :=
  (continuous_apply k).comp continuous_subtypeVal

lemma continuous_pair (V : Fin 4 → ℝ) : Continuous fun u : SU2 => qdot u.1 V := by
  unfold qdot
  exact (((((continuous_coord 0).mul continuous_const).add ((continuous_coord 1).mul continuous_const)).add
    ((continuous_coord 2).mul continuous_const)).add ((continuous_coord 3).mul continuous_const))

lemma integrable_of_continuous {f : SU2 → ℝ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma weight_pos (V : Fin 4 → ℝ) : 0 < su2Z V :=
  integral_exp_pos (integrable_of_continuous (continuous_pair V).rexp)

lemma chord_nonneg (u w : SU2) : 0 ≤ su2ChordDist u w := Real.sqrt_nonneg _

lemma chord_self (u : SU2) : su2ChordDist u u = 0 := by
  unfold su2ChordDist su2ChordSq qnormSq qdot; simp

lemma chord_eq_zero {u w : SU2} (h : su2ChordDist u w = 0) : u = w := by
  unfold su2ChordDist su2ChordSq at h
  have h0 : qnormSq (u.1 - w.1) = 0 := (Real.sqrt_eq_zero (qnormSq_nonneg _)).mp h
  unfold qnormSq qdot at h0
  simp only [Pi.sub_apply] at h0
  have a := mul_self_nonneg (u.1 0 - w.1 0)
  have b := mul_self_nonneg (u.1 1 - w.1 1)
  have c := mul_self_nonneg (u.1 2 - w.1 2)
  have d := mul_self_nonneg (u.1 3 - w.1 3)
  have k0 : u.1 0 = w.1 0 := sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm (by linarith) a))
  have k1 : u.1 1 = w.1 1 := sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm (by linarith) b))
  have k2 : u.1 2 = w.1 2 := sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm (by linarith) c))
  have k3 : u.1 3 = w.1 3 := sub_eq_zero.mp (mul_self_eq_zero.mp (le_antisymm (by linarith) d))
  refine Subtype.ext (funext fun k => ?_)
  fin_cases k
  exacts [k0, k1, k2, k3]

lemma chord_le_two (u w : SU2) : su2ChordDist u w ≤ 2 := by
  unfold su2ChordDist su2ChordSq
  rw [Real.sqrt_le_iff]
  refine ⟨by norm_num, ?_⟩
  have hcs := qdot_sq_le u.1 w.1
  rw [qnormSq_su2, qnormSq_su2, mul_one] at hcs
  have hexp : qnormSq (u.1 - w.1) = qnormSq u.1 + qnormSq w.1 - 2 * qdot u.1 w.1 := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  rw [hexp, qnormSq_su2, qnormSq_su2]; nlinarith

lemma continuous_chord (u : SU2) : Continuous fun w : SU2 => su2ChordDist u w := by
  unfold su2ChordDist su2ChordSq qnormSq qdot
  have hc : ∀ k : Fin 4, Continuous fun w : SU2 => (u.1 k - w.1 k) * (u.1 k - w.1 k) := fun k =>
    (continuous_const.sub (continuous_coord k)).mul (continuous_const.sub (continuous_coord k))
  exact Real.continuous_sqrt.comp (((hc 0).add (hc 1)).add (hc 2) |>.add (hc 3))

def IsLip (F : (E → SU2) → ℝ) (v : E → ℝ) : Prop :=
  (∀ e, 0 ≤ v e) ∧ ∀ (U V : E → SU2) (e : E), (∀ x, x ≠ e → U x = V x) →
    |F U - F V| ≤ v e * su2ChordDist (U e) (V e)

lemma IsLip.sum {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsLip F v) (U V : E → SU2) :
    |F U - F V| ≤ ∑ e, v e * su2ChordDist (U e) (V e) := by
  have gen : ∀ (s : Finset E) (U' V' : E → SU2), (∀ e, e ∉ s → U' e = V' e) →
      |F U' - F V'| ≤ ∑ e ∈ s, v e * su2ChordDist (U' e) (V' e) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro U' V' h
      have : U' = V' := funext fun e => h e (Finset.notMem_empty e)
      simp [this]
    | insert a s ha ih =>
      intro U' V' h
      set W := Function.update U' a (V' a)
      have h1 : |F U' - F W| ≤ v a * su2ChordDist (U' a) (V' a) := by
        simpa [W] using hF.2 U' W a fun l hl => by simp [W, hl]
      have h2 := ih W V' fun e he => by
        by_cases hea : e = a
        · subst hea; simp [W]
        · simp [W, hea]; exact h e (by simp [hea, he])
      have h3 : ∑ e ∈ s, v e * su2ChordDist (W e) (V' e) = ∑ e ∈ s, v e * su2ChordDist (U' e) (V' e) :=
        Finset.sum_congr rfl fun e he => by
          have : e ≠ a := fun h' => ha (h' ▸ he)
          simp [W, this]
      rw [h3] at h2
      rw [Finset.sum_insert ha]
      calc |F U' - F V'| = |(F U' - F W) + (F W - F V')| := by ring_nf
        _ ≤ |F U' - F W| + |F W - F V'| := abs_add_le _ _
        _ ≤ _ := add_le_add h1 h2
  exact gen Finset.univ U V fun e h => absurd (Finset.mem_univ e) h

lemma IsLip.continuous {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsLip F v) : Continuous F := by
  rw [continuous_iff_continuousAt]
  intro U
  rw [Metric.continuousAt_iff]
  intro ε hε
  set g : (E → SU2) → ℝ := fun V => ∑ e, v e * su2ChordDist (U e) (V e)
  have hg : Continuous g := continuous_finsetSum _ fun e _ =>
    continuous_const.mul ((continuous_chord (U e)).comp (continuous_apply e))
  have h0 : g U = 0 := Finset.sum_eq_zero fun e _ => by rw [chord_self, mul_zero]
  have near : {V | g V < ε} ∈ 𝓝 U := (isOpen_lt hg continuous_const).mem_nhds (by simpa [h0] using hε)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp near
  refine ⟨δ, hδ, fun V hV => ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  exact (hF.sum U V).trans_lt (hball hV)

lemma continuous_update (e : E) : Continuous fun p : (E → SU2) × SU2 => Function.update p.1 e p.2 :=
  continuous_pi fun x => by
    by_cases hx : x = e
    · subst hx; simpa using continuous_snd
    · simp only [Function.update_of_ne hx]; exact (continuous_apply x).comp continuous_fst

lemma continuous_update_right (e : E) (U : E → SU2) : Continuous fun u : SU2 => Function.update U e u :=
  (continuous_update e).comp ((continuous_const (y := U)).prodMk continuous_id)

lemma continuous_average {f : (E → SU2) × SU2 → ℝ} (hf : Continuous f) :
    Continuous fun U : E → SU2 => ∫ u, f (U, u) ∂su2Haar := by
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hf.norm.continuousOn
  exact continuous_of_dominated
    (fun U => (hf.comp ((continuous_const (y := U)).prodMk continuous_id)).aestronglyMeasurable)
    (fun U => Eventually.of_forall fun u => hp (Set.mem_univ (U, u))) (integrable_const _)
    (Eventually.of_forall fun u => hf.comp (continuous_id.prodMk (continuous_const (y := u))))

lemma continuous_cond {S F : (E → SU2) → ℝ} (hS : Continuous S) (hF : Continuous F) (e : E) :
    Continuous (singleLinkCond S e F) := by
  unfold singleLinkCond singleLinkZ
  have hw := (hS.comp (continuous_update e)).rexp
  have hne : ∀ U : E → SU2, (∫ u : SU2, Real.exp (S (Function.update U e u)) ∂su2Haar) ≠ 0 := fun U =>
    (integral_exp_pos (integrable_of_continuous (hS.comp (continuous_update_right e U)).rexp)).ne'
  exact ((continuous_average hw).inv₀ hne).mul (continuous_average ((hF.comp (continuous_update e)).mul hw))

lemma isOpenPos : (piHaar E).IsOpenPosMeasure := by
  constructor
  intro U hU hne
  obtain ⟨f, hf⟩ := hne
  obtain ⟨I, t, ht, hsub⟩ := isOpen_pi_iff.mp hU f hf
  have inside : Set.univ.pi (fun i : E => if i ∈ I then t i else Set.univ) ⊆ U := by
    intro g hg
    refine hsub fun i hi => ?_
    have := hg i (Set.mem_univ i)
    simpa only [Finset.mem_coe.mp hi, ↓reduceIte] using this
  have pos : piHaar E (Set.univ.pi (fun i : E => if i ∈ I then t i else Set.univ)) ≠ 0 := by
    unfold piHaar
    rw [Measure.pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    split_ifs with hi
    · exact (ht i hi).1.measure_ne_zero su2Haar ⟨f i, (ht i hi).2⟩
    · simp
  exact fun h0 => pos (le_antisymm ((measure_mono inside).trans h0.le) bot_le)

structure Action (E : Type*) where
  val : (E → SU2) → ℝ
  continuous : Continuous val

lemma Action.measurable (S : Action E) : Measurable S.val := S.continuous.measurable

lemma bounded_of_continuous {F : (E → SU2) → ℝ} (hF : Continuous F) : ∃ M : ℝ, ∀ U, |F U| ≤ M := by
  obtain ⟨U0, _, h⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hF.abs.continuousOn
  exact ⟨|F U0|, fun U => h (Set.mem_univ U)⟩

lemma Action.bounded (S : Action E) : ∃ M : ℝ, ∀ U, |S.val U| ≤ M := bounded_of_continuous S.continuous

structure LinearInLinks (S : (E → SU2) → ℝ) (A : E → (E → SU2) → Fin 4 → ℝ) (a : E → E → ℝ) : Prop where
  split : ∀ e U, ∃ r : ℝ, ∀ u : SU2, S (Function.update U e u) = qdot u.1 (A e U) + r
  move : ∀ e d (U V : E → SU2), (∀ x, x ≠ d → U x = V x) →
    Real.sqrt (qnormSq (A e U - A e V)) ≤ a e d * su2ChordDist (U d) (V d)
  nonneg : ∀ e d, 0 ≤ a e d
  symm : ∀ e d, a e d = a d e
  diag : ∀ e, a e e = 0

variable {S : Action E} {A : E → (E → SU2) → Fin 4 → ℝ} {a : E → E → ℝ}

lemma cond_eq (h : LinearInLinks S.val A a) (e : E) (F : (E → SU2) → ℝ) (U : E → SU2) :
    singleLinkCond S.val e F U = su2Expect (A e U) fun u => F (Function.update U e u) := by
  obtain ⟨r, hr⟩ := h.split e U
  unfold singleLinkCond singleLinkZ su2Expect su2Z
  have hexp : ∀ u : SU2, Real.exp (S.val (Function.update U e u)) = Real.exp r * Real.exp (qdot u.1 (A e U)) :=
    fun u => by rw [hr u, add_comm, Real.exp_add]
  have hn : (fun u : SU2 => F (Function.update U e u) * Real.exp (S.val (Function.update U e u))) =
      fun u => Real.exp r * (F (Function.update U e u) * Real.exp (qdot u.1 (A e U))) :=
    funext fun u => by rw [hexp u]; ring
  simp_rw [hexp]
  rw [show (fun u : SU2 => F (Function.update U e u) * (Real.exp r * Real.exp (qdot u.1 (A e U)))) =
    fun u => Real.exp r * (F (Function.update U e u) * Real.exp (qdot u.1 (A e U))) from funext fun u => by ring,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, mul_inv, div_eq_inv_mul]
  field_simp

theorem cond_isLip (h : LinearInLinks S.val A a) {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsLip F v) (e : E) :
    IsLip (singleLinkCond S.val e F) (dobrushinUpdate (fun e d => a e d / 4) e v) := by
  have hc := hF.continuous
  refine ⟨fun d => ?_, fun U V d hUV => ?_⟩
  · unfold dobrushinUpdate
    split_ifs
    · exact le_rfl
    · exact add_nonneg (hF.1 d) (mul_nonneg (div_nonneg (h.nonneg e d) (by norm_num)) (hF.1 e))
  unfold dobrushinUpdate
  by_cases hd : d = e
  · subst hd
    have : ∀ u : SU2, Function.update U d u = Function.update V d u := fun u => by
      funext x
      by_cases hx : x = d
      · subst hx; simp
      · simp [Function.update, hx, hUV x hx]
    unfold singleLinkCond singleLinkZ
    simp_rw [this]; simp
  simp only [hd, ↓reduceIte]
  rw [cond_eq h, cond_eq h]
  set fU : SU2 → ℝ := fun u => F (Function.update U e u)
  set fV : SU2 → ℝ := fun u => F (Function.update V e u)
  have cU : Continuous fU := hc.comp (continuous_update_right e U)
  have cV : Continuous fV := hc.comp (continuous_update_right e V)
  have first : |su2Expect (A e U) fU - su2Expect (A e U) fV| ≤ v d * su2ChordDist (U d) (V d) := by
    have hZ := weight_pos (A e U)
    have hw := (continuous_pair (A e U)).rexp
    have iU : Integrable (fun u : SU2 => fU u * Real.exp (qdot u.1 (A e U))) su2Haar :=
      integrable_of_continuous (cU.mul hw)
    have iV : Integrable (fun u : SU2 => fV u * Real.exp (qdot u.1 (A e U))) su2Haar :=
      integrable_of_continuous (cV.mul hw)
    unfold su2Expect
    rw [← sub_div, abs_div, abs_of_pos hZ, div_le_iff₀ hZ, ← integral_sub iU iV]
    calc |∫ u : SU2, (fU u * Real.exp (qdot u.1 (A e U)) - fV u * Real.exp (qdot u.1 (A e U))) ∂su2Haar|
        ≤ ∫ u : SU2, |fU u * Real.exp (qdot u.1 (A e U)) - fV u * Real.exp (qdot u.1 (A e U))| ∂su2Haar :=
          abs_integral_le_integral_abs
      _ ≤ ∫ u : SU2, v d * su2ChordDist (U d) (V d) * Real.exp (qdot u.1 (A e U)) ∂su2Haar := by
          refine integral_mono (integrable_of_continuous ((cU.mul hw).sub (cV.mul hw)).abs)
            (integrable_of_continuous (continuous_const.mul hw)) fun u => ?_
          dsimp only
          rw [← sub_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have := hF.2 (Function.update U e u) (Function.update V e u) d fun x hx => by
            by_cases hxe : x = e
            · subst hxe; simp
            · simp [Function.update, hxe, hUV x hx]
          simpa [Function.update, hd] using this
      _ = _ := by rw [MeasureTheory.integral_const_mul]; rfl
  have lip : ∀ u w : SU2, |fV u - fV w| ≤ v e * su2ChordDist u w := fun u w => by
    have := hF.2 (Function.update V e u) (Function.update V e w) e fun x hx => by simp [Function.update, hx]
    simpa [Function.update] using this
  have second : |su2Expect (A e U) fV - su2Expect (A e V) fV| ≤ a e d / 4 * v e * su2ChordDist (U d) (V d) :=
    calc |su2Expect (A e U) fV - su2Expect (A e V) fV|
        ≤ (1 / 4 : ℝ) * v e * Real.sqrt (qnormSq (A e U - A e V)) :=
          FrontierVerified.su2_boltzmann_chordal_w1_quarter_scaled (A e V) (A e U) (hF.1 e) lip
      _ ≤ (1 / 4 : ℝ) * v e * (a e d * su2ChordDist (U d) (V d)) :=
          mul_le_mul_of_nonneg_left (h.move e d U V hUV) (mul_nonneg (by norm_num) (hF.1 e))
      _ = _ := by ring
  calc |su2Expect (A e U) fU - su2Expect (A e V) fV|
      = |(su2Expect (A e U) fU - su2Expect (A e U) fV) + (su2Expect (A e U) fV - su2Expect (A e V) fV)| := by
        ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add first second
    _ = _ := by ring

@[ext]
structure LipFun (S : Action E) where
  toFun : (E → SU2) → ℝ
  isLip : ∃ v : E → ℝ, IsLip toFun v

namespace LipFun

lemma continuous (F : LipFun S) : Continuous F.toFun := let ⟨_, h⟩ := F.isLip; h.continuous

lemma bounded (F : LipFun S) : ∃ M : ℝ, ∀ U, |F.toFun U| ≤ M := bounded_of_continuous F.continuous

instance : Zero (LipFun S) := ⟨⟨fun _ => 0, fun _ => 0, fun _ => le_rfl, fun _ _ _ _ => by simp⟩⟩

instance : Add (LipFun S) := ⟨fun F G => ⟨fun U => F.toFun U + G.toFun U, by
  obtain ⟨v, hv⟩ := F.isLip
  obtain ⟨w, hw⟩ := G.isLip
  refine ⟨fun e => v e + w e, fun e => add_nonneg (hv.1 e) (hw.1 e), fun U V e h => ?_⟩
  calc |F.toFun U + G.toFun U - (F.toFun V + G.toFun V)|
      = |(F.toFun U - F.toFun V) + (G.toFun U - G.toFun V)| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add (hv.2 U V e h) (hw.2 U V e h)
    _ = _ := by ring⟩⟩

instance : SMul ℝ (LipFun S) := ⟨fun c F => ⟨fun U => c * F.toFun U, by
  obtain ⟨v, hv⟩ := F.isLip
  refine ⟨fun e => |c| * v e, fun e => mul_nonneg (abs_nonneg _) (hv.1 e), fun U V e h => ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.2 U V e h) (abs_nonneg _)⟩⟩

instance : Neg (LipFun S) := ⟨fun F => (-1 : ℝ) • F⟩

instance : Sub (LipFun S) := ⟨fun F G => F + -G⟩

@[simp] lemma zero_apply (U : E → SU2) : (0 : LipFun S).toFun U = 0 := rfl
@[simp] lemma add_apply (F G : LipFun S) (U : E → SU2) : (F + G).toFun U = F.toFun U + G.toFun U := rfl
@[simp] lemma smul_apply (c : ℝ) (F : LipFun S) (U : E → SU2) : (c • F).toFun U = c * F.toFun U := rfl
@[simp] lemma neg_apply (F : LipFun S) (U : E → SU2) : (-F).toFun U = -F.toFun U := by
  change (-1 : ℝ) * F.toFun U = _; ring
@[simp] lemma sub_apply (F G : LipFun S) (U : E → SU2) : (F - G).toFun U = F.toFun U - G.toFun U := by
  change F.toFun U + (-G).toFun U = _; rw [neg_apply]; ring

instance : AddCommGroup (LipFun S) where
  add_assoc F G H := by ext U; simp [add_assoc]
  zero_add F := by ext U; simp
  add_zero F := by ext U; simp
  add_comm F G := by ext U; simp [add_comm]
  neg_add_cancel F := by ext U; simp
  sub_eq_add_neg F G := by ext U; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℝ (LipFun S) where
  one_smul F := by ext U; simp
  mul_smul c d F := by ext U; simp [mul_assoc]
  smul_zero c := by ext U; simp
  smul_add c F G := by ext U; simp [mul_add]
  add_smul c d F := by ext U; simp [add_mul]
  zero_smul F := by ext U; simp

lemma mul_bounded (F G : LipFun S) : ∃ M : ℝ, ∀ U, |F.toFun U * G.toFun U| ≤ M :=
  bounded_of_continuous (F.continuous.mul G.continuous)

@[instance_reducible]
def core (S : Action E) : InnerProductSpace.Core ℝ (LipFun S) where
  inner F G := gibbsExpect S.val fun U => F.toFun U * G.toFun U
  conj_inner_symm F G := by simp only [RCLike.conj_to_real, mul_comm]
  re_inner_nonneg F := by
    simp only [RCLike.re_to_real]
    unfold gibbsExpect
    exact mul_nonneg (inv_nonneg.mpr (gibbsPartition_pos S.measurable S.bounded).le)
      (integral_nonneg fun U => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
  add_left F G H := by
    have : (fun U => (F + G).toFun U * H.toFun U) = fun U => F.toFun U * H.toFun U + G.toFun U * H.toFun U :=
      funext fun U => add_mul _ _ _
    change gibbsExpect S.val (fun U => (F + G).toFun U * H.toFun U) = _
    rw [this]
    exact gibbsExpect_add S.measurable S.bounded (F.continuous.mul H.continuous).measurable (mul_bounded F H)
      (G.continuous.mul H.continuous).measurable (mul_bounded G H)
  smul_left F G c := by
    have : (fun U => (c • F).toFun U * G.toFun U) = fun U => c * (F.toFun U * G.toFun U) :=
      funext fun U => mul_assoc c _ _
    change gibbsExpect S.val (fun U => (c • F).toFun U * G.toFun U) = _
    rw [this]
    exact gibbsExpect_const_mul c
  definite F hF := by
    change gibbsExpect S.val (fun U => F.toFun U * F.toFun U) = 0 at hF
    unfold gibbsExpect at hF
    have zero : ∫ U, F.toFun U * F.toFun U * gibbsWeight S.val U ∂piHaar E = 0 :=
      (mul_eq_zero.mp hF).resolve_left (inv_ne_zero (gibbsPartition_pos S.measurable S.bounded).ne')
    have cont : Continuous fun U => F.toFun U * F.toFun U * gibbsWeight S.val U :=
      (F.continuous.mul F.continuous).mul S.continuous.rexp
    have nonneg : ∀ U, 0 ≤ F.toFun U * F.toFun U * gibbsWeight S.val U := fun U =>
      mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le
    have : (piHaar E).IsOpenPosMeasure := isOpenPos
    have ae := (integral_eq_zero_iff_of_nonneg nonneg
      (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp zero
    have all := (cont.ae_eq_iff_eq (piHaar E) continuous_const).mp ae
    ext U
    exact mul_self_eq_zero.mp ((mul_eq_zero.mp (congrFun all U)).resolve_right (Real.exp_pos _).ne')

instance : NormedAddCommGroup (LipFun S) := (core S).toNormedAddCommGroup

instance : InnerProductSpace ℝ (LipFun S) := InnerProductSpace.ofCore (core S).toCore

lemma inner_eq (F G : LipFun S) : ⟪F, G⟫ = gibbsExpect S.val fun U => F.toFun U * G.toFun U := rfl

lemma norm_sq_eq (F : LipFun S) : ‖F‖ ^ 2 = gibbsExpect S.val fun U => F.toFun U ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq]
  congr 1; funext U; ring

def vac : LipFun S := ⟨fun _ => 1, fun _ => 0, fun _ => le_rfl, fun _ _ _ _ => by simp⟩

def lip (e : E) (F : LipFun S) : ℝ :=
  sInf {c : ℝ | 0 ≤ c ∧ ∀ (U : E → SU2) (u w : SU2),
    |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ c * su2ChordDist u w}

lemma lip_nonneg (e : E) (F : LipFun S) : 0 ≤ lip e F := Real.sInf_nonneg fun _ h => h.1

lemma lip_le (e : E) (F : LipFun S) {c : ℝ} (hc : 0 ≤ c) (h : ∀ (U : E → SU2) (u w : SU2),
    |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ c * su2ChordDist u w) : lip e F ≤ c :=
  csInf_le ⟨0, fun _ h => h.1⟩ ⟨hc, h⟩

lemma sub_le_lip (e : E) (F : LipFun S) (U : E → SU2) (u w : SU2) :
    |F.toFun (Function.update U e u) - F.toFun (Function.update U e w)| ≤ lip e F * su2ChordDist u w := by
  by_cases h : u = w
  · subst h; simp [chord_self]
  have pos : 0 < su2ChordDist u w := lt_of_le_of_ne (chord_nonneg u w) fun h' => h (chord_eq_zero h'.symm)
  rw [← div_le_iff₀ pos]
  obtain ⟨v, hv⟩ := F.isLip
  refine le_csInf ⟨v e, hv.1 e, fun U u w => ?_⟩ fun c hc => (div_le_iff₀ pos).mpr (hc.2 U u w)
  simpa [Function.update] using hv.2 (Function.update U e u) (Function.update U e w) e fun l hl => by
    simp [Function.update, hl]

lemma isLip_lip (F : LipFun S) : IsLip F.toFun fun e => lip e F := by
  refine ⟨fun e => lip_nonneg e F, fun U V e hUV => ?_⟩
  have hV : Function.update U e (V e) = V := by
    funext l
    by_cases hl : l = e
    · subst hl; simp
    · simp [Function.update, hl, hUV l hl]
  simpa [Function.update_eq_self, hV] using sub_le_lip e F U (U e) (V e)

def cond (h : LinearInLinks S.val A a) (e : E) : LipFun S →ₗ[ℝ] LipFun S where
  toFun F := ⟨singleLinkCond S.val e F.toFun, _, cond_isLip h (isLip_lip F) e⟩
  map_add' F G := by
    ext U
    have hw := (S.continuous.comp (continuous_update_right e U)).rexp
    have iF : Integrable (fun u : SU2 => F.toFun (Function.update U e u) *
        Real.exp (S.val (Function.update U e u))) su2Haar :=
      integrable_of_continuous ((F.continuous.comp (continuous_update_right e U)).mul hw)
    have iG : Integrable (fun u : SU2 => G.toFun (Function.update U e u) *
        Real.exp (S.val (Function.update U e u))) su2Haar :=
      integrable_of_continuous ((G.continuous.comp (continuous_update_right e U)).mul hw)
    change singleLinkCond S.val e (F + G).toFun U = singleLinkCond S.val e F.toFun U + singleLinkCond S.val e G.toFun U
    unfold singleLinkCond
    rw [← mul_add, ← integral_add iF iG]
    congr 2; funext u; exact add_mul _ _ _
  map_smul' c F := by
    ext U
    change singleLinkCond S.val e (c • F).toFun U = c * singleLinkCond S.val e F.toFun U
    unfold singleLinkCond
    rw [show (fun u : SU2 => (c • F).toFun (Function.update U e u) * Real.exp (S.val (Function.update U e u))) =
      fun u => c * (F.toFun (Function.update U e u) * Real.exp (S.val (Function.update U e u))) from
      funext fun u => mul_assoc c _ _, MeasureTheory.integral_const_mul]
    ring

lemma cond_apply (h : LinearInLinks S.val A a) (e : E) (F : LipFun S) (U : E → SU2) :
    (cond h e F).toFun U = singleLinkCond S.val e F.toFun U := rfl

end LipFun

open LipFun

def system (h : LinearInLinks S.val A a) : GlauberW1System E (LipFun S) where
  vac := vac
  vac_norm := by
    have : ‖(vac : LipFun S)‖ ^ 2 = 1 := by
      rw [norm_sq_eq]
      simpa [vac] using gibbsExpect_const S.measurable S.bounded (1 : ℝ)
    nlinarith [norm_nonneg (vac : LipFun S)]
  cond := cond h
  cond_vac e := by
    ext U
    change (singleLinkZ S.val e U)⁻¹ * ∫ u, (1 : ℝ) * Real.exp (S.val (Function.update U e u)) ∂su2Haar = 1
    simp_rw [one_mul]
    exact inv_mul_cancel₀ (singleLinkZ_pos S.measurable S.bounded e U).ne'
  cond_symm e F G := by
    rw [inner_eq, inner_eq]
    have one : gibbsExpect S.val (fun U => (cond h e F).toFun U * G.toFun U) =
        gibbsExpect S.val fun U => (cond h e G).toFun U * (cond h e F).toFun U := by
      rw [show (fun U => (cond h e F).toFun U * G.toFun U) = fun U => G.toFun U * (cond h e F).toFun U from
        funext fun U => mul_comm _ _]
      exact (gibbsExpect_singleLinkCond_mul S.measurable S.bounded G.continuous.measurable G.bounded
        (cond h e F).continuous.measurable (cond h e F).bounded e
        fun U u => singleLinkCond_update_indep _ _ _ _ _).symm
    have two : gibbsExpect S.val (fun U => F.toFun U * (cond h e G).toFun U) =
        gibbsExpect S.val fun U => (cond h e F).toFun U * (cond h e G).toFun U :=
      (gibbsExpect_singleLinkCond_mul S.measurable S.bounded F.continuous.measurable F.bounded
        (cond h e G).continuous.measurable (cond h e G).bounded e
        fun U u => singleLinkCond_update_indep _ _ _ _ _).symm
    rw [one, two]
    congr 1; funext U; ring
  cond_idem e F := by
    ext U
    change singleLinkCond S.val e (singleLinkCond S.val e F.toFun) U = singleLinkCond S.val e F.toFun U
    conv_lhs => rw [singleLinkCond]
    simp_rw [singleLinkCond_update_indep]
    rw [MeasureTheory.integral_const_mul]
    have hZ := singleLinkZ_pos S.measurable S.bounded e U
    change (singleLinkZ S.val e U)⁻¹ * (singleLinkCond S.val e F.toFun U * singleLinkZ S.val e U) = _
    field_simp [hZ.ne']
  gNorm e F := Real.sqrt (3 * ‖F - cond h e F‖ ^ 2)
  gNorm_nonneg e F := Real.sqrt_nonneg _
  ρ := 3
  ρ_pos := by norm_num
  cond_poincare e F := by
    rw [Real.sq_sqrt (by positivity)]; ring_nf; exact le_rfl
  lip := lip
  lip_nonneg := lip_nonneg
  lip_add e F G := lip_le e (F + G) (add_nonneg (lip_nonneg e F) (lip_nonneg e G)) fun U u w => by
    simp only [LipFun.add_apply]
    calc _ = |(F.toFun (Function.update U e u) - F.toFun (Function.update U e w)) +
          (G.toFun (Function.update U e u) - G.toFun (Function.update U e w))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add (sub_le_lip e F U u w) (sub_le_lip e G U u w)
      _ = _ := by ring
  lip_smul e {c} hc F := lip_le e (c • F) (mul_nonneg hc (lip_nonneg e F)) fun U u w => by
    simp only [LipFun.smul_apply]
    rw [← mul_sub, abs_mul, abs_of_nonneg hc, mul_assoc]
    exact mul_le_mul_of_nonneg_left (sub_le_lip e F U u w) hc
  lip_sub_vac e F c := by
    unfold lip
    congr 1; ext b
    refine and_congr_right fun _ => forall₃_congr fun U u w => ?_
    simp only [LipFun.sub_apply, LipFun.smul_apply]
    rw [show F.toFun (Function.update U e u) - c * (vac : LipFun S).toFun (Function.update U e u) -
      (F.toFun (Function.update U e w) - c * (vac : LipFun S).toFun (Function.update U e w)) =
      F.toFun (Function.update U e u) - F.toFun (Function.update U e w) by simp only [vac]; ring]
  gNorm_le_lip e F := by
    refine Real.sqrt_le_iff.mpr ⟨lip_nonneg e F, ?_⟩
    rw [norm_sq_eq]
    set D : LipFun S := F - cond h e F
    have cD : Continuous fun U => D.toFun U ^ 2 := D.continuous.pow 2
    have point : ∀ U, singleLinkCond S.val e (fun V => D.toFun V ^ 2) U ≤ (1 / 3 : ℝ) * lip e F ^ 2 := fun U => by
      rw [cond_eq h]
      have : su2Expect (A e U) (fun u => D.toFun (Function.update U e u) ^ 2) =
          su2Var (A e U) fun u => F.toFun (Function.update U e u) := by
        unfold su2Var
        congr 1; funext u
        change (F - cond h e F).toFun (Function.update U e u) ^ 2 = _
        rw [LipFun.sub_apply, cond_apply, singleLinkCond_update_indep, cond_eq h]
      rw [this]
      exact su2_vmf_poincare_three_lip_scaled _ (lip_nonneg e F) fun u w => sub_le_lip e F U u w
    have total : gibbsExpect S.val (fun U => D.toFun U ^ 2) ≤ (1 / 3 : ℝ) * lip e F ^ 2 := by
      rw [← gibbsExpect_singleLinkCond S.measurable S.bounded cD.measurable (bounded_of_continuous cD) e,
        ← gibbsExpect_const S.measurable S.bounded ((1 / 3 : ℝ) * lip e F ^ 2)]
      unfold gibbsExpect
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (gibbsPartition_pos S.measurable S.bounded).le)
      exact integral_mono
        (((continuous_cond S.continuous cD e).mul S.continuous.rexp).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul S.continuous.rexp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun U => mul_le_mul_of_nonneg_right (point U) (Real.exp_pos _).le
    linarith
  C e d := a e d / 4
  C_nonneg e d := div_nonneg (h.nonneg e d) (by norm_num)
  C_diag e := by rw [h.diag, zero_div]
  C_symm e d := by rw [h.symm]
  cond_lip_self e F := by
    refine le_antisymm (lip_le e _ le_rfl fun U u w => ?_) (lip_nonneg _ _)
    rw [cond_apply, cond_apply, singleLinkCond_update_indep, singleLinkCond_update_indep, sub_self, abs_zero, zero_mul]
  cond_lip_other e d F hde := by
    refine lip_le d _ (add_nonneg (lip_nonneg d F) (mul_nonneg (div_nonneg (h.nonneg e d) (by norm_num))
      (lip_nonneg e F))) fun U u w => ?_
    have := (cond_isLip h (isLip_lip F) e).2 (Function.update U d u) (Function.update U d w) d fun l hl => by
      simp [Function.update, hl]
    simpa [dobrushinUpdate, hde, Function.update, cond_apply] using this
  finLip := by
    refine ⟨2, by norm_num, fun F hF => ?_⟩
    have mean : gibbsExpect S.val F.toFun = 0 := by
      rw [inner_eq] at hF
      simpa [vac] using hF
    have osc : ∀ U V, |F.toFun U - F.toFun V| ≤ 2 * ∑ e, lip e F := fun U V =>
      calc |F.toFun U - F.toFun V| ≤ ∑ e, lip e F * su2ChordDist (U e) (V e) := (isLip_lip F).sum U V
        _ ≤ ∑ e, lip e F * 2 := Finset.sum_le_sum fun e _ =>
            mul_le_mul_of_nonneg_left (chord_le_two _ _) (lip_nonneg e F)
        _ = _ := by rw [← Finset.sum_mul, mul_comm]
    have small : ∀ U, |F.toFun U| ≤ 2 * ∑ e, lip e F := fun U => by
      have := gibbsExpect_sub_le_of_osc S.measurable S.bounded F.continuous.measurable F.bounded osc U
      rwa [mean, sub_zero] at this
    set B : ℝ := 2 * ∑ e, lip e F
    have hB : 0 ≤ B := mul_nonneg (by norm_num) (Finset.sum_nonneg fun e _ => lip_nonneg e F)
    have : ‖F‖ ^ 2 ≤ B ^ 2 := by
      rw [norm_sq_eq]
      refine (le_abs_self _).trans (abs_gibbsExpect_le S.measurable S.bounded (F.continuous.pow 2).measurable
        fun U => ?_)
      change |F.toFun U ^ 2| ≤ B ^ 2
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (small U) 2
    nlinarith [norm_nonneg F]

theorem variance_le [Nonempty E] (h : LinearInLinks S.val A a) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (row : ∀ e, ∑ d, a e d ≤ 4 * γ) {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsLip F v) :
    gibbsExpect S.val (fun U => (F U - gibbsExpect S.val F) ^ 2) ≤
      1 / (1 - γ) * ∑ e, gibbsExpect S.val fun U => (F U - singleLinkCond S.val e F U) ^ 2 := by
  set x : LipFun S := ⟨F, v, hF⟩
  have main := (system h).glauber_w1_poincare_uniform (v := fun _ => 1) (γ := γ) (fun _ => one_pos) h0 h1
    (fun e => by
      have := row e
      change ∑ d, a e d / 4 * 1 ≤ γ * 1
      simp only [mul_one]
      rw [← Finset.sum_div]; linarith) x
  have left : (system h).var x = gibbsExpect S.val fun U => (F U - gibbsExpect S.val F) ^ 2 := by
    change ‖x - ⟪x, (vac : LipFun S)⟫ • (vac : LipFun S)‖ ^ 2 = _
    rw [norm_sq_eq]
    congr 1; funext U
    have : ⟪x, (vac : LipFun S)⟫ = gibbsExpect S.val F := by
      rw [inner_eq]; congr 1; funext V; exact mul_one _
    rw [LipFun.sub_apply, LipFun.smul_apply, this]
    change (F U - gibbsExpect S.val F * 1) ^ 2 = _
    rw [mul_one]
  have right : ∀ e, ((system h).gNorm e x) ^ 2 =
      3 * gibbsExpect S.val fun U => (F U - singleLinkCond S.val e F U) ^ 2 := fun e => by
    change Real.sqrt (3 * ‖x - cond h e x‖ ^ 2) ^ 2 = _
    rw [Real.sq_sqrt (by positivity), norm_sq_eq]
    congr 2; funext U; rw [LipFun.sub_apply]; rfl
  rw [left] at main
  refine main.trans (le_of_eq ?_)
  simp_rw [right]
  rw [← Finset.mul_sum]
  change 1 / (3 * (1 - γ)) * _ = _
  have : 1 - γ ≠ 0 := by linarith
  field_simp

lemma pair_eq (u v : SU2) : qdot u.1 v.1 = SU2.normTrace (u * v⁻¹) := qdot_su2_eq_normTrace_mul_inv u v

lemma chord_eq (u w : SU2) : su2ChordDist u w = Real.sqrt (2 - 2 * SU2.normTrace (u * w⁻¹)) := by
  unfold su2ChordDist su2ChordSq
  have : qnormSq (u.1 - w.1) = qnormSq u.1 + qnormSq w.1 - 2 * qdot u.1 w.1 := by
    unfold qnormSq qdot; simp only [Pi.sub_apply]; ring
  rw [this, qnormSq_su2, qnormSq_su2, pair_eq]; norm_num

lemma chord_mul_left (g u w : SU2) : su2ChordDist (g * u) (g * w) = su2ChordDist u w := by
  rw [chord_eq, chord_eq, show g * u * (g * w)⁻¹ = g * (u * w⁻¹ * g⁻¹) by group, SU2.normTrace_mul_comm,
    inv_mul_cancel_right]

lemma chord_mul_right (g u w : SU2) : su2ChordDist (u * g) (w * g) = su2ChordDist u w := by
  rw [chord_eq, chord_eq, show u * g * (w * g)⁻¹ = u * w⁻¹ by group]

lemma chord_inv (u w : SU2) : su2ChordDist u⁻¹ w⁻¹ = su2ChordDist u w := by
  rw [chord_eq, chord_eq, inv_inv, SU2.normTrace_mul_comm, ← SU2.normTrace_inv, mul_inv_rev, inv_inv]

lemma length_eq (v : Fin 4 → ℝ) : Real.sqrt (qnormSq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 4))‖ := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp only [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  unfold qnormSq qdot; ring

lemma length_sum_le {I : Type*} (s : Finset I) (v : I → Fin 4 → ℝ) :
    Real.sqrt (qnormSq (∑ i ∈ s, v i)) ≤ ∑ i ∈ s, Real.sqrt (qnormSq (v i)) := by
  simp only [length_eq]
  rw [WithLp.toLp_sum]
  exact norm_sum_le _ _

lemma length_smul (c : ℝ) (v : Fin 4 → ℝ) : Real.sqrt (qnormSq (c • v)) = |c| * Real.sqrt (qnormSq v) := by
  simp only [length_eq]
  rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma length_zero : Real.sqrt (qnormSq (0 : Fin 4 → ℝ)) = 0 := by unfold qnormSq qdot; simp

def step (x : E × Bool) (U : E → SU2) : SU2 := if x.2 then U x.1 else (U x.1)⁻¹

def hol : List (E × Bool) → (E → SU2) → SU2
  | [], _ => 1
  | x :: w, U => step x U * hol w U

lemma hol_append (w z : List (E × Bool)) (U : E → SU2) : hol (w ++ z) U = hol w U * hol z U := by
  induction w with
  | nil => simp [hol]
  | cons x w ih => simp [hol, ih, mul_assoc]

lemma hol_congr {w : List (E × Bool)} {U V : E → SU2} (h : ∀ x ∈ w.map Prod.fst, U x = V x) : hol w U = hol w V := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx : U x.1 = V x.1 := h x.1 (by simp)
    simp only [hol, step, hx]
    rw [ih fun y hy => h y (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hy)]

lemma hol_update {w : List (E × Bool)} {e : E} (h : e ∉ w.map Prod.fst) (U : E → SU2) (u : SU2) :
    hol w (Function.update U e u) = hol w U :=
  hol_congr fun x hx => Function.update_of_ne (fun hxe : x = e => h (hxe ▸ hx)) u U

lemma continuous_hol (w : List (E × Bool)) : Continuous (hol w) := by
  induction w with
  | nil => exact continuous_const
  | cons x w ih =>
    refine Continuous.mul ?_ ih
    unfold step
    split_ifs
    · exact continuous_apply x.1
    · exact (continuous_apply x.1).inv

lemma chord_step (x : E × Bool) (U V : E → SU2) : su2ChordDist (step x U) (step x V) = su2ChordDist (U x.1) (V x.1) := by
  unfold step
  split_ifs
  · rfl
  · exact chord_inv _ _

lemma split_word {w : List (E × Bool)} {e : E} (h : e ∈ w.map Prod.fst) : ∃ l b r, w = l ++ (e, b) :: r := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
  obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
  exact ⟨l, x.2, r, rfl⟩

lemma chord_hol {w : List (E × Bool)} (nodup : (w.map Prod.fst).Nodup) {d : E} {U V : E → SU2}
    (h : ∀ x, x ≠ d → U x = V x) :
    su2ChordDist (hol w U) (hol w V) ≤ (if d ∈ w.map Prod.fst then 1 else 0) * su2ChordDist (U d) (V d) := by
  split_ifs with hd
  · obtain ⟨l, b, r, rfl⟩ := split_word hd
    simp only [List.map_append, List.map_cons] at nodup
    have hl : ∀ x ∈ l.map Prod.fst, U x = V x := fun x hx => h x fun hxd => by
      subst hxd; exact (List.nodup_append.mp nodup).2.2 x hx x (by simp) rfl
    have hr : ∀ x ∈ r.map Prod.fst, U x = V x := fun x hx => h x fun hxd => by
      subst hxd; exact (List.nodup_cons.mp (List.nodup_append.mp nodup).2.1).1 hx
    rw [hol_append, hol_append, hol_congr hl]
    simp only [hol]
    rw [hol_congr hr, chord_mul_left, chord_mul_right, chord_step, one_mul]
  · rw [hol_congr fun x hx => h x fun hxd => hd (hxd ▸ hx), chord_self, zero_mul]

def shared (w : List (E × Bool)) (e d : E) : ℝ :=
  if e ≠ d ∧ e ∈ w.map Prod.fst ∧ d ∈ w.map Prod.fst then 1 else 0

theorem loop_linear {w : List (E × Bool)} (nodup : (w.map Prod.fst).Nodup) :
    ∃ A, LinearInLinks (fun U => SU2.normTrace (hol w U)) A (shared w) := by
  have rest : ∀ e, ∃ R : (E → SU2) → SU2,
      (e ∈ w.map Prod.fst → ∀ U u, SU2.normTrace (hol w (Function.update U e u)) = qdot u.1 (R U).1) ∧
      ∀ d U V, (∀ x, x ≠ d → U x = V x) → su2ChordDist (R U) (R V) ≤ shared w e d * su2ChordDist (U d) (V d) := by
    intro e
    by_cases he : e ∈ w.map Prod.fst
    swap
    · refine ⟨fun _ => 1, fun h => absurd h he, fun d U V _ => ?_⟩
      rw [chord_self, shared, ite_eq_right fun h => he h.2.1, zero_mul]
    obtain ⟨l, b, r, rfl⟩ := split_word he
    have order : ((l ++ (e, b) :: r).map Prod.fst).Nodup := nodup
    simp only [List.map_append, List.map_cons] at nodup
    have parts := List.nodup_append.mp nodup
    have notl : e ∉ l.map Prod.fst := fun h => parts.2.2 e h e (by simp) rfl
    have notr : e ∉ r.map Prod.fst := (List.nodup_cons.mp parts.2.1).1
    have nod : ((r ++ l).map Prod.fst).Nodup := by
      rw [List.map_append]
      refine List.nodup_append.mpr ⟨(List.nodup_cons.mp parts.2.1).2, parts.1, fun x hx y hy hxy => ?_⟩
      exact parts.2.2 y hy x (List.mem_cons_of_mem _ hx) hxy.symm
    have bound : ∀ d (U V : E → SU2), (∀ x, x ≠ d → U x = V x) →
        su2ChordDist (hol (r ++ l) U) (hol (r ++ l) V) ≤ shared (l ++ (e, b) :: r) e d * su2ChordDist (U d) (V d) := by
      intro d U V h
      refine (chord_hol nod h).trans (mul_le_mul_of_nonneg_right ?_ (chord_nonneg _ _))
      unfold shared
      split_ifs with h1 h2 h2
      · exact le_rfl
      · refine absurd ⟨fun hed => ?_, he, ?_⟩ h2
        · subst hed
          rw [List.map_append, List.mem_append] at h1
          exact h1.elim notr notl
        · simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h1 ⊢
          tauto
      · exact zero_le_one
      · exact le_rfl
    have same : ∀ U u, hol l (Function.update U e u) = hol l U ∧ hol r (Function.update U e u) = hol r U := fun U u =>
      ⟨hol_update notl U u, hol_update notr U u⟩
    cases b
    · refine ⟨hol (r ++ l), fun _ U u => ?_, bound⟩
      rw [hol_append, hol_append]
      simp only [hol, step, Function.update_self, (same U u).1, (same U u).2, Bool.false_eq_true, ↓reduceIte]
      rw [SU2.normTrace_mul_comm, ← SU2.normTrace_inv, pair_eq,
        show (u⁻¹ * hol r U * hol l U)⁻¹ = (hol l U)⁻¹ * (hol r U)⁻¹ * u by group, SU2.normTrace_mul_comm]
      congr 1; group
    · refine ⟨fun U => (hol (r ++ l) U)⁻¹, fun _ U u => ?_, fun d U V h => by rw [chord_inv]; exact bound d U V h⟩
      rw [hol_append]
      simp only [hol, step, Function.update_self, (same U u).1, (same U u).2, ↓reduceIte]
      rw [SU2.normTrace_mul_comm, pair_eq, inv_inv, hol_append, mul_assoc]
  choose R hR using rest
  refine ⟨fun e U => if e ∈ w.map Prod.fst then (R e U).1 else 0, ⟨fun e U => ?_, fun e d U V h => ?_, ?_, ?_, ?_⟩⟩
  · by_cases he : e ∈ w.map Prod.fst
    · exact ⟨0, fun u => by simp only [ite_eq_left he, add_zero]; exact (hR e).1 he U u⟩
    · refine ⟨SU2.normTrace (hol w U), fun u => ?_⟩
      simp only [ite_eq_right he]
      rw [hol_update he]
      unfold qdot; simp
  · by_cases he : e ∈ w.map Prod.fst
    · simp only [ite_eq_left he]; exact (hR e).2 d U V h
    · simp only [ite_eq_right he, sub_zero, length_zero]
      exact mul_nonneg (by unfold shared; split_ifs <;> norm_num) (chord_nonneg _ _)
  · intro e d; unfold shared; split_ifs <;> norm_num
  · intro e d; unfold shared; congr 1; exact propext ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  · intro e; unfold shared; simp

def loopAction {I : Type*} [Fintype I] (w : I → List (E × Bool)) (c : I → ℝ) : Action E where
  val U := ∑ i, c i * SU2.normTrace (hol (w i) U)
  continuous := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_coord 0).comp (continuous_hol (w i)))

theorem loopAction_linear {I : Type*} [Fintype I] {w : I → List (E × Bool)} {c : I → ℝ}
    (nodup : ∀ i, ((w i).map Prod.fst).Nodup) :
    ∃ A, LinearInLinks (loopAction w c).val A fun e d => ∑ i, |c i| * shared (w i) e d := by
  choose A hA using fun i => loop_linear (nodup i)
  refine ⟨fun e U => ∑ i, c i • A i e U, ⟨fun e U => ?_, fun e d U V h => ?_, ?_, ?_, ?_⟩⟩
  · choose r hr using fun i => (hA i).split e U
    refine ⟨∑ i, c i * r i, fun u => ?_⟩
    change ∑ i, c i * SU2.normTrace (hol (w i) (Function.update U e u)) = _
    have lin : qdot u.1 (∑ i, c i • A i e U) = ∑ i, c i * qdot u.1 (A i e U) := by
      unfold qdot
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [lin, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [hr i u]; ring
  · rw [← Finset.sum_sub_distrib]
    refine (length_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_sub, length_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hA i).move e d U V h) (abs_nonneg _)
  · exact fun e d => Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) ((hA i).nonneg e d)
  · exact fun e d => Finset.sum_congr rfl fun i _ => by rw [(hA i).symm]
  · exact fun e => Finset.sum_eq_zero fun i _ => by rw [(hA i).diag, mul_zero]

lemma shared_sum {w : List (E × Bool)} (nodup : (w.map Prod.fst).Nodup) (e : E) :
    ∑ d, shared w e d = if e ∈ w.map Prod.fst then (w.length : ℝ) - 1 else 0 := by
  split_ifs with he
  · have : ∀ d, shared w e d = if d ∈ (w.map Prod.fst).toFinset.erase e then 1 else 0 := fun d => by
      unfold shared
      congr 1
      simp only [Finset.mem_erase, List.mem_toFinset]
      exact propext ⟨fun h => ⟨h.1.symm, h.2.2⟩, fun h => ⟨h.1.symm, he, h.2⟩⟩
    simp_rw [this]
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (List.mem_toFinset.mpr he), List.toFinset_card_of_nodup nodup, List.length_map]
    have : 1 ≤ w.length := by
      rw [← List.length_map (f := Prod.fst)]; exact List.length_pos_of_mem he
    push_cast [Nat.cast_sub this]; ring
  · exact Finset.sum_eq_zero fun d _ => by unfold shared; rw [ite_eq_right fun h => he h.2.1]

theorem loop_variance_le [Nonempty E] {I : Type*} [Fintype I] {w : I → List (E × Bool)} {c : I → ℝ}
    (nodup : ∀ i, ((w i).map Prod.fst).Nodup) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ < 1)
    (small : ∀ e, ∑ i, |c i| * (if e ∈ (w i).map Prod.fst then ((w i).length : ℝ) - 1 else 0) ≤ 4 * γ)
    {F : (E → SU2) → ℝ} {v : E → ℝ} (hF : IsLip F v) :
    gibbsExpect (loopAction w c).val (fun U => (F U - gibbsExpect (loopAction w c).val F) ^ 2) ≤
      1 / (1 - γ) * ∑ e, gibbsExpect (loopAction w c).val fun U =>
        (F U - singleLinkCond (loopAction w c).val e F U) ^ 2 := by
  obtain ⟨A, hA⟩ := loopAction_linear (w := w) (c := c) nodup
  refine variance_le hA h0 h1 (fun e => ?_) hF
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => ?_).le.trans (small e)
  rw [← Finset.mul_sum, shared_sum (nodup i)]

end YMMassGap.WeakCoupling.LoopAction
