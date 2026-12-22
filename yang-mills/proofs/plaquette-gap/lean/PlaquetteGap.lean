module

public import MassGap.VolumeGap.LocalGap
public import MassGap.VolumeGap.StrongCoupling
public import MassGap.WeakCoupling.LoopActionGap
public import StrongCouplingGap.TemporalGauge

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap YMMassGap.VolumeGap.LocalGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open YMMassGap.WeakCoupling.LoopAction (continuous_cond bounded_of_continuous)
open Results.YMLiteral4DSU2

namespace Results.YMPlaquetteGap

section Conditioning

variable {E : Type*} [Fintype E] [DecidableEq E]

abbrev Fun (E : Type*) := C(E → SU2, ℝ)

lemma bounded (F : Fun E) : ∃ M : ℝ, ∀ U, |F U| ≤ M := bounded_of_continuous F.continuous

lemma measurable (F : Fun E) : Measurable F := F.continuous.measurable

lemma expect_add (S F G : Fun E) :
    gibbsExpect S (fun U => F U + G U) = gibbsExpect S F + gibbsExpect S G :=
  gibbsExpect_add (measurable S) (bounded S) (measurable F) (bounded F) (measurable G) (bounded G)

def form (S : Fun E) : Fun E →ₗ[ℝ] Fun E →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun F G => gibbsExpect S fun U => F U * G U)
    (fun F F' G => (congrArg (gibbsExpect S) (funext fun U => add_mul (F U) (F' U) (G U))).trans
      (expect_add S (F * G) (F' * G)))
    (fun c F G => by
      rw [smul_eq_mul, ← gibbsExpect_const_mul]
      exact congrArg _ (funext fun U => mul_assoc _ _ _))
    (fun F G G' => (congrArg (gibbsExpect S) (funext fun U => mul_add (F U) (G U) (G' U))).trans
      (expect_add S (F * G) (F * G')))
    (fun c F G => by
      rw [smul_eq_mul, ← gibbsExpect_const_mul]
      exact congrArg _ (funext fun U => mul_left_comm _ _ _))

lemma form_apply (S F G : Fun E) : form S F G = gibbsExpect S fun U => F U * G U := rfl

lemma integrable_haar {f : SU2 → ℝ} (hf : Continuous f) : Integrable f su2Haar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma continuous_slice (F : Fun E) (e : E) (U : E → SU2) :
    Continuous fun u : SU2 => F (Function.update U e u) :=
  F.continuous.comp (WeakCoupling.LoopAction.continuous_update_right e U)

def avg (S : Fun E) (e : E) : Fun E →ₗ[ℝ] Fun E where
  toFun F := ⟨singleLinkCond S e F, continuous_cond S.continuous F.continuous e⟩
  map_add' F G := by
    ext U
    change singleLinkCond S e (fun U => F U + G U) U = singleLinkCond S e F U + singleLinkCond S e G U
    unfold singleLinkCond
    rw [← mul_add, ← integral_add]
    · exact congrArg _ (integral_congr_ae (Eventually.of_forall fun u => add_mul _ _ _))
    · exact integrable_haar ((continuous_slice F e U).mul (continuous_slice S e U).rexp)
    · exact integrable_haar ((continuous_slice G e U).mul (continuous_slice S e U).rexp)
  map_smul' c F := by
    ext U
    change singleLinkCond S e (fun U => c * F U) U = c * singleLinkCond S e F U
    unfold singleLinkCond
    simp_rw [mul_assoc]
    rw [integral_const_mul]
    ring

lemma avg_apply (S : Fun E) (e : E) (F : Fun E) (U : E → SU2) :
    avg S e F U = singleLinkCond S e F U := rfl

lemma avg_update (S : Fun E) (e : E) (F : Fun E) (U : E → SU2) (u : SU2) :
    avg S e F (Function.update U e u) = avg S e F U := singleLinkCond_update_indep S e F U u

lemma avg_of_indep (S : Fun E) {e : E} {F : Fun E} (h : ∀ U u, F (Function.update U e u) = F U) :
    avg S e F = F := by
  ext U
  have hZ : singleLinkZ S e U ≠ 0 := (singleLinkZ_pos (measurable S) (bounded S) e U).ne'
  change (singleLinkZ S e U)⁻¹ *
    ∫ u : SU2, F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar = F U
  simp_rw [h]
  rw [integral_const_mul]
  change (singleLinkZ S e U)⁻¹ * (F U * singleLinkZ S e U) = F U
  field_simp

def heatBath (S : Fun E) : HeatBath E (Fun E) where
  form := form S
  symm F G := congrArg (gibbsExpect S) (funext fun U => mul_comm (F U) (G U))
  nonneg F := by
    rw [form_apply]
    unfold gibbsExpect
    exact mul_nonneg (inv_nonneg.mpr (gibbsPartition_pos (measurable S) (bounded S)).le)
      (integral_nonneg fun U => mul_nonneg (mul_self_nonneg _) (Real.exp_pos _).le)
  one := 1
  form_one := by
    have := gibbsExpect_const (E := E) (S := S) (measurable S) (bounded S) 1
    simpa [form_apply] using this
  avg := avg S
  avg_symm e F G := by
    have h : ∀ F G : Fun E, form S (avg S e F) (avg S e G) = form S F (avg S e G) := fun F G =>
      gibbsExpect_singleLinkCond_mul (measurable S) (bounded S) (measurable F) (bounded F)
        (measurable (avg S e G)) (bounded (avg S e G)) e (avg_update S e G)
    have c : ∀ F G : Fun E, form S F G = form S G F := fun F G =>
      congrArg (gibbsExpect S) (funext fun U => mul_comm (F U) (G U))
    rw [← h F G, c (avg S e F) G, ← h G F, c]
  avg_idem e F := avg_of_indep S (avg_update S e F)
  avg_one e := avg_of_indep S fun _ _ => rfl

lemma heatBath_form (S F G : Fun E) :
    (heatBath S).form F G = gibbsExpect S fun U => F U * G U := rfl

lemma heatBath_rest (S : Fun E) (e : E) (F : Fun E) (U : E → SU2) :
    (heatBath S).rest e F U = F U - singleLinkCond S e F U := rfl

def Decoupled (S : (E → SU2) → ℝ) (e f : E) : Prop :=
  ∀ (U : E → SU2) (u u' v v' : SU2),
    S (Function.update (Function.update U e u) f v) - S (Function.update (Function.update U e u) f v') =
      S (Function.update (Function.update U e u') f v) - S (Function.update (Function.update U e u') f v')

lemma avg_comm {S : Fun E} {e f : E} (hef : e ≠ f) (h : Decoupled S e f) (F : Fun E) :
    avg S e (avg S f F) = avg S f (avg S e F) := by
  ext U
  set G : SU2 → SU2 → ℝ := fun u v => F (Function.update (Function.update U e u) f v)
  set a : SU2 → ℝ := fun u => Real.exp (S (Function.update U e u))
  set b : SU2 → ℝ := fun v => Real.exp (S (Function.update U f v))
  set c : ℝ := Real.exp (S U)
  have base : ∀ u, Function.update (Function.update U e u) f (U f) = Function.update U e u := fun u => by
    rw [Function.update_comm hef, Function.update_eq_self]
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  have split : ∀ u v, Real.exp (S (Function.update (Function.update U e u) f v)) = a u * b v * c⁻¹ := by
    intro u v
    have h1 := h U u (U e) v (U f)
    simp only [base, Function.update_eq_self] at h1
    simp only [a, b, c]
    rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  have cont : Continuous fun p : SU2 × SU2 => Function.update (Function.update U e p.1) f p.2 :=
    (WeakCoupling.LoopAction.continuous_update f).comp
      (((WeakCoupling.LoopAction.continuous_update_right e U).comp continuous_fst).prodMk continuous_snd)
  have ca : Continuous a := (continuous_slice S e U).rexp
  have cb : Continuous b := (continuous_slice S f U).rexp
  have pa : 0 < ∫ u, a u ∂su2Haar := integral_exp_pos (integrable_haar ca)
  have pb : 0 < ∫ v, b v ∂su2Haar := integral_exp_pos (integrable_haar cb)
  have cG : Continuous fun p : SU2 × SU2 => G p.1 p.2 * b p.2 * a p.1 :=
    ((F.continuous.comp cont).mul (cb.comp continuous_snd)).mul (ca.comp continuous_fst)
  have inner1 : ∀ u, avg S f F (Function.update U e u) =
      (∫ v, G u v * b v ∂su2Haar) / ∫ v, b v ∂su2Haar := by
    intro u
    change (∫ v, Real.exp (S (Function.update (Function.update U e u) f v)) ∂su2Haar)⁻¹ *
      ∫ v, F (Function.update (Function.update U e u) f v) *
        Real.exp (S (Function.update (Function.update U e u) f v)) ∂su2Haar = _
    simp_rw [split]
    have e1 : (fun v => a u * b v * c⁻¹) = fun v => (a u * c⁻¹) * b v := funext fun v => by ring
    have e2 : (fun v => F (Function.update (Function.update U e u) f v) * (a u * b v * c⁻¹)) =
        fun v => (a u * c⁻¹) * (G u v * b v) := funext fun v => by simp only [G]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul]
    have hau : a u ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have inner2 : ∀ v, avg S e F (Function.update U f v) =
      (∫ u, G u v * a u ∂su2Haar) / ∫ u, a u ∂su2Haar := by
    intro v
    have sw : ∀ u, Function.update (Function.update U f v) e u =
        Function.update (Function.update U e u) f v := fun u => Function.update_comm hef.symm _ _ _
    change (∫ u, Real.exp (S (Function.update (Function.update U f v) e u)) ∂su2Haar)⁻¹ *
      ∫ u, F (Function.update (Function.update U f v) e u) *
        Real.exp (S (Function.update (Function.update U f v) e u)) ∂su2Haar = _
    simp_rw [sw, split]
    have e1 : (fun u => a u * b v * c⁻¹) = fun u => (b v * c⁻¹) * a u := funext fun u => by ring
    have e2 : (fun u => F (Function.update (Function.update U e u) f v) * (a u * b v * c⁻¹)) =
        fun u => (b v * c⁻¹) * (G u v * a u) := funext fun u => by simp only [G]; ring
    rw [e1, e2, integral_const_mul, integral_const_mul]
    have hbv : b v ≠ 0 := (Real.exp_pos _).ne'
    field_simp
  have outer1 : avg S e (avg S f F) U =
      (∫ u, avg S f F (Function.update U e u) * a u ∂su2Haar) / ∫ u, a u ∂su2Haar := by
    change (∫ u, Real.exp (S (Function.update U e u)) ∂su2Haar)⁻¹ *
      ∫ u, avg S f F (Function.update U e u) * Real.exp (S (Function.update U e u)) ∂su2Haar = _
    rw [div_eq_inv_mul]
  have outer2 : avg S f (avg S e F) U =
      (∫ v, avg S e F (Function.update U f v) * b v ∂su2Haar) / ∫ v, b v ∂su2Haar := by
    change (∫ v, Real.exp (S (Function.update U f v)) ∂su2Haar)⁻¹ *
      ∫ v, avg S e F (Function.update U f v) * Real.exp (S (Function.update U f v)) ∂su2Haar = _
    rw [div_eq_inv_mul]
  have fub : ∫ u, (∫ v, G u v * b v ∂su2Haar) * a u ∂su2Haar =
      ∫ v, (∫ u, G u v * a u ∂su2Haar) * b v ∂su2Haar := by
    have i : Integrable (Function.uncurry fun u v => G u v * b v * a u) (su2Haar.prod su2Haar) :=
      cG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc ∫ u, (∫ v, G u v * b v ∂su2Haar) * a u ∂su2Haar
        = ∫ u, ∫ v, G u v * b v * a u ∂su2Haar ∂su2Haar := by simp_rw [integral_mul_const]
      _ = ∫ v, ∫ u, G u v * b v * a u ∂su2Haar ∂su2Haar := integral_integral_swap i
      _ = ∫ v, (∫ u, G u v * a u ∂su2Haar) * b v ∂su2Haar := by
          refine integral_congr_ae (Eventually.of_forall fun v => ?_)
          change ∫ u, G u v * b v * a u ∂su2Haar = (∫ u, G u v * a u ∂su2Haar) * b v
          rw [← integral_mul_const]
          exact integral_congr_ae (Eventually.of_forall fun u => by ring)
  rw [outer1, outer2]
  simp_rw [inner1, inner2]
  have k1 : (fun u => (∫ v, G u v * b v ∂su2Haar) / (∫ v, b v ∂su2Haar) * a u) =
      fun u => (∫ v, b v ∂su2Haar)⁻¹ * ((∫ v, G u v * b v ∂su2Haar) * a u) := funext fun u => by ring
  have k2 : (fun v => (∫ u, G u v * a u ∂su2Haar) / (∫ u, a u ∂su2Haar) * b v) =
      fun v => (∫ u, a u ∂su2Haar)⁻¹ * ((∫ u, G u v * a u ∂su2Haar) * b v) := funext fun v => by ring
  rw [k1, k2, integral_const_mul, integral_const_mul, fub]
  field_simp

lemma compare (S S' : Fun E) : ∃ K : ℝ, 0 ≤ K ∧ ∀ H : Fun E, (∀ U, 0 ≤ H U) →
    gibbsExpect S H ≤ K * gibbsExpect S' H := by
  obtain ⟨A, hA⟩ := bounded S
  obtain ⟨A', hA'⟩ := bounded S'
  have z := gibbsPartition_pos (measurable S) (bounded S)
  have z' := gibbsPartition_pos (measurable S') (bounded S')
  refine ⟨(gibbsPartition S)⁻¹ * (Real.exp (A + A') * gibbsPartition S'), by positivity, fun H hH => ?_⟩
  have h : ∫ U, H U * gibbsWeight S U ∂piHaar E ≤
      Real.exp (A + A') * ∫ U, H U * gibbsWeight S' U ∂piHaar E := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_mul_gibbsWeight (measurable S) (bounded S) (measurable H) (bounded H))
      ((integrable_mul_gibbsWeight (measurable S') (bounded S') (measurable H) (bounded H)).const_mul _)
      fun U => ?_
    have h1 : gibbsWeight S U ≤ Real.exp (A + A') * gibbsWeight S' U := by
      unfold gibbsWeight
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_abs_self (S U), neg_abs_le (S' U), hA U, hA' U])
    calc H U * gibbsWeight S U ≤ H U * (Real.exp (A + A') * gibbsWeight S' U) :=
          mul_le_mul_of_nonneg_left h1 (hH U)
      _ = Real.exp (A + A') * (H U * gibbsWeight S' U) := by ring
  unfold gibbsExpect
  calc (gibbsPartition S)⁻¹ * ∫ U, H U * gibbsWeight S U ∂piHaar E
      ≤ (gibbsPartition S)⁻¹ * (Real.exp (A + A') * ∫ U, H U * gibbsWeight S' U ∂piHaar E) :=
        mul_le_mul_of_nonneg_left h (inv_pos.mpr z).le
    _ = _ := by field_simp

lemma avg_zero_indep {e f : E} {G : Fun E} (h : ∀ U u, G (Function.update U f u) = G U) (U : E → SU2)
    (u : SU2) : avg (0 : Fun E) e G (Function.update U f u) = avg (0 : Fun E) e G U := by
  by_cases hef : e = f
  · subst hef; exact avg_update _ _ _ _ _
  · change (∫ v, Real.exp 0 ∂su2Haar)⁻¹ *
        ∫ v, G (Function.update (Function.update U f u) e v) * Real.exp 0 ∂su2Haar =
      (∫ v, Real.exp 0 ∂su2Haar)⁻¹ * ∫ v, G (Function.update U e v) * Real.exp 0 ∂su2Haar
    simp_rw [Function.update_comm (Ne.symm hef), h]

lemma constant_of_indep {G : Fun E} (h : ∀ e U u, G (Function.update U e u) = G U) (U V : E → SU2) :
    G U = G V := by
  have gen : ∀ s : Finset E, G (s.piecewise V U) = G U := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [piecewise_empty]
    | insert a s _ ih => rw [piecewise_insert, h, ih]
  rw [← gen univ, piecewise_univ]

lemma average_out (s : Finset E) : ∃ c : ℝ, 0 ≤ c ∧ ∀ F : Fun E, ∃ G : Fun E,
    (∀ e ∈ s, ∀ U u, G (Function.update U e u) = G U) ∧
      (heatBath (0 : Fun E)).form (F - G) (F - G) ≤ c * ∑ e, (heatBath (0 : Fun E)).energy e F := by
  set B := heatBath (0 : Fun E)
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, fun F => ⟨F, by simp, by simp⟩⟩
  | insert a s _ ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨2 + 2 * c, by positivity, fun F => ?_⟩
    obtain ⟨G, ind, bound⟩ := h F
    refine ⟨B.avg a G, fun e he U u => ?_, ?_⟩
    · rcases mem_insert.mp he with rfl | hs
      · exact avg_update _ _ _ _ _
      · exact avg_zero_indep (ind e hs) U u
    · have e1 : F - B.avg a G = B.rest a F + B.avg a (F - G) := by
        rw [B.rest_apply, map_sub]; abel
      have two : ∀ x y : Fun E, B.form (x + y) (x + y) ≤ 2 * B.form x x + 2 * B.form y y := fun x y => by
        have := B.nonneg (x - y)
        simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, B.symm y x] at this ⊢
        linarith
      have h1 : B.energy a F ≤ ∑ e, B.energy e F :=
        single_le_sum (fun e _ => B.energy_nonneg e F) (mem_univ a)
      calc B.form (F - B.avg a G) (F - B.avg a G)
          ≤ 2 * B.energy a F + 2 * B.form (F - G) (F - G) := by
            rw [e1]
            refine (two _ _).trans ?_
            have := B.avg_contracts a (F - G)
            unfold HeatBath.energy
            linarith
        _ ≤ _ := by linarith

theorem ergodic (S : Fun E) : ∃ M : ℝ, 0 ≤ M ∧ ∀ F : Fun E,
    (heatBath S).form F (heatBath S).one = 0 →
      (heatBath S).form F F ≤ M * ∑ e, (heatBath S).energy e F := by
  obtain ⟨c, hc, h⟩ := average_out (univ : Finset E)
  obtain ⟨K, hK, up⟩ := compare S (0 : Fun E)
  obtain ⟨K', hK', down⟩ := compare (0 : Fun E) S
  refine ⟨K * (c * K'), by positivity, fun F mean => ?_⟩
  obtain ⟨G, ind, bound⟩ := h F
  set B := heatBath S
  set B₀ := heatBath (0 : Fun E)
  set t : ℝ := G fun _ => 1
  have hG : G = t • B.one := by
    ext U
    change G U = t * 1
    rw [mul_one]
    exact constant_of_indep (fun e => ind e (mem_univ e)) _ _
  have h1 : B.form F F ≤ B.form (F - G) (F - G) := by
    rw [hG]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
      B.symm B.one F, mean, B.form_one]
    nlinarith [sq_nonneg t]
  have h2 : B.form (F - G) (F - G) ≤ K * B₀.form (F - G) (F - G) :=
    up ((F - G) * (F - G)) fun U => mul_self_nonneg _
  have h3 : ∀ e, B₀.energy e F ≤ K' * B.energy e F := fun e => by
    have ind' : B₀.avg e (B.avg e F) = B.avg e F := avg_of_indep _ (avg_update S e F)
    have same : B₀.energy e F = B₀.energy e (F - B.avg e F) := by
      have : B₀.rest e (B.avg e F) = 0 := by rw [B₀.rest_apply, ind', sub_self]
      unfold HeatBath.energy
      rw [map_sub, this, sub_zero]
    rw [same]
    exact (B₀.energy_le e _).trans (down (B.rest e F * B.rest e F) fun U => mul_self_nonneg _)
  calc B.form F F ≤ K * (c * ∑ e, B₀.energy e F) :=
        h1.trans (h2.trans (mul_le_mul_of_nonneg_left bound hK))
    _ ≤ K * (c * ∑ e, K' * B.energy e F) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc) hK
        exact sum_le_sum fun e _ => h3 e
    _ = _ := by rw [← mul_sum]; ring

lemma expect_nonneg (S : Fun E) {H : (E → SU2) → ℝ} (h : ∀ U, 0 ≤ H U) : 0 ≤ gibbsExpect S H := by
  unfold gibbsExpect
  exact mul_nonneg (inv_nonneg.mpr (gibbsPartition_pos (measurable S) (bounded S)).le)
    (integral_nonneg fun U => mul_nonneg (h U) (Real.exp_pos _).le)

lemma expect_nonneg_of_block (S G : Fun E) (p : Finset E)
    (h : ∀ U : E → SU2, 0 ≤ ∫ u : p → SU2, G (blockUpdate U p u) * Real.exp (S (blockUpdate U p u)) ∂piHaar p) :
    0 ≤ gibbsExpect S G := by
  rw [← gibbsExpect_blockCond (measurable S) (bounded S) (measurable G) (bounded G) p]
  exact expect_nonneg S fun U => div_nonneg (h U) (blockZ_pos (measurable S) (bounded S) p U).le

end Conditioning

section Square

variable {E : Type*} [Fintype E] [DecidableEq E]

lemma continuous_qdot (v : Fin 4 → ℝ) : Continuous fun u : SU2 => qdot u.1 v :=
  WeakCoupling.LoopAction.continuous_pair v

def square (U : Fin 4 → SU2) : SU2 := U 0 * U 1 * (U 2)⁻¹ * (U 3)⁻¹

def squareAction (b : ℝ) (h : Fin 4 → Fin 4 → ℝ) : Fun (Fin 4) where
  toFun U := b * SU2.normTrace (square U) + ∑ i, qdot (U i).1 (h i)
  continuous_toFun := by
    unfold square
    refine (continuous_const.mul (SU2.continuous_normTrace.comp ?_)).add
      (continuous_finsetSum _ fun i _ => (continuous_qdot (h i)).comp (continuous_apply i))
    exact ((((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2).inv).mul
      (continuous_apply 3).inv)

def SquareGap (β γ : ℝ) : Prop :=
  ∀ (b : ℝ) (h : Fin 4 → Fin 4 → ℝ), 0 ≤ b → b ≤ β → (∀ i, √(qnormSq (h i)) ≤ 5 * β) →
    ∀ F : Fun (Fin 4),
      γ * (gibbsExpect (squareAction b h) (fun U => F U ^ 2) - gibbsExpect (squareAction b h) F ^ 2) ≤
        ∑ i, gibbsExpect (squareAction b h)
          fun U => (F U - singleLinkCond (squareAction b h) i F U) ^ 2

def HasGap (S : Fun E) (γ : ℝ) : Prop := ∀ F : Fun E,
  γ * ((heatBath S).form F F - (heatBath S).form F (heatBath S).one ^ 2) ≤
    ∑ e, (heatBath S).energy e F

lemma SquareGap.hasGap {β γ : ℝ} (g : SquareGap β γ) {b : ℝ} {h : Fin 4 → Fin 4 → ℝ} (h0 : 0 ≤ b)
    (h1 : b ≤ β) (hh : ∀ i, √(qnormSq (h i)) ≤ 5 * β) : HasGap (squareAction b h) γ := fun F => by
  have := g b h h0 h1 hh F
  have e1 : (heatBath (squareAction b h)).form F F = gibbsExpect (squareAction b h) fun U => F U ^ 2 :=
    congrArg (gibbsExpect _) (funext fun U => (sq _).symm)
  have e2 : (heatBath (squareAction b h)).form F (heatBath (squareAction b h)).one =
      gibbsExpect (squareAction b h) F := congrArg (gibbsExpect _) (funext fun U => mul_one _)
  have e3 : ∀ i, (heatBath (squareAction b h)).energy i F = gibbsExpect (squareAction b h)
      fun U => (F U - singleLinkCond (squareAction b h) i F U) ^ 2 := fun i =>
    congrArg (gibbsExpect _) (funext fun U => (sq _).symm)
  rw [e1, e2]
  simp_rw [e3]
  exact this

lemma expect_shift {S S' : Fun E} {c : ℝ} (h : ∀ U, S' U = S U + c) (F : (E → SU2) → ℝ) :
    gibbsExpect S' F = gibbsExpect S F := by
  have w : ∀ U, gibbsWeight S' U = Real.exp c * gibbsWeight S U := fun U => by
    unfold gibbsWeight; rw [h, Real.exp_add, mul_comm]
  unfold gibbsExpect gibbsPartition
  simp_rw [w]
  have e1 : (fun U => F U * (Real.exp c * gibbsWeight S U)) = fun U => Real.exp c * (F U * gibbsWeight S U) :=
    funext fun U => by ring
  rw [e1, integral_const_mul, integral_const_mul, mul_inv]
  have : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  field_simp

lemma HasGap.shift {S S' : Fun E} {c γ : ℝ} (g : HasGap S γ) (h : ∀ U, S' U = S U + c) :
    HasGap S' γ := fun F => by
  have cond : ∀ e, singleLinkCond S' e F = singleLinkCond S e F := fun e =>
    singleLinkCond_eq_of_diff_eq e F fun U u v => by rw [h, h]; ring
  have forms : ∀ F G : Fun E, (heatBath S').form F G = (heatBath S).form F G := fun F G =>
    expect_shift h _
  have en : ∀ e, (heatBath S').energy e F = (heatBath S).energy e F := fun e => by
    have : (heatBath S').rest e F = (heatBath S).rest e F := by
      ext U
      rw [heatBath_rest, heatBath_rest, cond]
    unfold HeatBath.energy
    rw [this, forms]
  rw [forms, forms]
  simp_rw [en]
  exact g F

lemma HasGap.pairs {S : Fun E} {γ : ℝ} (hγ : 0 < γ) (g : HasGap S γ) (F : Fun E) :
    0 ≤ ∑ e, ∑ f ∈ univ.erase e, (heatBath S).form ((heatBath S).rest e F) ((heatBath S).rest f F) +
      (1 - γ) * ∑ e, (heatBath S).energy e F := by
  have h1 := (heatBath S).energy_le_of_gap hγ g F
  rw [(heatBath S).form_gen_gen] at h1
  linarith

lemma extend_update {I : Type*} [DecidableEq I] (ι : I ↪ E) (u : I → SU2) (U : E → SU2) (i : I) (v : SU2) :
    Function.update (Function.extend ι u U) (ι i) v = Function.extend ι (Function.update u i v) U := by
  funext e
  by_cases he : ∃ j, ι j = e
  · obtain ⟨j, rfl⟩ := he
    rw [ι.injective.extend_apply]
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne (fun h => hj (ι.injective h)), ι.injective.extend_apply,
        Function.update_of_ne hj]
  · rw [Function.extend_apply' _ _ _ he, Function.update_of_ne (fun h => he ⟨i, h.symm⟩),
      Function.extend_apply' _ _ _ he]

lemma continuous_extend {I : Type*} (ι : I ↪ E) (U : E → SU2) :
    Continuous fun u : I → SU2 => Function.extend ι u U := by
  refine continuous_pi fun e => ?_
  by_cases he : ∃ j, ι j = e
  · obtain ⟨j, rfl⟩ := he
    simp_rw [ι.injective.extend_apply]
    exact continuous_apply j
  · simp_rw [Function.extend_apply' _ _ _ he]
    exact continuous_const

lemma block_integral {I : Type*} [Fintype I] (ι : I ↪ E) (U : E → SU2) (H : (E → SU2) → ℝ) :
    ∫ v : ↥(univ.map ι) → SU2, H (blockUpdate U (univ.map ι) v) ∂piHaar ↥(univ.map ι) =
      ∫ u : I → SU2, H (Function.extend ι u U) ∂piHaar I := by
  let σ : I ≃ ↥(univ.map ι) := Equiv.ofBijective (fun i => ⟨ι i, mem_map_of_mem ι (mem_univ i)⟩)
    ⟨fun i j h => ι.injective (Subtype.ext_iff.mp h), fun ⟨e, he⟩ => by
      obtain ⟨i, _, rfl⟩ := mem_map.mp he
      exact ⟨i, rfl⟩⟩
  have pt : ∀ v : ↥(univ.map ι) → SU2, blockUpdate U (univ.map ι) v =
      Function.extend ι (piEquiv σ v) U := fun v => by
    funext e
    by_cases he : ∃ j, ι j = e
    · obtain ⟨j, rfl⟩ := he
      rw [ι.injective.extend_apply]
      have hm : ι j ∈ univ.map ι := mem_map_of_mem ι (mem_univ j)
      simp only [blockUpdate, hm, ↓reduceDIte]
      rfl
    · have hm : e ∉ univ.map ι := fun h => by
        obtain ⟨j, _, hj⟩ := mem_map.mp h
        exact he ⟨j, hj⟩
      rw [Function.extend_apply' _ _ _ he]
      simp only [blockUpdate, hm, ↓reduceDIte]
  simp_rw [pt]
  exact (measurePreserving_piHaar_equiv σ).integral_comp' (fun u => H (Function.extend ι u U))

def fibre (F : Fun E) {I : Type*} (ι : I ↪ E) (U : E → SU2) : Fun I :=
  ⟨fun u => F (Function.extend ι u U), F.continuous.comp (continuous_extend ι U)⟩

lemma rest_fibre {I : Type*} [Fintype I] [DecidableEq I] (S F : Fun E) (ι : I ↪ E) (U : E → SU2) (i : I)
    (u : I → SU2) : (heatBath S).rest (ι i) F (Function.extend ι u U) =
      (heatBath (fibre S ι U)).rest i (fibre F ι U) u := by
  rw [heatBath_rest, heatBath_rest]
  unfold singleLinkCond singleLinkZ
  simp_rw [extend_update]
  rfl

theorem local_gap_of_fibres {I : Type*} [Fintype I] [DecidableEq I] (S : Fun E) (ι : I ↪ E) {γ : ℝ}
    (hγ : 0 < γ) (g : ∀ U : E → SU2, HasGap (fibre S ι U) γ) (F : Fun E) :
    -((1 - γ) * ∑ e ∈ univ.map ι, (heatBath S).energy e F) ≤
      ∑ e ∈ univ.map ι, ∑ f ∈ (univ.map ι).erase e,
        (heatBath S).form ((heatBath S).rest e F) ((heatBath S).rest f F) := by
  set B := heatBath S
  set G : Fun E := ∑ e ∈ univ.map ι, ∑ f ∈ (univ.map ι).erase e, B.rest e F * B.rest f F +
    (1 - γ) • ∑ e ∈ univ.map ι, B.rest e F * B.rest e F
  have key : 0 ≤ gibbsExpect S G := by
    refine expect_nonneg_of_block S G (univ.map ι) fun U => ?_
    rw [block_integral ι U fun W => G W * Real.exp (S W)]
    set B' := heatBath (fibre S ι U)
    set f := fibre F ι U
    set G' : Fun I := ∑ i, ∑ j ∈ univ.erase i, B'.rest i f * B'.rest j f +
      (1 - γ) • ∑ i, B'.rest i f * B'.rest i f
    have same : ∀ u : I → SU2, G (Function.extend ι u U) = G' u := fun u => by
      simp only [G, G', add_apply, smul_apply, sum_apply,
        mul_apply, sum_map]
      congr 1
      · refine sum_congr rfl fun i _ => ?_
        rw [← map_erase, sum_map]
        exact sum_congr rfl fun j _ => by rw [rest_fibre, rest_fibre]
      · congr 1
        exact sum_congr rfl fun i _ => by rw [rest_fibre]
    have expect : gibbsExpect (fibre S ι U) G' =
        ∑ i, ∑ j ∈ univ.erase i, B'.form (B'.rest i f) (B'.rest j f) + (1 - γ) * ∑ i, B'.energy i f := by
      have one : ∀ H : Fun I, gibbsExpect (fibre S ι U) H = B'.form 1 H := fun H =>
        congrArg (gibbsExpect _) (funext fun u => (one_mul _).symm)
      rw [one]
      simp only [G', map_add, map_smul, map_sum, smul_eq_mul]
      have mul : ∀ H K : Fun I, B'.form 1 (H * K) = B'.form H K := fun H K =>
        congrArg (gibbsExpect _) (funext fun u => one_mul _)
      simp_rw [mul]
      rfl
    have nonneg := (g U).pairs hγ f
    rw [← expect] at nonneg
    have z := gibbsPartition_pos (measurable (fibre S ι U)) (bounded (fibre S ι U))
    have : ∫ u, G (Function.extend ι u U) * Real.exp (S (Function.extend ι u U)) ∂piHaar I =
        gibbsPartition (fibre S ι U) * gibbsExpect (fibre S ι U) G' := by
      unfold gibbsExpect
      rw [← mul_assoc, mul_inv_cancel₀ z.ne', one_mul]
      exact integral_congr_ae (Eventually.of_forall fun u => by
        change G (Function.extend ι u U) * _ = _
        rw [same]; rfl)
    rw [this]
    exact mul_nonneg z.le nonneg
  have expand : gibbsExpect S G = ∑ e ∈ univ.map ι, ∑ f ∈ (univ.map ι).erase e,
      B.form (B.rest e F) (B.rest f F) + (1 - γ) * ∑ e ∈ univ.map ι, B.energy e F := by
    have one : ∀ H : Fun E, gibbsExpect S H = B.form 1 H := fun H =>
      congrArg (gibbsExpect _) (funext fun u => (one_mul _).symm)
    have mul : ∀ H K : Fun E, B.form 1 (H * K) = B.form H K := fun H K =>
      congrArg (gibbsExpect _) (funext fun u => one_mul _)
    rw [one]
    simp only [G, map_add, map_smul, map_sum, smul_eq_mul]
    simp_rw [mul]
    rfl
  rw [expand] at key
  linarith

end Square

section Geometry

variable {L T : ℕ} [NeZero L] [NeZero T]

lemma step_inj {x y : Site4 L T} {μ : Fin 4} (h : stepSite4 x μ = stepSite4 y μ) : x = y := by
  rw [← backSite4_stepSite4 x μ, h, backSite4_stepSite4]

lemma step_twice {n : ℕ} (hn : 3 ≤ n) [NeZero n] (a : Fin n) : finSuccMod (finSuccMod a) ≠ a := by
  intro h
  have h1 := congrArg Fin.val h
  simp only [finSuccMod] at h1
  have ha := a.isLt
  rw [Nat.mod_add_mod] at h1
  rcases Nat.lt_or_ge (a.val + 1 + 1) n with lt | ge
  · rw [Nat.mod_eq_of_lt lt] at h1; omega
  · rw [Nat.mod_eq_sub_mod ge, Nat.mod_eq_of_lt (by omega)] at h1; omega

lemma step_dir (hL : 2 ≤ L) (hT : 2 ≤ T) {x : Site4 L T} {μ ν : Fin 4}
    (h : stepSite4 x μ = stepSite4 x ν) : μ = ν := by
  rcases x with ⟨x0, x1, x2, x3⟩
  by_contra hne
  fin_cases μ <;> fin_cases ν <;>
    simp_all [stepSite4, finSuccMod_ne_self hL, finSuccMod_ne_self hT,
      (finSuccMod_ne_self hL _).symm, (finSuccMod_ne_self hT _).symm]

lemma step_step_ne (hL : 3 ≤ L) (hT : 3 ≤ T) (x : Site4 L T) (μ ν : Fin 4) :
    stepSite4 (stepSite4 x μ) ν ≠ x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ <;> fin_cases ν <;>
    simp [stepSite4, finSuccMod_ne_self (by omega : 2 ≤ L), finSuccMod_ne_self (by omega : 2 ≤ T),
      step_twice hL, step_twice hT]

lemma site_of_cross (hL : 3 ≤ L) (hT : 3 ≤ T) {x y z z' : Site4 L T} {α α' : Fin 4} (hne : α ≠ α')
    (h1 : z = x ∨ z = stepSite4 x α') (h2 : z = y ∨ z = stepSite4 y α')
    (h3 : z' = x ∨ z' = stepSite4 x α) (h4 : z' = y ∨ z' = stepSite4 y α) : x = y := by
  have k : ∀ {x y : Site4 L T}, x = stepSite4 y α' → (z' = x ∨ z' = stepSite4 x α) →
      (z' = y ∨ z' = stepSite4 y α) → x = y := by
    rintro x y rfl h3 h4
    exfalso
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4
    · exact stepSite4_ne_self (by omega) (by omega) y α' (h3.symm.trans h4)
    · exact hne (step_dir (by omega) (by omega) (h4.symm.trans h3))
    · exact step_step_ne hL hT y α' α (h3.symm.trans h4)
    · have := h3.symm.trans h4
      rw [stepSite4_comm] at this
      exact stepSite4_ne_self (by omega) (by omega) _ _ this
  rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2
  · exact h2
  · exact k h2 h3 h4
  · exact (k h2.symm h4 h3).symm
  · exact step_inj h2

lemma site_of_parallel (hL : 3 ≤ L) (hT : 3 ≤ T) {x y z z' : Site4 L T} {β β' : Fin 4} (hz : z ≠ z')
    (h1 : z = x ∨ z = stepSite4 x β) (h2 : z' = x ∨ z' = stepSite4 x β)
    (h3 : z = y ∨ z = stepSite4 y β') (h4 : z' = y ∨ z' = stepSite4 y β') : x = y ∧ β = β' := by
  have k : ∀ {z z' : Site4 L T}, z = x → z' = stepSite4 x β → (z = y ∨ z = stepSite4 y β') →
      (z' = y ∨ z' = stepSite4 y β') → z ≠ z' → x = y ∧ β = β' := by
    intro z z' h1 h2 h3 h4 hz
    subst h1
    rcases h3 with rfl | h3
    · rcases h4 with h4 | h4
      · exact absurd h4.symm hz
      · exact ⟨rfl, step_dir (by omega) (by omega) (h2.symm.trans h4)⟩
    · rcases h4 with h4 | h4
      · exfalso
        rw [h2, h3] at h4
        exact step_step_ne hL hT y β' β h4
      · exact absurd (h3.trans h4.symm) hz
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hz
  · exact k h1 h2 h3 h4 hz
  · exact k h2 h1 h4 h3 hz.symm
  · exact absurd (h1.trans h2.symm) hz

lemma mem_links {z x : Site4 L T} {α μ ν : Fin 4} : (z, α) ∈ plaqLinks4 x μ ν ↔
    (α = μ ∧ (z = x ∨ z = stepSite4 x ν)) ∨ (α = ν ∧ (z = x ∨ z = stepSite4 x μ)) := by
  simp only [plaqLinks4, mem_insert, mem_singleton, Prod.mk.injEq]
  tauto

theorem plaquette_unique (hL : 3 ≤ L) (hT : 3 ≤ T) {x y : Site4 L T} {p q : Fin 4 × Fin 4}
    (hp : p ∈ plaqPairs4) (hq : q ∈ plaqPairs4) {e f : Link4 L T} (hef : e ≠ f)
    (h1 : e ∈ plaqLinks4 x p.1 p.2) (h2 : f ∈ plaqLinks4 x p.1 p.2)
    (h3 : e ∈ plaqLinks4 y q.1 q.2) (h4 : f ∈ plaqLinks4 y q.1 q.2) : (x, p) = (y, q) := by
  obtain ⟨μ, ν⟩ := p
  obtain ⟨ρ, σ⟩ := q
  obtain ⟨z, α⟩ := e
  obtain ⟨z', α'⟩ := f
  have lt1 : μ < ν := (mem_filter.mp hp).2
  have lt2 : ρ < σ := (mem_filter.mp hq).2
  rw [mem_links] at h1 h2 h3 h4
  dsimp only at h1 h2 h3 h4
  have apart : α = α' → z ≠ z' := fun h hz => hef (by rw [h, hz])
  rcases h1 with ⟨a1, h1⟩ | ⟨a1, h1⟩ <;> rcases h2 with ⟨a2, h2⟩ | ⟨a2, h2⟩ <;>
    rcases h3 with ⟨a3, h3⟩ | ⟨a3, h3⟩ <;> rcases h4 with ⟨a4, h4⟩ | ⟨a4, h4⟩
  · obtain ⟨rfl, rfl⟩ := site_of_parallel hL hT (apart (a1.trans a2.symm)) h1 h2 h3 h4
    rw [← a1, a3]
  · exact absurd (a3.symm.trans (a1.trans (a2.symm.trans a4))) (ne_of_lt lt2)
  · exact absurd (a4.symm.trans (a2.trans (a1.symm.trans a3))) (ne_of_lt lt2)
  · obtain ⟨_, h⟩ := site_of_parallel hL hT (apart (a1.trans a2.symm)) h1 h2 h3 h4
    rw [← h, ← a3, a1] at lt2
    exact absurd lt1 (lt_asymm lt2)
  · exact absurd (a1.symm.trans (a3.trans (a4.symm.trans a2))) (ne_of_lt lt1)
  · have e1 : μ = ρ := a1.symm.trans a3
    have e2 : ν = σ := a2.symm.trans a4
    subst e1 e2
    rw [site_of_cross hL hT (ne_of_lt lt1) h1 h3 h2 h4]
  · have e1 : μ = σ := a1.symm.trans a3
    have e2 : ν = ρ := a2.symm.trans a4
    rw [← e1, ← e2] at lt2
    exact absurd lt1 (lt_asymm lt2)
  · exact absurd (a1.symm.trans (a3.trans (a4.symm.trans a2))) (ne_of_lt lt1)
  · exact absurd (a2.symm.trans (a4.trans (a3.symm.trans a1))) (ne_of_lt lt1)
  · have e1 : ν = ρ := a1.symm.trans a3
    have e2 : μ = σ := a2.symm.trans a4
    rw [← e1, ← e2] at lt2
    exact absurd lt1 (lt_asymm lt2)
  · have e1 : ν = σ := a1.symm.trans a3
    have e2 : μ = ρ := a2.symm.trans a4
    subst e1 e2
    rw [site_of_cross hL hT (ne_of_lt lt1) h2 h4 h1 h3]
  · exact absurd (a2.symm.trans (a4.trans (a3.symm.trans a1))) (ne_of_lt lt1)
  · obtain ⟨_, h⟩ := site_of_parallel hL hT (apart (a1.trans a2.symm)) h1 h2 h3 h4
    rw [← h, ← a3, a1] at lt2
    exact absurd lt1 (lt_asymm lt2)
  · exact absurd (a3.symm.trans (a1.trans (a2.symm.trans a4))) (ne_of_lt lt2)
  · exact absurd (a4.symm.trans (a2.trans (a1.symm.trans a3))) (ne_of_lt lt2)
  · obtain ⟨rfl, rfl⟩ := site_of_parallel hL hT (apart (a1.trans a2.symm)) h1 h2 h3 h4
    rw [← a1, a3]

end Geometry

section Lattice

variable {L T : ℕ} [NeZero L] [NeZero T]

abbrev Plaq (L T : ℕ) : Type := Site4 L T × (Fin 4 × Fin 4)

def plaqs (L T : ℕ) : Finset (Plaq L T) := univ ×ˢ plaqPairs4

def edges (q : Plaq L T) : Finset (Link4 L T) := plaqLinks4 q.1 q.2.1 q.2.2

def trace (q : Plaq L T) (U : Config4 L T) : ℝ := SU2.normTrace (plaquetteHol4 U q.1 q.2.1 q.2.2)

lemma mem_plaqs {q : Plaq L T} : q ∈ plaqs L T ↔ q.2 ∈ plaqPairs4 := by simp [plaqs]

lemma abs_trace_le (q : Plaq L T) (U : Config4 L T) : |trace q U| ≤ 1 := SU2.abs_normTrace_le_one _

lemma continuous_trace (q : Plaq L T) : Continuous (trace q) :=
  SU2.continuous_normTrace.comp (continuous_plaquetteHol4 q.1 q.2.1 q.2.2)

lemma trace_congr {q : Plaq L T} {U V : Config4 L T} (h : ∀ e ∈ edges q, U e = V e) :
    trace q U = trace q V := congrArg SU2.normTrace (plaquetteHol4_congr_plaqLinks4 h)

def action (w : Plaq L T → ℝ) : Fun (Link4 L T) :=
  ⟨fun U => ∑ q ∈ plaqs L T, w q * trace q U,
    continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_trace q)⟩

lemma action_apply (w : Plaq L T → ℝ) (U : Config4 L T) :
    action w U = ∑ q ∈ plaqs L T, w q * trace q U := rfl

def corner (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) : Fin 4 ↪ Link4 L T where
  toFun := ![(q.1, q.2.1), (stepSite4 q.1 q.2.1, q.2.2), (stepSite4 q.1 q.2.2, q.2.1), (q.1, q.2.2)]
  inj' := by
    have lt : q.2.1 < q.2.2 := (mem_filter.mp (mem_plaqs.mp hq)).2
    have ne := ne_of_lt lt
    have s1 := stepSite4_ne_self hL hT q.1 q.2.1
    have s2 := stepSite4_ne_self hL hT q.1 q.2.2
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [Prod.ext_iff, eq_comm]

lemma map_corner (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) :
    univ.map (corner hL hT q hq) = edges q := by
  ext e
  simp only [Finset.mem_map, mem_univ, true_and, edges, plaqLinks4, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i <;> simp [corner]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

lemma trace_eq_square (hL : 2 ≤ L) (hT : 2 ≤ T) (q : Plaq L T) (hq : q ∈ plaqs L T) (U : Config4 L T) :
    trace q U = SU2.normTrace (square fun i => U (corner hL hT q hq i)) := rfl

lemma square_linear (u : Fin 4 → SU2) (i : Fin 4) : ∃ S : SU2, ∀ v : SU2,
    SU2.normTrace (square (Function.update u i v)) = qdot v.1 S.1 := by
  have key : ∀ (S v : SU2), qdot v.1 (S⁻¹).1 = SU2.normTrace (v * S) := fun S v => by
    rw [qdot_su2_eq_normTrace_mul_inv, inv_inv]
  fin_cases i
  · refine ⟨(u 1 * (u 2)⁻¹ * (u 3)⁻¹)⁻¹, fun v => ?_⟩
    rw [key]
    simp [square, mul_assoc]
  · refine ⟨((u 2)⁻¹ * (u 3)⁻¹ * u 0)⁻¹, fun v => ?_⟩
    rw [key]
    have : v * ((u 2)⁻¹ * (u 3)⁻¹ * u 0) = (v * (u 2)⁻¹ * (u 3)⁻¹) * u 0 := by group
    rw [this, SU2.normTrace_mul_comm]
    simp [square, mul_assoc]
  · refine ⟨((u 1)⁻¹ * (u 0)⁻¹ * u 3)⁻¹, fun v => ?_⟩
    rw [key]
    have : v * ((u 1)⁻¹ * (u 0)⁻¹ * u 3) = (v * (u 1)⁻¹ * (u 0)⁻¹) * u 3 := by group
    rw [this, SU2.normTrace_mul_comm, ← SU2.normTrace_inv]
    simp [square, mul_assoc]
  · refine ⟨(u 2 * (u 1)⁻¹ * (u 0)⁻¹)⁻¹, fun v => ?_⟩
    rw [key, ← SU2.normTrace_inv]
    simp [square, mul_assoc]

lemma trace_linear (hL : 2 ≤ L) (hT : 2 ≤ T) {q : Plaq L T} (hq : q ∈ plaqs L T) {e : Link4 L T}
    (he : e ∈ edges q) (U : Config4 L T) : ∃ S : SU2, ∀ v : SU2,
      trace q (Function.update U e v) = qdot v.1 S.1 := by
  rw [← map_corner hL hT q hq, Finset.mem_map] at he
  obtain ⟨i, _, rfl⟩ := he
  obtain ⟨S, hS⟩ := square_linear (fun j => U (corner hL hT q hq j)) i
  refine ⟨S, fun v => ?_⟩
  rw [trace_eq_square hL hT q hq, ← hS]
  congr 2
  funext j
  by_cases h : j = i
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne fun hh => h ((corner hL hT q hq).injective hh)]

lemma card_through_le (e : Link4 L T) : ((plaqs L T).filter fun q => e ∈ edges q).card ≤ 6 :=
  (card_le_card fun _ h => mem_incidentPlaqs4_of_mem_plaqLinks4 (mem_plaqs.mp (mem_filter.mp h).1)
    (mem_filter.mp h).2).trans (card_incidentPlaqs4_le e)

theorem fibre_action (hL : 3 ≤ L) (hT : 3 ≤ T) {β : ℝ} {w : Plaq L T → ℝ} (hw0 : ∀ q, 0 ≤ w q)
    (hw1 : ∀ q, w q ≤ β) {p : Plaq L T} (hp : p ∈ plaqs L T) (U : Config4 L T) :
    ∃ (h : Fin 4 → Fin 4 → ℝ) (c : ℝ), (∀ i, √(qnormSq (h i)) ≤ 5 * β) ∧
      ∀ u, fibre (action w) (corner (by omega) (by omega) p hp) U u = squareAction (w p) h u + c := by
  classical
  have hL2 : 2 ≤ L := by omega
  have hT2 : 2 ≤ T := by omega
  set ι := corner hL2 hT2 p hp
  have edge : ∀ i, ι i ∈ edges p := fun i => by
    rw [← map_corner hL2 hT2 p hp]; exact mem_map_of_mem _ (mem_univ i)
  have uniq : ∀ q ∈ plaqs L T, q ≠ p → ∀ i j, ι i ∈ edges q → ι j ∈ edges q → i = j := by
    intro q hq hqp i j hi hj
    by_contra hij
    exact hqp (plaquette_unique hL hT (mem_plaqs.mp hq) (mem_plaqs.mp hp)
      (fun h => hij (ι.injective h)) hi hj (edge i) (edge j))
  have staple : ∀ q : Plaq L T, ∀ i : Fin 4, ∃ S : SU2, q ∈ plaqs L T → ι i ∈ edges q →
      ∀ v : SU2, trace q (Function.update U (ι i) v) = qdot v.1 S.1 := by
    intro q i
    by_cases h : q ∈ plaqs L T ∧ ι i ∈ edges q
    · obtain ⟨S, hS⟩ := trace_linear hL2 hT2 h.1 h.2 U
      exact ⟨S, fun _ _ => hS⟩
    · exact ⟨1, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose S hS using staple
  set s : Plaq L T → Fin 4 → Fin 4 → ℝ := fun q i => if ι i ∈ edges q then (S q i).1 else 0
  set t : Plaq L T → ℝ := fun q => if ∃ i, ι i ∈ edges q then 0 else trace q U
  have split : ∀ q ∈ (plaqs L T).erase p, ∀ u : Fin 4 → SU2,
      trace q (Function.extend ι u U) = ∑ i, qdot (u i).1 (s q i) + t q := by
    intro q hq u
    obtain ⟨hqp, hqm⟩ := mem_erase.mp hq
    have zero : ∀ v : Fin 4 → ℝ, qdot v 0 = 0 := fun v => by simp [qdot]
    by_cases h : ∃ i, ι i ∈ edges q
    · obtain ⟨i, hi⟩ := h
      have e1 : trace q (Function.extend ι u U) = trace q (Function.update U (ι i) (u i)) := by
        refine trace_congr fun l hl => ?_
        by_cases hex : ∃ j, ι j = l
        · obtain ⟨j, rfl⟩ := hex
          rw [uniq q hqm hqp j i hl hi, ι.injective.extend_apply, Function.update_self]
        · rw [Function.extend_apply' _ _ _ hex, Function.update_of_ne fun h => hex ⟨i, h.symm⟩]
      have e2 : t q = 0 := by simp only [t]; exact ite_eq_left ⟨i, hi⟩
      rw [e1, hS q i hqm hi, e2, add_zero, sum_eq_single i]
      · simp only [s, hi, ↓reduceIte]
      · intro j _ hj
        have : ι j ∉ edges q := fun h => hj (uniq q hqm hqp j i h hi)
        simp only [s, this, ↓reduceIte]
        exact zero _
      · exact fun h => absurd (mem_univ i) h
    · have e1 : trace q (Function.extend ι u U) = trace q U := by
        refine trace_congr fun l hl => ?_
        exact Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => h ⟨j, hj ▸ hl⟩
      have e2 : t q = trace q U := by simp only [t]; exact ite_eq_right h
      rw [e1, e2, sum_eq_zero, zero_add]
      intro i _
      have : ι i ∉ edges q := fun hi => h ⟨i, hi⟩
      simp only [s, this, ↓reduceIte]
      exact zero _
  refine ⟨fun i => ∑ q ∈ (plaqs L T).erase p, w q • s q i, ∑ q ∈ (plaqs L T).erase p, w q * t q,
    fun i => ?_, fun u => ?_⟩
  · refine (WeakCoupling.LoopAction.length_sum_le _ _).trans ?_
    have one : ∀ q ∈ (plaqs L T).erase p, √(qnormSq (w q • s q i)) ≤ if ι i ∈ edges q then β else 0 := by
      intro q _
      rw [WeakCoupling.LoopAction.length_smul, abs_of_nonneg (hw0 q)]
      by_cases hi : ι i ∈ edges q
      · simp only [s, hi, ↓reduceIte, qnormSq_su2, Real.sqrt_one, mul_one]
        exact hw1 q
      · simp only [s, hi, ↓reduceIte, WeakCoupling.LoopAction.length_zero, mul_zero, le_refl]
    refine (sum_le_sum one).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hβ : 0 ≤ β := (hw0 p).trans (hw1 p)
    refine mul_le_mul_of_nonneg_right ?_ hβ
    have : ((plaqs L T).erase p).filter (fun q => ι i ∈ edges q) =
        ((plaqs L T).filter fun q => ι i ∈ edges q).erase p := by
      ext q; simp only [mem_filter, mem_erase]; tauto
    rw [this, card_erase_of_mem (mem_filter.mpr ⟨hp, edge i⟩)]
    have := card_through_le (ι i)
    exact_mod_cast (by omega : ((plaqs L T).filter fun q => ι i ∈ edges q).card - 1 ≤ 5)
  · change ∑ q ∈ plaqs L T, w q * trace q (Function.extend ι u U) = _
    rw [← add_sum_erase _ _ hp]
    have main : trace p (Function.extend ι u U) = SU2.normTrace (square u) := by
      rw [trace_eq_square hL2 hT2 p hp]
      congr 2
      funext i
      exact ι.injective.extend_apply _ _ _
    rw [main, sum_congr rfl fun q hq => by rw [split q hq u]]
    change _ = w p * SU2.normTrace (square u) + ∑ i, qdot (u i).1 (∑ q ∈ (plaqs L T).erase p, w q • s q i) + _
    have scale : ∀ (c : ℝ) (a b : Fin 4 → ℝ), qdot a (c • b) = c * qdot a b := fun c a b => by
      simp only [qdot, Pi.smul_apply, smul_eq_mul]; ring
    have swap : ∑ i, qdot (u i).1 (∑ q ∈ (plaqs L T).erase p, w q • s q i) =
        ∑ q ∈ (plaqs L T).erase p, w q * ∑ i, qdot (u i).1 (s q i) := by
      calc ∑ i, qdot (u i).1 (∑ q ∈ (plaqs L T).erase p, w q • s q i)
          = ∑ i, ∑ q ∈ (plaqs L T).erase p, w q * qdot (u i).1 (s q i) :=
            sum_congr rfl fun i _ => by
              rw [show (∑ q ∈ (plaqs L T).erase p, w q • s q i) =
                fun k => ∑ q ∈ (plaqs L T).erase p, (w q • s q i) k from
                funext fun k => Finset.sum_apply k _ _, qdot_sum_right]
              exact sum_congr rfl fun q _ => scale _ _ _
        _ = _ := by
            rw [sum_comm]
            exact sum_congr rfl fun q _ => (mul_sum _ _ _).symm
    rw [swap, add_assoc, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun q _ => mul_add _ _ _

lemma decoupled {w : Plaq L T → ℝ} {e f : Link4 L T} (hef : e ≠ f)
    (h : ∀ q ∈ plaqs L T, ¬ (e ∈ edges q ∧ f ∈ edges q)) : Decoupled (action w) e f := by
  intro U u u' v v'
  simp only [action_apply]
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  by_cases hf : f ∈ edges q
  · have he : e ∉ edges q := fun he => h q hq ⟨he, hf⟩
    have k : ∀ x y : SU2, trace q (Function.update (Function.update U e x) f y) =
        trace q (Function.update U f y) := fun x y => trace_congr fun l hl => by
      have hle : l ≠ e := fun hh => he (hh ▸ hl)
      by_cases hlf : l = f
      · subst hlf; simp
      · rw [Function.update_of_ne hlf, Function.update_of_ne hle, Function.update_of_ne hlf]
    simp_rw [k]
  · have k : ∀ x y : SU2, trace q (Function.update (Function.update U e x) f y) =
        trace q (Function.update U e x) := fun x y => trace_congr fun l hl =>
      Function.update_of_ne (fun hh => hf (by rw [← hh]; exact hl)) _ _
    simp_rw [k, sub_self]

theorem cells (hL : 3 ≤ L) (hT : 3 ≤ T) {β γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (g : SquareGap β γ)
    {w : Plaq L T → ℝ} (hw0 : ∀ q, 0 ≤ w q) (hw1 : ∀ q, w q ≤ β) :
    (heatBath (action w)).Cells (fun q : ↥(plaqs L T) => edges q.1) (1 - γ) 6 1 4 where
  pos := one_pos
  loss := by linarith
  size q := card_plaqLinks4_le _ _ _
  degree e := by
    refine le_trans (le_of_eq ?_) (card_through_le e)
    refine card_bij (fun q _ => q.1) (fun q h => mem_filter.mpr ⟨q.2, (mem_filter.mp h).2⟩)
      (fun _ _ _ _ h => Subtype.ext h) fun q h => ?_
    exact ⟨⟨q, (mem_filter.mp h).1⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩, rfl⟩
  pairs e f hef := by
    by_cases h : ∃ q : ↥(plaqs L T), e ∈ edges q.1 ∧ f ∈ edges q.1
    · left
      obtain ⟨q, h1, h2⟩ := h
      rw [card_eq_one]
      refine ⟨q, ?_⟩
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h3, h4⟩
        exact Subtype.ext (plaquette_unique hL hT (mem_plaqs.mp r.2) (mem_plaqs.mp q.2) hef h3 h4 h1 h2)
      · rintro rfl
        exact ⟨h1, h2⟩
    · right
      refine ⟨?_, fun x => (heatBath (action w)).rest_pair_nonneg
        (avg_comm hef (decoupled hef fun q hq hh => h ⟨⟨q, hq⟩, hh⟩)) x⟩
      refine card_le_one.mpr fun q hq _ _ => absurd ⟨q, ?_⟩ h
      simpa using hq
  local_gap q F := by
    have hL2 : 2 ≤ L := by omega
    have hT2 : 2 ≤ T := by omega
    have := local_gap_of_fibres (action w) (corner hL2 hT2 q.1 q.2) hγ (fun U => by
      obtain ⟨h, c, bound, eq⟩ := fibre_action hL hT hw0 hw1 q.2 U
      exact (g.hasGap (hw0 q.1) (hw1 q.1) bound).shift eq) F
    rwa [map_corner hL2 hT2 q.1 q.2] at this

end Lattice

section Decay

lemma energy_of_indep {E : Type*} [Fintype E] [DecidableEq E] (S F : Fun E) {e : E}
    (h : ∀ U u, F (Function.update U e u) = F U) : (heatBath S).energy e F = 0 := by
  have : (heatBath S).rest e F = 0 := by
    rw [HeatBath.rest_apply]
    exact sub_eq_zero.mpr (avg_of_indep S h).symm
  unfold HeatBath.energy
  rw [this, map_zero]

lemma form_self_le {E : Type*} [Fintype E] [DecidableEq E] (S F : Fun E) {M : ℝ} (hM : ∀ U, |F U| ≤ M) :
    (heatBath S).form F F ≤ M ^ 2 := by
  refine (le_abs_self _).trans ?_
  refine abs_gibbsExpect_le (F := fun U => F U * F U) (measurable S) (bounded S)
    ((measurable F).mul (measurable F)) fun U => ?_
  rw [abs_mul, sq]
  exact mul_le_mul (hM U) (hM U) (abs_nonneg _) ((abs_nonneg _).trans (hM U))

theorem covariance_decay {β γ : ℝ} (hγ : 5 / 6 < γ) (hγ1 : γ ≤ 1) (g : SquareGap β γ) :
    ∃ a C : ℝ, 1 < a ∧ 0 ≤ C ∧ ∀ (L T : ℕ) [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T →
      ∀ w : Plaq L T → ℝ, (∀ q, 0 ≤ w q) → (∀ q, w q ≤ β) →
      ∀ (o : Site4 L T) (F G : Fun (Link4 L T)) (X Y : Finset (Link4 L T)) (K : ℕ) (M N : ℝ),
        (∀ U, |F U| ≤ M) → (∀ U, |G U| ≤ N) →
        (∀ e ∉ X, ∀ U u, F (Function.update U e u) = F U) →
        (∀ e ∉ Y, ∀ U u, G (Function.update U e u) = G U) →
        (∀ e ∈ X, siteDist4 o e.1 ≤ 1) → (∀ e ∈ Y, K ≤ siteDist4 o e.1) →
        |(heatBath (action w)).form F G - (heatBath (action w)).form F (heatBath (action w)).one *
            (heatBath (action w)).form (heatBath (action w)).one G| ≤
          C * √X.card * √Y.card * M * N * a⁻¹ ^ K := by
  set s := (6 * γ - 5) / 36
  have hs : 0 < s := by simp only [s]; linarith
  have hs1 : s ≤ 1 := by simp only [s]; linarith
  set a := 1 + s / 15
  have ha : 1 < a := by simp only [a]; linarith
  have ha0 : 0 < a := by linarith
  have a4 : a ^ 4 ≤ 1 + s := by
    simp only [a]
    have h0 : 0 ≤ s / 15 := by positivity
    have h1 : s / 15 ≤ 1 := by linarith
    nlinarith [pow_le_one₀ h0 h1 (n := 2), pow_le_one₀ h0 h1 (n := 3), mul_nonneg h0 h0,
      mul_nonneg h0 (mul_nonneg h0 h0), pow_nonneg h0 4, mul_le_mul_of_nonneg_left h1 h0,
      mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 (n := 2)) h0,
      mul_le_mul_of_nonneg_left (pow_le_one₀ h0 h1 (n := 3)) h0]
  set δ := (6 * γ - 5) / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  refine ⟨a, 2 / δ * a, ha, by positivity, ?_⟩
  intro L T _ _ hL hT w hw0 hw1 o F G X Y K M N hF hG hX hY dX dY
  set B := heatBath (action w)
  have hM : 0 ≤ M := (abs_nonneg _).trans (hF fun _ => 1)
  have hN : 0 ≤ N := (abs_nonneg _).trans (hG fun _ => 1)
  set W : Link4 L T → ℝ := fun e => a ^ (2 * siteDist4 o e.1)
  have hW : ∀ e, 0 < W e := fun e => pow_pos ha0 _
  have near : ∀ (q : ↥(plaqs L T)), ∀ e ∈ edges q.1, siteDist4 q.1.1 e.1 ≤ 1 := fun q e he => by
    have ne : q.1.2.1 ≠ q.1.2.2 := ne_of_lt (mem_filter.mp (mem_plaqs.mp q.2)).2
    exact siteDist4_le_one_of_mem_plaqLinks4 (e₁ := (q.1.1, q.1.2.1)) ne (by simp [plaqLinks4]) he
  have gap : ∀ x, δ * ∑ e, W e * B.energy e x ≤ ∑ e, W e * B.form (B.rest e x) (B.gen x) := fun x => by
    have h := HeatBath.weighted_gap (cells hL hT (by linarith : 0 < γ) hγ1 g hw0 hw1) (w := W)
      (v := fun q => a ^ (2 * (siteDist4 o q.1.1 - 1))) hs.le (fun e => (hW e).le)
      (fun q => (pow_pos ha0 _).le)
      (fun q e he => pow_le_pow_right₀ ha.le (by
        have h1 := near q e he
        have h2 := siteDist4_triangle o e.1 q.1.1
        rw [siteDist4_comm e.1 q.1.1] at h2
        omega))
      (fun q e he => by
        have h1 := near q e he
        have h2 := siteDist4_triangle o q.1.1 e.1
        calc W e ≤ a ^ (4 + 2 * (siteDist4 o q.1.1 - 1)) := pow_le_pow_right₀ ha.le (by omega)
          _ = a ^ 4 * a ^ (2 * (siteDist4 o q.1.1 - 1)) := pow_add _ _ _
          _ ≤ _ := mul_le_mul_of_nonneg_right a4 (pow_pos ha0 _).le) x
    have e1 : (1 : ℝ) - ((6 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) * (1 - γ + ((4 - 1 : ℕ) : ℝ) * s) = δ := by
      simp only [δ, s]; norm_num; ring
    rwa [e1] at h
  have main := HeatBath.covariance_le hW hδ gap (ergodic (action w)) F G
  have up1 : √(∑ e, W e * B.energy e F) ≤ √X.card * (a * M) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ a * M), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sum_subset (subset_univ X) fun e _ he => by rw [energy_of_indep _ _ (hX e he), mul_zero]]
    calc ∑ e ∈ X, W e * B.energy e F ≤ ∑ _e ∈ X, (a * M) ^ 2 := by
          refine sum_le_sum fun e he => ?_
          have h1 : W e ≤ a ^ 2 := pow_le_pow_right₀ ha.le (by have := dX e he; omega)
          calc W e * B.energy e F ≤ a ^ 2 * M ^ 2 :=
                mul_le_mul h1 ((B.energy_le e F).trans (form_self_le _ F hF)) (B.energy_nonneg e F)
                  (by positivity)
            _ = (a * M) ^ 2 := by ring
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have up2 : √(∑ e, B.energy e G / W e) ≤ √Y.card * (N * a⁻¹ ^ K) := by
    have hai : 0 ≤ a⁻¹ ^ K := pow_nonneg (inv_nonneg.mpr ha0.le) K
    rw [← Real.sqrt_sq (mul_nonneg hN hai), ← Real.sqrt_mul (Nat.cast_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    rw [← sum_subset (subset_univ Y) fun e _ he => by rw [energy_of_indep _ _ (hY e he), zero_div]]
    calc ∑ e ∈ Y, B.energy e G / W e ≤ ∑ _e ∈ Y, (N * a⁻¹ ^ K) ^ 2 := by
          refine sum_le_sum fun e he => ?_
          have h1 : a ^ (2 * K) ≤ W e := pow_le_pow_right₀ ha.le (by have := dY e he; omega)
          have h2 : B.energy e G ≤ N ^ 2 := (B.energy_le e G).trans (form_self_le _ G hG)
          calc B.energy e G / W e ≤ N ^ 2 / a ^ (2 * K) :=
                div_le_div₀ (sq_nonneg N) h2 (pow_pos ha0 _) h1
            _ = (N * a⁻¹ ^ K) ^ 2 := by
                rw [mul_pow, ← pow_mul, inv_pow, mul_comm K 2]; rfl
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  calc _ ≤ 2 / δ * √(∑ e, W e * B.energy e F) * √(∑ e, B.energy e G / W e) := main
    _ ≤ 2 / δ * (√X.card * (a * M)) * (√Y.card * (N * a⁻¹ ^ K)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left up1 (by positivity)) up2 (Real.sqrt_nonneg _)
          (by positivity)
    _ = _ := by ring

end Decay

section Comparison

lemma expect_tilt {E : Type*} [Fintype E] [DecidableEq E] (S H F : Fun E) :
    gibbsExpect (S + H) F = gibbsExpect S (fun U => F U * Real.exp (H U)) /
      gibbsExpect S (fun U => Real.exp (H U)) := by
  have w : ∀ U, gibbsWeight (S + H) U = Real.exp (H U) * gibbsWeight S U := fun U => by
    unfold gibbsWeight
    rw [add_apply, Real.exp_add, mul_comm]
  have z := (gibbsPartition_pos (measurable S) (bounded S)).ne'
  unfold gibbsExpect
  have e1 : gibbsPartition (S + H) = ∫ U, Real.exp (H U) * gibbsWeight S U ∂piHaar E := by
    unfold gibbsPartition
    exact integral_congr_ae (Eventually.of_forall w)
  have e2 : ∫ U, F U * gibbsWeight (S + H) U ∂piHaar E =
      ∫ U, F U * Real.exp (H U) * gibbsWeight S U ∂piHaar E :=
    integral_congr_ae (Eventually.of_forall fun U => by
      change F U * gibbsWeight (S + H) U = F U * Real.exp (H U) * gibbsWeight S U
      rw [w, mul_assoc])
  rw [e1, e2, mul_div_mul_left _ _ (inv_ne_zero z), div_eq_inv_mul]

theorem switch_off {β γ : ℝ} (hγ : 5 / 6 < γ) (hγ1 : γ ≤ 1) (g : SquareGap β γ) :
    ∃ a C : ℝ, 1 < a ∧ 0 ≤ C ∧ ∀ (L T : ℕ) [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T →
      ∀ (o : Site4 L T) (F : Fun (Link4 L T)) (X : Finset (Link4 L T)) (K : ℕ), (∀ U, |F U| ≤ 1) →
        (∀ e ∉ X, ∀ U u, F (Function.update U e u) = F U) → (∀ e ∈ X, siteDist4 o e.1 ≤ 1) →
        ∀ (D : Finset (Plaq L T)), D ⊆ plaqs L T → (∀ q ∈ D, ∀ e ∈ edges q, K ≤ siteDist4 o e.1) →
        ∀ w w' : Plaq L T → ℝ, (∀ q, 0 ≤ w q) → (∀ q, w q ≤ β) → (∀ q, 0 ≤ w' q) → (∀ q, w' q ≤ β) →
          (∀ q ∉ D, w q = w' q) →
          |gibbsExpect (action w) F - gibbsExpect (action w') F| ≤ D.card * (C * √X.card * a⁻¹ ^ K) := by
  classical
  obtain ⟨a, C, ha, hC, decay⟩ := covariance_decay hγ hγ1 g
  refine ⟨a, C * 2 * Real.exp β * Real.exp β, ha, by positivity, ?_⟩
  intro L T _ _ hL hT o F X K hF hX dX D
  induction D using Finset.induction_on with
  | empty =>
    intro _ _ w w' _ _ _ _ same
    have : w = w' := funext fun q => same q (notMem_empty q)
    simp [this]
  | insert p D hp ih =>
    intro sub far w w' hw0 hw1 hw0' hw1' same
    have hpm : p ∈ plaqs L T := sub (mem_insert_self p D)
    set w₁ := Function.update w p (w' p)
    have b0 : ∀ q, 0 ≤ w₁ q := fun q => by
      by_cases h : q = p
      · subst h; simp [w₁, hw0']
      · simp [w₁, h, hw0]
    have b1 : ∀ q, w₁ q ≤ β := fun q => by
      by_cases h : q = p
      · subst h; simp [w₁, hw1']
      · simp [w₁, h, hw1]
    have rest := ih (fun q hq => sub (mem_insert_of_mem hq)) (fun q hq => far q (mem_insert_of_mem hq))
      w₁ w' b0 b1 hw0' hw1' (fun q hq => by
        by_cases h : q = p
        · subst h; simp [w₁]
        · simp only [w₁, Function.update_of_ne h]
          exact same q fun hh => (mem_insert.mp hh).elim h hq)
    set c := w' p - w p
    have hc : |c| ≤ β := abs_le.mpr ⟨by linarith [hw0' p, hw1 p], by linarith [hw1' p, hw0 p]⟩
    have hβ : 0 ≤ β := (hw0 p).trans (hw1 p)
    set H : Fun (Link4 L T) := ⟨fun U => c * trace p U, continuous_const.mul (continuous_trace p)⟩
    have hH : ∀ U, |H U| ≤ β := fun U => by
      change |c * trace p U| ≤ β
      rw [abs_mul]
      calc |c| * |trace p U| ≤ β * 1 := mul_le_mul hc (abs_trace_le p U) (abs_nonneg _) hβ
        _ = β := mul_one β
    set G : Fun (Link4 L T) := ⟨fun U => Real.exp (H U), H.continuous.rexp⟩
    have sum : action w₁ = action w + H := by
      ext U
      change ∑ q ∈ plaqs L T, w₁ q * trace q U = ∑ q ∈ plaqs L T, w q * trace q U + c * trace p U
      rw [← add_sum_erase _ _ hpm, ← add_sum_erase (plaqs L T) (fun q => w q * trace q U) hpm]
      have : ∑ q ∈ (plaqs L T).erase p, w₁ q * trace q U = ∑ q ∈ (plaqs L T).erase p, w q * trace q U :=
        sum_congr rfl fun q hq => by simp only [w₁, Function.update_of_ne (ne_of_mem_erase hq)]
      rw [this]
      simp only [w₁, Function.update_self, c]
      ring
    have hG : ∀ U, |G U| ≤ Real.exp β := fun U => by
      change |Real.exp (H U)| ≤ _
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hH U))
    have low : Real.exp (-β) ≤ gibbsExpect (action w) G := by
      have h1 : gibbsExpect (action w) (fun _ => Real.exp (-β)) = Real.exp (-β) :=
        gibbsExpect_const (measurable (action w)) (bounded (action w)) _
      rw [← h1, ← sub_nonneg]
      rw [← gibbsExpect_sub (measurable (action w)) (bounded (action w)) (measurable G) (bounded G)
        measurable_const ⟨|Real.exp (-β)|, fun _ => le_rfl⟩]
      refine expect_nonneg (action w) fun U => sub_nonneg.mpr ?_
      exact Real.exp_le_exp.mpr (by linarith [neg_abs_le (H U), hH U])
    have cov := decay L T hL hT w hw0 hw1 o F G X (edges p) K 1 (Real.exp β) hF hG hX
      (fun e he U u => congrArg Real.exp (congrArg (c * ·) (trace_congr fun l hl =>
        Function.update_of_ne (fun h => he (by rw [← h]; exact hl)) _ _)))
      dX (far p (mem_insert_self p D))
    have two : √((edges p).card : ℝ) ≤ 2 := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by exact_mod_cast card_plaqLinks4_le p.1 p.2.1 p.2.2)
    have ai : 0 ≤ a⁻¹ ^ K := pow_nonneg (inv_nonneg.mpr (by linarith)) K
    have once : |gibbsExpect (action w) F - gibbsExpect (action w₁) F| ≤
        C * 2 * Real.exp β * Real.exp β * √X.card * a⁻¹ ^ K := by
      have pos : 0 < gibbsExpect (action w) G := (Real.exp_pos _).trans_le low
      have e1 : gibbsExpect (action w) F - gibbsExpect (action w₁) F =
          -((heatBath (action w)).form F G - (heatBath (action w)).form F (heatBath (action w)).one *
            (heatBath (action w)).form (heatBath (action w)).one G) / gibbsExpect (action w) G := by
        have t1 : (heatBath (action w)).form F (heatBath (action w)).one = gibbsExpect (action w) F :=
          congrArg (gibbsExpect _) (funext fun U => mul_one _)
        have t2 : (heatBath (action w)).form (heatBath (action w)).one G = gibbsExpect (action w) G :=
          congrArg (gibbsExpect _) (funext fun U => one_mul _)
        have t3 : gibbsExpect (action w₁) F =
            (heatBath (action w)).form F G / gibbsExpect (action w) G := by
          rw [sum]; exact expect_tilt (action w) H F
        rw [t1, t2, t3]
        field_simp
        ring
      rw [e1, abs_div, abs_neg, abs_of_pos pos, div_le_iff₀ pos]
      refine cov.trans ?_
      have h1 : C * √X.card * √((edges p).card : ℝ) * 1 * Real.exp β * a⁻¹ ^ K ≤
          C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K := by gcongr
      refine h1.trans ?_
      have h2 : 1 ≤ Real.exp β * gibbsExpect (action w) G := by
        calc (1 : ℝ) = Real.exp β * Real.exp (-β) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ _ := mul_le_mul_of_nonneg_left low (Real.exp_pos _).le
      have h3 : 0 ≤ C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K := by positivity
      calc C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K
          ≤ C * √X.card * 2 * 1 * Real.exp β * a⁻¹ ^ K * (Real.exp β * gibbsExpect (action w) G) :=
            le_mul_of_one_le_right h3 h2
        _ = _ := by ring
    calc |gibbsExpect (action w) F - gibbsExpect (action w') F|
        ≤ |gibbsExpect (action w) F - gibbsExpect (action w₁) F| +
            |gibbsExpect (action w₁) F - gibbsExpect (action w') F| := abs_sub_le _ _ _
      _ ≤ C * 2 * Real.exp β * Real.exp β * √X.card * a⁻¹ ^ K +
            D.card * (C * 2 * Real.exp β * Real.exp β * √X.card * a⁻¹ ^ K) := add_le_add once rest
      _ = _ := by rw [card_insert_of_notMem hp]; push_cast; ring

end Comparison

section Box

lemma exists_lift {n K : ℕ} [NeZero n] (b : Fin n) (h : torusDist (intModFin n 0) b < K) :
    ∃ k : ℤ, k.natAbs < K ∧ intModFin n k = b := by
  have hz : (intModFin n 0).val = 0 := by simp [intModFin]
  have hb := b.isLt
  unfold torusDist at h
  rw [hz] at h
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  rcases le_total b.val (n - b.val) with hle | hle
  · exact ⟨b.val, by omega, intModFin_natCast_of_lt hb⟩
  · refine ⟨(b.val : ℤ) - n, by omega, ?_⟩
    apply Fin.ext
    simp only [intModFin]
    rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]

variable (L T : ℕ) [NeZero L] [NeZero T]

def base : Site4 L T := projPeriodic L T (0, 0, 0, 0)

variable {L T}

lemma exists_site {K : ℕ} {x : Site4 L T} (h : siteDist4 (base L T) x < K) :
    ∃ z : SiteZ4, siteZ4Norm z < K ∧ projPeriodic L T z = x := by
  obtain ⟨x0, x1, x2, x3⟩ := x
  simp only [siteDist4, base, projPeriodic, max_lt_iff] at h
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := h
  obtain ⟨k0, a0, b0⟩ := exists_lift x0 h0
  obtain ⟨k1, a1, b1⟩ := exists_lift x1 h1
  obtain ⟨k2, a2, b2⟩ := exists_lift x2 h2
  obtain ⟨k3, a3, b3⟩ := exists_lift x3 h3
  refine ⟨(k0, k1, k2, k3), ?_, ?_⟩
  · simp only [siteZ4Norm, max_lt_iff]
    exact ⟨⟨a0, a1⟩, a2, a3⟩
  · simp only [projPeriodic, b0, b1, b2, b3]

def origin (L T : ℕ) [NeZero L] [NeZero T] : Fun (Link4 L T) :=
  ⟨fun U => (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, trace (base L T, p) U,
    continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_trace (base L T, p))⟩

lemma origin_apply (U : Config4 L T) :
    origin L T U = originPlaqAvg (pullbackConfig (projPeriodic L T) U) := by
  change (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, trace (base L T, p) U = _
  unfold originPlaqAvg
  congr 1

lemma abs_origin_le (U : Config4 L T) : |origin L T U| ≤ 1 := by
  rw [origin_apply]; exact abs_originPlaqAvg_le_one _

def support (L T : ℕ) [NeZero L] [NeZero T] : Finset (Link4 L T) :=
  plaqPairs4.biUnion fun p => edges (base L T, p)

lemma card_support_le : (support L T).card ≤ 24 := by
  refine card_biUnion_le.trans ?_
  calc ∑ p ∈ plaqPairs4, (edges (base L T, p)).card ≤ ∑ _p ∈ plaqPairs4, 4 :=
        sum_le_sum fun p _ => card_plaqLinks4_le _ _ _
    _ = 24 := by decide

lemma origin_indep {e : Link4 L T} (he : e ∉ support L T) (U : Config4 L T) (u : SU2) :
    origin L T (Function.update U e u) = origin L T U := by
  change (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, trace (base L T, p) _ = (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, _
  congr 1
  refine sum_congr rfl fun p hp => trace_congr fun l hl => ?_
  refine Function.update_of_ne (fun h => he ?_) _ _
  rw [← h]
  exact mem_biUnion.mpr ⟨p, hp, hl⟩

lemma support_near {e : Link4 L T} (he : e ∈ support L T) : siteDist4 (base L T) e.1 ≤ 1 := by
  obtain ⟨p, hp, hl⟩ := mem_biUnion.mp he
  exact siteDist4_le_one_of_mem_plaqLinks4 (e₁ := (base L T, p.1)) (ne_of_lt (mem_filter.mp hp).2)
    (by simp [plaqLinks4]) hl

def cubeWeight (L T K : ℕ) [NeZero L] [NeZero T] (x : ℝ) (q : Plaq L T) : ℝ :=
  open Classical in
  if ∃ c : CubeSite K, projPeriodic L T (cubeToZ4 K c) = q.1 ∧ isCubePlaq K (cubeToZ4 K c) q.2 then x else 0

lemma action_eq_weighted (w : Plaq L T → ℝ) :
    (action w : Config4 L T → ℝ) = wilsonWeightedAction4 fun x p => w (x, p) := by
  funext U
  change ∑ q ∈ plaqs L T, w q * trace q U = _
  unfold plaqs wilsonWeightedAction4
  rw [sum_product]
  rfl

theorem cube_expect {K : ℕ} (hK : 1 ≤ K) (hKL : 2 * K + 1 ≤ L) (hKT : 2 * K + 1 ≤ T) (x : ℝ) :
    gibbsExpect (action (cubeWeight L T K x)) (origin L T) = wilsonCubeExpect K x originPlaqAvg := by
  classical
  set π := projPeriodic L T
  have hπ_inj : ∀ z₁ z₂, siteZ4Norm z₁ ≤ K → siteZ4Norm z₂ ≤ K → π z₁ = π z₂ → z₁ = z₂ := by
    intro ⟨a0, a1, a2, a3⟩ ⟨b0, b1, b2, b3⟩ ha hb heq
    have ⟨ha0, ha1, ha2, ha3⟩ := (siteZ4Norm_le_iff (a0, a1, a2, a3) K).mp ha
    have ⟨hb0, hb1, hb2, hb3⟩ := (siteZ4Norm_le_iff (b0, b1, b2, b3) K).mp hb
    simp only [π, projPeriodic, Prod.mk.injEq] at heq
    exact Prod.ext (intModFin_inj_on_ball hKL ha0 hb0 heq.1)
      (Prod.ext (intModFin_inj_on_ball hKL ha1 hb1 heq.2.1)
        (Prod.ext (intModFin_inj_on_ball hKL ha2 hb2 heq.2.2.1)
          (intModFin_inj_on_ball hKT ha3 hb3 heq.2.2.2)))
  let site : CubeSite K ↪ Site4 L T := ⟨fun c => π (cubeToZ4 K c), fun c₁ c₂ h =>
    cubeToZ4_injective K (hπ_inj _ _ (siteZ4Norm_cubeToZ4_le K c₁) (siteZ4Norm_cubeToZ4_le K c₂) h)⟩
  let ι : CubeLink K ↪ Link4 L T := ⟨fun c => (site c.1, c.2), fun ⟨c₁, μ₁⟩ ⟨c₂, μ₂⟩ h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (site.injective h.1) h.2⟩
  have hι : ∀ c : CubeLink K, ι c = (π (cubeToZ4 K c.1), c.2) := fun _ => rfl
  have link : ∀ (U : Config4 L T) (z : SiteZ4) (α : Fin 4), siteZ4Norm z ≤ K →
      U (π z, α) = extendCubeConfig K (fun l => U (ι l)) (z, α) := fun U z α hz => by
    simp only [extendCubeConfig, hz, ↓reduceDIte, hι, cubeToZ4_z4ToCube K z hz]
  have act : (action (cubeWeight L T K x) : Config4 L T → ℝ) =
      fun U => wilsonCubeAction K x (fun c => U (ι c)) := by
    funext U
    rw [action_eq_weighted]
    unfold wilsonWeightedAction4 wilsonCubeAction
    rw [← sum_subset (subset_univ (univ.image site))]
    · rw [sum_image (fun a _ b _ h => site.injective h)]
      refine sum_congr rfl fun c _ => sum_congr rfl fun p _ => ?_
      have iff : (∃ c' : CubeSite K, π (cubeToZ4 K c') = site c ∧ isCubePlaq K (cubeToZ4 K c') p) ↔
          isCubePlaq K (cubeToZ4 K c) p :=
        ⟨fun ⟨c', h1, h2⟩ => (site.injective h1) ▸ h2, fun h => ⟨c, rfl, h⟩⟩
      simp only [cubeWeight]
      by_cases hcp : isCubePlaq K (cubeToZ4 K c) p
      · rw [ite_eq_left (iff.mpr hcp), ite_eq_left hcp]
        congr 2
        unfold plaquetteHol4 plaquetteHolZ4
        obtain ⟨hz0, hz1, hz2⟩ := hcp
        change U (π (cubeToZ4 K c), p.1) * U (stepSite4 (π (cubeToZ4 K c)) p.1, p.2) *
          (U (stepSite4 (π (cubeToZ4 K c)) p.2, p.1))⁻¹ * (U (π (cubeToZ4 K c), p.2))⁻¹ = _
        rw [← stepSite4_projPeriodic, ← stepSite4_projPeriodic, link U _ _ hz0, link U _ _ hz1,
          link U _ _ hz2, link U _ _ hz0]
      · rw [ite_eq_right (fun h => hcp (iff.mp h)), ite_eq_right hcp, zero_mul]
    · intro y _ hy
      refine sum_eq_zero fun p _ => ?_
      have : ¬ ∃ c : CubeSite K, π (cubeToZ4 K c) = y ∧ isCubePlaq K (cubeToZ4 K c) p := by
        rintro ⟨c, hc, _⟩
        exact hy (mem_image.mpr ⟨c, mem_univ c, hc⟩)
      simp only [cubeWeight]
      rw [ite_eq_right this, zero_mul]
  have obs : (origin L T : Config4 L T → ℝ) =
      fun U => originPlaqAvg (extendCubeConfig K fun c => U (ι c)) := by
    funext U
    rw [origin_apply]
    refine originPlaqAvg_dep_one _ _ fun ⟨z, α⟩ hz => ?_
    exact link U z α (hz.trans hK)
  rw [act, obs]
  exact gibbsExpect_comp_emb ι (measurable_wilsonCubeAction K x) (bounded_wilsonCubeAction K x)
    (measurable_originPlaqAvg.comp (measurable_extendCubeConfig K)) ⟨1, fun W => abs_originPlaqAvg_le_one _⟩

lemma cubeWeight_far {K : ℕ} {x : ℝ} {q : Plaq L T} (hqm : q ∈ plaqs L T) (hqx : cubeWeight L T K x q ≠ x)
    {e : Link4 L T} (he : e ∈ edges q) : K - 1 ≤ siteDist4 (base L T) e.1 := by
  by_contra hlt
  have hpair := mem_plaqs.mp hqm
  have h1 : siteDist4 e.1 q.1 ≤ 1 := by
    rw [siteDist4_comm]
    exact siteDist4_le_one_of_mem_plaqLinks4 (e₁ := (q.1, q.2.1)) (ne_of_lt (mem_filter.mp hpair).2)
      (by simp [plaqLinks4]) he
  have h2 := siteDist4_triangle (base L T) e.1 q.1
  obtain ⟨z, hz, hzq⟩ := exists_site (K := K) (x := q.1) (by omega)
  apply hqx
  unfold cubeWeight
  refine ite_eq_left ⟨z4ToCube K z hz.le, ?_, ?_⟩
  · rw [cubeToZ4_z4ToCube K z hz.le, hzq]
  · rw [cubeToZ4_z4ToCube K z hz.le]
    exact ⟨hz.le, (siteZ4Norm_stepSiteZ4_le z _).trans (by omega),
      (siteZ4Norm_stepSiteZ4_le z _).trans (by omega)⟩

lemma cubeWeight_cases (K : ℕ) (x : ℝ) (q : Plaq L T) :
    cubeWeight L T K x q = x ∨ cubeWeight L T K x q = 0 := by
  unfold cubeWeight; split_ifs <;> simp

lemma full_expect {w : Plaq L T → ℝ} {x : ℝ} (hw : ∀ q ∈ plaqs L T, w q = x) :
    gibbsExpect (action w) (origin L T) = meanRect L L L T x := by
  rw [meanRect_eq_wilsonExpect4_originPlaqAvg, wilsonExpect4_eq_gibbsExpect, wilsonAction4_eq_weighted]
  have e1 : (action w : Config4 L T → ℝ) = wilsonWeightedAction4 fun _ _ => x := by
    rw [action_eq_weighted]
    funext U
    unfold wilsonWeightedAction4
    refine sum_congr rfl fun y _ => sum_congr rfl fun p hp => ?_
    exact congrArg (· * _) (hw (y, p) (mem_plaqs.mpr hp))
  rw [e1]
  exact congrArg _ (funext origin_apply)

def NearCube (β : ℝ) : Prop :=
  ∃ a C : ℝ, 1 < a ∧ 0 ≤ C ∧ ∀ (L T K : ℕ) [NeZero L] [NeZero T], 1 ≤ K → 2 * K + 1 ≤ L →
    2 * K + 1 ≤ T → ∀ x : ℝ, 0 ≤ x → x ≤ β →
      |meanRect L L L T x - wilsonCubeExpect K x originPlaqAvg| ≤
        C * ((L : ℝ) ^ 3 * T) * a⁻¹ ^ (K - 1)

theorem mean_near_cube {β γ : ℝ} (hγ : 5 / 6 < γ) (hγ1 : γ ≤ 1) (g : SquareGap β γ) : NearCube β := by
  classical
  obtain ⟨a, C, ha, hC, sw⟩ := switch_off hγ hγ1 g
  refine ⟨a, 30 * C, ha, by positivity, ?_⟩
  intro L T K _ _ hK hKL hKT x hx0 hx1
  set D := (plaqs L T).filter fun q => cubeWeight L T K x q ≠ x
  have far : ∀ q ∈ D, ∀ e ∈ edges q, K - 1 ≤ siteDist4 (base L T) e.1 := fun q hq e he =>
    cubeWeight_far (mem_filter.mp hq).1 (mem_filter.mp hq).2 he
  have cw := cubeWeight_cases (L := L) (T := T) K x
  have main := sw L T (by omega) (by omega) (base L T) (origin L T) (support L T) (K - 1) abs_origin_le
    (fun e he U u => origin_indep he U u) (fun e he => support_near he) D (filter_subset _ _) far
    (fun q => if q ∈ plaqs L T then x else cubeWeight L T K x q) (cubeWeight L T K x)
    (fun q => by split_ifs <;> rcases cw q with h | h <;> simp [h, hx0])
    (fun q => by split_ifs <;> rcases cw q with h | h <;> simp [h, hx1, hx0.trans hx1])
    (fun q => by rcases cw q with h | h <;> simp [h, hx0])
    (fun q => by rcases cw q with h | h <;> simp [h, hx1, hx0.trans hx1])
    (fun q hq => by
      split_ifs with hm
      · by_contra hne
        exact hq (mem_filter.mpr ⟨hm, fun h => hne h.symm⟩)
      · rfl)
  rw [cube_expect hK hKL hKT] at main
  have full : gibbsExpect (action fun q : Plaq L T => if q ∈ plaqs L T then x else cubeWeight L T K x q)
      (origin L T) = meanRect L L L T x := full_expect fun q hq => ite_eq_left hq
  rw [full] at main
  refine main.trans ?_
  have ai : 0 ≤ a⁻¹ ^ (K - 1) := pow_nonneg (inv_nonneg.mpr (by linarith)) _
  have cD : (D.card : ℝ) ≤ 6 * ((L : ℝ) ^ 3 * T) := by
    have h1 : D.card ≤ (plaqs L T).card := card_filter_le _ _
    have h2 : (plaqs L T).card = L * (L * (L * T)) * 6 := by
      unfold plaqs
      rw [card_product, card_univ]
      have : (plaqPairs4).card = 6 := by decide
      rw [this]
      simp [Fintype.card_prod]
    have h3 : (D.card : ℝ) ≤ ((L * (L * (L * T)) * 6 : ℕ) : ℝ) := by exact_mod_cast h1.trans h2.le
    push_cast at h3
    calc (D.card : ℝ) ≤ L * (L * (L * T)) * 6 := h3
      _ = _ := by ring
  have cS : √((support L T).card : ℝ) ≤ 5 := by
    rw [show (5 : ℝ) = √25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact (Real.sqrt_sq (by norm_num)).symm]
    refine Real.sqrt_le_sqrt ?_
    have := card_support_le (L := L) (T := T)
    have h : ((support L T).card : ℝ) ≤ 24 := by exact_mod_cast this
    linarith
  have t1 : C * √((support L T).card : ℝ) * a⁻¹ ^ (K - 1) ≤ C * 5 * a⁻¹ ^ (K - 1) := by gcongr
  calc (D.card : ℝ) * (C * √((support L T).card : ℝ) * a⁻¹ ^ (K - 1))
      ≤ 6 * ((L : ℝ) ^ 3 * T) * (C * 5 * a⁻¹ ^ (K - 1)) :=
        mul_le_mul cD t1 (by positivity) (by positivity)
    _ = _ := by ring

end Box

section Gap

lemma poly_decay {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Tendsto (fun t : ℕ => (t : ℝ) ^ 8 * q ^ ((t - 1) / 2 - 1)) atTop (𝓝 0) := by
  set r := √q
  have hr0 : 0 < r := Real.sqrt_pos.mpr h0
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt h0.le h1
  have hq : q = r ^ 2 := (Real.sq_sqrt h0.le).symm
  have lim : Tendsto (fun t : ℕ => r⁻¹ ^ 4 * ((t : ℝ) ^ 8 * r ^ t)) atTop (𝓝 0) := by
    have := (tendsto_pow_const_mul_const_pow_of_lt_one 8 hr0.le hr1).const_mul (r⁻¹ ^ 4)
    rwa [mul_zero] at this
  refine squeeze_zero' (Eventually.of_forall fun t => by positivity) ?_ lim
  filter_upwards [eventually_ge_atTop 4] with t ht
  have e1 : q ^ ((t - 1) / 2 - 1) ≤ r⁻¹ ^ 4 * r ^ t := by
    rw [hq, ← pow_mul]
    have h2 : r ^ (2 * ((t - 1) / 2 - 1) + 4) ≤ r ^ t := pow_le_pow_of_le_one hr0.le hr1.le (by omega)
    calc r ^ (2 * ((t - 1) / 2 - 1)) = r⁻¹ ^ 4 * r ^ (2 * ((t - 1) / 2 - 1) + 4) := by
          rw [pow_add]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc (t : ℝ) ^ 8 * q ^ ((t - 1) / 2 - 1) ≤ (t : ℝ) ^ 8 * (r⁻¹ ^ 4 * r ^ t) :=
        mul_le_mul_of_nonneg_left e1 (by positivity)
    _ = _ := by ring

theorem defect_of_near_cube {β : ℝ} (hβ : 0 ≤ β) (g : NearCube β) :
    ∃ t : ℕ, 3 ≤ t ∧ rectDefect t β ≤ 1 / 1000 := by
  obtain ⟨a, C, ha, hC, near⟩ := g
  have hq0 : 0 < a⁻¹ := inv_pos.mpr (by linarith)
  have hq1 : a⁻¹ < 1 := inv_lt_one_of_one_lt₀ ha
  have lim : Tendsto (fun t : ℕ => 324 * β * (81 * C) * ((t : ℝ) ^ 8 * a⁻¹ ^ ((t - 1) / 2 - 1))) atTop (𝓝 0) := by
    simpa using (poly_decay hq0 hq1).const_mul (324 * β * (81 * C))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 1000)))
  set t := max 5 N
  have ht : 5 ≤ t := le_max_left _ _
  refine ⟨t, by omega, ?_⟩
  have : NeZero t := ⟨by omega⟩
  have : NeZero (3 * t) := ⟨by omega⟩
  have : NeZero (2 * t) := ⟨by omega⟩
  set K := (t - 1) / 2
  have diff : ∀ x ∈ Set.Icc (0 : ℝ) β,
      meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x ≤
        81 * C * (t : ℝ) ^ 4 * a⁻¹ ^ (K - 1) := by
    intro x hx
    have h1 := near (3 * t) t K (by omega) (by omega) (by omega) x hx.1 hx.2
    have h2 := near (3 * t) (2 * t) K (by omega) (by omega) (by omega) x hx.1 hx.2
    have h3 := abs_sub_le (meanRect (3 * t) (3 * t) (3 * t) t x) (wilsonCubeExpect K x originPlaqAvg)
      (meanRect (3 * t) (3 * t) (3 * t) (2 * t) x)
    rw [abs_sub_comm (wilsonCubeExpect K x originPlaqAvg)] at h3
    refine (le_abs_self _).trans (h3.trans ((add_le_add h1 h2).trans (le_of_eq ?_)))
    push_cast; ring
  have int := intervalIntegral.integral_mono_on (μ := volume) hβ
    (((meanRect_cont (3 * t) (3 * t) (3 * t) t).sub
      (meanRect_cont (3 * t) (3 * t) (3 * t) (2 * t))).intervalIntegrable 0 β)
    (continuous_const.intervalIntegrable 0 β) diff
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at int
  rw [← rectDefect_identity t β]
  calc 324 * (t : ℝ) ^ 4 * ∫ x in (0 : ℝ)..β,
        meanRect (3 * t) (3 * t) (3 * t) t x - meanRect (3 * t) (3 * t) (3 * t) (2 * t) x
      ≤ 324 * (t : ℝ) ^ 4 * (β * (81 * C * (t : ℝ) ^ 4 * a⁻¹ ^ (K - 1))) :=
        mul_le_mul_of_nonneg_left int (by positivity)
    _ = 324 * β * (81 * C) * ((t : ℝ) ^ 8 * a⁻¹ ^ ((t - 1) / 2 - 1)) := by simp only [K]; ring
    _ ≤ 1 / 1000 := (hN t (le_max_right _ _)).le

theorem defect_of_square_gap {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 5 / 6 < γ) (hγ1 : γ ≤ 1) (g : SquareGap β γ) :
    ∃ t : ℕ, 3 ≤ t ∧ rectDefect t β ≤ 1 / 1000 := defect_of_near_cube hβ (mean_near_cube hγ hγ1 g)

theorem volume_gap_of_near_cube {β a_time : ℝ} (hβ : 0 ≤ β) (g : NearCube β) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m := by
  obtain ⟨t, ht, hdef⟩ := defect_of_near_cube hβ g
  have tpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  refine ⟨3 * t, by omega, Real.log (125 / 98) / ((t : ℝ) * a_time),
    div_pos (Real.log_pos (by norm_num)) (mul_pos tpos ha), fun n hn => ?_⟩
  exact wilson_transferGap_of_defect ht hn hβ ha hdef

theorem volume_gap_of_square_gap {β γ a_time : ℝ} (hβ : 0 ≤ β) (hγ : 5 / 6 < γ) (hγ1 : γ ≤ 1)
    (g : SquareGap β γ) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m :=
  volume_gap_of_near_cube hβ (mean_near_cube hγ hγ1 g) ha

end Gap

section Small

open YMMassGap.QuantumRigidity.Concrete4DWeakLattice (su2ChordDist su2ChordSq)
open YMMassGap.WeakCoupling.LoopAction (IsLip LinearInLinks variance_le chord_mul_left chord_mul_right chord_inv
  chord_nonneg chord_self length_smul)

def staple (i : Fin 4) (u : Fin 4 → SU2) : SU2 :=
  match i with
  | 0 => (u 1 * (u 2)⁻¹ * (u 3)⁻¹)⁻¹
  | 1 => ((u 2)⁻¹ * (u 3)⁻¹ * u 0)⁻¹
  | 2 => ((u 1)⁻¹ * (u 0)⁻¹ * u 3)⁻¹
  | 3 => (u 2 * (u 1)⁻¹ * (u 0)⁻¹)⁻¹

lemma square_staple (u : Fin 4 → SU2) (i : Fin 4) (v : SU2) :
    SU2.normTrace (square (Function.update u i v)) = qdot v.1 (staple i u).1 := by
  have key : ∀ S : SU2, qdot v.1 (S⁻¹).1 = SU2.normTrace (v * S) := fun S => by
    rw [qdot_su2_eq_normTrace_mul_inv, inv_inv]
  match i with
  | 0 =>
    simp only [staple]
    rw [key]
    simp [square, mul_assoc]
  | 1 =>
    simp only [staple]
    rw [key]
    have : v * ((u 2)⁻¹ * (u 3)⁻¹ * u 0) = (v * (u 2)⁻¹ * (u 3)⁻¹) * u 0 := by group
    rw [this, SU2.normTrace_mul_comm]
    simp [square, mul_assoc]
  | 2 =>
    simp only [staple]
    rw [key]
    have : v * ((u 1)⁻¹ * (u 0)⁻¹ * u 3) = (v * (u 1)⁻¹ * (u 0)⁻¹) * u 3 := by group
    rw [this, SU2.normTrace_mul_comm, ← SU2.normTrace_inv]
    simp [square, mul_assoc]
  | 3 =>
    simp only [staple]
    rw [key, ← SU2.normTrace_inv]
    simp [square, mul_assoc]

lemma staple_move {i d : Fin 4} {u v : Fin 4 → SU2} (h : ∀ x, x ≠ d → u x = v x) :
    su2ChordDist (staple i u) (staple i v) ≤ if i = d then 0 else su2ChordDist (u d) (v d) := by
  fin_cases i <;> fin_cases d <;>
    simp [staple, h 0, h 1, h 2, h 3, chord_mul_left, chord_mul_right, chord_inv, chord_self]

def lipschitz : Subalgebra ℝ (Fun (Fin 4)) where
  carrier := {F | ∃ v, IsLip (F : (Fin 4 → SU2) → ℝ) v}
  mul_mem' := by
    rintro F G ⟨v, hF⟩ ⟨w, hG⟩
    obtain ⟨M, hM⟩ := bounded F
    obtain ⟨N, hN⟩ := bounded G
    have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM fun _ => 1)
    have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN fun _ => 1)
    refine ⟨fun e => M * w e + N * v e, fun e => add_nonneg (mul_nonneg hM0 (hG.1 e)) (mul_nonneg hN0 (hF.1 e)),
      fun U V e h => ?_⟩
    calc |F U * G U - F V * G V| = |F U * (G U - G V) + G V * (F U - F V)| := by ring_nf
      _ ≤ |F U| * |G U - G V| + |G V| * |F U - F V| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ M * (w e * su2ChordDist (U e) (V e)) + N * (v e * su2ChordDist (U e) (V e)) :=
          add_le_add (mul_le_mul (hM U) (hG.2 U V e h) (abs_nonneg _) hM0)
            (mul_le_mul (hN V) (hF.2 U V e h) (abs_nonneg _) hN0)
      _ = _ := by ring
  add_mem' := by
    rintro F G ⟨v, hF⟩ ⟨w, hG⟩
    refine ⟨fun e => v e + w e, fun e => add_nonneg (hF.1 e) (hG.1 e), fun U V e h => ?_⟩
    calc |F U + G U - (F V + G V)| = |(F U - F V) + (G U - G V)| := by ring_nf
      _ ≤ v e * su2ChordDist (U e) (V e) + w e * su2ChordDist (U e) (V e) :=
          (abs_add_le _ _).trans (add_le_add (hF.2 U V e h) (hG.2 U V e h))
      _ = _ := by ring
  algebraMap_mem' c := ⟨fun _ => 0, fun _ => le_rfl, fun U V e _ => by simp [Algebra.algebraMap_eq_smul_one]⟩

lemma coordinate_le (u v : SU2) (k : Fin 4) : |u.1 k - v.1 k| ≤ su2ChordDist u v := by
  unfold su2ChordDist su2ChordSq
  refine Real.abs_le_sqrt ?_
  have : qnormSq (u.1 - v.1) = ∑ k, (u.1 k - v.1 k) ^ 2 := by
    rw [Fin.sum_univ_four]
    unfold qnormSq qdot
    simp only [Pi.sub_apply]
    ring
  rw [this]
  exact single_le_sum (f := fun k => (u.1 k - v.1 k) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)

lemma lipschitz_dense (F : Fun (Fin 4)) : F ∈ lipschitz.topologicalClosure := by
  rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints lipschitz]
  · exact Algebra.mem_top
  · intro U V hUV
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hUV
    obtain ⟨k, hk⟩ := Function.ne_iff.mp fun h => hi (Subtype.ext h)
    refine ⟨fun W => (W i).1 k, ⟨⟨fun W => (W i).1 k, ?_⟩, ⟨fun e => if e = i then 1 else 0, ?_, ?_⟩, rfl⟩, hk⟩
    · exact (WeakCoupling.LoopAction.continuous_coord k).comp (continuous_apply i)
    · intro e; dsimp only; split_ifs <;> norm_num
    · intro W W' e h
      change |(W i).1 k - (W' i).1 k| ≤ _
      by_cases he : e = i
      · subst he
        simpa using coordinate_le (W e) (W' e) k
      · rw [h i fun hh => he hh.symm, sub_self, abs_zero]
        simp [he]

lemma continuous_expect {E : Type*} [Fintype E] [DecidableEq E] (S : Fun E) :
    Continuous fun F : Fun E => gibbsExpect S F := by
  have h : Continuous fun F : Fun E => form S 1 F :=
    AddMonoidHomClass.continuous_of_bound (form S 1) 1 fun F => by
      rw [one_mul, Real.norm_eq_abs]
      refine abs_gibbsExpect_le (F := fun U => (1 : Fun E) U * F U) (measurable S) (bounded S)
        ((measurable (1 : Fun E)).mul (measurable F)) fun U => ?_
      change |1 * F U| ≤ ‖F‖
      rw [one_mul]
      exact F.norm_coe_le_norm U
  refine h.congr fun F => congrArg (gibbsExpect S) (funext fun U => one_mul _)

lemma continuous_avg {E : Type*} [Fintype E] [DecidableEq E] (S : Fun E) (e : E) : Continuous (avg S e) :=
  AddMonoidHomClass.continuous_of_bound (avg S e) 1 fun F => by
    rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg F)]
    exact fun U => abs_singleLinkCond_le (measurable S) (bounded S) (measurable F)
      (fun V => F.norm_coe_le_norm V) e U

theorem square_gap_small {β : ℝ} (h0 : 0 ≤ β) (h1 : 3 * β / 4 < 1) : SquareGap β (1 - 3 * β / 4) := by
  intro b h hb0 hb1 _ F
  set S := squareAction b h
  set A : Fin 4 → (Fin 4 → SU2) → Fin 4 → ℝ := fun i U k => h i k + b * (staple i U).1 k
  have lin : LinearInLinks (S : (Fin 4 → SU2) → ℝ) A (fun i d => if i = d then 0 else b) := by
    refine ⟨fun i U => ⟨∑ j ∈ univ.erase i, qdot (U j).1 (h j), fun u => ?_⟩, fun i d U V huv => ?_,
      fun i d => by split_ifs <;> simp [hb0], fun i d => by simp only [eq_comm], fun i => by simp⟩
    · change b * SU2.normTrace (square (Function.update U i u)) +
        ∑ j, qdot (Function.update U i u j).1 (h j) = _
      rw [square_staple, ← add_sum_erase _ _ (mem_univ i), Function.update_self,
        sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]]
      have : qdot u.1 (A i U) = qdot u.1 (h i) + b * qdot u.1 (staple i U).1 := by
        simp only [A, qdot]; ring
      rw [this]; ring
    · have e1 : A i U - A i V = b • ((staple i U).1 - (staple i V).1) := by
        funext k; simp only [A, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [e1, length_smul, abs_of_nonneg hb0]
      have := mul_le_mul_of_nonneg_left (staple_move (i := i) huv) hb0
      refine this.trans (le_of_eq ?_)
      split_ifs <;> ring
  have row : ∀ i : Fin 4, ∑ d, (if i = d then 0 else b) ≤ 4 * (3 * β / 4) := fun i => by
    have : ∑ d, (if i = d then 0 else b) = 3 * b := by
      rw [← add_sum_erase _ _ (mem_univ i), ite_eq_left rfl, zero_add,
        sum_congr rfl fun d hd => ite_eq_right (ne_of_mem_erase hd).symm, sum_const,
        card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    rw [this]; linarith
  have closed : IsClosed {F : Fun (Fin 4) | (1 - 3 * β / 4) *
      (gibbsExpect S (F * F : Fun (Fin 4)) - gibbsExpect S F ^ 2) ≤
        ∑ i, gibbsExpect S ((F - avg S i F) * (F - avg S i F) : Fun (Fin 4))} := by
    refine isClosed_le ?_ ?_
    · exact continuous_const.mul (((continuous_expect S).comp (continuous_id.mul continuous_id)).sub
        ((continuous_expect S).pow 2))
    · refine continuous_finsetSum _ fun i _ => (continuous_expect S).comp ?_
      exact (continuous_id.sub (continuous_avg S i)).mul (continuous_id.sub (continuous_avg S i))
  have all : (lipschitz.topologicalClosure : Set (Fun (Fin 4))) ⊆ {F : Fun (Fin 4) | (1 - 3 * β / 4) *
      (gibbsExpect S (F * F : Fun (Fin 4)) - gibbsExpect S F ^ 2) ≤
        ∑ i, gibbsExpect S ((F - avg S i F) * (F - avg S i F) : Fun (Fin 4))} := by
    rw [Subalgebra.topologicalClosure_coe]
    refine closure_minimal ?_ closed
    rintro G ⟨v, hG⟩
    have main := variance_le (S := ⟨S, S.continuous⟩) lin (by linarith : 0 ≤ 3 * β / 4) h1 row hG
    have pos : 0 < 1 - 3 * β / 4 := by linarith
    have left : gibbsExpect S (fun U => (G U - gibbsExpect S G) ^ 2) =
        gibbsExpect S (G * G : Fun (Fin 4)) - gibbsExpect S G ^ 2 := by
      set m := gibbsExpect S G
      have : (fun U => (G U - m) ^ 2) = fun U => (G * G : Fun (Fin 4)) U - (2 * m * G U - m ^ 2) := by
        funext U; change _ = G U * G U - _; ring
      rw [this, gibbsExpect_sub (measurable S) (bounded S) (measurable (G * G)) (bounded (G * G))
        ((measurable G).const_mul _ |>.sub_const _) (bounded ((2 * m) • G - ContinuousMap.const _ (m ^ 2))),
        gibbsExpect_sub (measurable S) (bounded S) ((measurable G).const_mul _) (bounded ((2 * m) • G))
          measurable_const ⟨|m ^ 2|, fun _ => le_rfl⟩, gibbsExpect_const_mul,
        gibbsExpect_const (measurable S) (bounded S)]
      ring
    change gibbsExpect S (fun U => (G U - gibbsExpect S G) ^ 2) ≤ _ at main
    rw [left] at main
    have right : ∀ i, gibbsExpect S (fun U => (G U - singleLinkCond S i G U) ^ 2) =
        gibbsExpect S ((G - avg S i G) * (G - avg S i G) : Fun (Fin 4)) := fun i =>
      congrArg (gibbsExpect S) (funext fun U => sq _)
    change _ ≤ 1 / (1 - 3 * β / 4) * ∑ i, gibbsExpect S (fun U => (G U - singleLinkCond S i G U) ^ 2) at main
    simp_rw [right] at main
    change (1 - 3 * β / 4) * _ ≤ _
    calc (1 - 3 * β / 4) * (gibbsExpect S (G * G : Fun (Fin 4)) - gibbsExpect S G ^ 2)
        ≤ (1 - 3 * β / 4) * (1 / (1 - 3 * β / 4) *
            ∑ i, gibbsExpect S ((G - avg S i G) * (G - avg S i G) : Fun (Fin 4))) :=
          mul_le_mul_of_nonneg_left main pos.le
      _ = _ := by rw [← mul_assoc, mul_one_div_cancel pos.ne', one_mul]
  have fin := all (lipschitz_dense F)
  have e1 : gibbsExpect S (fun U => F U ^ 2) = gibbsExpect S (F * F : Fun (Fin 4)) :=
    congrArg (gibbsExpect S) (funext fun U => sq _)
  have e2 : ∀ i, gibbsExpect S (fun U => (F U - singleLinkCond S i F U) ^ 2) =
      gibbsExpect S ((F - avg S i F) * (F - avg S i F) : Fun (Fin 4)) := fun i =>
    congrArg (gibbsExpect S) (funext fun U => sq _)
  rw [e1]
  simp_rw [e2]
  exact fin

theorem volume_gap_small {β a_time : ℝ} (h0 : 0 ≤ β) (h1 : β < 2 / 9) (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m :=
  volume_gap_of_square_gap h0 (by linarith) (by linarith) (square_gap_small h0 (by linarith)) ha

end Small

end Results.YMPlaquetteGap
