module

public import MassGap.WeakCoupling.IndependentLinks

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped BigOperators
open Set Filter Topology Real Finset MeasureTheory
open YMMassGap YMMassGap.ScaleAnomaly
open YMMassGap.MasterAssembly.SU2SchwingerDyson (qdot qnormSq fwdStaple4 bwdStaple4 stapleSum4
  qnormSq_stapleSum4_le)

namespace YMMassGap.WeakCoupling

variable {L T : ℕ} [NeZero L] [NeZero T]

def side (x : Site4 L T) (p : Fin 4 × Fin 4) (i : Fin 4) : Link4 L T :=
  match i with
  | 0 => (x, p.1)
  | 1 => (stepSite4 x p.1, p.2)
  | 2 => (stepSite4 x p.2, p.1)
  | 3 => (x, p.2)

def Isolated (I : Finset (Link4 L T)) : Prop :=
  ∀ x, ∀ p ∈ plaqPairs4, ∀ i j, side x p i ∈ I → side x p j ∈ I → i = j

lemma side_mem_links (x : Site4 L T) (p : Fin 4 × Fin 4) (i : Fin 4) : side x p i ∈ links x p := by
  fin_cases i <;> simp [side, links]

lemma side_of_mem_links {x : Site4 L T} {p : Fin 4 × Fin 4} {e : Link4 L T} (h : e ∈ links x p) :
    ∃ i, side x p i = e := by
  simp only [links, Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩

lemma side_injective (hL : 2 ≤ L) (hT : 2 ≤ T) (x : Site4 L T) {p : Fin 4 × Fin 4}
    (hp : p.1 ≠ p.2) : Function.Injective (side x p) := by
  have s1 : stepSite4 x p.1 ≠ x := stepSite4_ne_self hL hT x p.1
  have s2 : stepSite4 x p.2 ≠ x := stepSite4_ne_self hL hT x p.2
  intro i j h
  fin_cases i <;> fin_cases j <;>
    simp_all [side, Prod.ext_iff, eq_comm]

theorem isolated_iff (hL : 2 ≤ L) (hT : 2 ≤ T) (I : Finset (Link4 L T)) :
    Isolated I ↔ ∀ x, ∀ p ∈ plaqPairs4, ∀ e ∈ I, ∀ e' ∈ I, e ∈ links x p → e' ∈ links x p →
      e = e' := by
  constructor
  · intro iso x p hp e he e' he' h h'
    obtain ⟨i, rfl⟩ := side_of_mem_links h
    obtain ⟨j, rfl⟩ := side_of_mem_links h'
    rw [iso x p hp i j he he']
  · intro sep x p hp i j hi hj
    exact side_injective hL hT x (pair_ne hp)
      (sep x p hp _ hi _ hj (side_mem_links x p i) (side_mem_links x p j))

def sideStaple (U : Config4 L T) (x : Site4 L T) (p : Fin 4 × Fin 4) (i : Fin 4) : SU2 :=
  match i with
  | 0 => fwdStaple4 U x p.1 p.2
  | 1 => bwdStaple4 U (stepSite4 x p.1) p.2 p.1
  | 2 => bwdStaple4 U (stepSite4 x p.2) p.1 p.2
  | 3 => fwdStaple4 U x p.2 p.1

lemma trace_mul_inv_qdot (g h : SU2) : SU2.normTrace (g * h⁻¹) = qdot g.1 h.1 :=
  SU2.normTrace_mul_inv g h

lemma trace_inv_mul_qdot (g h : SU2) : SU2.normTrace (h * g⁻¹) = qdot g.1 h.1 := by
  rw [trace_mul_inv_qdot]
  unfold qdot; ring

lemma trace_side (V : Config4 L T) (x : Site4 L T) (p : Fin 4 × Fin 4) (i : Fin 4) :
    SU2.normTrace (plaquetteHol4 V x p.1 p.2) = qdot (V (side x p i)).1 (sideStaple V x p i).1 := by
  unfold plaquetteHol4
  fin_cases i
  · change _ = qdot (V (x, p.1)).1 (fwdStaple4 V x p.1 p.2).1
    rw [← trace_mul_inv_qdot]
    unfold fwdStaple4
    congr 1
    group
  · change _ = qdot (V (stepSite4 x p.1, p.2)).1 (bwdStaple4 V (stepSite4 x p.1) p.2 p.1).1
    rw [← trace_mul_inv_qdot]
    unfold bwdStaple4
    rw [backSite4_stepSite4, ← SU2.normTrace_conj (V (x, p.1))⁻¹]
    congr 1
    group
  · change _ = qdot (V (stepSite4 x p.2, p.1)).1 (bwdStaple4 V (stepSite4 x p.2) p.1 p.2).1
    rw [← trace_inv_mul_qdot]
    unfold bwdStaple4
    rw [backSite4_stepSite4, ← SU2.normTrace_conj (V (x, p.2))⁻¹]
    congr 1
    group
  · change _ = qdot (V (x, p.2)).1 (fwdStaple4 V x p.2 p.1).1
    rw [← trace_inv_mul_qdot]
    unfold fwdStaple4
    congr 1

lemma sideStaple_congr {V U : Config4 L T} {x : Site4 L T} {p : Fin 4 × Fin 4} {i : Fin 4}
    (h : ∀ j, j ≠ i → V (side x p j) = U (side x p j)) :
    sideStaple V x p i = sideStaple U x p i := by
  have h0 : i ≠ 0 → V (x, p.1) = U (x, p.1) := fun n => h 0 n.symm
  have h1 : i ≠ 1 → V (stepSite4 x p.1, p.2) = U (stepSite4 x p.1, p.2) := fun n => h 1 n.symm
  have h2 : i ≠ 2 → V (stepSite4 x p.2, p.1) = U (stepSite4 x p.2, p.1) := fun n => h 2 n.symm
  have h3 : i ≠ 3 → V (x, p.2) = U (x, p.2) := fun n => h 3 n.symm
  fin_cases i
  · change fwdStaple4 V x p.1 p.2 = fwdStaple4 U x p.1 p.2
    unfold fwdStaple4
    rw [h1 (by decide), h2 (by decide), h3 (by decide)]
  · change bwdStaple4 V (stepSite4 x p.1) p.2 p.1 = bwdStaple4 U (stepSite4 x p.1) p.2 p.1
    unfold bwdStaple4
    rw [backSite4_stepSite4, h0 (by decide), h2 (by decide), h3 (by decide)]
  · change bwdStaple4 V (stepSite4 x p.2) p.1 p.2 = bwdStaple4 U (stepSite4 x p.2) p.1 p.2
    unfold bwdStaple4
    rw [backSite4_stepSite4, h0 (by decide), h1 (by decide), h3 (by decide)]
  · change fwdStaple4 V x p.2 p.1 = fwdStaple4 U x p.2 p.1
    unfold fwdStaple4
    rw [h0 (by decide), h1 (by decide), h2 (by decide)]

lemma mix_inside {I : Finset (Link4 L T)} {e : Link4 L T} (h : e ∈ I) (U W : Config4 L T) :
    mix I U W e = W e := ite_eq_left h

lemma mix_outside {I : Finset (Link4 L T)} {e : Link4 L T} (h : e ∉ I) (U W : Config4 L T) :
    mix I U W e = U e := ite_eq_right h

lemma trace_mix {I : Finset (Link4 L T)} (iso : Isolated I) (U W : Config4 L T) (x : Site4 L T)
    {p : Fin 4 × Fin 4} (hp : p ∈ plaqPairs4) :
    SU2.normTrace (plaquetteHol4 (mix I U W) x p.1 p.2) =
      ∑ i, (if side x p i ∈ I then qdot (W (side x p i)).1 (sideStaple U x p i).1 else 0) +
        if ∃ i, side x p i ∈ I then 0 else SU2.normTrace (plaquetteHol4 U x p.1 p.2) := by
  by_cases h : ∃ i, side x p i ∈ I
  · obtain ⟨i, hi⟩ := h
    have others : ∀ j, j ≠ i → side x p j ∉ I := fun j ne hj => ne (iso x p hp j i hj hi)
    rw [ite_eq_left ⟨i, hi⟩, add_zero, Finset.sum_eq_single i
      (fun j _ ne => ite_eq_right (others j ne)) (fun n => absurd (Finset.mem_univ i) n),
      ite_eq_left hi, trace_side _ x p i, mix_inside hi,
      sideStaple_congr fun j ne => mix_outside (others j ne) U W]
  · have none : ∀ i, side x p i ∉ I := fun i hi => h ⟨i, hi⟩
    rw [ite_eq_right h, Finset.sum_eq_zero fun i _ => ite_eq_right (none i), zero_add]
    unfold plaquetteHol4
    have h0 : mix I U W (x, p.1) = U (x, p.1) := mix_outside (none 0) U W
    have h1 : mix I U W (stepSite4 x p.1, p.2) = U (stepSite4 x p.1, p.2) := mix_outside (none 1) U W
    have h2 : mix I U W (stepSite4 x p.2, p.1) = U (stepSite4 x p.2, p.1) := mix_outside (none 2) U W
    have h3 : mix I U W (x, p.2) = U (x, p.2) := mix_outside (none 3) U W
    rw [h0, h1, h2, h3]

def stepEquiv (ν : Fin 4) : Site4 L T ≃ Site4 L T where
  toFun x := stepSite4 x ν
  invFun x := backSite4 x ν
  left_inv x := backSite4_stepSite4 x ν
  right_inv x := stepSite4_backSite4 x ν

lemma sum_at_link (φ : Site4 L T → ℝ) (d : Fin 4) (e : Link4 L T) :
    ∑ x, (if ((x, d) : Link4 L T) = e then φ x else 0) = if d = e.2 then φ e.1 else 0 := by
  obtain ⟨y, κ⟩ := e
  by_cases h : d = κ
  · simp only [Prod.mk.injEq, h, and_true, ite_true, Finset.sum_ite_eq', Finset.mem_univ]
  · simp only [Prod.mk.injEq, h, and_false, ite_false, Finset.sum_const_zero]

lemma sum_at_step (φ : Site4 L T → ℝ) (d ν : Fin 4) (e : Link4 L T) :
    ∑ x, (if ((stepSite4 x ν, d) : Link4 L T) = e then φ (stepSite4 x ν) else 0) =
      if d = e.2 then φ e.1 else 0 := by
  rw [← sum_at_link φ d e]
  exact (stepEquiv ν).sum_comp fun x => if ((x, d) : Link4 L T) = e then φ x else 0

lemma sum_pairs_through (g : Fin 4 → Fin 4 → ℝ) (κ : Fin 4) :
    ∑ p ∈ plaqPairs4, ((if p.1 = κ then g p.1 p.2 else 0) + if p.2 = κ then g p.2 p.1 else 0) =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ κ), g κ ν := by
  unfold plaqPairs4
  rw [Finset.sum_filter, Finset.sum_filter, Fintype.sum_prod_type]
  fin_cases κ <;> simp [Fin.sum_univ_four, add_assoc]

lemma sum_sides (U : Config4 L T) (φ : SU2 → ℝ) (e : Link4 L T) :
    ∑ x, ∑ p ∈ plaqPairs4, ∑ i, (if side x p i = e then φ (sideStaple U x p i) else 0) =
      ∑ ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ e.2),
        (φ (fwdStaple4 U e.1 e.2 ν) + φ (bwdStaple4 U e.1 e.2 ν)) := by
  rw [Finset.sum_comm, ← sum_pairs_through (fun μ ν => φ (fwdStaple4 U e.1 μ ν) +
    φ (bwdStaple4 U e.1 μ ν)) e.2]
  refine Finset.sum_congr rfl fun p _ => ?_
  have s0 : ∑ x, (if side x p 0 = e then φ (sideStaple U x p 0) else 0) =
      if p.1 = e.2 then φ (fwdStaple4 U e.1 p.1 p.2) else 0 :=
    sum_at_link (fun x => φ (fwdStaple4 U x p.1 p.2)) p.1 e
  have s1 : ∑ x, (if side x p 1 = e then φ (sideStaple U x p 1) else 0) =
      if p.2 = e.2 then φ (bwdStaple4 U e.1 p.2 p.1) else 0 :=
    sum_at_step (fun x => φ (bwdStaple4 U x p.2 p.1)) p.2 p.1 e
  have s2 : ∑ x, (if side x p 2 = e then φ (sideStaple U x p 2) else 0) =
      if p.1 = e.2 then φ (bwdStaple4 U e.1 p.1 p.2) else 0 :=
    sum_at_step (fun x => φ (bwdStaple4 U x p.1 p.2)) p.1 p.2 e
  have s3 : ∑ x, (if side x p 3 = e then φ (sideStaple U x p 3) else 0) =
      if p.2 = e.2 then φ (fwdStaple4 U e.1 p.2 p.1) else 0 :=
    sum_at_link (fun x => φ (fwdStaple4 U x p.2 p.1)) p.2 e
  simp only [Fin.sum_univ_four]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s0, s1, s2, s3]
  split_ifs <;> ring

lemma qdot_staples (U : Config4 L T) (e : Link4 L T) (u : SU2) :
    qdot u.1 (stapleSum4 U e) =
      ∑ x, ∑ p ∈ plaqPairs4, ∑ i, (if side x p i = e then qdot u.1 (sideStaple U x p i).1 else 0) := by
  rw [sum_sides U (fun s => qdot u.1 s.1) e]
  unfold stapleSum4 qdot
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ν _ => by ring

def frozenTrace (I : Finset (Link4 L T)) (U : Config4 L T) : ℝ :=
  ∑ x, ∑ p ∈ plaqPairs4,
    if ∃ i, side x p i ∈ I then 0 else SU2.normTrace (plaquetteHol4 U x p.1 p.2)

theorem trace_sum_mix {I : Finset (Link4 L T)} (iso : Isolated I) (U W : Config4 L T) :
    ∑ x, ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 (mix I U W) x p.1 p.2) =
      ∑ e ∈ I, qdot (W e).1 (stapleSum4 U e) + frozenTrace I U := by
  have moving : ∑ e ∈ I, qdot (W e).1 (stapleSum4 U e) = ∑ x, ∑ p ∈ plaqPairs4, ∑ i,
      (if side x p i ∈ I then qdot (W (side x p i)).1 (sideStaple U x p i).1 else 0) := by
    simp_rw [qdot_staples]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_ite_eq I (side x p i) fun e => qdot (W e).1 (sideStaple U x p i).1
  unfold frozenTrace
  rw [moving, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p hp => trace_mix iso U W x hp

lemma staple_strength_le (U : Config4 L T) (e : Link4 L T) : fieldStrength (stapleSum4 U e) ≤ 6 := by
  unfold fieldStrength
  rw [show (6 : ℝ) = √36 by rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (qnormSq_stapleSum4_le U e)

theorem stage_fields_exist {I : Finset (Link4 L T)} (iso : Isolated I) (U : Config4 L T) :
    ∃ (G : Link4 L T → Fin 4 → ℝ) (c : ℝ), (∀ e, fieldStrength (G e) ≤ 6) ∧
      ∀ W : Config4 L T, ∑ x, ∑ p ∈ plaqPairs4,
        SU2.normTrace (plaquetteHol4 (mix I U W) x p.1 p.2) = ∑ e ∈ I, qdot (W e).1 (G e) + c :=
  ⟨stapleSum4 U, frozenTrace I U, staple_strength_le U, trace_sum_mix iso U⟩

theorem wilson_stage {I : Finset (Link4 L T)} (iso : Isolated I) (β : ℝ) (U W : Config4 L T) :
    wilsonAction4 β (mix I U W) =
      -fieldEnergy I (fun e k => β * stapleSum4 U e k) W + β * frozenTrace I U := by
  unfold wilsonAction4 fieldEnergy
  rw [trace_sum_mix iso, mul_add, neg_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold qdot; ring

lemma continuous_mix_right (I : Finset (Link4 L T)) (U : Config4 L T) :
    Continuous fun W => mix I U W :=
  (continuous_mix I).comp (continuous_const.prodMk continuous_id)

lemma mix_update_inside {I : Finset (Link4 L T)} {e : Link4 L T} (h : e ∈ I) (U W : Config4 L T)
    (g : SU2) : mix I U (Function.update W e g) = Function.update (mix I U W) e g := by
  funext e'
  by_cases same : e' = e
  · subst same
    rw [mix_inside h, Function.update_self, Function.update_self]
  · rw [Function.update_of_ne same]
    unfold mix
    rw [Function.update_of_ne same]

lemma mix_update_outside {I : Finset (Link4 L T)} {e : Link4 L T} (h : e ∉ I) (U W : Config4 L T)
    (g : SU2) : mix I U (Function.update W e g) = mix I U W := by
  funext e'
  by_cases inside : e' ∈ I
  · have ne : e' ≠ e := fun q => h (q ▸ inside)
    rw [mix_inside inside, mix_inside inside, Function.update_of_ne ne]
  · rw [mix_outside inside, mix_outside inside]

lemma stage_deriv {I : Finset (Link4 L T)} (U : Config4 L T) {e : Link4 L T} {a : Fin 3}
    {F XF : Config4 L T → ℝ} (h : HasLinkLeftDeriv e a F XF) :
    HasLinkLeftDeriv e a (fun W => F (mix I U W)) fun W => if e ∈ I then XF (mix I U W) else 0 := by
  have cm := continuous_mix_right I U
  by_cases inside : e ∈ I
  · simp only [ite_eq_left inside]
    refine ⟨h.1.comp cm, h.2.1.comp cm, fun W t => ?_⟩
    have d := h.2.2 (mix I U W) t
    simp only [mix_update_inside inside]
    rwa [mix_inside inside] at d
  · simp only [ite_eq_right inside]
    refine ⟨h.1.comp cm, continuous_const, fun W t => ?_⟩
    simp only [mix_update_outside inside]
    exact hasDerivAt_const t _

theorem isolated_stage_gap {I : Finset (Link4 L T)} (iso : Isolated I) {β : ℝ} (hβ : 0 ≤ β)
    (U : Config4 L T) {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ W, (F (mix I U W) - (∫ V, F (mix I U V) * Real.exp (wilsonAction4 β (mix I U V))
        ∂configHaar4 L T) / ∫ V, Real.exp (wilsonAction4 β (mix I U V)) ∂configHaar4 L T) ^ 2 *
          Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T ≤
      ∫ W, (∑ e ∈ I, ∑ a, 1 / (1 / 2 + β * fieldStrength (stapleSum4 U e) / 5) *
        XF e a (mix I U W) ^ 2) * Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T := by
  obtain ⟨G, hG⟩ : ∃ G : Link4 L T → Fin 4 → ℝ, G = fun e k => β * stapleSum4 U e k := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = Real.exp (β * frozenTrace I U) := ⟨_, rfl⟩
  have pos : 0 < K := hK ▸ Real.exp_pos _
  have weight : ∀ W, Real.exp (wilsonAction4 β (mix I U W)) = Real.exp (-fieldEnergy I G W) * K :=
    fun W => by rw [wilson_stage iso, Real.exp_add, hG, hK]
  have h := independent_links_gap I G fun e a => stage_deriv (I := I) U (hF e a)
  have rates : ∀ W, ∑ e, ∑ a, 1 / linkRate I G e *
      (if e ∈ I then XF e a (mix I U W) else 0) ^ 2 =
      ∑ e ∈ I, ∑ a, 1 / (1 / 2 + β * fieldStrength (stapleSum4 U e) / 5) *
        XF e a (mix I U W) ^ 2 := by
    intro W
    rw [← Finset.sum_subset (Finset.subset_univ I) fun e _ out => Finset.sum_eq_zero fun a _ => by
      rw [ite_eq_right out]; ring]
    refine Finset.sum_congr rfl fun e inside => Finset.sum_congr rfl fun a _ => ?_
    unfold linkRate
    rw [ite_eq_left inside, ite_eq_left inside, hG, fieldStrength_scale hβ]
  simp_rw [rates] at h
  simp_rw [weight, ← mul_assoc]
  rw [integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const,
    mul_div_mul_right _ _ pos.ne']
  exact mul_le_mul_of_nonneg_right h pos.le

theorem isolated_stage_strong_gap {I : Finset (Link4 L T)} (iso : Isolated I) {β : ℝ} (hβ : 0 ≤ β)
    (U : Config4 L T) {g : ℝ} (hg : 0 ≤ g) (strong : ∀ e ∈ I, g ≤ fieldStrength (stapleSum4 U e))
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ W, (F (mix I U W) - (∫ V, F (mix I U V) * Real.exp (wilsonAction4 β (mix I U V))
        ∂configHaar4 L T) / ∫ V, Real.exp (wilsonAction4 β (mix I U V)) ∂configHaar4 L T) ^ 2 *
          Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T ≤
      1 / (1 / 2 + β * g / 5) * ∫ W, (∑ e ∈ I, ∑ a, XF e a (mix I U W) ^ 2) *
        Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T := by
  have cm := continuous_mix_right I U
  have cw : Continuous fun W => Real.exp (wilsonAction4 β (mix I U W)) :=
    Real.continuous_exp.comp ((continuous_wilsonAction4 β).comp cm)
  have cX : ∀ e a, Continuous fun W => XF e a (mix I U W) ^ 2 := fun e a =>
    ((hF e a).2.1.comp cm).pow 2
  refine (isolated_stage_gap iso hβ U hF).trans ?_
  rw [← integral_const_mul]
  refine integral_mono (integrable_of_continuous ((continuous_finsetSum _ fun e _ =>
      continuous_finsetSum _ fun a _ => continuous_const.mul (cX e a)).mul cw))
    (integrable_of_continuous (continuous_const.mul ((continuous_finsetSum _ fun e _ =>
      continuous_finsetSum _ fun a _ => cX e a).mul cw))) fun W => ?_
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun e he => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine one_div_le_one_div_of_le (by positivity) ?_
  have := mul_le_mul_of_nonneg_left (strong e he) hβ
  linarith

theorem isolated_stage_uniform_gap {I : Finset (Link4 L T)} (iso : Isolated I) {β : ℝ} (hβ : 0 ≤ β)
    (U : Config4 L T) {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    ∫ W, (F (mix I U W) - (∫ V, F (mix I U V) * Real.exp (wilsonAction4 β (mix I U V))
        ∂configHaar4 L T) / ∫ V, Real.exp (wilsonAction4 β (mix I U V)) ∂configHaar4 L T) ^ 2 *
          Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T ≤
      2 * ∫ W, (∑ e ∈ I, ∑ a, XF e a (mix I U W) ^ 2) * Real.exp (wilsonAction4 β (mix I U W))
        ∂configHaar4 L T := by
  have h := isolated_stage_strong_gap iso hβ U le_rfl (fun e _ => fieldStrength_nonneg _) hF
  rwa [mul_zero, zero_div, add_zero, one_div_one_div] at h

def stageMean (β : ℝ) (I : Finset (Link4 L T)) (U : Config4 L T) (H : Config4 L T → ℝ) : ℝ :=
  (∫ W, H (mix I U W) * Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T) /
    ∫ W, Real.exp (wilsonAction4 β (mix I U W)) ∂configHaar4 L T

theorem isolated_stage_strong_variance {I : Finset (Link4 L T)} (iso : Isolated I) {β : ℝ}
    (hβ : 0 ≤ β) (U : Config4 L T) {g : ℝ} (hg : 0 ≤ g)
    (strong : ∀ e ∈ I, g ≤ fieldStrength (stapleSum4 U e))
    {F : Config4 L T → ℝ} {XF : Link4 L T → Fin 3 → Config4 L T → ℝ}
    (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    stageMean β I U (fun V => (F V - stageMean β I U F) ^ 2) ≤
      1 / (1 / 2 + β * g / 5) * stageMean β I U fun V => ∑ e ∈ I, ∑ a, XF e a V ^ 2 := by
  unfold stageMean
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (isolated_stage_strong_gap iso hβ U hg strong hF)
    (integral_nonneg fun W => (Real.exp_pos _).le)

theorem isolated_stage_uniform_variance {I : Finset (Link4 L T)} (iso : Isolated I) {β : ℝ}
    (hβ : 0 ≤ β) (U : Config4 L T) {F : Config4 L T → ℝ}
    {XF : Link4 L T → Fin 3 → Config4 L T → ℝ} (hF : ∀ e a, HasLinkLeftDeriv e a F (XF e a)) :
    stageMean β I U (fun V => (F V - stageMean β I U F) ^ 2) ≤
      2 * stageMean β I U fun V => ∑ e ∈ I, ∑ a, XF e a V ^ 2 := by
  unfold stageMean
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (isolated_stage_uniform_gap iso hβ U hF)
    (integral_nonneg fun W => (Real.exp_pos _).le)

end YMMassGap.WeakCoupling
