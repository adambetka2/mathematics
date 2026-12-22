module

public import MassGap.Torus.Zeros
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter Metric
open scoped Classical

namespace YMMassGap.Torus

section Product
variable {I X : Type} [Fintype I] [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

theorem mixed (C : Finset I) : MeasurePreserving
    (fun p : (I → X) × (I → X) => C.piecewise p.1 p.2)
    ((Measure.pi fun _ : I => ν).prod (Measure.pi fun _ : I => ν)) (Measure.pi fun _ : I => ν) := by
  have hm : Measurable (fun p : (I → X) × (I → X) => C.piecewise p.1 p.2) := by
    refine measurable_pi_iff.mpr fun i => ?_
    by_cases h : i ∈ C
    · simp only [Finset.piecewise,h,ite_true]
      exact (measurable_pi_apply i).comp measurable_fst
    · simp only [Finset.piecewise,h,ite_false]
      exact (measurable_pi_apply i).comp measurable_snd
  refine ⟨hm,(Measure.pi_eq fun S hS => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hS)]
  have pre : (fun p : (I → X) × (I → X) => C.piecewise p.1 p.2) ⁻¹' univ.pi S =
      (univ.pi fun i => if i ∈ C then S i else univ) ×ˢ
        (univ.pi fun i => if i ∈ C then univ else S i) := by
    ext p
    simp only [mem_preimage, Set.mem_pi, mem_univ, forall_true_left, mem_prod, Finset.piecewise]
    constructor
    · intro h
      refine ⟨fun i => ?_,fun i => ?_⟩ <;> have := h i <;> by_cases c : i ∈ C <;> simp_all
    · rintro ⟨h₁,h₂⟩ i
      have a := h₁ i
      have b := h₂ i
      by_cases c : i ∈ C <;> simp_all
  rw [pre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases c : i ∈ C <;> simp [c]

end Product

structure Factors (I J G : Type) [Fintype I] [TopologicalSpace G] (ε : ℝ) (s Δ : ℕ) where
  h : J → (I → G) → ℂ
  cont : ∀ j, Continuous (h j)
  supp : J → Finset I
  local_ : ∀ j U V, (∀ i ∈ supp j, U i = V i) → h j U = h j V
  near : ∀ j U, ‖h j U - 1‖ ≤ ε
  size : ∀ j, (supp j).card ≤ s
  few : ∀ (S : Finset J) (i : I), (S.filter fun j => i ∈ supp j).card ≤ Δ

section Factors
variable {I J G : Type} [Fintype I] [TopologicalSpace G]

theorem pw_cont {Y : Type} [TopologicalSpace Y] (B : Finset I) {u v : Y → I → G}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun y => B.piecewise (u y) (v y) := by
  refine continuous_pi fun i => ?_
  by_cases h : i ∈ B
  · simp only [Finset.piecewise,h,ite_true]
    exact (continuous_apply i).comp hu
  · simp only [Finset.piecewise,h,ite_false]
    exact (continuous_apply i).comp hv

variable {ε : ℝ} {s Δ : ℕ} (H : Factors I J G ε s Δ)

theorem prod_cont (S : Finset J) : Continuous fun U => ∏ j ∈ S, H.h j U :=
  continuous_finsetProd _ fun j _ => H.cont j

variable [CompactSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G)

def held (S : Finset J) (B : Finset I) (V : I → G) : ℂ :=
  ∫ U, ∏ j ∈ S, H.h j (B.piecewise V U) ∂Measure.pi fun _ : I => ν

variable [IsProbabilityMeasure ν]

theorem integrable_cont {Y E : Type} [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y] [NormedAddCommGroup E]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : Y → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem held_congr (S : Finset J) (B : Finset I) {V W : I → G} (h : ∀ i ∈ B, V i = W i) :
    held H ν S B V = held H ν S B W := by
  unfold held
  congr 1
  funext U
  refine Finset.prod_congr rfl fun j _ => congrArg _ ?_
  funext i
  by_cases b : i ∈ B
  · simp [Finset.piecewise,b,h i b]
  · simp [Finset.piecewise,b]

theorem held_cont (S : Finset J) (B : Finset I) : Continuous (held H ν S B) := by
  have c : Continuous (Function.uncurry fun V U : I → G => ∏ j ∈ S, H.h j (B.piecewise V U)) :=
    (prod_cont H S).comp (pw_cont B continuous_fst continuous_snd)
  have := continuous_parametric_integral_of_continuous
    (μ := Measure.pi fun _ : I => ν) c isCompact_univ
  rw [Measure.restrict_univ] at this
  exact this

theorem split_off (S : Finset J) (B E : Finset I) (V : I → G) {g : (I → G) → ℂ}
    (hg : Continuous g) (loc : ∀ U W, (∀ i ∈ E, U i = W i) → g U = g W) :
    (∫ U, g U * ∏ j ∈ S, H.h j (B.piecewise V U) ∂Measure.pi fun _ : I => ν) =
      ∫ U, g U * held H ν S (B ∪ E) (B.piecewise V U) ∂Measure.pi fun _ : I => ν := by
  have m := mixed (ν := ν) E
  have c : Continuous fun U => g U * ∏ j ∈ S, H.h j (B.piecewise V U) :=
    hg.mul ((prod_cont H S).comp (pw_cont B continuous_const continuous_id))
  rw [← m.map_eq, integral_map m.measurable.aemeasurable c.aestronglyMeasurable, m.map_eq]
  refine (integral_prod _ (integrable_cont
    (c.comp (pw_cont E continuous_fst continuous_snd)))).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  dsimp only
  unfold held
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_)
  dsimp only [Function.comp_apply]
  have e₁ : g (E.piecewise U W) = g U := loc _ _ fun i hi => by simp [Finset.piecewise,hi]
  have e₂ : B.piecewise V (E.piecewise U W) = (B ∪ E).piecewise (B.piecewise V U) W := by
    funext i
    by_cases b : i ∈ B <;> by_cases e : i ∈ E <;> simp [Finset.piecewise,b,e]
  rw [e₁, e₂]

theorem held_average (S : Finset J) (B : Finset I) (l : I) (V : I → G) :
    held H ν S B V = ∫ U, held H ν S (insert l B) (B.piecewise V U) ∂Measure.pi fun _ : I => ν := by
  have e := split_off H ν S B {l} V (g := fun _ => 1) continuous_const fun _ _ _ => rfl
  simp only [one_mul] at e
  refine e.trans ?_
  rw [Finset.union_comm, ← Finset.insert_eq]

theorem sweep_norm {S : Finset J} {κ : ℝ} (hκ : 0 ≤ κ)
    (one : ∀ (B : Finset I) (l : I) (V : I → G),
      ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) ≤
        κ * ‖held H ν S B V‖) (B : Finset I) (V : I → G) (E : Finset I) :
    ∫ U, ‖held H ν S (B ∪ E) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) ≤
      κ^E.card * ‖held H ν S B V‖ := by
  induction E using Finset.induction_on with
  | empty =>
    have e (U : I → G) : held H ν S (B ∪ ∅) (B.piecewise V U) = held H ν S B V := by
      rw [Finset.union_empty]
      exact held_congr H ν S B fun i hi => by simp [Finset.piecewise,hi]
    simp_rw [e]
    simp
  | insert l E hl ih =>
    have m := mixed (ν := ν) (B ∪ E)
    have c : Continuous fun U => ‖held H ν S (B ∪ insert l E) (B.piecewise V U)‖ :=
      ((held_cont H ν S _).comp (pw_cont B continuous_const continuous_id)).norm
    have pair : Continuous fun p : (I → G) × (I → G) =>
        ‖held H ν S (B ∪ insert l E) (B.piecewise V ((B ∪ E).piecewise p.1 p.2))‖ :=
      c.comp (pw_cont (B ∪ E) continuous_fst continuous_snd)
    have split : ∫ U, ‖held H ν S (B ∪ insert l E) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) =
        ∫ U, ∫ W, ‖held H ν S (B ∪ insert l E) (B.piecewise V ((B ∪ E).piecewise U W))‖
          ∂(Measure.pi fun _ : I => ν) ∂(Measure.pi fun _ : I => ν) := by
      conv_lhs => rw [← m.map_eq, integral_map m.measurable.aemeasurable c.aestronglyMeasurable]
      exact integral_prod _ (integrable_cont pair)
    rw [split, Finset.card_insert_of_notMem hl]
    have step (U : I → G) :
        ∫ W, ‖held H ν S (B ∪ insert l E) (B.piecewise V ((B ∪ E).piecewise U W))‖
          ∂(Measure.pi fun _ : I => ν) ≤ κ * ‖held H ν S (B ∪ E) (B.piecewise V U)‖ := by
      refine (le_of_eq ?_).trans (one (B ∪ E) l (B.piecewise V U))
      refine integral_congr_ae (Eventually.of_forall fun W => ?_)
      dsimp only
      rw [Finset.union_insert]
      congr 2
      funext i
      by_cases b : i ∈ B <;> by_cases e : i ∈ E <;> simp [Finset.piecewise,b,e]
    have ci : Continuous fun U => ‖held H ν S (B ∪ E) (B.piecewise V U)‖ :=
      ((held_cont H ν S _).comp (pw_cont B continuous_const continuous_id)).norm
    refine (integral_mono (integrable_cont pair).integral_prod_left
      ((integrable_cont ci).const_mul κ) step).trans ?_
    rw [integral_const_mul, pow_succ]
    have := mul_le_mul_of_nonneg_left ih hκ
    linarith only [this]

theorem held_drop {S : Finset J} {l : I} (h : ∀ j ∈ S, l ∉ H.supp j) (B : Finset I) (V : I → G) :
    held H ν S (insert l B) V = held H ν S B V := by
  unfold held
  congr 1
  funext U
  refine Finset.prod_congr rfl fun j hj => H.local_ j _ _ fun i hi => ?_
  have ne : i ≠ l := fun e => h j hj (e ▸ hi)
  by_cases b : i ∈ B <;> simp [Finset.piecewise,b,ne]

theorem held_ne (ε1 : ε < 1) (small : (exp (Δ*ε) - 1) * 2^(s*Δ) ≤ 1/3) (S : Finset J) :
    (∀ (B : Finset I) (V : I → G), held H ν S B V ≠ 0) ∧ ∀ (B : Finset I) (l : I) (V : I → G),
      ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) ≤
        2 * ‖held H ν S B V‖ := by
  induction S using Finset.strongInduction with
  | H S ih =>

  have key (B : Finset I) (l : I) (V : I → G) (meet : ∃ j ∈ S, l ∈ H.supp j) :
      ∃ z : ℂ, z ≠ 0 ∧ ∀ U, ‖held H ν S (insert l B) (B.piecewise V U) - z‖ ≤ 1/3*‖z‖ := by
    let T := S.filter fun j => l ∈ H.supp j
    let R := S.filter fun j => l ∉ H.supp j
    have less : R ⊂ S := by
      refine Finset.filter_ssubset.mpr ?_
      obtain ⟨j,hj,hl⟩ := meet
      exact ⟨j,hj,not_not.mpr hl⟩
    obtain ⟨ne,avg⟩ := ih R less
    let E := T.biUnion H.supp
    have hT : T.card ≤ Δ := H.few S l
    have hE : E.card ≤ s*Δ := by
      refine (Finset.card_biUnion_le_card_mul T H.supp s fun j _ => H.size j).trans ?_
      rw [mul_comm]
      exact Nat.mul_le_mul_left s hT
    refine ⟨held H ν R B V,ne B V,fun U => ?_⟩
    let W := B.piecewise V U
    let C := insert l B
    have same : held H ν R C W = held H ν R B V := by
      rw [held_drop H ν (fun j hj => (Finset.mem_filter.mp hj).2)]
      exact held_congr H ν R B fun i hi => by simp [W,hi]
    let g (X : I → G) : ℂ := ∏ j ∈ T, H.h j (C.piecewise W X) - 1
    have gc : Continuous g :=
      ((prod_cont H T).comp (pw_cont C continuous_const continuous_id)).sub continuous_const
    have gl (X Y : I → G) (h : ∀ i ∈ E, X i = Y i) : g X = g Y := by
      refine congrArg (· - 1) (Finset.prod_congr rfl fun j hj => H.local_ j _ _ fun i hi => ?_)
      have := h i (Finset.mem_biUnion.mpr ⟨j,hj,hi⟩)
      by_cases c : i ∈ C <;> simp [Finset.piecewise,c,this]
    have gb (X : I → G) : ‖g X‖ ≤ exp (Δ*ε) - 1 := by
      have b := Finset.norm_prod_one_add_sub_one_le T fun j => H.h j (C.piecewise W X) - 1
      simp only [add_sub_cancel] at b
      refine b.trans (sub_le_sub_right (exp_le_exp.mpr ?_) 1)
      have e0 : 0 ≤ ε := by
        obtain ⟨j,_⟩ := meet
        exact (norm_nonneg _).trans (H.near j X)
      refine (Finset.sum_le_card_nsmul T _ ε fun j _ => H.near j _).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hT) e0
    have split : held H ν S C W - held H ν R B V =
        ∫ X, g X * held H ν R (C ∪ E) (C.piecewise W X) ∂Measure.pi fun _ : I => ν := by
      rw [← split_off H ν R C E W gc gl, ← same]
      have ci (Q : Finset J) : Continuous fun X => ∏ j ∈ Q, H.h j (C.piecewise W X) :=
        (prod_cont H Q).comp (pw_cont C continuous_const continuous_id)
      refine (integral_sub (integrable_cont (ci S)) (integrable_cont (ci R))).symm.trans ?_
      refine integral_congr_ae (Eventually.of_forall fun X => ?_)
      have e := Finset.prod_filter_mul_prod_filter_not S (fun j => l ∈ H.supp j)
        fun j => H.h j (C.piecewise W X)
      dsimp only
      rw [← e]
      change _ = (∏ j ∈ T, _ - 1) * ∏ j ∈ R, _
      ring
    have hc : Continuous fun X => held H ν R (C ∪ E) (C.piecewise W X) :=
      (held_cont H ν R _).comp (pw_cont C continuous_const continuous_id)
    have η0 : 0 ≤ exp (Δ*ε) - 1 := (norm_nonneg _).trans (gb V)
    have sweep := sweep_norm H ν two_pos.le avg C W E
    rw [same] at sweep
    change ‖held H ν S C W - held H ν R B V‖ ≤ _
    rw [split]
    calc
      _ ≤ ∫ X, (exp (Δ*ε) - 1) * ‖held H ν R (C ∪ E) (C.piecewise W X)‖
          ∂Measure.pi fun _ : I => ν := by
        refine (norm_integral_le_integral_norm _).trans (integral_mono
          (integrable_cont (gc.mul hc).norm) ((integrable_cont hc.norm).const_mul _) fun X => ?_)
        dsimp only
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (gb X) (norm_nonneg _)
      _ ≤ (exp (Δ*ε) - 1) * (2^(s*Δ) * ‖held H ν R B V‖) := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left (sweep.trans ?_) η0
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hE) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right small (norm_nonneg _)

  have near (B : Finset I) (l : I) (V : I → G) (meet : ∃ j ∈ S, l ∈ H.supp j) :
      held H ν S B V ≠ 0 ∧ ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖
        ∂(Measure.pi fun _ : I => ν) ≤ 2 * ‖held H ν S B V‖ := by
    obtain ⟨z,z0,hz⟩ := key B l V meet
    have hc : Continuous fun U => held H ν S (insert l B) (B.piecewise V U) :=
      (held_cont H ν S _).comp (pw_cont B continuous_const continuous_id)
    have p := norm_pos_iff.mpr z0
    have a : ‖held H ν S B V - z‖ ≤ 1/3*‖z‖ := by
      have e : held H ν S B V - z = ∫ U, (held H ν S (insert l B) (B.piecewise V U) - z)
          ∂Measure.pi fun _ : I => ν := by
        rw [integral_sub (integrable_cont hc) (integrable_const z), ← held_average H ν S B l V]
        simp
      rw [e]
      refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hz)).trans_eq ?_
      simp
    have b := norm_sub_norm_le z (z - held H ν S B V)
    rw [sub_sub_cancel, norm_sub_rev z] at b
    refine ⟨norm_pos_iff.mp (by linarith only [a,b,p]),?_⟩
    have c : ∫ U, ‖held H ν S (insert l B) (B.piecewise V U)‖ ∂(Measure.pi fun _ : I => ν) ≤
        ∫ _, 4/3*‖z‖ ∂(Measure.pi fun _ : I => ν) := by
      refine integral_mono (integrable_cont hc.norm) (integrable_const _) fun U => ?_
      have := norm_le_norm_add_norm_sub' (held H ν S (insert l B) (B.piecewise V U)) z
      have := hz U
      dsimp only
      linarith only [this,‹‖held H ν S (insert l B) (B.piecewise V U)‖ ≤ _›]
    rw [integral_const] at c
    simp only [probReal_univ, smul_eq_mul, one_mul] at c
    linarith only [a,b,c,p]
  refine ⟨fun B V => ?_,fun B l V => ?_⟩
  · by_cases meet : ∃ l, ∃ j ∈ S, l ∈ H.supp j
    · obtain ⟨l,meet⟩ := meet
      exact (near B l V meet).1
    · push Not at meet
      have e : held H ν S B V = ∏ j ∈ S, H.h j V := by
        have (U : I → G) : ∏ j ∈ S, H.h j (B.piecewise V U) = ∏ j ∈ S, H.h j V :=
          Finset.prod_congr rfl fun j hj => H.local_ j _ _ fun i hi => absurd hi (meet i j hj)
        unfold held
        simp_rw [this]
        simp
      rw [e]
      refine Finset.prod_ne_zero_iff.mpr fun j _ z => ?_
      have := H.near j V
      rw [z, zero_sub, norm_neg, norm_one] at this
      linarith only [this,ε1]
  · by_cases meet : ∃ j ∈ S, l ∈ H.supp j
    · exact (near B l V meet).2
    · push Not at meet
      have e (U : I → G) : held H ν S (insert l B) (B.piecewise V U) = held H ν S B V := by
        rw [held_drop H ν meet]
        exact held_congr H ν S B fun i hi => by simp [Finset.piecewise,hi]
      simp_rw [e]
      simp only [integral_const, probReal_univ, one_smul]
      linarith only [norm_nonneg (held H ν S B V)]

theorem factors_ne (ε1 : ε < 1) (small : (exp (Δ*ε) - 1) * 2^(s*Δ) ≤ 1/3) (S : Finset J) :
    ∫ U, ∏ j ∈ S, H.h j U ∂(Measure.pi fun _ : I => ν) ≠ 0 := by
  have i : Nonempty G := nonempty_of_isProbabilityMeasure ν
  have h := (held_ne H ν ε1 small S).1 ∅ fun _ => i.some
  unfold held at h
  simpa using h

end Factors

section Gauge
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

abbrev Cells (W ι : Type) := (W × ι × ι) ⊕ (W × ι)

def rim {W ι : Type} (u : ι → W → W) : Cells W ι → Finset (W × ι) :=
  Sum.elim (fun p => {(p.1,p.2.1),(u p.2.1 p.1,p.2.2),(u p.2.2 p.1,p.2.1),(p.1,p.2.2)})
    fun l => {l}

theorem rim_few {W ι : Type} [Fintype ι] {u : ι → W → W} (hu : ∀ i, Function.Injective (u i))
    (S : Finset (Cells W ι)) (l : W × ι) :
    (S.filter fun j => l ∈ rim u j).card ≤ 4*Fintype.card ι + 1 := by
  obtain ⟨q,k⟩ := l
  have fiber (P : Cells W ι → Prop) (f : Cells W ι → ι)
      (inj : ∀ x y, P x → P y → f x = f y → x = y) : (S.filter P).card ≤ Fintype.card ι := by
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) ?_
    intro x hx y hy e
    exact inj x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2 e
  let P₁ : Cells W ι → Prop := Sum.elim (fun p => (q,k) = (p.1,p.2.1)) fun _ => False
  let P₂ : Cells W ι → Prop := Sum.elim (fun p => (q,k) = (u p.2.1 p.1,p.2.2)) fun _ => False
  let P₃ : Cells W ι → Prop := Sum.elim (fun p => (q,k) = (u p.2.2 p.1,p.2.1)) fun _ => False
  let P₄ : Cells W ι → Prop := Sum.elim (fun p => (q,k) = (p.1,p.2.2)) fun _ => False
  let P₅ : Cells W ι → Prop := Sum.elim (fun _ => False) fun l => (q,k) = l
  have h₁ := fiber P₁ (Sum.elim (fun p => p.2.2) fun _ => k) (by
    rintro (⟨p,i,j⟩|_) (⟨p',i',j'⟩|_) <;> simp [P₁]
    rintro rfl rfl rfl rfl rfl
    simp)
  have h₂ := fiber P₂ (Sum.elim (fun p => p.2.1) fun _ => k) (by
    rintro (⟨p,i,j⟩|_) (⟨p',i',j'⟩|_) <;> simp [P₂]
    rintro h rfl h' rfl rfl
    exact ⟨hu _ (h.symm.trans h'),rfl,rfl⟩)
  have h₃ := fiber P₃ (Sum.elim (fun p => p.2.2) fun _ => k) (by
    rintro (⟨p,i,j⟩|_) (⟨p',i',j'⟩|_) <;> simp [P₃]
    rintro h rfl h' rfl rfl
    exact ⟨hu _ (h.symm.trans h'),rfl,rfl⟩)
  have h₄ := fiber P₄ (Sum.elim (fun p => p.2.1) fun _ => k) (by
    rintro (⟨p,i,j⟩|_) (⟨p',i',j'⟩|_) <;> simp [P₄]
    rintro rfl rfl rfl rfl rfl
    simp)
  have h₅ : (S.filter P₅).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    have a := (Finset.mem_filter.mp hx).2
    have b := (Finset.mem_filter.mp hy).2
    revert a b
    rcases x with x|x <;> rcases y with y|y <;> simp [P₅]
    rintro rfl rfl
    rfl
  have sub : (S.filter fun j => (q,k) ∈ rim u j) ⊆
      S.filter P₁ ∪ (S.filter P₂ ∪ (S.filter P₃ ∪ (S.filter P₄ ∪ S.filter P₅))) := by
    intro x hx
    obtain ⟨hS,h⟩ := Finset.mem_filter.mp hx
    simp only [Finset.mem_union, Finset.mem_filter, hS, true_and]
    rcases x with x|x
    · simpa only [rim, Sum.elim_inl, Finset.mem_insert, Finset.mem_singleton, P₁, P₂, P₃, P₄, P₅,
        or_false] using h
    · simpa only [rim, Sum.elim_inr, Finset.mem_singleton, P₁, P₂, P₃, P₄, P₅, false_or] using h
  have c := (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _)) _))
  omega

def weights (D : Action G) {M : ℝ} (hM : D.Bound M) {W ι : Type} [Fintype W] [Fintype ι]
    {u : ι → W → W} (hu : ∀ i, Function.Injective (u i)) (z : ℂ) (hz : ‖z‖ * M ≤ 1) :
    Factors (W × ι) (Cells W ι) G (2*(‖z‖*M)) 4 (4*Fintype.card ι + 1) where
  h := Sum.elim (fun p U => Complex.exp (-(z * ((D.E (hol u U p.1 p.2.1 p.2.2) / 2 : ℝ) : ℂ))))
    fun l U => Complex.exp (-(z * (D.link (U l) : ℂ)))
  cont j := by
    have := D.cont
    have := D.link_cont
    rcases j with j|j
    · have h : Continuous fun U : W × ι → G => D.E (hol u U j.1 j.2.1 j.2.2) / 2 := by
        unfold hol
        fun_prop
      exact (continuous_const.mul (Complex.continuous_ofReal.comp h)).neg.cexp
    · have h : Continuous fun U : W × ι → G => D.link (U j) := by fun_prop
      exact (continuous_const.mul (Complex.continuous_ofReal.comp h)).neg.cexp
  supp := rim u
  local_ j U V h := by
    rcases j with j|j
    · have e : hol u U j.1 j.2.1 j.2.2 = hol u V j.1 j.2.1 j.2.2 := by
        unfold hol
        rw [h (j.1,j.2.1) (by simp [rim]), h (u j.2.1 j.1,j.2.2) (by simp [rim]),
          h (u j.2.2 j.1,j.2.1) (by simp [rim]), h (j.1,j.2.2) (by simp [rim])]
      simp only [Sum.elim_inl, e]
    · simp only [Sum.elim_inr, h j (by simp [rim])]
  near j U := by
    have bound {x : ℝ} (hx : |x| ≤ M) :
        ‖Complex.exp (-(z * (x:ℂ))) - 1‖ ≤ 2*(‖z‖*M) := by
      have n : ‖-(z*(x:ℂ))‖ ≤ ‖z‖*M := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hx (norm_nonneg z)
      have := Complex.norm_exp_sub_one_le (n.trans hz)
      linarith only [this,n]
    rcases j with j|j
    · refine bound ?_
      have := hM.1 (hol u U j.1 j.2.1 j.2.2)
      rw [abs_div, abs_two]
      have := abs_nonneg (D.E (hol u U j.1 j.2.1 j.2.2))
      linarith only [this,hM.1 (hol u U j.1 j.2.1 j.2.2)]
    · exact bound (hM.2 _)
  size j := by
    rcases j with j|j
    · exact Finset.card_le_four
    · simp [rim]
  few S l := by convert rim_few hu S l

theorem shift_inj (a b c t : ℕ) (i : Fin 4) : Function.Injective (shift a b c t i) := by
  intro p q h
  obtain ⟨p₁,p₂,p₃,p₄⟩ := p
  obtain ⟨q₁,q₂,q₃,q₄⟩ := q
  fin_cases i <;> simpa [shift] using h

theorem zero_free_disc (D : Action G) {M : ℝ} (hM : D.Bound M) (ν : Measure G)
    [IsProbabilityMeasure ν] (n : ℕ) {z : ℂ} (hz : ‖z‖*M ≤ 1/2^77) :
    partition (Action.none G) D ν n z ≠ 0 := by
  have hu := shift_inj (2*n) (2*n) (2*n) (2*n)
  have z1 : ‖z‖*M ≤ 1 := hz.trans (by norm_num)
  have M0 : 0 ≤ M := (abs_nonneg _).trans (hM.1 1)
  have z0 : 0 ≤ ‖z‖*M := mul_nonneg (norm_nonneg z) M0
  let H := weights D hM hu z z1
  have small : (exp ((4*Fintype.card (Fin 4) + 1 : ℕ)*(2*(‖z‖*M))) - 1) *
      2^(4*(4*Fintype.card (Fin 4) + 1)) ≤ 1/3 := by
    simp only [Fintype.card_fin]
    have b := Real.exp_bound_div_one_sub_of_interval (x := ((4*4+1 : ℕ):ℝ)*(2*(‖z‖*M)))
      (by positivity) (by push_cast; linarith only [hz])
    have c : 1/(1-((4*4+1 : ℕ):ℝ)*(2*(‖z‖*M))) ≤ 1 + 1/2^71 := by
      rw [div_le_iff₀ (by push_cast; linarith only [hz])]
      push_cast
      have := mul_nonneg z0 z0
      linarith only [hz,z0]
    calc
      _ ≤ (1/2^71 : ℝ) * 2^(4*(4*4+1)) :=
        mul_le_mul_of_nonneg_right (by linarith only [b,c]) (by positivity)
      _ ≤ 1/3 := by norm_num
  have ne := factors_ne H ν (by linarith only [hz]) small Finset.univ
  refine fun e => ne (Eq.trans ?_ e)
  unfold partition
  refine integral_congr_ae (Eventually.of_forall fun U => ?_)
  have none : total (Action.none G) n U = 0 := energy_none _ U
  dsimp only
  rw [none, Complex.ofReal_zero, zero_add, Fintype.prod_sum_type]
  simp only [H, weights, Sum.elim_inl, Sum.elim_inr]
  rw [← Complex.exp_sum, ← Complex.exp_sum, ← Complex.exp_add]
  congr 1
  unfold total energy
  rw [Finset.sum_neg_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← neg_add, ← mul_add]
  congr 2
  simp only [Fintype.sum_prod_type]
  push_cast
  simp only [Finset.sum_div]

theorem zero_free_start (D : Action G) (ν : Measure G) [IsProbabilityMeasure ν] :
    ∃ r > 0, ∀ n, ZeroFree (Action.none G) D ν r r n := by
  obtain ⟨M,M1,hM⟩ := D.bounded
  refine ⟨1/2^78/M,by positivity,fun n c c₀ hc z hz => zero_free_disc D hM ν n ?_⟩
  have M0 : 0 < M := one_pos.trans_le M1
  rw [mem_ball, dist_eq_norm] at hz
  have t := norm_le_norm_add_norm_sub' z (c:ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg c₀] at t
  have : ‖z‖ ≤ 1/2^77/M := by
    refine (show ‖z‖ ≤ 1/2^78/M + 1/2^78/M by linarith only [t,hz,hc]).trans_eq ?_
    ring
  rwa [le_div_iff₀ M0] at this

end Gauge
end YMMassGap.Torus
