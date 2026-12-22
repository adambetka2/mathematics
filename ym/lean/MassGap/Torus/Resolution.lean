module

public import MassGap.Torus.Spectrum

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false
open MeasureTheory Set Real Topology Filter
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep
open scoped InnerProductSpace

namespace YMMassGap.Torus

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsProbabilityMeasure μ] {K : X → X → ℝ}

def compose (μ : Measure X) (A B : X → X → ℝ) (x y : X) : ℝ := ∫ z, A x z * B z y ∂μ

abbrev Regular₂ (A : X → X → ℝ) : Prop := Continuous (fun p : X × X => A p.1 p.2)

omit [T2Space X] [SecondCountableTopology X] in
theorem compose_cont {A B : X → X → ℝ} (ha : Regular₂ A) (hb : Regular₂ B) :
    Regular₂ (compose μ A B) :=
  cp ((ha.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).mul
    (hb.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))

omit [CompactSpace X] [T2Space X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] in
theorem transpose_cont {A : X → X → ℝ} (ha : Regular₂ A) : Regular₂ (fun x y => A y x) :=
  ha.comp (continuous_snd.prodMk continuous_fst)

theorem op_compose {A B : X → X → ℝ} (ha : Regular₂ A) (hb : Regular₂ B) (f : Lp ℝ 2 μ) :
    op μ (compose_cont (μ := μ) ha hb) f = op μ ha (op μ hb f) := by
  refine vec_dense.induction_on (p := fun f =>
    op μ (compose_cont (μ := μ) ha hb) f = op μ ha (op μ hb f)) f ?_ ?_
  · exact isClosed_eq (op μ _).continuous ((op μ ha).continuous.comp (op μ hb).continuous)
  · intro u
    rw [op_vec,op_vec,op_vec]
    congr 1
    ext x
    change (∫ y, (∫ z, A x z * B z y ∂μ) * u y ∂μ) = ∫ z, A x z * ∫ y, B z y * u y ∂μ ∂μ
    have h : Continuous (fun p : X × X => A x p.2 * (B p.2 p.1 * u p.1)) :=
      (ha.comp (continuous_const.prodMk continuous_snd)).mul
        ((hb.comp (continuous_snd.prodMk continuous_fst)).mul (u.continuous.comp continuous_fst))
    simp_rw [← integral_mul_const, ← integral_const_mul]
    rw [← integral_integral_swap (f := fun y z => A x z * (B z y * u y)) (ci h)]
    simp_rw [mul_assoc]

omit [T2Space X] in
theorem hs_transpose {A : X → X → ℝ} (ha : Regular₂ A) :
    hs μ (fun x y => A y x) = hs μ A := by
  unfold hs dot
  exact integral_integral_swap (f := fun x y => A y x * A y x)
    (ci ((transpose_cont ha).mul (transpose_cont ha)))

def pair (μ : Measure X) (K B : X → X → ℝ) (s e : ℕ) : ℝ :=
  hs μ (compose μ (chain μ K s) (compose μ B (chain μ K e)))

theorem pair_swap (hc : Regular₂ K) (sym : ∀ x y, K x y = K y x) {B : X → X → ℝ}
    (hb : Regular₂ B) (s e : ℕ) : pair μ K B s e = pair μ K (fun x y => B y x) e s := by
  have cs := iter_cont (μ := μ) hc (s-1)
  have ce := iter_cont (μ := μ) hc (e-1)
  have ss := iter_sym (μ := μ) hc sym (s-1)
  have se := iter_sym (μ := μ) hc sym (e-1)
  unfold pair chain
  rw [← hs_transpose (compose_cont cs (compose_cont hb ce))]
  congr 1
  funext x y
  change (∫ z, iter μ K (s-1) y z * ∫ w, B z w * iter μ K (e-1) w x ∂μ ∂μ) =
    ∫ w, iter μ K (e-1) x w * ∫ z, B z w * iter μ K (s-1) z y ∂μ ∂μ
  have h : Continuous (fun p : X × X =>
      iter μ K (s-1) y p.1 * (B p.1 p.2 * iter μ K (e-1) p.2 x)) :=
    (cs.comp (continuous_const.prodMk continuous_fst)).mul
      (hb.mul (ce.comp (continuous_snd.prodMk continuous_const)))
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap
    (f := fun z w => iter μ K (s-1) y z * (B z w * iter μ K (e-1) w x)) (ci h)]
  refine integral_congr_ae (Eventually.of_forall fun w => integral_congr_ae
    (Eventually.of_forall fun z => ?_))
  dsimp only
  rw [se w x, ss y z]
  ring

structure Resolution (μ : Measure X) [IsProbabilityMeasure μ] (K : X → X → ℝ)
    (hc : Regular₂ K) where
  ι : Type
  b : HilbertBasis ι ℝ (Lp ℝ 2 μ)
  l : ι → ℝ
  eig : ∀ i, op μ hc (b i) = l i • b i
  o : ι
  top : ℝ
  pos : 0 < top
  vac : l o = top
  bound : ∀ i, l i ^ 2 ≤ top^2
  num : {i : ι // i ≠ o ∧ l i ≠ 0} → ℕ
  inj : Function.Injective num

theorem exists_resolution [μ.IsOpenPosMeasure] [Nonempty X] (hc : Regular₂ K)
    (hp : ∀ x y, 0 < K x y) (sym : ∀ x y, K x y = K y x) : Nonempty (Resolution μ K hc) := by
  obtain ⟨ι,b,l,eig⟩ := exists_eigenbasis (op_compact (μ := μ) hc) (op_symm hc sym)
  have glue := gluing (μ := μ) hc hp sym
  obtain ⟨w,L,hL,lev⟩ := glue.levels
  have d := lev 1 (by decide)
  rw [pow_one] at d
  change Level μ K w L at d
  have upper (f : Lp ℝ 2 μ) : ‖op μ hc f‖^2 ≤ L^2 * ‖f‖^2 := by
    refine vec_dense.induction_on (p := fun f => ‖op μ hc f‖^2 ≤ L^2 * ‖f‖^2) f ?_ ?_
    · exact isClosed_le ((op μ hc).continuous.norm.pow 2)
        (continuous_const.mul (continuous_norm.pow 2))
    · intro u
      rw [op_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, vec_inner, vec_inner]
      have h := d.upper u.continuous
      rwa [weight_act] at h
  have bound (i : ι) : l i ^ 2 ≤ L^2 := by
    have h := upper (b i)
    rwa [eig, norm_smul, b.orthonormal.1 i, mul_one, one_pow, mul_one, Real.norm_eq_abs,
      sq_abs] at h
  let W : C(X,ℝ) := ⟨w,d.state.cont⟩
  have eW : op μ hc (vec μ W) = L • vec μ W := by
    rw [op_vec, ← map_smul]
    exact congrArg (vec μ) (ContinuousMap.ext fun x => congrFun d.eig x)
  have nW : vec μ W ≠ 0 := by
    intro h
    have p := d.wp
    have q := vec_inner (μ := μ) W W
    rw [h,inner_zero_left] at q
    exact p.ne q
  obtain ⟨o,ho⟩ : ∃ o, l o = L := by
    by_contra! hn
    apply nW
    have z (i : ι) : ⟪b i,vec μ W⟫_ℝ = 0 := by
      have s := op_symm (μ := μ) hc sym (b i) (vec μ W)
      change ⟪op μ hc (b i),vec μ W⟫_ℝ = ⟪b i,op μ hc (vec μ W)⟫_ℝ at s
      rw [eig,eW,real_inner_smul_left,inner_smul_right] at s
      have e : (l i - L) * ⟪b i,vec μ W⟫_ℝ = 0 := by linarith only [s]
      exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (hn i))
    have h := b.hasSum_norm_inner_sq (vec μ W)
    simp only [z, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h
    exact norm_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp (h.unique hasSum_zero))
  have count : {i : ι | i ≠ o ∧ l i ≠ 0}.Countable := by
    have s := (chain_hasSum (μ := μ) hc eig (t := 1) (by decide)).summable.countable_support
    refine s.mono fun i hi => ?_
    rw [Function.mem_support, pow_one]
    exact pow_ne_zero 2 hi.2
  have : Countable {i : ι // i ≠ o ∧ l i ≠ 0} := count.to_subtype
  obtain ⟨e,he⟩ := exists_injective_nat {i : ι // i ≠ o ∧ l i ≠ 0}
  exact ⟨⟨ι,b,l,eig,o,L,hL,ho,bound,e,he⟩⟩

namespace Resolution
variable {hc : Regular₂ K} (R : Resolution μ K hc)

def ratio (i : R.ι) : ℝ := R.l i ^ 2 / R.top^2

theorem ratio_mem (i : R.ι) : R.ratio i ∈ Icc (0:ℝ) 1 :=
  ⟨div_nonneg (sq_nonneg _) (sq_nonneg _),
    (div_le_one (pow_pos R.pos 2)).mpr (R.bound i)⟩

theorem ratio_vac : R.ratio R.o = 1 := by
  unfold ratio
  rw [R.vac]
  exact div_self (pow_pos R.pos 2).ne'

def lift (w : R.ι → ℝ) : ℕ → ℝ := Function.extend R.num (fun s => w s.1) 0

theorem lift_out (w : R.ι → ℝ) {n : ℕ} (h : ¬ ∃ s, R.num s = n) : R.lift w n = 0 := by
  unfold lift
  rw [Function.extend_apply' _ _ _ h]
  rfl

def r : ℕ → ℝ := R.lift R.ratio

theorem lift_mem {w : R.ι → ℝ} {S : Set ℝ} (h₀ : (0:ℝ) ∈ S) (hw : ∀ i, w i ∈ S) (n : ℕ) :
    R.lift w n ∈ S := by
  unfold lift
  by_cases h : ∃ s, R.num s = n
  · obtain ⟨s,rfl⟩ := h
    rw [R.inj.extend_apply]
    exact hw _
  · rw [Function.extend_apply' _ _ _ h]
    exact h₀

theorem r_mem (n : ℕ) : R.r n ∈ Icc (0:ℝ) 1 :=
  R.lift_mem (S := Icc (0:ℝ) 1) ⟨le_rfl,zero_le_one⟩ R.ratio_mem n

theorem excited {w : R.ι → ℝ} {S : ℝ} {t : ℕ} (ht : 0 < t)
    (h : HasSum (fun i => R.ratio i ^ t * w i) S) :
    HasSum (fun n => R.r n ^ t * R.lift w n) (S - w R.o) := by
  classical
  have q := h.sub (hasSum_ite_eq R.o (w R.o))
  have e : HasSum (fun i => if i = R.o then 0 else R.ratio i ^ t * w i) (S - w R.o) := by
    refine q.congr_fun fun i => ?_
    by_cases hi : i = R.o
    · subst hi
      simp [R.ratio_vac]
    · simp [hi]
  have s : HasSum (fun i : {i : R.ι // i ≠ R.o ∧ R.l i ≠ 0} => R.ratio i.1 ^ t * w i.1)
      (S - w R.o) := by
    have k := (hasSum_subtype_iff_of_support_subset
      (s := {i : R.ι | i ≠ R.o ∧ R.l i ≠ 0}) (fun i hi => ?_)).mpr e
    · refine k.congr_fun fun i => ?_
      change _ = if i.1 = R.o then 0 else _
      rw [ite_eq_right i.2.1]
    · rw [Function.mem_support] at hi
      refine ⟨fun h => hi (ite_eq_left h),fun h => hi ?_⟩
      have z : R.ratio i = 0 := by unfold ratio; rw [h]; simp
      simp [z, ht.ne']
  refine (R.inj.hasSum_iff ?_).mp (s.congr_fun fun i => ?_)
  · intro n hn
    have z : R.r n = 0 := R.lift_out _ fun ⟨s,hs⟩ => hn ⟨s,hs⟩
    rw [z, zero_pow ht.ne', zero_mul]
  · change R.r (R.num i) ^ t * R.lift w (R.num i) = _
    unfold r lift
    rw [R.inj.extend_apply, R.inj.extend_apply]

theorem top_pow (t : ℕ) : 0 < (R.top^2)^t := pow_pos (pow_pos R.pos 2) t

theorem trace {t : ℕ} (ht : 0 < t) :
    HasSum (fun n => R.r n ^ t) (hs μ (chain μ K t) / (R.top^2)^t - 1) := by
  have h : HasSum (fun i => R.ratio i ^ t * 1) (hs μ (chain μ K t) / (R.top^2)^t) := by
    refine ((chain_hasSum hc R.eig ht).div_const _).congr_fun fun i => ?_
    unfold ratio
    rw [mul_one, div_pow]
  refine (R.excited ht h).congr_fun fun n => ?_
  by_cases hn : ∃ s, R.num s = n
  · obtain ⟨s,rfl⟩ := hn
    unfold lift
    rw [R.inj.extend_apply, mul_one]
  · have z : R.r n = 0 := R.lift_out _ hn
    rw [z, zero_pow ht.ne', zero_mul]

def diagonal {B : X → X → ℝ} (hb : Regular₂ B) (s : ℕ) (i : R.ι) : ℝ :=
  ‖op μ (compose_cont (μ := μ) (iter_cont (μ := μ) hc (s-1)) hb) (R.b i)‖^2

theorem diagonal_nonneg {B : X → X → ℝ} (hb : Regular₂ B) (s : ℕ) (i : R.ι) :
    0 ≤ R.diagonal hb s i := sq_nonneg _

theorem pair_sum {B : X → X → ℝ} (hb : Regular₂ B) (s : ℕ) {e : ℕ} (he : 0 < e) :
    HasSum (fun i => R.ratio i ^ e * R.diagonal hb s i) (pair μ K B s e / (R.top^2)^e) := by
  have cs := iter_cont (μ := μ) hc (s-1)
  have ce := iter_cont (μ := μ) hc (e-1)
  have h := (hs_hasSum (compose_cont (μ := μ) cs (compose_cont (μ := μ) hb ce)) R.b).div_const
    ((R.top^2)^e)
  refine h.congr_fun fun i => ?_
  rw [op_compose cs (compose_cont hb ce), op_compose hb ce, op_power hc R.eig, map_smul, map_smul,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold ratio diagonal
  rw [op_compose cs hb, div_pow, ← pow_mul, ← pow_mul, ← pow_mul, show (e-1+1)*2 = 2*e by omega]
  ring

end Resolution
end YMMassGap.Torus
