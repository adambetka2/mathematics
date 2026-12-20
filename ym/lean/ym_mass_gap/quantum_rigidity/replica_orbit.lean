module

public import ym_mass_gap.quantum_rigidity.replica

/-!
# Disagreement under uniform finite translations, shift-bits.md §4

Averaging a translated event over the group gives an invariant occupation
fraction. Averaging disagreement over both endpoints gives twice the
conditional Bernoulli variance. No freeness of the action is needed.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Finset
open scoped symmDiff
namespace YMMassGap.ReplicaOrbit

variable {X G : Type*} [MeasurableSpace X] [Group G] [Fintype G]
  (μ : Measure X) [IsProbabilityMeasure μ] (T : G → X ≃ᵐ X)

def avg (f : X → ℝ) (x : X) := (∑ g, f (T g x)) / (Fintype.card G:ℝ)

omit [IsProbabilityMeasure μ] in
theorem average_integral (mp : ∀ g, MeasurePreserving (T g) μ μ)
    (f : X → ℝ) (hi : Integrable f μ) :
    (∫ x, avg T f x ∂μ) = ∫ x, f x ∂μ := by
  have : Nonempty G := ⟨1⟩
  have hc (g : G) : Integrable (fun x => f (T g x)) μ := (mp g).integrable_comp_of_integrable hi
  unfold avg
  rw [integral_div,integral_finsetSum _ (fun g _ => hc g)]
  simp_rw [fun g => (mp g).integral_comp' f]
  simp

omit [IsProbabilityMeasure μ] [Group G] in
theorem average_integrable (mp : ∀ g, MeasurePreserving (T g) μ μ)
    (f : X → ℝ) (hi : Integrable f μ) : Integrable (avg T f) μ := by
  exact (integrable_finsetSum _ (fun g _ => (mp g).integrable_comp_of_integrable hi)).div_const _

theorem invariant (act : ∀ g h x, T g (T h x) = T (g*h) x)
    (f : X → ℝ) (h : G) (x : X) : avg T f (T h x) = avg T f x := by
  unfold avg
  simp_rw [act]
  exact congrArg (· / (Fintype.card G:ℝ)) (Equiv.sum_comp (Equiv.mulRight h) (fun g => f (T g x)))

def bit (S : Set X) := S.indicator (fun _ => (1:ℝ))

def different (S : Set X) (g : G) := S ∆ ((T g) ⁻¹' S)

omit [Group G] [Fintype G] in
theorem point (S : Set X) (g : G) (x : X) :
    bit (different T S g) x = bit S x + bit S (T g x) - 2*bit S x*bit S (T g x) := by
  by_cases a : x ∈ S <;> by_cases b : T g x ∈ S <;>
    norm_num [bit,different,Set.mem_symmDiff,a,b]

def mismatch (S : Set X) (x : X) :=
  (∑ g, bit (different T S g) x) / (Fintype.card G:ℝ)

theorem occupation (S : Set X) (x : X) :
    mismatch T S x = bit S x + avg T (bit S) x - 2*bit S x*avg T (bit S) x := by
  unfold mismatch avg
  simp_rw [point]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem conditional (act : ∀ g h x, T g (T h x) = T (g*h) x)
    (S : Set X) (x : X) :
    avg T (mismatch T S) x = 2*avg T (bit S) x*(1-avg T (bit S) x) := by
  unfold avg
  simp_rw [occupation,invariant T act]
  rw [sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
  unfold avg
  field_simp
  ring

def disagreement (S : Set X) :=
  (∑ g, μ.real (different T S g)) / (Fintype.card G:ℝ)

theorem moments (mp : ∀ g, MeasurePreserving (T g) μ μ)
    (act : ∀ g h x, T g (T h x) = T (g*h) x)
    {S : Set X} (hs : MeasurableSet S) :
    (∫ x, 2*avg T (bit S) x*(1-avg T (bit S) x) ∂μ) = disagreement μ T S := by
  have hd (g : G) : MeasurableSet (different T S g) :=
    hs.symmDiff ((T g).measurable hs)
  have hi (g : G) : Integrable (bit (different T S g)) μ :=
    (integrable_const _).indicator (hd g)
  have hm : Integrable (mismatch T S) μ :=
    (integrable_finsetSum _ (fun g _ => hi g)).div_const _
  simp_rw [← conditional T act S]
  rw [average_integral μ T mp _ hm]
  unfold mismatch disagreement
  rw [integral_div,integral_finsetSum _ (fun g _ => hi g)]
  congr 1
  apply sum_congr rfl
  intro g _
  rw [bit,integral_indicator (hd g)]
  simp [measureReal_def]

theorem bound (mp : ∀ g, MeasurePreserving (T g) μ μ)
    (act : ∀ g h x, T g (T h x) = T (g*h) x)
    {S : Set X} (hs : MeasurableSet S) :
    disagreement μ T S ≤ 2*μ.real S*(1-μ.real S) := by
  have hi : Integrable (bit S) μ := (integrable_const _).indicator hs
  have ha := average_integrable μ T mp _ hi
  have : Nonempty G := ⟨1⟩
  have hb (x : X) : ‖avg T (bit S) x‖ ≤ 1 := by
    unfold avg
    rw [norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ (Fintype.card G:ℝ)),
      div_le_iff₀ (show 0 < (Fintype.card G:ℝ) by exact_mod_cast Fintype.card_pos)]
    apply (norm_sum_le _ _).trans
    have e (g : G) : ‖bit S (T g x)‖ ≤ 1 := by
      by_cases h : T g x ∈ S <;> simp [bit,h]
    simpa using sum_le_sum (s := univ) (fun g _ => e g)
  have hsquare : Integrable (fun x => avg T (bit S) x ^ 2) μ := by
    simp_rw [sq]
    exact ha.bdd_mul ha.aestronglyMeasurable (Filter.Eventually.of_forall hb)
  refine Replica.orbit μ ha hsquare ?_ (moments μ T mp act hs)
  rw [average_integral μ T mp _ hi,bit,integral_indicator hs]
  simp [measureReal_def]

/- With two replicas, sharing a uniform shift strictly reduces parity
disagreement whenever the original mean disagreement is positive. -/
omit [IsProbabilityMeasure μ] in
theorem shared_strict (unit : ∀ x, T 1 x = x) (S : Set X)
    (hp : 0 < disagreement μ T S) :
    (∑ g, (1-(1-2*μ.real (different T S g))^2)/2) / (Fintype.card G:ℝ) <
      (1-(1-2*disagreement μ T S)^2)/2 := by
  let d (g : G) := μ.real (different T S g)
  let D := disagreement μ T S
  let n := (Fintype.card G:ℝ)
  have : Nonempty G := ⟨1⟩
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos (α := G)
  have zero : d 1 = 0 := by
    have e : (T 1) ⁻¹' S = S := by ext x; simp [unit]
    simp [d,different,e]
  have pos : 0 < ∑ g, (d g-D)^2 := by
    refine sum_pos' (fun g _ => sq_nonneg _) ⟨1,mem_univ _,?_⟩
    rw [zero,zero_sub,neg_sq]
    exact pow_pos hp _
  have h : ∑ g, d g = D*n := (div_mul_cancel₀ _ hn.ne').symm
  have e (g : G) : (1-(1-2*d g)^2)/2 =
      (1-(1-2*D)^2)/2 + (2-4*D)*(d g-D) - 2*(d g-D)^2 := by ring
  change (∑ g, (1-(1-2*d g)^2)/2) / n < (1-(1-2*D)^2)/2
  rw [div_lt_iff₀ hn]
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,h,
    sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul]
  unfold n
  linarith

end YMMassGap.ReplicaOrbit
