module

public import ym_mass_gap.shift.wilson
public import ym_mass_gap.torus.couplings

/-!
# Cancellation at every time slice

An arbitrary part of the one-step kernel fixed under moving either
endpoint can be subtracted at *every* step in a shifted difference.
This gives a zero of high order in the coupling, independently of
volume-dependent prefactors.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter Real
open scoped Topology
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.Shift

section Subtraction

variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {K J : X → X → ℝ} {S : X → X} {c a : ℝ}

/-- The shift derivative vanishes on J. Insert K-J instead of K at
each step. This works even for a signed difference kernel. -/
theorem subtracted (hk : Continuous (fun p : X × X => K p.1 p.2))
    (hj : Continuous (fun p : X × X => J p.1 p.2))
    (sc : Continuous S) (sp : MeasurePreserving S μ μ)
    (inv : ∀ x y, K (S x) (S y) = K x y)
    (left : ∀ x y, J (S x) y = J x y) (right : ∀ x y, J x (S y) = J x y)
    (n : ℕ) (x y : X) :
    iter μ K n (S x) y - iter μ K n x y =
      iter μ (K-J) n (S x) y - iter μ (K-J) n x y := by
  have move (F : X → X → ℝ) (cf : Continuous (fun p : X × X => F p.1 p.2))
      (ef : ∀ u v, F (S u) (S v) = F u v)
      (k : ℕ) (u : X) :
      iter μ F (k+1) (S u) y - iter μ F (k+1) u y =
        ∫ z, F u z * (iter μ F k (S z) y - iter μ F k z y) ∂μ := by
    have d : Continuous (fun z => iter μ F k z y) :=
      (iter_cont cf k).comp (continuous_id.prodMk continuous_const)
    have h : Continuous (fun z => F (S u) z * iter μ F k z y) := (row_cont cf _).mul d
    simp only [iter,mul_sub]
    rw [← subst_integral sp h]
    simp only [ef]
    exact (integral_sub (ci ((row_cont cf _).mul (d.comp sc)))
      (ci ((row_cont cf _).mul d))).symm
  have ck : Continuous (fun p : X × X => (K-J) p.1 p.2) := hk.sub hj
  have ek (u v) : (K-J) (S u) (S v) = (K-J) u v := by
    simp only [Pi.sub_apply,inv,left,right]
  induction n generalizing x with
  | zero => simp [iter,left]
  | succ n ih =>
    rw [move K hk inv,move (K-J) ck ek]
    simp_rw [← ih,Pi.sub_apply,sub_mul]
    have d : Continuous (fun z => iter μ K n z y) :=
      (iter_cont hk n).comp (continuous_id.prodMk continuous_const)
    have v := (d.comp sc).sub d
    erw [integral_sub (ci ((row_cont hk x).mul v)) (ci ((row_cont hj x).mul v))]
    have e := subst_integral sp ((row_cont hj x).mul d)
    simp only [Pi.mul_apply,right] at e
    simp only [Pi.mul_apply,Pi.sub_apply,Function.comp_apply,mul_sub]
    erw [integral_sub (ci ((row_cont hj x).mul (d.comp sc))) (ci ((row_cont hj x).mul d))]
    simp only [Pi.mul_apply,Function.comp_apply,e,sub_self,sub_zero]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] in
theorem iter_bound (hc : 0 ≤ c) (h : ∀ x y, |K x y| ≤ c)
    (n : ℕ) (x y : X) : |iter μ K n x y| ≤ c^(n+1) := by
  induction n generalizing x with
  | zero => simpa [iter] using h x y
  | succ n ih =>
    rw [iter, pow_succ' _ (n+1), ← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (C:=c*c^(n+1)) ?_).trans_eq (by simp)
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (h x z) (ih z) (abs_nonneg _) hc

theorem iter_lower (hk : Continuous (fun p : X × X => K p.1 p.2))
    (ha : 0 ≤ a) (h : ∀ x y, a ≤ K x y) (n : ℕ) (x y : X) :
    a^(n+1) ≤ iter μ K n x y := by
  induction n generalizing x with
  | zero => simpa [iter] using h x y
  | succ n ih =>
    rw [iter, pow_succ' _ (n+1)]
    have d : Continuous (fun z => K x z * iter μ K n z y) :=
      (row_cont hk x).mul ((iter_cont hk n).comp (continuous_id.prodMk continuous_const))
    apply le_trans _ (integral_mono (integrable_const _) (ci d) (fun z =>
      mul_le_mul (h x z) (ih z) (by positivity) (ha.trans (h x z))))
    simp

theorem drift_power (hk : Continuous (fun p : X × X => K p.1 p.2))
    (hj : Continuous (fun p : X × X => J p.1 p.2))
    (sc : Continuous S) (sp : MeasurePreserving S μ μ)
    (inv : ∀ x y, K (S x) (S y) = K x y)
    (left : ∀ x y, J (S x) y = J x y) (right : ∀ x y, J x (S y) = J x y)
    (hc : 0 ≤ c) (h : ∀ x y, |K x y - J x y| ≤ c)
    (ha : 0 < a) (low : ∀ x y, a ≤ K x y)
    {t : ℕ} (ht : 0 < t) :
    drift μ (chain μ K t) S ≤ 4 * (c/a)^(2*t) := by
  have eq : t-1+1=t := by omega
  have d : Continuous (fun p : X × X => chain μ K t p.1 p.2) := iter_cont hk _
  have s : Continuous (fun p : X × X => chain μ K t (S p.1) p.2) :=
    d.comp ((sc.comp continuous_fst).prodMk continuous_snd)
  have f (x y) : |chain μ K t x y - chain μ K t (S x) y| ≤ 2*c^t := by
    have h₁ (u) := iter_bound (μ:=μ) (K:=K-J) hc h (t-1) u y
    rw [abs_sub_comm, chain, subtracted hk hj sc sp inv left right]
    refine (abs_sub _ _).trans ?_
    simpa only [two_mul,eq] using add_le_add (h₁ (S x)) (h₁ x)
  have ub : hs μ (fun x y => chain μ K t x y - chain μ K t (S x) y) ≤ (2*c^t)^2 := by
    have cp : Continuous (fun p : X × X => chain μ K t p.1 p.2 - chain μ K t (S p.1) p.2) :=
      d.sub s
    refine le_trans (integral_mono (ci (hs_cont (μ:=μ)
      (K:=fun x y => chain μ K t x y - chain μ K t (S x) y) cp)) (integrable_const ((2*c^t)^2)) ?_)
      (by simp)
    intro x
    have k := row_cont d x |>.sub (row_cont d (S x))
    refine le_trans (integral_mono (ci (k.mul k)) (integrable_const ((2*c^t)^2)) ?_) (by simp)
    intro y
    change (chain μ K t x y - chain μ K t (S x) y) * (chain μ K t x y - chain μ K t (S x) y) ≤ _
    rw [← sq, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (f x y) 2
  have lb : (a^t)^2 ≤ hs μ (chain μ K t) := by
    apply le_trans _ (integral_mono (integrable_const ((a^t)^2)) (ci (hs_cont (μ:=μ) d)) ?_)
    · simp
    intro x
    have k := row_cont d x
    apply le_trans _ (integral_mono (integrable_const ((a^t)^2)) (ci (k.mul k)) ?_)
    · simp
    intro y
    have l := iter_lower (μ:=μ) hk ha.le low (t-1) x y
    rw [eq] at l
    exact (pow_le_pow_left₀ (by positivity) l 2).trans_eq (sq _)
  unfold drift
  refine (div_le_div₀ (by positivity) ub (by positivity) lb).trans_eq ?_
  rw [mul_pow, mul_comm 2 t, pow_mul, div_pow]
  ring

end Subtraction

section Lattice

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν] {V : Type} [Fintype V] (A : Action G) (s : Fin 3 → V → V)

omit [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] in
theorem step_at (b : ℝ) (x y : Torus.Slice G V) (z : Verticals G V) :
    stepEnergy (A.at b) s x y z = b * stepEnergy A s x y z := by
  unfold stepEnergy
  rw [energy_at, energy_at]
  have v : vertical (A.at b) s x y z = b * vertical A s x y z := by
    simp [vertical, Action.at, Action.none, Action.along, mul_add, Finset.mul_sum]
  rw [v]
  ring

omit [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] in
theorem step_bound : ∃ M : ℝ, 0 < M ∧ ∀ x y z, |stepEnergy A s x y z| ≤ M := by
  have hc : Continuous (fun p : Torus.Slice G V × Torus.Slice G V × Verticals G V =>
      |stepEnergy A s p.1 p.2.1 p.2.2|) :=
    (step_cont A s continuous_fst (continuous_fst.comp continuous_snd)
      (continuous_snd.comp continuous_snd)).abs
  obtain ⟨M,hM⟩ := (isCompact_range hc).bddAbove
  exact ⟨max 1 M,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun x y z => (hM ⟨(x,y,z),rfl⟩).trans (le_max_right _ _)⟩

theorem small_kernel {b M : ℝ} (hb : |b| * M ≤ 1) (hm : ∀ x y z, |stepEnergy A s x y z| ≤ M)
    (x y : Torus.Slice G V) : |kern (A.at b) s ν x y - 1| ≤ 2*(|b| * M) := by
  have u (z) : |-(stepEnergy (A.at b) s x y z)| ≤ |b| * M := by
    rw [abs_neg, step_at, abs_mul]
    exact mul_le_mul_of_nonneg_left (hm _ _ _) (abs_nonneg _)
  let f := fun z => exp (-(stepEnergy (A.at b) s x y z))
  have c : ∀ z, |f z - 1| ≤ 2*(|b| * M) := fun z =>
    (abs_exp_sub_one_le ((u z).trans hb)).trans
      (mul_le_mul_of_nonneg_left (u z) (by norm_num))
  have hc : Continuous (fun z => f z) :=
    (step_cont (A.at b) s continuous_const continuous_const continuous_id).neg.rexp
  have hi := norm_integral_le_of_norm_le_const (μ:=links ν V) (f:=fun z => f z - 1)
    (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact c z)
  rw [integral_sub (ci hc) (integrable_const _), Real.norm_eq_abs] at hi
  simp only [integral_const,probReal_univ,one_smul,mul_one] at hi
  exact hi

/-- At fixed box size the prefactor need not be controlled. Only the
order of vanishing matters for the complex estimate. -/
theorem origin {t : ℕ} (ht : 0 < t) (h : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ b : ℝ in 𝓝 0,
      defect (A.at b) ν t h ≤ 4 * (B * |b|)^(2*t) := by
  let r := shift₃ (2*t) (2*t) (2*t)
  let e := roll (2*t) (2*t) (2*t) h
  obtain ⟨M,hM,m⟩ := step_bound A r
  have he : ContinuousAt (fun b : ℝ => |b| * M) 0 :=
    (continuous_abs.mul continuous_const).continuousAt
  refine ⟨4*M,by positivity,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| * M < 1/4))] with b hb
  have ck (x y) := small_kernel ν A r (show |b| * M ≤ 1 by linarith) m x y
  have low (x y) : (1:ℝ)/2 ≤ kern (A.at b) r ν x y := by
    linarith only [(abs_le.mp (ck x y)).1,hb]
  have d := drift_power (kern_cont (ν:=ν) (A.at b) r)
    (J:=fun _ _ => 1) continuous_const (move_cont e) (move_preserving (ν:=ν) e)
    (kern_move e (roll_commute _ _ _ h) (A.at b))
    (fun _ _ => rfl) (fun _ _ => rfl) (by positivity : 0 ≤ 2*(|b| * M)) ck
    (by norm_num : (0:ℝ) < 1/2) low ht
  rw [show 2*(|b| * M)/(1/2) = 4*M*|b| by ring] at d
  exact d

end Lattice

end YMMassGap.Shift
