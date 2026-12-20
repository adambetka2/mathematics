module

public import ym_mass_gap.torus.couplings

/-!
# Joining cylinders at fixed spatial size

Time and space are measured in pairs of links. The probability calculation
uses only the finite joint law of the eligibility and opening tests.
The field estimates and the weight-preserving gluing are separate inputs.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

open Real Filter Gromov.Quantum.Thermal
namespace YMMassGap.Shift.Cylinder

/-- Two bits per slot. The opening test may pass on an ineligible slot. -/
abbrev Tests (J : ℕ) := Fin J → Bool × Bool

variable {J : ℕ}

def weight (d : ℝ) (s : Bool × Bool) : ℝ :=
  if s.2 then 0 else (1 + d) ^ (if s.1 then 1 else 0 : ℕ)

def total (d : ℝ) (S : Finset (Fin J)) (x : Tests J) :=
  ∏ i ∈ S, weight d (x i)

def eligible (x : Tests J) : ℕ :=
  ∑ i, if (x i).1 then 1 else 0

def miss (x : Tests J) : Prop := ∀ i, (x i).2 = false

instance (x : Tests J) : Decidable (miss x) := by unfold miss; infer_instance

/-- Conditional opening probability at least d times conditional eligibility.
Integrating against arbitrary nonnegative functions of the other bits avoids
conditioning on a null event. No independence is assumed. -/
structure Law (J : ℕ) (d : ℝ) where
  p : Tests J → ℝ
  pos : ∀ x, 0 ≤ p x
  norm : ∑ x, p x = 1
  opening : ∀ (i : Fin J) (f : Tests J → ℝ), (∀ x, 0 ≤ f x) →
    (∀ x y, (∀ j, j ≠ i → x j = y j) → f x = f y) →
    d * (∑ x, p x * f x * (if (x i).1 then 1 else 0)) ≤
      ∑ x, p x * f x * (if (x i).2 then 1 else 0)

variable {d : ℝ} (P : Law J d)

private theorem total_nonneg (hd : 0 ≤ d) (S : Finset (Fin J)) (x : Tests J) :
    0 ≤ total d S x := by
  apply Finset.prod_nonneg
  intro i _
  unfold weight
  split <;> positivity

theorem Law.product (hd : 0 ≤ d) (S : Finset (Fin J)) :
    ∑ x, P.p x * total d S x ≤ 1 := by
  induction S using Finset.induction_on with
  | empty => simp [total, P.norm]
  | @insert i S hi ih =>
    have h := P.opening i (total d S) (total_nonneg hd S) (by
      intro x y he
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [he j (fun eq => hi (eq ▸ hj))])
    refine le_trans (b := (∑ x, P.p x * total d S x) +
        d * (∑ x, P.p x * total d S x * (if (x i).1 then 1 else 0)) -
          ∑ x, P.p x * total d S x * (if (x i).2 then 1 else 0)) ?_ (by linarith)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [show total d (insert i S) x = weight d (x i) * total d S x by
      unfold total; rw [Finset.prod_insert hi]]
    have hp := mul_nonneg (P.pos x) (total_nonneg hd S x)
    have hdp := mul_nonneg hd hp
    unfold weight
    split_ifs <;> (try simp only [pow_zero, pow_one]) <;> linarith only [hdp]

def Law.failure := ∑ x, P.p x * (if miss x then 1 else 0)

def Law.few (m : ℕ) := ∑ x, P.p x * (if eligible x < m then 1 else 0)

/-- Fewer than m eligible slots is charged separately. -/
theorem Law.tail (hd : 0 ≤ d) (m : ℕ) :
    P.failure ≤ P.few m + (1 + d)⁻¹ ^ m := by
  have hp : 0 < 1 + d := by linarith
  have prod := P.product hd Finset.univ
  unfold Law.failure Law.few
  refine le_trans (b := _ + (1+d)⁻¹ ^ m * (∑ x, P.p x * total d Finset.univ x))
    ?_ (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) prod))
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hx := P.pos x
  have hx' := total_nonneg hd Finset.univ x
  by_cases hm : miss x
  · rw [ite_eq_left hm, mul_one]
    split_ifs with h
    · rw [mul_one]
      exact le_add_of_nonneg_right (by positivity)
    rw [mul_zero, zero_add]
    have eq : total d Finset.univ x = (1+d) ^ eligible x := by
      unfold total eligible
      rw [Finset.prod_congr rfl (g := fun j => (1+d) ^ (if (x j).1 then 1 else 0 : ℕ))
        (fun j _ => by simp [weight, hm j]), Finset.prod_pow_eq_pow_sum]
    rw [eq, inv_pow, ← mul_assoc, mul_comm _ (P.p x), mul_assoc]
    apply le_mul_of_one_le_right hx
    rw [le_inv_mul_iff₀ (pow_pos hp m), mul_one]
    exact pow_le_pow_right₀ (by linarith : 1 ≤ 1 + d) (le_of_not_gt h)
  · rw [ite_eq_right hm, mul_zero]
    split <;> positivity

variable {Z : ℕ → ℕ → ℕ → ℕ → ℝ} (H : Tori Z) {n t : ℕ}

/-- One minus the trace purity on the spatial cube of side 2n. -/
def loss (Z : ℕ → ℕ → ℕ → ℕ → ℝ) (n t : ℕ) :=
  1 - exp (Z n n n (2*t) - 2*Z n n n t)

/-- The square-root loss from a norm estimate is unnecessary. -/
theorem term (hn : 3 ≤ n) (ht : 3 ≤ t) (i : ℕ) :
    H.r n n n i ^ t ≤ 2 * loss Z n t := by
  have h := H.ratios n n n hn hn hn i
  have hi := pow_le_one₀ h.1 h.2 (n := t)
  have he := pow_nonneg h.1 t
  have hs : H.thermal n n n (2*t) ≤ H.thermal n n n t := by
    apply exp_le_exp.mp
    apply (sub_le_sub_iff_right (1 : ℝ)).mp
    exact hasSum_le (fun j => pow_le_pow_of_le_one
      (H.ratios n n n hn hn hn j).1 (H.ratios n n n hn hn hn j).2 (by omega : t ≤ 2*t))
      (H.trace n n n (2*t) hn hn hn (by omega)) (H.trace n n n t hn hn hn ht)
  let a := Z n n n (2*t) - 2*Z n n n t
  have ha : exp a * (1 + H.r n n n i ^ t) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (show 1 + H.r n n n i ^ t ≤
      exp (H.thermal n n n t) by linarith only [H.term hn ht i]) (exp_pos a).le) ?_
    rw [← exp_add, exp_le_one_iff]
    unfold a
    unfold Tori.thermal at hs ⊢
    push_cast at hs
    linarith
  change _ ≤ 2 * (1 - exp a)
  have hu : exp a ≤ 1 := (le_mul_of_one_le_right (exp_pos _).le (by linarith only [he])).trans ha
  nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr hu)]

/-- Any unbounded sequence of time lengths suffices. The prefactor can
depend on the cutoff. The rate is retained without a loss. -/
theorem ratios (hn : 3 ≤ n) {C w : ℝ} (hw : 0 < w)
    (join : ∃ᶠ t : ℕ in atTop, loss Z n t ≤ C * w ^ t) (i : ℕ) :
    H.r n n n i ≤ w := by
  by_contra! h
  have ht := tendsto_pow_atTop_atTop_of_one_lt ((one_lt_div hw).mpr h)
  obtain ⟨t,hj,ht3,hl⟩ := (join.and_eventually
    ((eventually_ge_atTop 3).and (ht.eventually_gt_atTop (2*C)))).exists
  rw [div_pow, lt_div_iff₀ (pow_pos hw t)] at hl
  linarith only [hl, term H hn ht3 i, mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2)]

/-- M = 2t links, spacing 1/D. Recover the physical energy inequality. -/
theorem physical (hn : 3 ≤ n) {C γ D : ℝ} (hD : 0 < D)
    (join : ∃ᶠ t : ℕ in atTop, loss Z n t ≤ C * exp (-γ * (2*t:ℝ) / D))
    (i : ℕ) (hi : 0 < H.r n n n i) :
    γ ≤ -(D/2) * log (H.r n n n i) := by
  have hu := ratios H hn (C := C) (exp_pos (-γ*2/D)) (by
    refine join.mono fun t ht => ?_
    rw [← exp_natCast_mul]
    convert ht using 3
    ring) i
  have hl := log_le_log hi hu
  rw [log_exp, le_div_iff₀ hD] at hl
  linarith

/-- The complete excited trace at every longer time, including those
outside the sequence used in the comparison. -/
theorem later (hn : 3 ≤ n) {C w : ℝ} (hw : 0 < w)
    (join : ∃ᶠ t : ℕ in atTop, loss Z n t ≤ C * w ^ t)
    (ht : 3 ≤ t) (k : ℕ) :
    exp (H.thermal n n n (t+k)) - 1 ≤ (exp (H.thermal n n n t) - 1) * w^k := by
  refine hasSum_le ?_ (H.trace n n n (t+k) hn hn hn (by omega))
    ((H.trace n n n t hn hn hn ht).mul_right _)
  intro j
  rw [pow_add]
  have h := (H.ratios n n n hn hn hn j).1
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h (ratios H hn hw join j) k)
    (pow_nonneg h t)

/-- From conditional opening, a gluing inequality with exceptional mass e,
and the two error estimates to a physical energy bound. All three inputs
are on one spatial torus. Neither the opening cost nor the rate is assumed
uniform in its spatial side. -/
theorem from_openings (hn : 3 ≤ n) {C γ D : ℝ} (hD : 0 < D) (hd : 0 < d)
    (test : ∃ᶠ t : ℕ in atTop, ∃ (J m : ℕ) (P : Law J d) (e : ℝ),
      1 - P.failure - e ≤ exp (Z n n n (2*t) - 2*Z n n n t) ∧
      P.few m + e ≤ C * exp (-γ * (2*t:ℝ) / D) ∧
      (1 + d)⁻¹ ^ m ≤ C * exp (-γ * (2*t:ℝ) / D))
    (i : ℕ) (hi : 0 < H.r n n n i) :
    γ ≤ -(D/2) * log (H.r n n n i) := by
  refine physical H hn (C := 2*C) hD ?_ i hi
  refine test.mono fun t ht => ?_
  obtain ⟨J,m,P,e,hg,he,hm⟩ := ht
  unfold loss
  linarith only [hg, he, hm, P.tail hd.le m]

open MeasureTheory YMMassGap.Torus

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {ν : Measure G}
  [IsProbabilityMeasure ν] (A : Action G)

/-- Loss is computed from ordinary Haar integrals on exactly two tori. -/
theorem loss_table (n t : ℕ) :
    loss (table A ν) n t = 1 - torus A ν (2*n) (2*n) (2*n) (4*t) /
      torus A ν (2*n) (2*n) (2*n) (2*t) ^ 2 := by
  unfold loss table
  rw [exp_sub, show 2*(2*t) = 4*t by omega, exp_log (torus_pos _ _ _ _ _),
    show (2:ℝ) = (↑(2:ℕ) : ℝ) by norm_num, exp_natCast_mul, exp_log (torus_pos _ _ _ _ _)]

/-- Specialization to the actual compact-group transfer trace. -/
theorem wilson [T2Space G] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
    (hn : 3 ≤ n) {C γ D : ℝ} (hD : 0 < D)
    (join : ∃ᶠ t : ℕ in atTop, 1 - torus A ν (2*n) (2*n) (2*n) (4*t) /
      torus A ν (2*n) (2*n) (2*n) (2*t) ^ 2 ≤ C * exp (-γ * (2*t:ℝ) / D)) :
    ∃ B : Tori (table A ν), ∀ i, 0 < B.r n n n i → γ ≤ -(D/2) * log (B.r n n n i) := by
  obtain ⟨B⟩ := exists_tori (ν := ν) A
  refine ⟨B, physical B hn (C := C) hD ?_⟩
  simpa only [loss_table] using join

end YMMassGap.Shift.Cylinder

