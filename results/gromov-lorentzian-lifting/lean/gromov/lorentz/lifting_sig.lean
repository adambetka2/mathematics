module

public import gromov.lorentz.nash_sig
public import gromov.lorentz.openness_sig
public import gromov.lorentz.pseudo77
public import gromov.lifting.conclusion
public import gromov.lifting.bending

@[expose] public section

/-!
Signature-generic parametric short homotopy lifting (`LiftsSig`) and full
`ParametricPseudoEuclidean` for arbitrary constant diagonal signatures η (in particular
ℝ^{qp, qm} with qp + qm > s_n).

We also expose `local_estimateSig`, `local_inverseSig`, and `repairSigEvolving` (which
handles arbitrary evolving smooth tensor families `g : Time × P → Tensors n M`), so that
Objective 2 (`LorentzianLifting` and `Splitting`) and Objective 3 (`DiffInvariant`) build
directly on top of this module with zero duplication.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Metric Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Patching
  Gromov.Universal

namespace Gromov.Lorentz

/-! ### 1. Parametric family estimates and `local_estimateSig` / `local_inverseSig` -/

section LocalEstimateSig

variable {n q k j m i d : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {η : Sig q} {S : MachineSig (n := n) η k} {c : Clock m}
  {X : P → R n → R q} {g : P → R n → Mat n} {Z : SetupSig S m}

lemma Family.metricSig {p : P} {x : R n} (h : Family X p x) :
    Family (fun a => phiSig η (X a)) p x :=
  h.deriv.bilin h.deriv (gramSig n η)

structure BatchSig (Z : SetupSig S m) (c : Clock m) (X : P → R n → R q)
    (g : P → R n → Mat n) : Prop where
  run : ∀ a, RunSig Z c (X a) (g a)
  base : On Z.outer X
  target : On Z.outer g

namespace BatchSig

variable [CompactSpace P]

lemma bounds (H₀ : BatchSig Z c X g) (j : ℕ) :
    ∃ B, 1 ≤ B ∧ ∀ a, DataBound Z.outer (X a) (g a) j B :=
  uniform_bounds Z.compact.cthickening H₀.base H₀.target j

theorem rapid (H₀ : BatchSig Z c X g) (hd : power m ≤ d) :
    ∀ᶠ i in atTop, ∀ a, ErrorSig η c (X a) (g a) (pathSig S c (X a) (g a) i) k i d := by
  induction d, hd using Nat.le_induction with
  | base => exact Eventually.of_forall fun i a => (H₀.run a).error i
  | succ d hd ih =>
    obtain ⟨B, hB, h⟩ := H₀.bounds (needed m d)
    obtain ⟨C, H⟩ := Z.improvement hd hB
    obtain ⟨N, hN⟩ := eventually_atTop.1
      ((ih.and (eventually_ge_atTop (depth m d))).and (c.improve C d))
    filter_upwards [eventually_ge_atTop (N + 1)] with i hi'
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    obtain ⟨⟨hi, hp⟩, hc⟩ := hN i (by omega)
    intro a
    have R₀ := H₀.run a
    exact (H R₀.toInputSig (h a) (R₀.valid i) (R₀.valid (i + 1))
      (hp.trans (Nat.le_add_left _ _)) (hi a)).mono le_rfl hc

theorem majorant (H₀ : BatchSig Z c X g) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ ∀ i a, Bound j (incrementSig S c (X a) (g a) i) (v i) := by
  let d := power m + (j + 2)
  let A := (Ksmooth n q j).cost
  let b := fun i => A * c.t i^j * 2^passes m i * (Z.D / c.t i^power m)
  let w := fun i => A * Z.D * (decay i / c.t 0)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H₀.rapid (d := d) (Nat.le_add_right _ _))
  refine ⟨fun i => if N ≤ i then w i else b i, ?_, ?_⟩
  · have hs : Summable w := (summable_decay.div_const _).mul_left _
    refine hs.congr_atTop ?_
    filter_upwards [eventually_ge_atTop N] with i hi
    simp [hi]
  · intro i a
    have R₀ := H₀.run a
    dsimp only
    split
    · rename_i hi
      have hA := zero_le_one.trans (Ksmooth n q j).pos
      have hp := c.pos i
      have hD := Z.nonneg
      refine (R₀.term j i (hN i hi a)).mono ?_
      apply le_trans _ (show A * Z.D * (1 / c.t i) ≤ w i from
        mul_le_mul_of_nonneg_left (c.tail i) (mul_nonneg hA hD))
      rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
      calc
        _ ≤ A * c.t i^j * c.t i * Z.D * c.t i := by
          unfold A; gcongr; exact c.cost i
        _ = A * Z.D * 1 * c.t i^(j + 2) := by rw [pow_add]; ring
        _ ≤ _ := by
          have ht := c.one i
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by unfold d; omega))
            (by unfold A; positivity)
    · exact R₀.term j i (R₀.error i)

omit [CompactSpace P] in
lemma next (H : BatchSig Z c X g) {v : P → R n → R q}
    (hv : ∀ a x, Family v a x) (hi : ∀ a, StageSig Z c i (v a)) (p : P) (x : R n) :
    Family (fun a => c.update i (S.correction (X a + v a) (g a))) p x := by
  apply smooth_family (K := zone Z.K Z.δ i) Z.compact.cthickening
    (fun a => (H.run a).toInputSig.smooth (hi a)) (fun a => (H.run a).toInputSig.vanish (hi a))
    _ (c.pos i)
  intro a y hy
  have hw := Z.sub i hy
  have hx := (H.base a y hw).add (hv a y)
  have he := (H.target a y hw).sub (Family.metricSig (η := η) hx)
  have hd := Z.P.inside ((H.run a).guard y hw (v a) (hi a).smooth.contDiffAt ((hi a).small y))
  exact ((S.coeff_reg hd).atPt.continuousAt.comp
    (f := fun z : P × R n => jet k (X z.1 + v z.1) z.2) (hx.jets k)).clm_apply (he.jets k)

omit [CompactSpace P] in
lemma stages (H : BatchSig Z c X g) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => pathSig S c (X a) (g a) i) p x := by
  induction i generalizing p x with
  | zero => exact Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)
  | succ i ih => exact (ih p x).add (H.next ih (fun a => (H.run a).valid i) p x)

omit [CompactSpace P] in
lemma term (H : BatchSig Z c X g) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => incrementSig S c (X a) (g a) i) p x :=
  H.next (H.stages i) (fun a => (H.run a).valid i) p x

theorem limit (H : BatchSig Z c X g) (p : P) (x : R n) :
    Family (fun a => solutionSig S c (X a) (g a)) p x := by
  refine ⟨Eventually.of_forall fun z => (H.run z.1).limit_smooth.contDiffAt, fun j => ?_⟩
  choose v hv h using H.majorant
  have hc : Continuous (fun z : P × R n =>
      ∑' i, iteratedFDeriv ℝ j (incrementSig S c (X z.1) (g z.1) i) z.2) :=
    continuous_tsum (fun i => continuous_iff_continuousAt.mpr fun z =>
      (H.term i z.1 z.2).joint j) (hv j) (fun i z => h j i z.1 z.2)
  apply ContinuousAt.congr hc.continuousAt
  filter_upwards with z
  exact (iteratedFDeriv_tsum_apply (N := ⊤) ((H.run z.1).smooth)
    (fun a _ => hv a) (fun a i y _ => h a i z.1 y) (by simp) (x := z.2) (k := j)).symm

end BatchSig

lemma stationarySig (S : MachineSig (n := n) η k) (c : Clock m) (Y : R n → R q) :
    solutionSig S c Y (phiSig η Y) = 0 := by
  have hu (i : ℕ) : pathSig S c Y (phiSig η Y) i = 0 ∧ incrementSig S c Y (phiSig η Y) i = 0 := by
    have e (i : ℕ) (h : pathSig S c Y (phiSig η Y) i = 0) :
        incrementSig S c Y (phiSig η Y) i = 0 := by
      funext x
      rw [incrementSig, h, add_zero]
      exact smooth_local (c.pos i) _ _ (fun y _ => S.correction_zero (EventuallyEq.refl _ _))
    induction i with
    | zero => exact ⟨rfl, e 0 rfl⟩
    | succ i ih =>
      have h : pathSig S c Y (phiSig η Y) (i + 1) = 0 := by
        rw [pathSig_next, ih.1, ih.2, add_zero]
      exact ⟨h, e _ h⟩
  funext x
  unfold solutionSig
  have h (i : ℕ) : incrementSig S c Y (phiSig η Y) i x = 0 := congrFun (hu i).2 x
  simp only [h, tsum_zero, Pi.zero_apply]

/-! ### 2. Crude residual dependence and 3/4-power Hölder estimate -/

namespace EstimateSig

def factor (Z : SetupSig S m) :=
  1 + ‖gramSig n η‖ * 2^k * Z.B + ‖gramSig n η‖ * 2^k * (Z.B + Z.δ)

lemma positive (Z : SetupSig S m) : 0 ≤ factor Z := by
  have hb := zero_le_one.trans Z.large
  have hd := Z.pos
  unfold factor
  positivity

lemma identity {X u : R n → R q} {x : R n} (hx : Reg X x) (hu : Reg u x) (g : R n → Mat n) :
    g - phiSig η (X + u) =ᶠ[𝓝 x] g - phiSig η X - pairSig η X u - pairSig η u (X + u) := by
  filter_upwards [hx, hu] with y hy hv
  have h := hy.differentiableAt (by simp)
  have e := hv.differentiableAt (by simp)
  have plus (a b : Lin (Slope n q) (Mat n)) (z : Slope n q) : (a + b) z = a z + b z := rfl
  simp only [Pi.sub_apply, phiSig_eq_pairSig, pairSig, fderiv_add h e, map_add, plus]
  abel

lemma bound {X u : R n → R q} {g : R n → Mat n} {B : ℝ}
    (I : InputSig Z X g) (H : StageSig Z c i u) (he : Small k (g - phiSig η X) B)
    (hu : Small m u B) :
    Bound 0 (S.correction (X + u) g) (Z.D * (factor Z * B)) := by
  refine bound_zero.mpr fun x => ?_
  by_cases hx : x ∈ Z.outer
  · have hX := I.map x hx
    have hr : Reg u x := Reg.of_global H.smooth
    have hv := hX.add hr
    have hb := (I.bound x hx).1.mono (show k + 1 ≤ order m by
      have := Z.hm; unfold order; omega) le_rfl
    have hf := hb.add ((H.small x).mono Z.hm le_rfl) hX.atPt hr.atPt
    have hw := (hu x).mono Z.hm le_rfl
    have he₁ := (he x).sub (bound_pairSig (η := η) hX hr hb hw)
      ((I.target x hx).sub (reg_phiSig (η := η) hX)).atPt (reg_pairSig (η := η) hX hr).atPt
    have he₂ := he₁.sub (bound_pairSig (η := η) hr hv hw hf)
      (((I.target x hx).sub (reg_phiSig (η := η) hX)).sub (reg_pairSig (η := η) hX hr)).atPt
      (reg_pairSig (η := η) hr hv).atPt
    apply S.low (Z.coeff _ (I.guard x hx u H.smooth.contDiffAt (H.small x)))
    exact (he₂.congr (identity hX hr g).symm).mono le_rfl (le_of_eq (by unfold factor; ring))
  · rw [I.vanish H x (fun h => hx (Z.sub i h)), norm_zero]
    exact mul_nonneg Z.nonneg (mul_nonneg (positive _) (he x).nonneg)

def loss (Z : SetupSig S m) (a : ℕ) := (Ksmooth n q a).cost * Z.D * factor Z

lemma loss_nn (Z : SetupSig S m) (a : ℕ) : 0 ≤ loss Z a :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (Ksmooth n q a).pos) Z.nonneg) (positive _)

lemma update {X u : R n → R q} {g : R n → Mat n} {B : ℝ}
    (I : InputSig Z X g) (H : StageSig Z c i u) (he : Small k (g - phiSig η X) B)
    (hu : Small m u B) (a : ℕ) :
    Small a (c.update i (S.correction (X + u) g)) (loss Z a * c.t i^(a + 1) * B) := by
  refine small_iff.mpr fun j hj => ?_
  have h := (Ksmooth n q a).bound (I.smooth H) (I.compact H) (bound I H he hu)
    (c.pos i) (passes m i) _ hj
  apply h.mono
  have hA := zero_le_one.trans (Ksmooth n q a).pos
  have ht := c.one i
  have ht' := c.pos i
  have hp := positive Z
  have hD := Z.nonneg
  have hB := (he 0).nonneg
  calc
    _ ≤ (Ksmooth n q a).cost * c.t i^a * c.t i * (Z.D * (factor Z * B)) := by
      gcongr; exact c.cost i
    _ = _ := by unfold loss; rw [pow_succ]; ring

lemma growth (Z : SetupSig S m) (c : Clock m) :
    ∃ d : ℕ, ∀ {X : R n → R q} {g : R n → Mat n} {B : ℝ}, RunSig Z c X g →
      Small k (g - phiSig η X) B → ∀ i, Small m (pathSig S c X g i) (c.t i ^ d * B) := by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (1 + loss Z m) (show (1 : ℝ) < c.t 0 by linarith [c.seed])
  let a := l + (m + 1)
  refine ⟨2 * a, ?_⟩
  intro X g B H he i
  have hB := (he 0).nonneg
  have hL := loss_nn Z m
  induction i with
  | zero =>
    intro x j _
    change ‖iteratedFDeriv ℝ j (0 : R n → R q) x‖ ≤ _
    have ht := c.pos 0
    simpa using mul_nonneg (pow_nonneg ht.le (2 * a)) hB
  | succ i ih =>
    have ht := c.one i
    have ht' := c.pos i
    have hb : B ≤ c.t i^(2 * a) * B := le_mul_of_one_le_left hB (one_le_pow₀ ht)
    have h := update H.toInputSig (H.valid i) (he.mono le_rfl hb) ih m
    rw [pathSig_next]
    apply small_iff.mpr
    intro j hj
    refine ((ih.der hj).add (h.der hj) (H.valid i).smooth (H.smooth i)).mono ?_
    have ha : 1 + loss Z m * c.t i^(m + 1) ≤ c.t i^a := by
      unfold a
      rw [pow_add _ l (m + 1)]
      calc
        _ ≤ (1 + loss Z m) * c.t i^(m + 1) := by
          rw [add_mul, one_mul]
          exact add_le_add_left (one_le_pow₀ ht) _
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (hl.le.trans (pow_le_pow_left₀ (c.pos 0).le (c.seed_le i) _)) (by positivity)
    rw [← one_add_mul, ← mul_assoc, pow_mul (c.t (i + 1)), c.link, ← pow_mul,
      show 3 * a = a + 2 * a by omega, pow_add _ a (2 * a)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha (pow_nonneg ht'.le _)) hB

theorem crude (Z : SetupSig S m) (c : Clock m) (j : ℕ) :
    ∃ d : ℕ, ∀ {X : R n → R q} {g : R n → Mat n} {B : ℝ}, RunSig Z c X g →
      Small k (g - phiSig η X) B → ∀ i,
      Bound j (incrementSig S c X g i) (loss Z j * c.t i ^ d * B) := by
  obtain ⟨d, h⟩ := growth Z c
  refine ⟨j + 1 + d, ?_⟩
  intro X g B H he i
  have hb : B ≤ c.t i^d * B := le_mul_of_one_le_left (he 0).nonneg (one_le_pow₀ (c.one _))
  have hu := update H.toInputSig (H.valid i) (he.mono le_rfl hb) (h H he i) j
  rw [← mul_assoc, mul_assoc (loss Z j), ← pow_add] at hu
  exact hu.der le_rfl

end EstimateSig

namespace BatchSig

variable [CompactSpace P]

lemma high_decay (H : BatchSig Z c X g) (j l : ℕ) :
    ∃ B, 0 ≤ B ∧ ∀ i p, Bound j (incrementSig S c (X p) (g p) i) (B / c.t i^l) := by
  let d := power m + (j + 1 + l)
  let A := (Ksmooth n q j).cost
  have ha : 0 ≤ A := zero_le_one.trans (Ksmooth n q j).pos
  have hd := Z.nonneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 (H.rapid (d := d) (Nat.le_add_right _ _))
  obtain ⟨v, _, hv⟩ := H.majorant j
  obtain ⟨D, hD⟩ := ((Finset.range N).finite_toSet.image (fun i => v i * c.t i ^ l)).bddAbove
  refine ⟨max D (A * Z.D), le_trans (mul_nonneg ha hd) (le_max_right _ _), fun i p => ?_⟩
  have ht := c.pos i
  have ho := c.one i
  by_cases h : N ≤ i
  · refine ((H.run p).term j i (hN i h p)).mono ?_
    change A * c.t i ^ j * 2^passes m i * (Z.D / c.t i^d) ≤ _
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ A * c.t i ^ j * c.t i * Z.D * c.t i ^ l := by gcongr; exact c.cost i
      _ = A * Z.D * c.t i ^ (j + 1 + l) := by rw [pow_add _ (j + 1) l, pow_succ]; ring
      _ ≤ _ := by
        apply mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ho (Nat.le_add_left _ _))
          (by positivity) (le_trans (mul_nonneg ha hd) (le_max_right _ _))
  · apply (hv i p).mono
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (hD (Set.mem_image_of_mem _ (show i ∈ (Finset.range N : Set ℕ) from
      Finset.mem_range.mpr (lt_of_not_ge h)))) (le_max_left _ _)

lemma scaled (H : BatchSig Z c X g) (j : ℕ) :
    ∃ v : ℕ → ℝ, Summable v ∧ (∀ i, 0 ≤ v i) ∧ ∀ p r, 0 ≤ r →
      Small k (g p - phiSig η (X p)) (r^4) →
      ∀ i, Bound j (incrementSig S c (X p) (g p) i) (v i * r^3) := by
  obtain ⟨d, h⟩ := EstimateSig.crude Z c j
  obtain ⟨B, hB, hb⟩ := H.high_decay j (3 * d + 4)
  let C := max B (EstimateSig.loss Z j)
  have hc : 0 ≤ C := hB.trans (le_max_left _ _)
  have ht := c.pos 0
  refine ⟨fun i => C * (decay i / c.t 0), (summable_decay.div_const _).mul_left _, ?_, ?_⟩
  · exact fun i => mul_nonneg hc (div_nonneg (decay_pos i).le ht.le)
  intro p r hr he i x
  have hp := c.pos i
  refine le_trans (Gromov.Lifting.Estimate.interpolate (d := d) (norm_nonneg _) hc hp hr ?_ ?_)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (c.tail i) hc) (by positivity))
  · exact le_trans (h (H.run p) he i x)
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity))
  · exact le_trans (hb i p x) (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))

theorem holder (H : BatchSig Z c X g) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p r, 0 ≤ r → Small k (g p - phiSig η (X p)) (r^4) →
      Bound j (solutionSig S c (X p) (g p)) (C * r^3) := by
  choose v hv h using H.majorant
  obtain ⟨w, hw, hw', hh⟩ := H.scaled j
  refine ⟨∑' i, w i, tsum_nonneg hw', fun p r hr he x => ?_⟩
  unfold solutionSig
  rw [iteratedFDeriv_tsum_apply (N := ⊤) (H.run p).smooth (fun a _ => hv a)
    (fun a i y _ => h a i p y) (by simp), ← tsum_mul_right]
  have hs : Summable (fun i => ‖iteratedFDeriv ℝ j (incrementSig S c (X p) (g p) i) x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hh p r hr he i x)
      (hw.mul_right (r^3))
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (fun i => hh p r hr he i x) (hw.mul_right (r^3)))

end BatchSig

/-! ### 3. Local parametric inverse and estimate for signature η -/

variable [CompactSpace P] {K L : Set (R n)}
  {Xt : Time × P → R n → R q} {gt : Time × P → R n → Mat n}

lemma uniform_guardSig (S : MachineSig (n := n) η k) (hL : IsCompact L) (hx : On L Xt)
    (hi : ∀ a, ∀ x ∈ L, jet k (Xt (0, a)) x ∈ S.domain) :
    ∃ (W : S.Region) (δ : ℝ), 0 < δ ∧
      ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L, ∀ v : R n → R q, ContDiffAt ℝ ∞ v x →
        Control k v x δ → jet k (Xt (t, p) + v) x ∈ W.carrier := by
  have : ProperSpace (Tower n k (R q)) := FiniteDimensional.proper ℝ _
  let f := fun z : P × R n => jet k (Xt (0, z.1)) z.2
  have hc : IsCompact (f '' (univ ×ˢ L)) := by
    refine (isCompact_univ.prod hL).image_of_continuousOn (fun z hz => ?_)
    have hu : Continuous (fun w : P × R n => (((0 : Time), w.1), w.2)) :=
      (continuous_const.prodMk continuous_fst).prodMk continuous_snd
    exact (show ContinuousAt f z from
      ((hx (0, z.1) z.2 hz.2).jets k).tendsto.comp hu.continuousAt.tendsto).continuousWithinAt
  obtain ⟨r, hr, hh⟩ := hc.exists_cthickening_subset_open S.isOpen
    (image_subset_iff.mpr fun z hz => hi _ _ hz.2)
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ L, dist (jet k (Xt (t, p)) x) (f (p, x)) < r / 2 := by
    refine over_set (B := fun z => dist (jet k (Xt z.1) z.2) (f (z.1.2, z.2)) < r / 2) hL ?_
    intro p x hy
    have hu : Continuous (fun w : (Time × P) × R n => (((0 : Time), w.1.2), w.2)) :=
      (continuous_const.prodMk continuous_fst.snd).prodMk continuous_snd
    have h := (hx (0, p) x hy).jets k
    have hv : ContinuousAt (fun w : (Time × P) × R n => f (w.1.2, w.2)) ((0, p), x) :=
      h.tendsto.comp (hu.continuousAt (x := ((0, p), x))).tendsto
    exact (h.dist hv).eventually (gt_mem_nhds (by simp [f]; positivity))
  refine ⟨⟨_, hc.cthickening, hh⟩, r / 2, by positivity, ?_⟩
  filter_upwards [he] with t ht
  intro p x hy v hv hb
  apply closedBall_subset_cthickening (mem_image_of_mem f (show (p, x) ∈ univ ×ˢ L from ⟨trivial, hy⟩)) r
  rw [mem_closedBall, dist_eq_norm_sub, jet_add (hx _ _ hy).atPt hv, add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add (show ‖jet k (Xt (t, p)) x - f (p, x)‖ ≤ r / 2 by
    rw [← dist_eq_norm_sub]; exact (ht p x hy).le) (control_iff.mp hb)).trans (by linarith))

lemma uniform_errorSig (hK : IsCompact K) (hKL : K ⊆ L) (hx : On L Xt) (hg : On L gt)
    (ho : ∀ a, ∀ x ∉ K, gt a x = phiSig η (Xt a) x) (he : ∀ p, gt (0, p) = phiSig η (Xt (0, p)))
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, Small k (gt (t, p) - phiSig η (Xt (t, p))) ε := by
  let e := fun a => gt a - phiSig η (Xt a)
  have H : ∀ᶠ t in 𝓝 (0 : Time), ∀ p, ∀ x ∈ K, ‖jet k (e (t, p)) x‖ < ε := by
    refine over_set (B := fun z => ‖jet k (e z.1) z.2‖ < ε) hK ?_
    intro p x hy
    have hu := ((hg (0, p) x (hKL hy)).sub (Family.metricSig (η := η) (hx _ _ (hKL hy)))).jets k
    exact hu.norm.eventually (gt_mem_nhds (by
      change ‖jet k (gt (0, p) - phiSig η (Xt (0, p))) x‖ < ε
      rw [he, sub_self, jet_zero (EventuallyEq.refl _ _), norm_zero]
      exact hε))
  filter_upwards [H] with t ht
  intro p x
  apply control_iff.mpr
  by_cases hy : x ∈ K
  · exact (ht p x hy).le
  have h : Off K (e (t, p)) := fun y h => sub_eq_zero.mpr (ho _ y h)
  change ‖jet k (e (t, p)) x‖ ≤ ε
  rw [jet_zero (h.near hK.isClosed hy), norm_zero]
  exact hε.le

theorem local_estimateSig (S : MachineSig (n := n) η k) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hx : On L Xt) (hg : On L gt)
    (hi : ∀ p, ∀ x ∈ L, jet k (Xt (0, p)) x ∈ S.domain)
    (hs : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i j, gt a y i j = gt a y j i)
    (ho : ∀ a, ∀ x ∉ K, gt a x = phiSig η (Xt a) x)
    (he : ∀ p, gt (0, p) = phiSig η (Xt (0, p))) :
    ∃ (r : Clip) (u : Time × P → R n → R q), (∀ a x, Family u a x) ∧
      (∀ a, Off L (u a)) ∧ (∀ a, phiSig η (Xt (r.re a) + u a) = gt (r.re a)) ∧
      (∀ a, gt (r.re a) = phiSig η (Xt (r.re a)) → u a = 0) ∧
      ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ a z, 0 ≤ z →
        Small k (gt (r.re a) - phiSig η (Xt (r.re a))) (z^4) → Bound j (u a) (C * z^3) := by
  obtain ⟨W, rW, hrW, hW⟩ := uniform_guardSig S hL hx hi
  obtain ⟨d, hd, hL'⟩ := hK.exists_cthickening_subset_open isOpen_interior hKL
  obtain ⟨D, hD⟩ := W.compact.exists_bound_of_continuousOn
    (S.regular.continuousOn.mono W.inside)
  obtain ⟨B, hB, h⟩ := uniform_bounds hL hx hg (order (k + 1))
  let δ := min (d / 2) rW
  have hp : 0 < δ := by unfold δ; positivity
  have hδd : δ ≤ d / 2 := min_le_left _ _
  let Z : SetupSig S (k + 1) := ⟨le_rfl, K, hK, δ, hp, W, max 0 D, le_max_left _ _,
    fun z hz => (hD z hz).trans (le_max_right _ _), B, hB⟩
  have hw : Z.outer ⊆ L := (cthickening_mono (show δ * 2 ≤ d by linarith) K).trans
    (hL'.trans interior_subset)
  obtain ⟨c, H⟩ := Z.run
  have ha := uniform_errorSig hK (hKL.trans interior_subset) hx hg ho he k
    (one_div_pos.mpr (pow_pos (c.pos 0) (power (k + 1))))
  obtain ⟨r, hr⟩ := clip (hW.and ha)
  have hu : BatchSig Z c (Xt ∘ r.re) (gt ∘ r.re) := by
    refine ⟨?_, fun a x h' => (hx (r.re a) x (hw h')).reparam r.continuous.continuousAt rfl,
      fun a x h' => (hg (r.re a) x (hw h')).reparam r.continuous.continuousAt rfl⟩
    rintro ⟨t, p⟩
    refine H ⟨fun x hy => (hx _ x (hw hy)).spatial, fun x hy => (hg _ x (hw hy)).spatial,
      fun x hy => hs _ x (hw hy), ho _, fun x hy => h _ x (hw hy), ?_⟩ ((hr t).2 p)
    exact fun x hy v hv hb => (hr t).1 p x (hw hy) v hv
      (hb.mono (Nat.le_succ _) (min_le_right _ _))
  refine ⟨r, fun a => solutionSig S c (Xt (r.re a)) (gt (r.re a)), hu.limit,
    fun a x hy => (hu.run a).off_outer x (fun h' => hy (hw h')), fun a => (hu.run a).exact,
    ?_, hu.holder⟩
  intro a he'
  dsimp only
  rw [he']
  exact stationarySig S c _

theorem local_inverseSig (S : MachineSig (n := n) η k) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hx : On L Xt) (hg : On L gt)
    (hi : ∀ p, ∀ x ∈ L, jet k (Xt (0, p)) x ∈ S.domain)
    (hs : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i j, gt a y i j = gt a y j i)
    (ho : ∀ a, ∀ x ∉ K, gt a x = phiSig η (Xt a) x)
    (he : ∀ p, gt (0, p) = phiSig η (Xt (0, p))) :
    ∃ (r : Clip) (u : Time × P → R n → R q), (∀ a x, Family u a x) ∧
      (∀ a, Off L (u a)) ∧ (∀ a, phiSig η (Xt (r.re a) + u a) = gt (r.re a)) ∧
      (∀ a, gt (r.re a) = phiSig η (Xt (r.re a)) → u a = 0) := by
  obtain ⟨r, u, h, h₁, h₂, h₃, _⟩ := local_estimateSig S hK hL hKL hx hg hi hs ho he
  exact ⟨r, u, h, h₁, h₂, h₃⟩

end LocalEstimateSig

/-! ### 4. Manifold chart repair (evolving and fixed), `LiftsSig`, and `ParametricPseudoEuclidean` -/

section ManifoldLiftingSig

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace (R n) M] {η : Sig q} {C : Cover n M} {S : MachineSig (n := n) η k}
  {U V K L : Set M} {c d : Chart n M} {x : R n}
  {X : P → M → R q} {H Y : Time × P → M → R q}

lemma metricSig_congr {f h : M → R q} (hx : x ∈ c.val.target)
    (he : f =ᶠ[𝓝 (c.val.symm x)] h) : metricSig η f c x = metricSig η h c x := by
  have ht : localMap f c =ᶠ[𝓝 x] localMap h c := local_congr hx he
  funext i j
  simp only [metricSig, partialMap, ht.fderiv_eq]

lemma eq_chartSig [IsManifold 𝓘(ℝ, R n) ∞ M] {g : Tensors n M}
    (hz : Maps n U Y) (h : x ∈ overlap c d) (hy : c.val.symm x ∈ U) (p : Time × P)
    (hg_trans : ∀ i l, g c x i l =
      ∑ a, ∑ b, J c d x i a * J c d x l b * g d (changeCoord c d x) a b)
    (he : metricSig η (Y p) d (changeCoord c d x) = g d (changeCoord c d x)) :
    metricSig η (Y p) c x = g c x := by
  have hs : d.val.symm (changeCoord c d x) ∈ U := by
    rwa [changeCoord, Function.comp_apply, d.val.left_inv h.2]
  funext i l
  rw [metricSig_transport h (hz d _ (switched h).1 hs p).atPt, he, hg_trans i l]

/-- Repair an indefinite metric defect confined to compact `K ⊆ interior L` inside a single chart `d`
for an arbitrary evolving `TensorFamily n U g`. Works simultaneously for fixed `g` (`LiftsSig`)
and evolving `g` (`EvolvingSignatureLifts`). -/
theorem repairSigEvolving [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace P]
    {g : Time × P → Tensors n M} (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLU : L ⊆ U) (d : Chart n M) (hd : L ⊆ d.val.source)
    (hfit_X : ∀ p, ∀ y ∈ L, jet k (localMap (X p) d) (d.val y) ∈ S.domain)
    (hg : TensorFamily n U g) (hY : Maps n U Y) (h0 : ∀ p, Y (0, p) = X p)
    (hg0 : ∀ p, SolvesSig η U (g (0, p)) (X p))
    (he : ∀ a, SolvesSig η (U \ K) (g a) (Y a)) :
    ∃ (r : Clip) (Z : Time × P → M → R q), Maps n U Z ∧
      (∀ a, SolvesSig η U (g (r.re a)) (Z a)) ∧
      (∀ a, EqOn (Z a) (Y (r.re a)) Lᶜ) ∧
      (∀ a, SolvesSig η U (g (r.re a)) (Y (r.re a)) → Z a = Y (r.re a)) := by
  classical
  have hc := (hKL.trans interior_subset).trans hd
  have hw : d.val '' K ⊆ interior (d.val '' L) :=
    (image_mono hKL).trans (interior_maximal (image_mono interior_subset)
      (d.val.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hd)))
  let f := fun a => localMap (Y a) d
  let A := d.val.target ∩ d.val.symm ⁻¹' U
  have hA : IsOpen A := d.val.symm.isOpen_inter_preimage hU
  have hsub : d.val '' L ⊆ A := by
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨d.val.map_source (hd hy), ?_⟩
    change d.val.symm (d.val y) ∈ U
    rw [d.val.left_inv (hd hy)]
    exact hLU hy
  let b := fun (a : Time × P) (y : R n) =>
    if y ∈ A then g a d y else phiSig η (f a) y
  have hf : On (d.val '' L) f := fun a y hy =>
    hY d y (hsub hy).1 (hsub hy).2 a
  have hb : On (d.val '' L) b := by
    intro a y hy
    refine (hg.1 d y (hsub hy).1 (hsub hy).2 a).congr ?_
    filter_upwards [hA.eventually_mem (hsub hy)] with z hz
    intro w
    simp [b, hz]
  have hfit : ∀ p, ∀ x ∈ d.val '' L, jet k (f (0, p)) x ∈ S.domain := by
    rintro p _ ⟨y, hy, rfl⟩
    simp only [f, h0]
    exact hfit_X p y hy
  have hs : ∀ a, ∀ y ∈ d.val '' L, ∀ᶠ z in 𝓝 y, ∀ i l, b a z i l = b a z l i := by
    intro a y hy
    filter_upwards [hA.eventually_mem (hsub hy)] with z hz i l
    simp only [b, hz, ↓reduceIte]
    exact hg.2.1 a d z hz.1 hz.2 i l
  have ho : ∀ a, ∀ y ∉ d.val '' K, b a y = phiSig η (f a) y := by
    intro a y hy
    unfold b
    split
    · rename_i h
      have hh : d.val.symm y ∉ K := fun h' => hy ⟨_, h', d.val.right_inv h.1⟩
      exact (he a d y h.1 ⟨h.2, hh⟩).symm
    · rfl
  have ht (a : Time × P) (hsol : SolvesSig η U (g a) (Y a)) : b a = phiSig η (f a) := by
    funext y
    unfold b f
    split
    · rename_i h
      exact (hsol d y h.1 h.2).symm
    · rfl
  obtain ⟨r, u, hu, huo, hue, hfix⟩ := local_inverseSig S
    (hK.image_of_continuousOn (d.val.continuousOn.mono hc))
    (hL.image_of_continuousOn (d.val.continuousOn.mono hd)) hw hf hb hfit hs ho
    (fun p => ht (0, p) (by rw [h0]; exact hg0 p))
  let Z := fun a => Y (r.re a) + place d (u a)
  have hz : Maps n U Z := (hY.reparam r.continuous).add (maps_place hL.isClosed hd hu huo)
  have hoff (a) : EqOn (Z a) (Y (r.re a)) Lᶜ := fun y hy =>
    add_eq_left.mpr (support_place hd (huo a) hy)
  refine ⟨r, Z, hz, ?_, hoff, ?_⟩
  · intro a c x hx hy
    by_cases hw' : c.val.symm x ∈ L
    · have h : x ∈ overlap c d := ⟨hx, hd hw'⟩
      refine eq_chartSig hz h hy a
        (fun i l => hg.2.2 (r.re a) c d x hx hy (hd hw') i l) ?_
      let y := changeCoord c d x
      have h1 : localMap (Z a) d =ᶠ[𝓝 y] f (r.re a) + u a :=
        (EventuallyEq.refl _ (f (r.re a))).add (place_germ (switched h).1 (u a))
      have h2 : y ∈ A := hsub ⟨_, hw', rfl⟩
      change phiSig η (localMap (Z a) d) y = g (r.re a) d y
      have h3 : phiSig η (localMap (Z a) d) y = phiSig η (f (r.re a) + u a) y := by
        simp only [phiSig_eq_pairSig, pairSig, h1.fderiv_eq]
      rw [h3, hue]
      simp [b, h2]
    · have h1 : Z a =ᶠ[𝓝 (c.val.symm x)] Y (r.re a) :=
        (hL.isClosed.isOpen_compl.eventually_mem hw').mono fun _ h => hoff a h
      exact (metricSig_congr hx h1).trans
        (he _ c x hx ⟨hy, fun h => hw' (interior_subset (hKL h))⟩)
  · intro a hsol
    have hu' := hfix a (ht (r.re a) hsol)
    funext y
    simp [Z, hu', place]

/-- Specialize `repairSigEvolving` to a fixed metric `g` (via `metricSig η (X p)`). -/
theorem repairSig [T2Space M] [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace P]
    {g : Tensors n M} (hU : IsOpen U) (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ interior L) (hLU : L ⊆ U) {i : ℕ} (hi : L ⊆ C.K i)
    (hX : SectionsSig C S g U X) (hY : Maps n U Y) (h0 : ∀ p, Y (0, p) = X p)
    (he : ∀ a, SolvesSig η (U \ K) g (Y a)) :
    ∃ (r : Clip) (Z : Time × P → M → R q), Maps n U Z ∧ (∀ a, SolvesSig η U g (Z a)) ∧
      (∀ a, EqOn (Z a) (Y (r.re a)) Lᶜ) ∧ (∀ a, Y (r.re a) = X a.2 → Z a = X a.2) := by
  let gconst : Time × P → Tensors n M := fun a => metricSig (n := n) η (X a.2)
  have hg_eq (a : Time × P) (c : Chart n M) (x : R n) (hx : x ∈ c.val.target)
      (hU' : c.val.symm x ∈ U) : gconst a c x = g c x :=
    (hX.2 a.2).1 c x hx hU'
  have hg_fam : TensorFamily n U gconst := by
    refine ⟨fun c x hx hU' a => ?_, fun a c x _ _ i l => metricSig_symm η (X a.2) c x i l,
      fun a c d x hx hU' hd i l => ?_⟩
    · exact Family.metricSig (η := η) ((hX.1.reparam (r := Prod.snd (α := Time)) continuous_snd) c x hx hU' a)
    · have ho : x ∈ overlap c d := ⟨hx, hd⟩
      have hU'' : d.val.symm (changeCoord c d x) ∈ U := by
        rwa [changeCoord, Function.comp_apply, d.val.left_inv hd]
      exact metricSig_transport ho (hX.1 d _ (switched ho).1 hU'' a.2).atPt i l
  have hfit_X : ∀ p, ∀ y ∈ L, jet k (localMap (X p) (C.chart i)) ((C.chart i).val y) ∈ S.domain :=
    fun p y hy => (hX.2 p).2 i y (hi hy) (hLU hy)
  obtain ⟨r, Z, hZ, hZsol, hZoff, hZfix⟩ := repairSigEvolving hU hK hL hKL hLU (C.chart i)
    (hi.trans (C.small_inside i)) hfit_X hg_fam hY h0
    (fun p c x hx hU' => rfl)
    (fun a c x hx hUK => (he a c x hx hUK).trans (hg_eq a c x hx hUK.1).symm)
  refine ⟨r, Z, hZ, fun a c x hx hU' => (hZsol a c x hx hU').trans (hg_eq (r.re a) c x hx hU'),
    hZoff, fun a hYX => ?_⟩
  have hsol : SolvesSig η U (gconst (r.re a)) (Y (r.re a)) := by
    intro c x hx hU'
    have h2 : (r.re a).2 = a.2 := rfl
    rw [hYX]
    simp only [gconst, h2]
  rw [hZfix a hsol, hYX]

structure DataSig (C : Cover n M) (S : MachineSig (n := n) η k) (U V : Set M) (g : Tensors n M)
    (X : P → M → R q) (H : Time × P → M → R q) : Prop where
  large : IsOpen U
  small : IsOpen V
  inside : V ⊆ U
  initial : SectionsSig C S g U X
  family : Maps n V H
  exact : ∀ a, SolvesSig η V g (H a)
  start : ∀ p, EqOn (H (0, p)) (X p) V

def CarriedSig (η : Sig q) (U V : Set M) (g : Tensors n M) (X : P → M → R q)
    (H : Time × P → M → R q) (A : Set M) : Prop :=
  ∃ (Y : Time × P → M → R q) (W D : Set M) (s : Clip),
    IsOpen W ∧ A ⊆ W ∧ W ⊆ V ∧ IsCompact D ∧ D ⊆ V ∧
    Maps n U Y ∧ (∀ a, SolvesSig η U g (Y a)) ∧ (∀ p, Y (0, p) = X p) ∧
    (∀ a, EqOn (Y a) (X a.2) Dᶜ) ∧ (∀ a, EqOn (Y a) (H (s.re a)) W) ∧
    (∀ p, (∀ t, EqOn (H (t, p)) (X p) V) → ∀ t, Y (t, p) = X p)

section LiftingProof

variable [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M] [CompactSpace P]

theorem DataSig.step {g : Tensors n M} (T : DataSig C S U V g X H) {A B : Set M}
    (hA : IsCompact A) (prev : CarriedSig η U V g X H A) (hB : IsCompact B) {i : ℕ}
    (hi : B ⊆ V ∩ interior (C.K i)) : CarriedSig η U V g X H (A ∪ B) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  obtain ⟨Y, W, D, s, hW, ha, hw, hD, hd, hY, hy, h0, hout, hold, hstat⟩ := prev
  have hv := T.small.inter (isOpen_interior (s := C.K i))
  obtain ⟨F, hF, hbf, hfv⟩ := exists_compact_between hB hv hi
  obtain ⟨χ, hχ, hχ₀, _⟩ := exists_contMDiffMap_one_nhds_of_subset_interior
    𝓘(ℝ, R n) (n := ⊤) hB.isClosed hbf
  let O := V ∩ interior {y | χ y = 1}
  have hO : IsOpen O := T.small.inter isOpen_interior
  have hb : B ⊆ O := subset_inter (hi.trans inter_subset_left)
    (subset_interior_iff_mem_nhdsSet.mpr hχ)
  have hov : W ∪ O ⊆ V := union_subset hw inter_subset_left
  have hwo := hW.union hO
  let E := F \ (W ∪ O)
  have hE : IsCompact E := hF.diff hwo
  have he : E ⊆ (V ∩ interior (C.K i)) \ (A ∪ B) :=
    fun _ h => ⟨hfv h.1, fun j => h.2 (union_subset_union ha hb j)⟩
  obtain ⟨L, hL, hel, hl⟩ := exists_compact_between hE
    (hv.sdiff (hA.union hB).isClosed) he
  have hlv : L ⊆ V := fun _ h => (hl h).1.1
  let Z := blend χ Y (H ∘ s.re)
  have hZ : Maps n U Z := maps_blend χ.contMDiff hF.isClosed (hfv.trans inter_subset_left)
    hχ₀ hY (T.family.reparam s.continuous)
  have out (a) : EqOn (Z a) (Y a) Fᶜ := fun y h => by simp [Z, blend, hχ₀ y h]
  have agree (a) : EqOn (Z a) (H (s.re a)) (W ∪ O) := by
    rintro y (h | h)
    · simp [Z, blend, hold a h]
    · have h1 : χ y = 1 := interior_subset h.2
      simp only [Z, blend, Function.comp_apply, h1, one_smul, add_sub_cancel]
  have zero (a) (h : Y a = X a.2) (e : EqOn (H (s.re a)) (X a.2) V) : Z a = X a.2 := by
    funext y
    by_cases hf : y ∈ F
    · simp [Z, blend, h, e (hfv hf).1]
    · exact (out a hf).trans (congrFun h y)
  have hz0 (p : P) : Z (0, p) = X p := zero _ (h0 p) (by rw [s.start]; exact T.start p)
  have hz (a) : SolvesSig η (U \ E) g (Z a) := by
    intro c x hx ht
    by_cases hm : c.val.symm x ∈ W ∪ O
    · have e := (agree a).eventuallyEq_of_mem (hwo.mem_nhds hm)
      exact (metricSig_congr hx e).trans (T.exact _ c x hx (hov hm))
    · have hf : c.val.symm x ∉ F := fun h => ht.2 ⟨h, hm⟩
      have e := (out a).eventuallyEq_of_mem (hF.isClosed.isOpen_compl.mem_nhds hf)
      exact (metricSig_congr hx e).trans (hy a c x hx ht.1)
  obtain ⟨r, R, hR, hr, hro, hr0⟩ := repairSig T.large hE hL hel (hlv.trans T.inside)
    (show L ⊆ C.K i from fun _ h => interior_subset (hl h).1.2) T.initial hZ hz0 hz
  refine ⟨R, (W ∪ O) \ L, D ∪ F ∪ L, s.thenDo r, hwo.sdiff hL.isClosed,
    fun _ h => ⟨union_subset_union ha hb h, fun j => (hl j).2 h⟩,
    fun _ h => hov h.1, (hD.union hF).union hL,
    union_subset (union_subset hd (hfv.trans inter_subset_left)) hlv, hR, hr, ?_, ?_, ?_, ?_⟩
  · intro p
    exact hr0 (0, p) (by rw [r.start]; exact hz0 p)
  · intro a y h
    have h₁ : y ∉ L := fun e => h (Or.inr e)
    have h₂ : y ∉ F := fun e => h (Or.inl (Or.inr e))
    have h₃ : y ∉ D := fun e => h (Or.inl (Or.inl e))
    exact (hro a h₁).trans ((out _ h₂).trans (hout _ h₃))
  · exact fun a _ h => (hro a h.2).trans (agree _ h.1)
  · intro p e t
    exact hr0 (t, p) (zero _ (hstat p e _) (e _))

theorem DataSig.finite {g : Tensors n M} (T : DataSig C S U V g X H)
    (hK : IsCompact K) (hKV : K ⊆ V) : CarriedSig η U V g X H K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (R n) M
  let R := CarriedSig η U V g X H
  have empty : R ∅ := by
    refine ⟨X ∘ Prod.snd, ∅, ∅, ⟨id, continuous_id, Eventually.of_forall fun _ => rfl⟩,
      isOpen_empty, Subset.rfl, empty_subset _, isCompact_empty, empty_subset _,
      T.initial.1.reparam continuous_snd, fun a => (T.initial.2 a.2).1,
      fun _ => rfl, fun _ _ _ => rfl, fun _ _ h => False.elim h, fun _ _ _ => rfl⟩
  let extend := fun B : Set M => ∀ A, IsCompact A → R A →
    ∃ D, IsCompact D ∧ A ∪ B ⊆ D ∧ R D
  have e : extend K := by
    refine hK.induction_on (p := extend) ?_ ?_ ?_ ?_
    · exact fun A hA h => ⟨A, hA, union_subset Subset.rfl (empty_subset _), h⟩
    · exact fun _ _ h e A hA ha => by
        obtain ⟨D, hD, hs, hr⟩ := e A hA ha
        exact ⟨D, hD, (union_subset_union Subset.rfl h).trans hs, hr⟩
    · intro B E eb ee A hA ha
      obtain ⟨D, hD, h1, hd⟩ := eb A hA ha
      obtain ⟨F, hF, h2, hf⟩ := ee D hD hd
      exact ⟨F, hF, by rw [← union_assoc]; exact (union_subset_union h1 Subset.rfl).trans h2, hf⟩
    · intro y hy
      obtain ⟨i, hi⟩ := C.covers y
      obtain ⟨B, hB, hb, hv⟩ := exists_compact_subset (T.small.inter isOpen_interior)
        (show y ∈ V ∩ interior (C.K i) from ⟨hKV hy, hi⟩)
      exact ⟨B, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hb),
        fun A hA ha => ⟨A ∪ B, hA.union hB, Subset.rfl, T.step hA ha hB hv⟩⟩
  obtain ⟨D, _, hs, Y, W, F, s, hW, hd, rest⟩ := e ∅ isCompact_empty empty
  exact ⟨Y, W, F, s, hW, subset_union_right.trans (hs.trans hd), rest⟩

omit [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M] in
lemma stableSig (hX : ∀ p, RegularSig C S U (X p)) (hY : Maps n U Y) (h0 : ∀ p, Y (0, p) = X p)
    (hK : IsCompact K) (hKU : K ⊆ U) (ho : ∀ a, EqOn (Y a) (X a.2) Kᶜ) :
    ∀ᶠ t in 𝓝 (0 : Time), ∀ p, RegularSig C S U (Y (t, p)) := by
  let B := {i | (C.K i ∩ K).Nonempty}
  have hb : B.Finite := C.small_finite.finite_nonempty_inter_compact hK
  let D := fun i => (C.chart i).val '' (C.K i ∩ K)
  have he : ∀ᶠ t in 𝓝 (0 : Time), ∀ i ∈ B, ∀ p, ∀ x ∈ D i,
      jet k (localMap (Y (t, p)) (C.chart i)) x ∈ S.domain := by
    refine (eventually_all_finite hb).mpr fun i _ => ?_
    have hc : IsCompact (D i) := ((C.compact i).inter_right hK.isClosed).image_of_continuousOn
      ((C.chart i).val.continuousOn.mono (inter_subset_left.trans (C.small_inside i)))
    refine over_set (B := fun z => jet k (localMap (Y z.1) (C.chart i)) z.2 ∈ S.domain) hc ?_
    rintro p _ ⟨y, hy, rfl⟩
    have H := C.small_inside i hy.1
    have hu := (hY _ _ ((C.chart i).val.map_source H)
      (by rw [(C.chart i).val.left_inv H]; exact hKU hy.2) (0, p)).jets k
    apply hu.eventually
    apply S.isOpen.eventually_mem
    dsimp only
    rw [h0]
    exact hX p i y hy.1 (hKU hy.2)
  filter_upwards [he] with t ht
  intro p i y hy hu
  by_cases hk : y ∈ K
  · exact ht i ⟨y, hy, hk⟩ p _ ⟨y, ⟨hy, hk⟩, rfl⟩
  have h := C.small_inside i hy
  have eq : localMap (Y (t, p)) (C.chart i) =ᶠ[𝓝 ((C.chart i).val y)]
      localMap (X p) (C.chart i) := by
    apply local_congr ((C.chart i).val.map_source h)
    rw [(C.chart i).val.left_inv h]
    exact (ho (t, p)).eventuallyEq_of_mem (hK.isClosed.isOpen_compl.mem_nhds hk)
  have hj : jet k (localMap (Y (t, p)) (C.chart i)) ((C.chart i).val y) =
      jet k (localMap (X p) (C.chart i)) ((C.chart i).val y) :=
    funext fun _ => (eq.iteratedFDeriv ℝ _).eq_of_nhds
  rw [hj]
  exact hX p i y hy hu

end LiftingProof

theorem liftingSig [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]
    (C : Cover n M) (S : MachineSig (n := n) η k) : LiftsSig C S := by
  intro P tP cP U V K hU hV hK hKV hVU g X H hX hH he h0
  have T : DataSig C S U V g X H := ⟨hU, hV, hVU, hX, hH, he, h0⟩
  obtain ⟨Y, W, D, s, hW, hkw, hw, hD, hd, hY, hy, hstart, ho, ha, hf⟩ := T.finite hK hKV
  obtain ⟨r, hr⟩ := clip (stableSig (fun p => (hX.2 p).2) hY hstart hD (hd.trans hVU) ho)
  obtain ⟨ε, hε, ht⟩ := interval (r.fixed.and s.fixed)
  refine ⟨Y ∘ r.re, W, D, ε, hW, hkw, hw, hD, hd, hε,
    ⟨hY.reparam r.continuous, fun a => ⟨hy _, hr a.1 a.2⟩⟩, ?_, fun a => ho _, ?_, ?_⟩
  · intro p
    rw [Function.comp_apply, r.start, hstart]
  · intro t h p
    have eq : s.re (r.re (t, p)) = (t, p) := by simp [Clip.re, (ht t h).2, (ht t h).1]
    have heq := ha (r.re (t, p))
    rw [eq] at heq
    exact heq
  · exact fun p h t => hf p h (r.time t)

theorem parametric_pseudo_euclidean : ParametricPseudoEuclidean := by
  intro n qp qm hn hq M _ _ _ _ _ _
  obtain ⟨C, ρ, A, b, hρ, hA, hU, _⟩ := global_linear hn hq M
  let η := stdSig qp qm
  have hη : IsUnitSig η := stdSig_isUnit qp qm
  refine ⟨_, C, fromPlanSig η hη hA, ?_, ?_, ?_, liftingSig C _⟩
  · rw [classOfSig_fromPlanSig]; exact hU
  · rw [classOfSig_fromPlanSig]; exact infinitesimalSig η hη hρ hA
  · rw [classOfSig_fromPlanSig]; exact locally_openSig η hη hA hU

end ManifoldLiftingSig

end Gromov.Lorentz
end
