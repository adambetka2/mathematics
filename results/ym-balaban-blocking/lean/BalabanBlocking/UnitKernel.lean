module

public import MassGap.Lattice.Wilson4D
public import Beta10235.FiniteRGBasin

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open scoped BigOperators
open MeasureTheory YMMassGap YMMassGap.VolumeGap Results.YMFrontierPush.FiniteKRG

namespace Results.YMBalabanRG.Balaban8Bridge

section Block24Combinatorics

abbrev LocalCoord4 : Type := Fin 2 × Fin 2 × Fin 2 × Fin 2

def localCoord (r : LocalCoord4) (μ : Fin 4) : Fin 2 :=
  match μ with
  | 0 => r.1
  | 1 => r.2.1
  | 2 => r.2.2.1
  | 3 => r.2.2.2

def isBridgeLink (r : LocalCoord4) (μ : Fin 4) : Bool :=
  localCoord r μ == 1

def isTreeLink (r : LocalCoord4) (μ : Fin 4) : Bool :=
  match μ with
  | 0 => r.1 == 0 && r.2.1 == 0 && r.2.2.1 == 0 && r.2.2.2 == 0
  | 1 => r.2.1 == 0 && r.2.2.1 == 0 && r.2.2.2 == 0
  | 2 => r.2.2.1 == 0 && r.2.2.2 == 0
  | 3 => r.2.2.2 == 0

def isInternalNonTreeLink (r : LocalCoord4) (μ : Fin 4) : Bool :=
  (!isBridgeLink r μ) && (!isTreeLink r μ)

def plaqCrossings (r : LocalCoord4) (μ ν : Fin 4) : Nat :=
  (if localCoord r μ == 1 then 1 else 0) + (if localCoord r ν == 1 then 1 else 0)

theorem block24_link_partition :
    (Finset.univ.filter fun p : LocalCoord4 × Fin 4 => isTreeLink p.1 p.2 = true).card = 15 ∧
    (Finset.univ.filter fun p : LocalCoord4 × Fin 4 => isInternalNonTreeLink p.1 p.2 = true).card = 17 ∧
    (Finset.univ.filter fun p : LocalCoord4 × Fin 4 => isBridgeLink p.1 p.2 = true).card = 32 ∧
    (∀ μ : Fin 4, (Finset.univ.filter fun r : LocalCoord4 => isBridgeLink r μ = true).card = 8) ∧
    (∀ r : LocalCoord4, ∀ μ : Fin 4,
      ¬ (isTreeLink r μ = true ∧ isBridgeLink r μ = true)) := by
  decide

theorem block24_plaquette_partition :
    (Finset.univ.filter fun p : LocalCoord4 × (Fin 4 × Fin 4) =>
      p.2.1 < p.2.2 ∧ plaqCrossings p.1 p.2.1 p.2.2 = 0).card = 24 ∧
    (Finset.univ.filter fun p : LocalCoord4 × (Fin 4 × Fin 4) =>
      p.2.1 < p.2.2 ∧ plaqCrossings p.1 p.2.1 p.2.2 = 1).card = 48 ∧
    (Finset.univ.filter fun p : LocalCoord4 × (Fin 4 × Fin 4) =>
      p.2.1 < p.2.2 ∧ plaqCrossings p.1 p.2.1 p.2.2 = 2).card = 24 ∧
    (∀ μ ν : Fin 4, μ < ν →
      (Finset.univ.filter fun r : LocalCoord4 => plaqCrossings r μ ν = 2).card = 4) := by
  decide

end Block24Combinatorics

section QuatLinearity

def qnormSq (v : Fin 4 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2

def qnorm (v : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (qnormSq v)

lemma qnormSq_nonneg (v : Fin 4 → ℝ) : 0 ≤ qnormSq v := by
  unfold qnormSq; positivity

lemma qnormSq_su2 (g : SU2) : qnormSq g.1 = 1 := g.2

lemma qmul_add_right (a x y : Fin 4 → ℝ) :
    SU2.qmul a (fun i => x i + y i) = fun i => SU2.qmul a x i + SU2.qmul a y i := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

lemma qmul_add_left (x y b : Fin 4 → ℝ) :
    SU2.qmul (fun i => x i + y i) b = fun i => SU2.qmul x b i + SU2.qmul y b i := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

lemma qmul_zero_right (a : Fin 4 → ℝ) :
    SU2.qmul a (fun _ => 0) = fun _ => 0 := by
  funext i; fin_cases i <;> simp [SU2.qmul]

lemma qmul_zero_left (b : Fin 4 → ℝ) :
    SU2.qmul (fun _ => 0) b = fun _ => 0 := by
  funext i; fin_cases i <;> simp [SU2.qmul]

lemma qmul_smul_right (a v : Fin 4 → ℝ) (c : ℝ) :
    SU2.qmul a (fun i => c * v i) = fun i => c * SU2.qmul a v i := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

lemma qmul_smul_left (v b : Fin 4 → ℝ) (c : ℝ) :
    SU2.qmul (fun i => c * v i) b = fun i => c * SU2.qmul v b i := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

lemma qmul_assoc_vec (a v b : Fin 4 → ℝ) :
    SU2.qmul (SU2.qmul a v) b = SU2.qmul a (SU2.qmul v b) := by
  funext i; fin_cases i <;> simp [SU2.qmul] <;> ring

lemma qmul_sum_right {ι : Type*} (s : Finset ι) (a : Fin 4 → ℝ) (f : ι → Fin 4 → ℝ) :
    SU2.qmul a (fun i => ∑ k ∈ s, f k i) = fun i => ∑ k ∈ s, SU2.qmul a (f k) i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun i : Fin 4 => ∑ k ∈ (∅ : Finset ι), f k i) = fun _ => (0 : ℝ) := by
      funext i; exact Finset.sum_empty
    rw [hz, qmul_zero_right]
    funext i; exact (Finset.sum_empty (f := fun k => SU2.qmul a (f k) i)).symm
  | insert x t hx ih =>
    have hsum : (fun i => ∑ k ∈ insert x t, f k i) = fun i => f x i + ∑ k ∈ t, f k i := by
      funext i; exact Finset.sum_insert hx
    rw [hsum, qmul_add_right, ih]
    funext i
    exact (Finset.sum_insert (f := fun k => SU2.qmul a (f k) i) hx).symm

lemma qmul_sum_left {ι : Type*} (s : Finset ι) (f : ι → Fin 4 → ℝ) (b : Fin 4 → ℝ) :
    SU2.qmul (fun i => ∑ k ∈ s, f k i) b = fun i => ∑ k ∈ s, SU2.qmul (f k) b i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hz : (fun i : Fin 4 => ∑ k ∈ (∅ : Finset ι), f k i) = fun _ => (0 : ℝ) := by
      funext i; exact Finset.sum_empty
    rw [hz, qmul_zero_left]
    funext i; exact (Finset.sum_empty (f := fun k => SU2.qmul (f k) b i)).symm
  | insert x t hx ih =>
    have hsum : (fun i => ∑ k ∈ insert x t, f k i) = fun i => f x i + ∑ k ∈ t, f k i := by
      funext i; exact Finset.sum_insert hx
    rw [hsum, qmul_add_left, ih]
    funext i
    exact (Finset.sum_insert (f := fun k => SU2.qmul (f k) b i) hx).symm

lemma qnormSq_qmul (p q : Fin 4 → ℝ) :
    qnormSq (SU2.qmul p q) = qnormSq p * qnormSq q := by
  unfold qnormSq SU2.qmul
  ring

lemma qnormSq_qmul_su2_left (a : SU2) (v : Fin 4 → ℝ) :
    qnormSq (SU2.qmul a.1 v) = qnormSq v := by
  rw [qnormSq_qmul, qnormSq_su2, one_mul]

lemma qnormSq_qmul_su2_right (v : Fin 4 → ℝ) (b : SU2) :
    qnormSq (SU2.qmul v b.1) = qnormSq v := by
  rw [qnormSq_qmul, qnormSq_su2, mul_one]

lemma qnorm_qmul_su2_bilin (a b : SU2) (v : Fin 4 → ℝ) :
    qnorm (SU2.qmul (SU2.qmul a.1 v) b.1) = qnorm v := by
  unfold qnorm
  rw [qnormSq_qmul_su2_right, qnormSq_qmul_su2_left]

def projectSU2 (v : Fin 4 → ℝ) : SU2 :=
  if h : 0 < qnorm v then
    ⟨fun i => (qnorm v)⁻¹ * v i, by
      have hsq : qnorm v ^ 2 = qnormSq v := Real.sq_sqrt (qnormSq_nonneg v)
      have hne : qnorm v ≠ 0 := ne_of_gt h
      have hcal : ((qnorm v)⁻¹ * v 0) ^ 2 + ((qnorm v)⁻¹ * v 1) ^ 2 +
          ((qnorm v)⁻¹ * v 2) ^ 2 + ((qnorm v)⁻¹ * v 3) ^ 2 =
          (qnorm v ^ 2)⁻¹ * qnormSq v := by
        unfold qnormSq; ring
      rw [hcal, hsq]
      have hsq_ne : qnormSq v ≠ 0 := by
        intro hz
        have : qnorm v = 0 := by unfold qnorm; rw [hz, Real.sqrt_zero]
        exact hne this
      exact inv_mul_cancel₀ hsq_ne⟩
  else 1

theorem projectSU2_qmul_su2 (a b : SU2) (v : Fin 4 → ℝ) (hv : 0 < qnorm v) :
    projectSU2 (SU2.qmul (SU2.qmul a.1 v) b.1) = a * projectSU2 v * b := by
  have hnorm : qnorm (SU2.qmul (SU2.qmul a.1 v) b.1) = qnorm v := qnorm_qmul_su2_bilin a b v
  have hv' : 0 < qnorm (SU2.qmul (SU2.qmul a.1 v) b.1) := by rw [hnorm]; exact hv
  apply Subtype.ext
  simp only [projectSU2, hv, ↓reduceDIte, hnorm]
  change (fun i => (qnorm v)⁻¹ * SU2.qmul (SU2.qmul a.1 v) b.1 i) =
    SU2.qmul (SU2.qmul a.1 (fun i => (qnorm v)⁻¹ * v i)) b.1
  rw [qmul_smul_right, qmul_smul_left]

end QuatLinearity

section Balaban8BridgeGaugeCovariance

variable {Lc Tc : ℕ} [NeZero Lc] [NeZero Tc]

instance instNeZeroTwoMulLc : NeZero (2 * Lc) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne Lc)⟩
instance instNeZeroTwoMulTc : NeZero (2 * Tc) := ⟨Nat.mul_ne_zero (by decide) (NeZero.ne Tc)⟩

def fineCoord {n : ℕ} (y : Fin n) (r : Fin 2) : Fin (2 * n) :=
  ⟨2 * y.val + r.val, by omega⟩

def blockSite (y : Site4 Lc Tc) (r : LocalCoord4) : Site4 (2 * Lc) (2 * Tc) :=
  (fineCoord y.1 r.1, fineCoord y.2.1 r.2.1, fineCoord y.2.2.1 r.2.2.1, fineCoord y.2.2.2 r.2.2.2)

def blockRoot (y : Site4 Lc Tc) : Site4 (2 * Lc) (2 * Tc) :=
  blockSite y (0, 0, 0, 0)

lemma finSuccMod_fineCoord_zero {n : ℕ} [NeZero n] (y : Fin n) :
    @finSuccMod (2 * n) ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩ (fineCoord y 0) =
      fineCoord y 1 := by
  apply Fin.ext
  simp only [finSuccMod, fineCoord, Fin.val_zero, Fin.val_one, add_zero]
  exact Nat.mod_eq_of_lt (by omega)

lemma finSuccMod_fineCoord_one {n : ℕ} [NeZero n] (y : Fin n) :
    @finSuccMod (2 * n) ⟨Nat.mul_ne_zero (by decide) (NeZero.ne n)⟩ (fineCoord y 1) =
      fineCoord (finSuccMod y) 0 := by
  apply Fin.ext
  simp only [finSuccMod, fineCoord, Fin.val_zero, Fin.val_one, add_zero]
  have hy := y.isLt
  by_cases hlast : y.val + 1 = n
  · have h1 : 2 * y.val + 1 + 1 = 2 * n := by omega
    rw [h1, Nat.mod_self, hlast, Nat.mod_self, mul_zero]
  · have hlt : y.val + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : 2 * y.val + 1 + 1 < 2 * n)]
    omega

def flipToZero (r : LocalCoord4) (μ : Fin 4) : LocalCoord4 :=
  match μ with
  | 0 => (0, r.2.1, r.2.2.1, r.2.2.2)
  | 1 => (r.1, 0, r.2.2.1, r.2.2.2)
  | 2 => (r.1, r.2.1, 0, r.2.2.2)
  | 3 => (r.1, r.2.1, r.2.2.1, 0)

lemma stepSite4_blockSite_bridge (y : Site4 Lc Tc) (r : LocalCoord4) (μ : Fin 4)
    (hbr : localCoord r μ = 1) :
    stepSite4 (blockSite y r) μ = blockSite (stepSite4 y μ) (flipToZero r μ) := by
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases r with ⟨r0, r1, r2, r3⟩
  fin_cases μ
  · simp only [localCoord] at hbr; subst hbr
    simp only [stepSite4, blockSite, flipToZero, finSuccMod_fineCoord_one]
  · simp only [localCoord] at hbr; subst hbr
    simp only [stepSite4, blockSite, flipToZero, finSuccMod_fineCoord_one]
  · simp only [localCoord] at hbr; subst hbr
    simp only [stepSite4, blockSite, flipToZero, finSuccMod_fineCoord_one]
  · simp only [localCoord] at hbr; subst hbr
    simp only [stepSite4, blockSite, flipToZero, finSuccMod_fineCoord_one]

def blockTreeTransport (U : Config4 (2 * Lc) (2 * Tc)) (y : Site4 Lc Tc) (r : LocalCoord4) : SU2 :=
  let g0 : SU2 := if r.1 = 1 then U (blockSite y (0, 0, 0, 0), 0) else 1
  let g1 : SU2 := if r.2.1 = 1 then U (blockSite y (r.1, 0, 0, 0), 1) else 1
  let g2 : SU2 := if r.2.2.1 = 1 then U (blockSite y (r.1, r.2.1, 0, 0), 2) else 1
  let g3 : SU2 := if r.2.2.2 = 1 then U (blockSite y (r.1, r.2.1, r.2.2.1, 0), 3) else 1
  g0 * g1 * g2 * g3

theorem balaban_tree_transport_gauge_covariant
    (g : Site4 (2 * Lc) (2 * Tc) → SU2) (U : Config4 (2 * Lc) (2 * Tc))
    (y : Site4 Lc Tc) (r : LocalCoord4) :
    blockTreeTransport (gaugeTransform4 g U) y r =
      g (blockRoot y) * blockTreeTransport U y r * (g (blockSite y r))⁻¹ := by
  rcases r with ⟨r0, r1, r2, r3⟩
  have hstep0 : stepSite4 (blockSite y (0, 0, 0, 0)) 0 = blockSite y (1, 0, 0, 0) := by
    simp only [stepSite4, blockSite, finSuccMod_fineCoord_zero]
  have hstep1 : ∀ a : Fin 2, stepSite4 (blockSite y (a, 0, 0, 0)) 1 = blockSite y (a, 1, 0, 0) :=
    fun a => by simp only [stepSite4, blockSite, finSuccMod_fineCoord_zero]
  have hstep2 : ∀ a b : Fin 2,
      stepSite4 (blockSite y (a, b, 0, 0)) 2 = blockSite y (a, b, 1, 0) :=
    fun a b => by simp only [stepSite4, blockSite, finSuccMod_fineCoord_zero]
  have hstep3 : ∀ a b c : Fin 2,
      stepSite4 (blockSite y (a, b, c, 0)) 3 = blockSite y (a, b, c, 1) :=
    fun a b c => by simp only [stepSite4, blockSite, finSuccMod_fineCoord_zero]
  fin_cases r0 <;> fin_cases r1 <;> fin_cases r2 <;> fin_cases r3 <;>
    simp only [blockTreeTransport, blockRoot, gaugeTransform4, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, zero_ne_one, ↓reduceIte, hstep0, hstep1, hstep2, hstep3] <;>
    group

def balabanBridgeLink (U : Config4 (2 * Lc) (2 * Tc)) (y : Site4 Lc Tc) (μ : Fin 4)
    (r : LocalCoord4) : SU2 :=
  blockTreeTransport U y r * U (blockSite y r, μ) *
    (blockTreeTransport U (stepSite4 y μ) (flipToZero r μ))⁻¹

theorem balaban_bridge_link_gauge_covariant
    (g : Site4 (2 * Lc) (2 * Tc) → SU2) (U : Config4 (2 * Lc) (2 * Tc))
    (y : Site4 Lc Tc) (μ : Fin 4) (r : LocalCoord4) (hbr : localCoord r μ = 1) :
    balabanBridgeLink (gaugeTransform4 g U) y μ r =
      g (blockRoot y) * balabanBridgeLink U y μ r * (g (blockRoot (stepSite4 y μ)))⁻¹ := by
  unfold balabanBridgeLink
  rw [balaban_tree_transport_gauge_covariant g U y r,
    balaban_tree_transport_gauge_covariant g U (stepSite4 y μ) (flipToZero r μ)]
  simp only [gaugeTransform4, stepSite4_blockSite_bridge y r μ hbr]
  group

def bridgeOffsets (μ : Fin 4) : Finset LocalCoord4 :=
  Finset.univ.filter fun r : LocalCoord4 => localCoord r μ = 1

def balaban8BridgeSum (U : Config4 (2 * Lc) (2 * Tc)) (y : Site4 Lc Tc) (μ : Fin 4) : Fin 4 → ℝ :=
  fun i => ∑ r ∈ bridgeOffsets μ, (balabanBridgeLink U y μ r).1 i

theorem balaban_8bridge_sum_gauge_covariant
    (g : Site4 (2 * Lc) (2 * Tc) → SU2) (U : Config4 (2 * Lc) (2 * Tc))
    (y : Site4 Lc Tc) (μ : Fin 4) :
    balaban8BridgeSum (gaugeTransform4 g U) y μ =
      SU2.qmul (SU2.qmul (g (blockRoot y)).1 (balaban8BridgeSum U y μ))
        ((g (blockRoot (stepSite4 y μ)))⁻¹).1 := by
  unfold balaban8BridgeSum
  rw [qmul_sum_right, qmul_sum_left]
  funext i
  refine Finset.sum_congr rfl fun r hr => ?_
  have hbr : localCoord r μ = 1 := (Finset.mem_filter.mp hr).2
  have hcov := balaban_bridge_link_gauge_covariant g U y μ r hbr
  exact congrArg (fun q : SU2 => q.1 i) hcov

theorem balaban_8bridge_norm_gauge_invariant
    (g : Site4 (2 * Lc) (2 * Tc) → SU2) (U : Config4 (2 * Lc) (2 * Tc))
    (y : Site4 Lc Tc) (μ : Fin 4) :
    qnorm (balaban8BridgeSum (gaugeTransform4 g U) y μ) =
      qnorm (balaban8BridgeSum U y μ) := by
  rw [balaban_8bridge_sum_gauge_covariant]
  exact qnorm_qmul_su2_bilin (g (blockRoot y)) (g (blockRoot (stepSite4 y μ)))⁻¹ _

def balabanUnitLink (U : Config4 (2 * Lc) (2 * Tc)) (y : Site4 Lc Tc) (μ : Fin 4) : SU2 :=
  projectSU2 (balaban8BridgeSum U y μ)

theorem balaban_unit_link_gauge_covariant
    (g : Site4 (2 * Lc) (2 * Tc) → SU2) (U : Config4 (2 * Lc) (2 * Tc))
    (y : Site4 Lc Tc) (μ : Fin 4)
    (hpos : 0 < qnorm (balaban8BridgeSum U y μ)) :
    balabanUnitLink (gaugeTransform4 g U) y μ =
      g (blockRoot y) * balabanUnitLink U y μ * (g (blockRoot (stepSite4 y μ)))⁻¹ := by
  unfold balabanUnitLink
  rw [balaban_8bridge_sum_gauge_covariant]
  exact projectSU2_qmul_su2 (g (blockRoot y)) (g (blockRoot (stepSite4 y μ)))⁻¹ _ hpos

end Balaban8BridgeGaugeCovariance

section UnitKernelNormalization

def kunitZ0 (lam : ℝ) : ℝ :=
  ∫ g : SU2, Real.exp (lam * SU2.normTrace g) ∂su2Haar

def kunitDensity (lam : ℝ) (W V : SU2) : ℝ :=
  Real.exp (lam * SU2.inner V W) / kunitZ0 lam

theorem kunitZ0_pos (lam : ℝ) : 0 < kunitZ0 lam := by
  have hcont : Continuous (fun g : SU2 => Real.exp (lam * SU2.normTrace g)) :=
    Real.continuous_exp.comp (continuous_const.mul SU2.continuous_normTrace)
  have hint : Integrable (fun g : SU2 => Real.exp (lam * SU2.normTrace g)) su2Haar :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlb : ∀ g : SU2, Real.exp (-|lam|) ≤ Real.exp (lam * SU2.normTrace g) := fun g => by
    apply Real.exp_le_exp.mpr
    have habs : |lam * SU2.normTrace g| ≤ |lam| := by
      rw [abs_mul]
      have h1 := SU2.abs_normTrace_le_one g
      nlinarith [abs_nonneg lam]
    linarith [(abs_le.mp habs).1]
  have hle : ∫ _ : SU2, Real.exp (-|lam|) ∂su2Haar ≤ kunitZ0 lam :=
    integral_mono (integrable_const _) hint hlb
  have hconst : ∫ _ : SU2, Real.exp (-|lam|) ∂su2Haar = Real.exp (-|lam|) := by
    simp [integral_const, measureReal_def]
  rw [hconst] at hle
  exact lt_of_lt_of_le (Real.exp_pos _) hle

theorem kunit_normalizer_independent_of_center (lam : ℝ) (W : SU2) :
    ∫ V : SU2, Real.exp (lam * SU2.inner V W) ∂su2Haar = kunitZ0 lam := by
  simp_rw [← SU2.normTrace_mul_inv]
  exact integral_su2Haar_mul_right W⁻¹ (fun g => Real.exp (lam * SU2.normTrace g))

theorem kunit_is_probability_density (lam : ℝ) (W : SU2) :
    (∀ V : SU2, 0 < kunitDensity lam W V) ∧
    (∫ V : SU2, kunitDensity lam W V ∂su2Haar = 1) := by
  have hZ := kunitZ0_pos lam
  refine ⟨fun V => div_pos (Real.exp_pos _) hZ, ?_⟩
  unfold kunitDensity
  rw [integral_div, kunit_normalizer_independent_of_center, div_self (ne_of_gt hZ)]

lemma su2_inner_bilin_invariant (a b W V : SU2) :
    SU2.inner (a * V * b⁻¹) (a * W * b⁻¹) = SU2.inner V W := by
  rw [← SU2.normTrace_mul_inv, ← SU2.normTrace_mul_inv]
  have h : a * V * b⁻¹ * (a * W * b⁻¹)⁻¹ = a * (V * W⁻¹) * a⁻¹ := by group
  rw [h, SU2.normTrace_conj]

theorem kunit_density_gauge_invariant (lam : ℝ) (a b W V : SU2) :
    kunitDensity lam (a * W * b⁻¹) (a * V * b⁻¹) = kunitDensity lam W V := by
  unfold kunitDensity
  rw [su2_inner_bilin_invariant]

end UnitKernelNormalization

section TwoScaleCovarianceAndIRHandoff

theorem law_of_total_covariance
    (Efg Ef Eg EcondCov EprodCond : ℝ)
    (hTower : Efg = EcondCov + EprodCond) :
    Efg - Ef * Eg = EcondCov + (EprodCond - Ef * Eg) := by
  linarith

theorem two_scale_exp_decay_of_cond_and_coarse
    {cov_fine e_cond_cov cov_coarse C_f C_c m_f m_c D : ℝ}
    (hCf : 0 ≤ C_f) (hCc : 0 ≤ C_c) (hD : 0 ≤ D)
    (hDecomp : cov_fine = e_cond_cov + cov_coarse)
    (hFluct : |e_cond_cov| ≤ C_f * Real.exp (-(m_f * D)))
    (hCoarse : |cov_coarse| ≤ C_c * Real.exp (-(m_c * (D / 2)))) :
    |cov_fine| ≤ (C_f + C_c) * Real.exp (-(min m_f (m_c / 2) * D)) := by
  have hm1 : -(m_f * D) ≤ -(min m_f (m_c / 2) * D) := by
    have : min m_f (m_c / 2) ≤ m_f := min_le_left _ _
    nlinarith
  have hm2 : -(m_c * (D / 2)) ≤ -(min m_f (m_c / 2) * D) := by
    have : min m_f (m_c / 2) ≤ m_c / 2 := min_le_right _ _
    nlinarith
  have he1 : Real.exp (-(m_f * D)) ≤ Real.exp (-(min m_f (m_c / 2) * D)) :=
    Real.exp_le_exp.mpr hm1
  have he2 : Real.exp (-(m_c * (D / 2))) ≤ Real.exp (-(min m_f (m_c / 2) * D)) :=
    Real.exp_le_exp.mpr hm2
  calc |cov_fine|
      = |e_cond_cov + cov_coarse| := by rw [hDecomp]
    _ ≤ |e_cond_cov| + |cov_coarse| := abs_add_le _ _
    _ ≤ C_f * Real.exp (-(m_f * D)) + C_c * Real.exp (-(m_c * (D / 2))) :=
        add_le_add hFluct hCoarse
    _ ≤ C_f * Real.exp (-(min m_f (m_c / 2) * D)) +
        C_c * Real.exp (-(min m_f (m_c / 2) * D)) :=
        add_le_add (mul_le_mul_of_nonneg_left he1 hCf) (mul_le_mul_of_nonneg_left he2 hCc)
    _ = (C_f + C_c) * Real.exp (-(min m_f (m_c / 2) * D)) := by ring

theorem kunit_ir_basin_regime_13_to_35_slacks :

    ((12 / 100 : ℝ) < 50 / 100 ∧ (18 / 100 : ℝ) < 50 / 100 ∧ (32 / 100 : ℝ) < 50 / 100 ∧
     (53 / 100 : ℝ) < 80 / 100 ∧ (90 / 100 : ℝ) < 1 ∧
     (52 / 100 : ℝ) < 80 / 100 ∧ (83 / 100 : ℝ) < 1 ∧ (96 / 100 : ℝ) < 1 ∧
     (1011133 / 1000000 : ℝ) < 1054 / 1000 ∧
     (1011133 / 1000000 : ℝ) < 1132 / 1000 ∧
     (1011133 / 1000000 : ℝ) < 1241 / 1000) := by
  norm_num

theorem kunit_rg_transfer_gap_handoff.{u}
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (T : H →L[ℝ] H) (Ω : H)
    (hΩ : ‖Ω‖ = 1) (heig : T Ω = Ω)
    (hsymm : ∀ x y : H, inner ℝ (T x) y = inner ℝ x (T y))
    (hnn : ∀ x : H, 0 ≤ inner ℝ x (T x))
    {K : ℕ} (C : FiniteKRGChain.{u} K)
    (h0 : C.scale 0 = hilbertObsSpace T Ω 1) :
    0 < C.gap0 ∧
    (∀ f : H, inner ℝ f Ω = 0 → inner ℝ f (T f) ≤ (1 - C.gap0) * inner ℝ f f) ∧
    (∀ a_time : ℝ, 0 < a_time →
      TransferGap T Ω 1 a_time (C.gap0 / a_time)) :=
  transfer_gap_of_finite_k_rg T Ω hΩ heig hsymm hnn C h0

theorem u1_kunit_coulomb_non_entry.{u}
    (K : ℕ) (chain : ℕ → FiniteKRGChain.{u} K)
    {θ_max γ_f γ_IR : ℝ}
    (hθ_max : 0 < θ_max) (hγ_f : 0 < γ_f) (hγ_IR : 0 < γ_IR)
    (hθ : ∀ L : ℕ, 1 ≤ L → ∀ j : Fin K, (chain L).θ j ≤ θ_max)
    (hγf : ∀ L : ℕ, 1 ≤ L → ∀ j : Fin K, γ_f ≤ (chain L).γ_fluct j)
    (hγK : ∀ L : ℕ, 1 ≤ L → γ_IR ≤ (chain L).γ_K) :
    ¬ ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L →
      ∃ f : ((chain L).scale 0).Obs,
        0 < ((chain L).scale 0).Var f ∧
        ((chain L).scale 0).Dir f ≤ (C / (L : ℝ) ^ 2) * ((chain L).scale 0).Var f :=
  no_coulomb_modes_of_uniform_finite_k_rg K chain hθ_max hγ_f hγ_IR hθ hγf hγK

end TwoScaleCovarianceAndIRHandoff

end Results.YMBalabanRG.Balaban8Bridge
