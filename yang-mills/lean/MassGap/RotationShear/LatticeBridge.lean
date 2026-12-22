module

public import MassGap.RotationShear.LatticeShearReduction
public import MassGap.RotationShear.LatticeHypercubicGeometry
public import MassGap.RotationShear.VacuumControl
public import MassGap.RotationShear.Falsification
public import MassGap.NonabelianRigidity.MultiscaleRG
public import MassGap.RouteAssembly.Contracts
public import MassGap.RouteAssembly.WallContraction
public import MassGap.ContinuumBridge.OSInput

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

open MeasureTheory Set Real Topology Filter Finset
open YMMassGap YMMassGap.ContinuumTarget YMMassGap.MasterAssembly
open YMMassGap.NonabelianRigidity YMMassGap.ContinuumBridge
open YMMassGap.Bending YMMassGap.Response YMMassGap.Vacuum YMMassGap.Vacuum.Assembly YMMassGap.Vacuum.Magnetic
open scoped YMMassGap.AxisContinuum RealInnerProductSpace

namespace YMMassGap.RotationShear

section SU2CloverShear

def su2Im (g : SU2) : Fin 3 → ℝ :=
  fun a => g.1 a.succ

def vec3Dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma su2Im_inv (g : SU2) : su2Im g⁻¹ = fun a => -su2Im g a := by
  funext a
  change SU2.qconj g.1 a.succ = -g.1 a.succ
  fin_cases a <;> rfl

lemma vec3Dot_add_left (u₁ u₂ v : Fin 3 → ℝ) :
    vec3Dot (fun a => u₁ a + u₂ a) v = vec3Dot u₁ v + vec3Dot u₂ v := by
  unfold vec3Dot; ring

lemma vec3Dot_add_right (u v₁ v₂ : Fin 3 → ℝ) :
    vec3Dot u (fun a => v₁ a + v₂ a) = vec3Dot u v₁ + vec3Dot u v₂ := by
  unfold vec3Dot; ring

lemma vec3Dot_smul_left (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot (fun a => c * u a) v = c * vec3Dot u v := by
  unfold vec3Dot; ring

lemma vec3Dot_smul_right (c : ℝ) (u v : Fin 3 → ℝ) :
    vec3Dot u (fun a => c * v a) = c * vec3Dot u v := by
  unfold vec3Dot; ring

lemma vec3Dot_neg_left (u v : Fin 3 → ℝ) :
    vec3Dot (fun a => -u a) v = -vec3Dot u v := by
  unfold vec3Dot; ring

lemma su2_inner_mul_left (h q₁ q₂ : SU2) :
    SU2.inner (h * q₁) (h * q₂) = SU2.inner q₁ q₂ := by
  have hh := h.2
  change SU2.qmul h.1 q₁.1 0 * SU2.qmul h.1 q₂.1 0 +
      SU2.qmul h.1 q₁.1 1 * SU2.qmul h.1 q₂.1 1 +
      SU2.qmul h.1 q₁.1 2 * SU2.qmul h.1 q₂.1 2 +
      SU2.qmul h.1 q₁.1 3 * SU2.qmul h.1 q₂.1 3 =
      q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3
  simp only [SU2.qmul]
  linear_combination (q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3) * hh

lemma su2_inner_mul_right (q₁ q₂ h : SU2) :
    SU2.inner (q₁ * h) (q₂ * h) = SU2.inner q₁ q₂ := by
  have hh := h.2
  change SU2.qmul q₁.1 h.1 0 * SU2.qmul q₂.1 h.1 0 +
      SU2.qmul q₁.1 h.1 1 * SU2.qmul q₂.1 h.1 1 +
      SU2.qmul q₁.1 h.1 2 * SU2.qmul q₂.1 h.1 2 +
      SU2.qmul q₁.1 h.1 3 * SU2.qmul q₂.1 h.1 3 =
      q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3
  simp only [SU2.qmul]
  linear_combination (q₁.1 0 * q₂.1 0 + q₁.1 1 * q₂.1 1 + q₁.1 2 * q₂.1 2 + q₁.1 3 * q₂.1 3) * hh

theorem vec3Dot_su2Im_conj (h q₁ q₂ : SU2) :
    vec3Dot (su2Im (h * q₁ * h⁻¹)) (su2Im (h * q₂ * h⁻¹)) =
      vec3Dot (su2Im q₁) (su2Im q₂) := by
  have hrel : ∀ a b : SU2,
      vec3Dot (su2Im a) (su2Im b) = SU2.inner a b - SU2.normTrace a * SU2.normTrace b := by
    intro a b
    change a.1 1 * b.1 1 + a.1 2 * b.1 2 + a.1 3 * b.1 3 =
      (a.1 0 * b.1 0 + a.1 1 * b.1 1 + a.1 2 * b.1 2 + a.1 3 * b.1 3) - a.1 0 * b.1 0
    ring
  rw [hrel, hrel, su2_inner_mul_right, su2_inner_mul_left, SU2.normTrace_conj, SU2.normTrace_conj]

lemma abs_vec3Dot_su2Im_le_one (q₁ q₂ : SU2) :
    |vec3Dot (su2Im q₁) (su2Im q₂)| ≤ 1 := by
  have h1 : (su2Im q₁ 0) ^ 2 + (su2Im q₁ 1) ^ 2 + (su2Im q₁ 2) ^ 2 ≤ 1 := by
    have hq : q₁.1 0 ^ 2 + q₁.1 1 ^ 2 + q₁.1 2 ^ 2 + q₁.1 3 ^ 2 = 1 := q₁.2
    change q₁.1 1 ^ 2 + q₁.1 2 ^ 2 + q₁.1 3 ^ 2 ≤ 1
    nlinarith [sq_nonneg (q₁.1 0)]
  have h2 : (su2Im q₂ 0) ^ 2 + (su2Im q₂ 1) ^ 2 + (su2Im q₂ 2) ^ 2 ≤ 1 := by
    have hq : q₂.1 0 ^ 2 + q₂.1 1 ^ 2 + q₂.1 2 ^ 2 + q₂.1 3 ^ 2 = 1 := q₂.2
    change q₂.1 1 ^ 2 + q₂.1 2 ^ 2 + q₂.1 3 ^ 2 ≤ 1
    nlinarith [sq_nonneg (q₂.1 0)]
  have hcs : (vec3Dot (su2Im q₁) (su2Im q₂)) ^ 2 ≤
      ((su2Im q₁ 0) ^ 2 + (su2Im q₁ 1) ^ 2 + (su2Im q₁ 2) ^ 2) *
      ((su2Im q₂ 0) ^ 2 + (su2Im q₂ 1) ^ 2 + (su2Im q₂ 2) ^ 2) := by
    unfold vec3Dot
    nlinarith [sq_nonneg (su2Im q₁ 0 * su2Im q₂ 1 - su2Im q₁ 1 * su2Im q₂ 0),
      sq_nonneg (su2Im q₁ 0 * su2Im q₂ 2 - su2Im q₁ 2 * su2Im q₂ 0),
      sq_nonneg (su2Im q₁ 1 * su2Im q₂ 2 - su2Im q₁ 2 * su2Im q₂ 1)]
  have hsq : (vec3Dot (su2Im q₁) (su2Im q₂)) ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg (su2Im q₁ 0), sq_nonneg (su2Im q₁ 1), sq_nonneg (su2Im q₁ 2),
      sq_nonneg (su2Im q₂ 0), sq_nonneg (su2Im q₂ 1), sq_nonneg (su2Im q₂ 2)]
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

def cloverPathPP (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(μ, true), (ν, true), (μ, false), (ν, false)]

def cloverPathNP (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(ν, true), (μ, false), (ν, false), (μ, true)]

def cloverPathNN (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(μ, false), (ν, false), (μ, true), (ν, true)]

def cloverPathPN (μ ν : Fin 4) : List (Fin 4 × Bool) :=
  [(ν, false), (μ, true), (ν, true), (μ, false)]

lemma backSite4_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    backSite4 (backSite4 x μ) ν = backSite4 (backSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> rfl

lemma stepSite4_backSite4_comm {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T)
    {μ ν : Fin 4} (hμν : μ ≠ ν) :
    stepSite4 (backSite4 x μ) ν = backSite4 (stepSite4 x ν) μ := by
  fin_cases μ <;> fin_cases ν <;> first | exact absurd rfl hμν | rfl

lemma cloverPaths_closed {L T : ℕ} [NeZero L] [NeZero T] (x : Site4 L T) (μ ν : Fin 4) :
    pathEnd4 x (cloverPathPP μ ν) = x ∧
    pathEnd4 x (cloverPathNP μ ν) = x ∧
    pathEnd4 x (cloverPathNN μ ν) = x ∧
    pathEnd4 x (cloverPathPN μ ν) = x := by
  by_cases h : μ = ν
  · subst h
    simp [pathEnd4, stepDir4, cloverPathPP, cloverPathNP, cloverPathNN, cloverPathPN,
      backSite4_stepSite4, stepSite4_backSite4]
  · refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [pathEnd4, stepDir4, cloverPathPP, ↓reduceIte, Bool.false_eq_true]
      rw [stepSite4_comm x μ ν, backSite4_stepSite4, backSite4_stepSite4]
    · simp only [pathEnd4, stepDir4, cloverPathNP, ↓reduceIte, Bool.false_eq_true]
      rw [← stepSite4_backSite4_comm x h, backSite4_stepSite4, stepSite4_backSite4]
    · simp only [pathEnd4, stepDir4, cloverPathNN, ↓reduceIte, Bool.false_eq_true]
      rw [backSite4_comm x μ ν, stepSite4_backSite4, stepSite4_backSite4]
    · simp only [pathEnd4, stepDir4, cloverPathPN, ↓reduceIte, Bool.false_eq_true]
      rw [stepSite4_comm _ μ ν, stepSite4_backSite4, backSite4_stepSite4]

def cloverField {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : Fin 3 → ℝ :=
  fun a => (1 / 4 : ℝ) * (
    su2Im (wilsonLoopHol4 U x (cloverPathPP μ ν)) a +
    su2Im (wilsonLoopHol4 U x (cloverPathNP μ ν)) a +
    su2Im (wilsonLoopHol4 U x (cloverPathNN μ ν)) a +
    su2Im (wilsonLoopHol4 U x (cloverPathPN μ ν)) a)

theorem vec3Dot_cloverField_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    vec3Dot (cloverField (gaugeTransform4 g U) x μ₁ ν₁)
        (cloverField (gaugeTransform4 g U) x μ₂ ν₂) =
      vec3Dot (cloverField U x μ₁ ν₁) (cloverField U x μ₂ ν₂) := by
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x μ₁ ν₁
  obtain ⟨d1, d2, d3, d4⟩ := cloverPaths_closed x μ₂ ν₂
  have hconj : ∀ (p q : List (Fin 4 × Bool)),
      pathEnd4 x p = x → pathEnd4 x q = x →
      vec3Dot (su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x p))
          (su2Im (wilsonLoopHol4 (gaugeTransform4 g U) x q)) =
        vec3Dot (su2Im (wilsonLoopHol4 U x p)) (su2Im (wilsonLoopHol4 U x q)) := by
    intro p q hp hq
    rw [wilsonLoopHol4_gaugeTransform, wilsonLoopHol4_gaugeTransform, hp, hq]
    exact vec3Dot_su2Im_conj (g x) _ _
  unfold cloverField
  simp only [vec3Dot_smul_left, vec3Dot_smul_right, vec3Dot_add_left, vec3Dot_add_right]
  rw [hconj _ _ c1 d1, hconj _ _ c1 d2, hconj _ _ c1 d3, hconj _ _ c1 d4,
    hconj _ _ c2 d1, hconj _ _ c2 d2, hconj _ _ c2 d3, hconj _ _ c2 d4,
    hconj _ _ c3 d1, hconj _ _ c3 d2, hconj _ _ c3 d3, hconj _ _ c3 d4,
    hconj _ _ c4 d1, hconj _ _ c4 d2, hconj _ _ c4 d3, hconj _ _ c4 d4]

theorem abs_vec3Dot_cloverField_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ₁ ν₁ μ₂ ν₂ : Fin 4) :
    |vec3Dot (cloverField U x μ₁ ν₁) (cloverField U x μ₂ ν₂)| ≤ 1 := by
  have h4l : ∀ (a b c d v : Fin 3 → ℝ),
      |vec3Dot a v| ≤ 1 → |vec3Dot b v| ≤ 1 → |vec3Dot c v| ≤ 1 → |vec3Dot d v| ≤ 1 →
      |vec3Dot (fun i => (1 / 4 : ℝ) * (a i + b i + c i + d i)) v| ≤ 1 := by
    intro a b c d v ha hb hc hd
    simp only [vec3Dot_smul_left, vec3Dot_add_left]
    rw [abs_le] at *
    constructor <;> linarith
  have h4r : ∀ (u a b c d : Fin 3 → ℝ),
      |vec3Dot u a| ≤ 1 → |vec3Dot u b| ≤ 1 → |vec3Dot u c| ≤ 1 → |vec3Dot u d| ≤ 1 →
      |vec3Dot u (fun i => (1 / 4 : ℝ) * (a i + b i + c i + d i))| ≤ 1 := by
    intro u a b c d ha hb hc hd
    simp only [vec3Dot_smul_right, vec3Dot_add_right]
    rw [abs_le] at *
    constructor <;> linarith
  unfold cloverField
  refine h4l _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
    exact h4r _ _ _ _ _ (abs_vec3Dot_su2Im_le_one _ _) (abs_vec3Dot_su2Im_le_one _ _)
      (abs_vec3Dot_su2Im_le_one _ _) (abs_vec3Dot_su2Im_le_one _ _)

def su2CloverShear {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (k : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * ∑ lam : Fin 4,
    if lam ≠ 3 ∧ lam ≠ k then vec3Dot (cloverField U x 3 lam) (cloverField U x k lam) else 0

def su2CloverDiagDiff {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ lam : Fin 4, if lam ≠ μ then vec3Dot (cloverField U x μ lam) (cloverField U x μ lam) else 0) -
     (∑ lam : Fin 4, if lam ≠ ν then vec3Dot (cloverField U x ν lam) (cloverField U x ν lam) else 0))

theorem su2CloverShear_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (k : Fin 4) :
    su2CloverShear (gaugeTransform4 g U) x k = su2CloverShear U x k := by
  unfold su2CloverShear
  congr 1
  refine Finset.sum_congr rfl fun lam _ => ?_
  split_ifs
  · exact vec3Dot_cloverField_gauge_invariant g U x 3 lam k lam
  · rfl

theorem su2CloverDiagDiff_gauge_invariant {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    su2CloverDiagDiff (gaugeTransform4 g U) x μ ν = su2CloverDiagDiff U x μ ν := by
  unfold su2CloverDiagDiff
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs
    · exact vec3Dot_cloverField_gauge_invariant g U x μ lam μ lam
    · rfl
  · refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs
    · exact vec3Dot_cloverField_gauge_invariant g U x ν lam ν lam
    · rfl

theorem abs_su2CloverShear_le_one {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    |su2CloverShear U x k| ≤ 1 := by
  unfold su2CloverShear
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hsum_le : |∑ lam : Fin 4,
      if lam ≠ 3 ∧ lam ≠ k then vec3Dot (cloverField U x 3 lam) (cloverField U x k lam) else 0| ≤ 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hpt : ∀ lam : Fin 4,
        |if lam ≠ 3 ∧ lam ≠ k then vec3Dot (cloverField U x 3 lam) (cloverField U x k lam) else 0| ≤
          if lam ≠ 3 ∧ lam ≠ k then (1 : ℝ) else 0 := fun lam => by
      split_ifs
      · exact abs_vec3Dot_cloverField_le_one U x 3 lam k lam
      · simp
    refine (Finset.sum_le_sum fun lam _ => hpt lam).trans ?_
    fin_cases k
    · rw [Fin.sum_univ_four]; simp; norm_num
    · rw [Fin.sum_univ_four]; simp; norm_num
    · rw [Fin.sum_univ_four]; simp; norm_num
    · exact absurd rfl hk
  linarith

theorem abs_su2CloverDiagDiff_le {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    |su2CloverDiagDiff U x μ ν| ≤ 3 / 2 := by
  have hdiag_bounds : ∀ α : Fin 4,
      0 ≤ ∑ lam : Fin 4, (if lam ≠ α then vec3Dot (cloverField U x α lam) (cloverField U x α lam) else 0) ∧
      (∑ lam : Fin 4, if lam ≠ α then vec3Dot (cloverField U x α lam) (cloverField U x α lam) else 0) ≤ 3 := by
    intro α
    constructor
    · refine Finset.sum_nonneg fun lam _ => ?_
      split_ifs
      · unfold vec3Dot; nlinarith [sq_nonneg (cloverField U x α lam 0),
          sq_nonneg (cloverField U x α lam 1), sq_nonneg (cloverField U x α lam 2)]
      · exact le_rfl
    · have hpt : ∀ lam : Fin 4,
          (if lam ≠ α then vec3Dot (cloverField U x α lam) (cloverField U x α lam) else 0) ≤
            if lam ≠ α then (1 : ℝ) else 0 := fun lam => by
        split_ifs
        · exact (le_abs_self _).trans (abs_vec3Dot_cloverField_le_one U x α lam α lam)
        · exact le_rfl
      refine (Finset.sum_le_sum fun lam _ => hpt lam).trans ?_
      fin_cases α <;> simp [Fin.sum_univ_four] <;> norm_num
  obtain ⟨hμ0, hμ3⟩ := hdiag_bounds μ
  obtain ⟨hν0, hν3⟩ := hdiag_bounds ν
  unfold su2CloverDiagDiff
  rw [abs_le]
  constructor <;> linarith

def siteCenterReflect {T : ℕ} [NeZero T] (t₀ : Fin T) (t : Fin T) : Fin T :=
  ⟨(2 * t₀.val + (T - t.val)) % T, Nat.mod_lt _ (NeZero.pos T)⟩

lemma siteCenterReflect_self {T : ℕ} [NeZero T] (t₀ : Fin T) :
    siteCenterReflect t₀ t₀ = t₀ := by
  apply Fin.ext
  have ht := t₀.isLt
  have hsum : 2 * t₀.val + (T - t₀.val) = t₀.val + T := by omega
  simp only [siteCenterReflect, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt ht]

lemma siteCenterReflect_involutive {T : ℕ} [NeZero T] (t₀ t : Fin T) :
    siteCenterReflect t₀ (siteCenterReflect t₀ t) = t := by
  apply Fin.ext
  have ht := t.isLt
  set r : ℕ := (2 * t₀.val + (T - t.val)) % T
  have hr_lt : r < T := Nat.mod_lt _ (NeZero.pos T)
  have hmod_r : r ≡ 2 * t₀.val + (T - t.val) [MOD T] := Nat.mod_modEq _ T
  have h1 : (2 * t₀.val + (T - r)) + r = 2 * t₀.val + T := by omega
  have h2 : (2 * t₀.val + (T - t.val)) + t.val = 2 * t₀.val + T := by omega
  have hcong : (2 * t₀.val + (T - r)) + (2 * t₀.val + (T - t.val)) ≡
      t.val + (2 * t₀.val + (T - t.val)) [MOD T] := by
    calc
      (2 * t₀.val + (T - r)) + (2 * t₀.val + (T - t.val))
          ≡ (2 * t₀.val + (T - r)) + r [MOD T] := hmod_r.symm.add_left _
      _ = 2 * t₀.val + T := h1
      _ = t.val + (2 * t₀.val + (T - t.val)) := by omega
  have hcancel : 2 * t₀.val + (T - r) ≡ t.val [MOD T] := Nat.ModEq.add_right_cancel' _ hcong
  simpa [siteCenterReflect, r, Nat.ModEq, Nat.mod_eq_of_lt ht] using hcancel

lemma siteCenterReflect_step {T : ℕ} [NeZero T] (t₀ t : Fin T) :
    finSuccMod (siteCenterReflect t₀ (finSuccMod t)) = siteCenterReflect t₀ t := by
  apply Fin.ext
  have ht := t.isLt
  set u : ℕ := (t.val + 1) % T
  have hu_lt : u < T := Nat.mod_lt _ (NeZero.pos T)
  have hu_mod : u ≡ t.val + 1 [MOD T] := Nat.mod_modEq _ T
  set v : ℕ := (2 * t₀.val + (T - u)) % T
  have hv_lt : v < T := Nat.mod_lt _ (NeZero.pos T)
  have hv_mod : v ≡ 2 * t₀.val + (T - u) [MOD T] := Nat.mod_modEq _ T
  set w : ℕ := (2 * t₀.val + (T - t.val)) % T
  have hw_lt : w < T := Nat.mod_lt _ (NeZero.pos T)
  have hw_mod : w ≡ 2 * t₀.val + (T - t.val) [MOD T] := Nat.mod_modEq _ T
  have hcong : (v + 1) + t.val ≡ w + t.val [MOD T] := by
    calc
      (v + 1) + t.val = v + (t.val + 1) := by omega
      _ ≡ (2 * t₀.val + (T - u)) + u [MOD T] := hv_mod.add hu_mod.symm
      _ = 2 * t₀.val + T := by omega
      _ = (2 * t₀.val + (T - t.val)) + t.val := by omega
      _ ≡ w + t.val [MOD T] := hw_mod.symm.add_right _
  have hcancel : v + 1 ≡ w [MOD T] := Nat.ModEq.add_right_cancel' _ hcong
  simpa [finSuccMod, siteCenterReflect, u, v, w, Nat.ModEq, Nat.mod_eq_of_lt hw_lt] using hcancel

def pathReflectTime (ds : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  ds.map fun d => if d.1 = 3 then (3, !d.2) else d

lemma pathReflectTime_cons (d : Fin 4 × Bool) (ds : List (Fin 4 × Bool)) :
    pathReflectTime (d :: ds) = (if d.1 = 3 then (3, !d.2) else d) :: pathReflectTime ds := rfl

def pathReverse (ds : List (Fin 4 × Bool)) : List (Fin 4 × Bool) :=
  ds.reverse.map fun d => (d.1, !d.2)

lemma pathReverse_cons (d : Fin 4 × Bool) (ds : List (Fin 4 × Bool)) :
    pathReverse (d :: ds) = pathReverse ds ++ [(d.1, !d.2)] := by
  simp [pathReverse]

lemma stepDir4_siteTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (y : Site4 L T) (d : Fin 4 × Bool) :
    siteTimeReflect θ (stepDir4 y d) =
      stepDir4 (siteTimeReflect θ y) (if d.1 = 3 then (3, !d.2) else d) := by
  have hback : ∀ t : Fin T, θ (finSuccMod t) = finPredMod (θ t) := fun t => by
    rw [← hstep t, finPredMod_finSuccMod]
  have hfwd : ∀ t : Fin T, θ (finPredMod t) = finSuccMod (θ t) := fun t => by
    have h1 := hstep (finPredMod t)
    rw [finSuccMod_finPredMod] at h1
    exact h1.symm
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;>
    simp [siteTimeReflect, stepDir4, stepSite4, backSite4, hback, hfwd]

lemma stepHol4_linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (U : Config4 L T) (y : Site4 L T) (d : Fin 4 × Bool) :
    stepHol4 (linkTimeReflect θ U) y d =
      stepHol4 U (siteTimeReflect θ y) (if d.1 = 3 then (3, !d.2) else d) := by
  have hback : ∀ t : Fin T, θ (finSuccMod t) = finPredMod (θ t) := fun t => by
    rw [← hstep t, finPredMod_finSuccMod]
  rcases y with ⟨y0, y1, y2, y3⟩
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;>
    simp [stepHol4, linkTimeReflect, siteTimeReflect, stepSite4, backSite4,
      hback, finSuccMod_finPredMod]

theorem wilsonLoopHol4_linkTimeReflect {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin T → Fin T} (hstep : ∀ t, finSuccMod (θ (finSuccMod t)) = θ t)
    (U : Config4 L T) (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    wilsonLoopHol4 (linkTimeReflect θ U) y ds =
      wilsonLoopHol4 U (siteTimeReflect θ y) (pathReflectTime ds) := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    rw [pathReflectTime_cons]
    simp only [wilsonLoopHol4]
    rw [stepHol4_linkTimeReflect hstep, ih, stepDir4_siteTimeReflect hstep]

lemma pathEnd4_append {L T : ℕ} [NeZero L] [NeZero T]
    (y : Site4 L T) (l₁ l₂ : List (Fin 4 × Bool)) :
    pathEnd4 y (l₁ ++ l₂) = pathEnd4 (pathEnd4 y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => rfl
  | cons d ds ih => exact ih (stepDir4 y d)

lemma wilsonLoopHol4_append {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (y : Site4 L T) (l₁ l₂ : List (Fin 4 × Bool)) :
    wilsonLoopHol4 U y (l₁ ++ l₂) =
      wilsonLoopHol4 U y l₁ * wilsonLoopHol4 U (pathEnd4 y l₁) l₂ := by
  induction l₁ generalizing y with
  | nil => simp [wilsonLoopHol4, pathEnd4]
  | cons d ds ih =>
    simp only [List.cons_append, wilsonLoopHol4, pathEnd4, ih, mul_assoc]

lemma stepDir4_rev {L T : ℕ} [NeZero L] [NeZero T] (y : Site4 L T) (d : Fin 4 × Bool) :
    stepDir4 (stepDir4 y d) (d.1, !d.2) = y := by
  rcases d with ⟨μ, b⟩
  cases b <;> simp [stepDir4, stepSite4_backSite4, backSite4_stepSite4]

lemma stepHol4_rev {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (y : Site4 L T) (d : Fin 4 × Bool) :
    stepHol4 U (stepDir4 y d) (d.1, !d.2) = (stepHol4 U y d)⁻¹ := by
  rcases d with ⟨μ, b⟩
  cases b
  · simp [stepHol4, stepDir4]
  · simp [stepHol4, stepDir4, backSite4_stepSite4]

lemma pathEnd4_reverse {L T : ℕ} [NeZero L] [NeZero T]
    (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    pathEnd4 (pathEnd4 y ds) (pathReverse ds) = y := by
  induction ds generalizing y with
  | nil => rfl
  | cons d ds ih =>
    rw [pathEnd4, pathReverse_cons, pathEnd4_append, ih, pathEnd4, pathEnd4, stepDir4_rev]

theorem wilsonLoopHol4_reverse {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (ds : List (Fin 4 × Bool)) (y : Site4 L T) :
    wilsonLoopHol4 U (pathEnd4 y ds) (pathReverse ds) = (wilsonLoopHol4 U y ds)⁻¹ := by
  induction ds generalizing y with
  | nil => simp [wilsonLoopHol4, pathReverse]
  | cons d ds ih =>
    rw [pathEnd4, pathReverse_cons, wilsonLoopHol4_append, ih, pathEnd4_reverse]
    simp only [wilsonLoopHol4, mul_one, stepHol4_rev, mul_inv_rev]

theorem cloverField_spatial_timeReflect_even {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {μ ν : Fin 4} (hμ : μ ≠ 3) (hν : ν ≠ 3) :
    cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x μ ν = cloverField U x μ ν := by
  have hfix : siteTimeReflect (siteCenterReflect x.2.2.2) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteTimeReflect, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  have hfix_path : ∀ p : List (Fin 4 × Bool), (∀ d ∈ p, d.1 ≠ 3) → pathReflectTime p = p := by
    intro p
    induction p with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hp
      rw [pathReflectTime_cons, ih (fun e he => hp e (by simp [he]))]
      simp [hp d (by simp)]
  have hpp : pathReflectTime (cloverPathPP μ ν) = cloverPathPP μ ν :=
    hfix_path _ (by simp [cloverPathPP, hμ, hν])
  have hnp : pathReflectTime (cloverPathNP μ ν) = cloverPathNP μ ν :=
    hfix_path _ (by simp [cloverPathNP, hμ, hν])
  have hnn : pathReflectTime (cloverPathNN μ ν) = cloverPathNN μ ν :=
    hfix_path _ (by simp [cloverPathNN, hμ, hν])
  have hpn : pathReflectTime (cloverPathPN μ ν) = cloverPathPN μ ν :=
    hfix_path _ (by simp [cloverPathPN, hμ, hν])
  funext a
  unfold cloverField
  rw [wilsonLoopHol4_linkTimeReflect hstep, wilsonLoopHol4_linkTimeReflect hstep,
    wilsonLoopHol4_linkTimeReflect hstep, wilsonLoopHol4_linkTimeReflect hstep,
    hfix, hpp, hnp, hnn, hpn]

theorem cloverField_temporal_timeReflect_odd {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x 3 k =
      fun a => -cloverField U x 3 k a := by
  have hfix : siteTimeReflect (siteCenterReflect x.2.2.2) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteTimeReflect, siteCenterReflect_self]
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  obtain ⟨c1, c2, c3, c4⟩ := cloverPaths_closed x 3 k
  have hpp : pathReflectTime (cloverPathPP 3 k) = pathReverse (cloverPathNP 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathPP, cloverPathNP, hk]
  have hnp : pathReflectTime (cloverPathNP 3 k) = pathReverse (cloverPathPP 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathPP, cloverPathNP, hk]
  have hnn : pathReflectTime (cloverPathNN 3 k) = pathReverse (cloverPathPN 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathNN, cloverPathPN, hk]
  have hpn : pathReflectTime (cloverPathPN 3 k) = pathReverse (cloverPathNN 3 k) := by
    simp [pathReflectTime, pathReverse, cloverPathNN, cloverPathPN, hk]
  have h1 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathPP 3 k) =
      (wilsonLoopHol4 U x (cloverPathNP 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hpp]
    simpa [c2] using wilsonLoopHol4_reverse U (cloverPathNP 3 k) x
  have h2 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathNP 3 k) =
      (wilsonLoopHol4 U x (cloverPathPP 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hnp]
    simpa [c1] using wilsonLoopHol4_reverse U (cloverPathPP 3 k) x
  have h3 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathNN 3 k) =
      (wilsonLoopHol4 U x (cloverPathPN 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hnn]
    simpa [c4] using wilsonLoopHol4_reverse U (cloverPathPN 3 k) x
  have h4 : wilsonLoopHol4 (linkTimeReflect (siteCenterReflect x.2.2.2) U) x (cloverPathPN 3 k) =
      (wilsonLoopHol4 U x (cloverPathNN 3 k))⁻¹ := by
    rw [wilsonLoopHol4_linkTimeReflect hstep, hfix, hpn]
    simpa [c3] using wilsonLoopHol4_reverse U (cloverPathNN 3 k) x
  funext a
  unfold cloverField
  rw [h1, h2, h3, h4, su2Im_inv, su2Im_inv, su2Im_inv, su2Im_inv]
  ring

theorem su2CloverShear_timeReflect_odd {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    su2CloverShear (linkTimeReflect (siteCenterReflect x.2.2.2) U) x k =
      -su2CloverShear U x k := by
  unfold su2CloverShear
  have hsum : (∑ lam : Fin 4,
        if lam ≠ 3 ∧ lam ≠ k then
          vec3Dot (cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x 3 lam)
            (cloverField (linkTimeReflect (siteCenterReflect x.2.2.2) U) x k lam)
        else 0) =
      -(∑ lam : Fin 4,
        if lam ≠ 3 ∧ lam ≠ k then
          vec3Dot (cloverField U x 3 lam) (cloverField U x k lam)
        else 0) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun lam _ => ?_
    split_ifs with h
    · rw [cloverField_temporal_timeReflect_odd U x h.1,
        cloverField_spatial_timeReflect_even U x hk h.1, vec3Dot_neg_left]
    · simp
  rw [hsum]
  ring

theorem wilson4D_cloverShear_expect_zero (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ)
    (x : Site4 L T) {k : Fin 4} (hk : k ≠ 3) :
    wilsonExpect4 L T β (fun U => su2CloverShear U x k) = 0 := by
  let θ := siteCenterReflect (T := T) x.2.2.2
  have hinv := siteCenterReflect_involutive (T := T) x.2.2.2
  have hstep := siteCenterReflect_step (T := T) x.2.2.2
  have hmp := measurePreserving_linkTimeReflect (L := L) (T := T) θ hinv hstep
  have h1 := hmp.integral_comp'
    (fun U : Config4 L T => su2CloverShear U x k * wilsonWeight4 β U)
  have h2 : ∫ U : Config4 L T,
        su2CloverShear (linkTimeReflectEquiv θ hinv hstep U) x k *
          wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U) ∂configHaar4 L T =
      -(∫ U : Config4 L T, su2CloverShear U x k * wilsonWeight4 β U ∂configHaar4 L T) := by
    have hpt : (fun U : Config4 L T =>
          su2CloverShear (linkTimeReflectEquiv θ hinv hstep U) x k *
            wilsonWeight4 β (linkTimeReflectEquiv θ hinv hstep U)) =
        fun U => -(su2CloverShear U x k * wilsonWeight4 β U) := by
      funext U
      change su2CloverShear (linkTimeReflect θ U) x k * Real.exp (wilsonAction4 β (linkTimeReflect θ U)) =
        -(su2CloverShear U x k * Real.exp (wilsonAction4 β U))
      rw [su2CloverShear_timeReflect_odd U x hk, wilsonAction4_linkTimeReflect hinv hstep β U]
      ring
    rw [hpt, integral_neg]
  have hint0 : ∫ U : Config4 L T, su2CloverShear U x k * wilsonWeight4 β U ∂configHaar4 L T = 0 := by
    linarith
  unfold wilsonExpect4
  rw [hint0, mul_zero]

end SU2CloverShear

theorem glauber_cov_eighth_power_decay
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < Real.sqrt 3 / 9)
    {R : ℕ} {M_F M_G : ℝ} (hMF : 0 ≤ M_F) (hMG : 0 ≤ M_G)
    {L T : ℕ → ℕ} [∀ k, NeZero (L k)] [∀ k, NeZero (T k)]
    {H : ℕ → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    (S : ∀ k, GlauberL2System (Link4 (L k) (T k)) (H k))
    (hρ : ∀ k, (S k).ρ = 3)
    (hC : ∀ k e f, (S k).C e f = wilson4DMatrix (su2Coeff β / 4) e f)
    (A B : ∀ k, Finset (Link4 (L k) (T k)))
    (ha : ∀ k, ∀ e ∈ A k, Feedback.dist e.1.2.2.2 ≤ R)
    (hd : ∀ k, ∀ e ∈ B k, k ≤ Feedback.dist e.1.2.2.2)
    (F G : ∀ k, H k)
    (hF_supp : ∀ k e, e ∉ A k → (S k).gNorm e (F k) = 0)
    (hG_dep : ∀ k e, e ∉ B k → (S k).cond e (G k) = G k)
    (hF_bd : ∀ k, ∑ e ∈ A k, (S k).gNorm e (F k) ≤ M_F)
    (hG_bd : ∀ k, ‖(S k).center (G k)‖ ≤ M_G) :
    let C_β := (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) * M_F * M_G
    (∀ k : ℕ, (k : ℝ) ^ 8 * |(S k).cov (F k) (G k)| ≤
      C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ)))) ∧
    Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|)) atTop (𝓝 0) ∧
    Axis.SmallMean (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|)) := by
  dsimp only
  set C_β : ℝ := (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) * M_F * M_G
  have hrate : 0 < su2Rate4D β := su2Rate4D_pos hβ0 hβ1
  have hgood : Feedback.Good (su2Coeff β) := (su2Coeff_good_iff β).mpr ⟨hβ0, hβ1⟩
  have hcap_nn : 0 ≤ Feedback.cap (su2Coeff β) R := by
    have h0 := Feedback.weight_pos hgood (L := L 0) (T := T 0)
      (((0, 0, 0, 0), 0) : Link4 (L 0) (T 0))
    have hle : Feedback.weight (su2Coeff β) (((0, 0, 0, 0), 0) : Link4 (L 0) (T 0)) ≤
        Feedback.cap (su2Coeff β) R :=
      Feedback.upper hgood (by simp [Feedback.dist])
    exact h0.le.trans hle
  have hgap_pos : 0 < su2PoincareGap4D β := su2PoincareGap4D_pos hβ1
  have hC_nn : 0 ≤ C_β := by dsimp [C_β]; positivity
  have hbound : ∀ k : ℕ, (k : ℝ) ^ 8 * |(S k).cov (F k) (G k)| ≤
      C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))) := by
    intro k
    have hdec := wilson4D_su2_cov_decay hβ0 hβ1 (S k) (hρ k) (hC k) (A k) (B k)
      (ha k) (hd k) (F k) (G k) (hF_supp k) (hG_dep k)
    have hsum_nn : 0 ≤ ∑ e ∈ A k, (S k).gNorm e (F k) :=
      Finset.sum_nonneg fun e _ => (S k).gNorm_nonneg e (F k)
    have hcoeff : (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) *
        (∑ e ∈ A k, (S k).gNorm e (F k)) * ‖(S k).center (G k)‖ ≤ C_β := by
      dsimp only [C_β]
      have h1 : (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) *
          (∑ e ∈ A k, (S k).gNorm e (F k)) ≤
          (Feedback.cap (su2Coeff β) R / Real.sqrt (su2PoincareGap4D β)) * M_F :=
        mul_le_mul_of_nonneg_left (hF_bd k) (by positivity)
      exact mul_le_mul h1 (hG_bd k) (norm_nonneg _) (by positivity)
    have hcov_le : |(S k).cov (F k) (G k)| ≤ C_β * Real.exp (-(su2Rate4D β) * (k : ℝ)) :=
      hdec.trans (mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le)
    calc
      (k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|
          ≤ (k : ℝ) ^ 8 * (C_β * Real.exp (-(su2Rate4D β) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hcov_le (by positivity)
      _ = C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))) := by ring
  have hexp_zero : Tendsto (fun k : ℕ => (k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ)))
      atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8
    have hmul : Tendsto (fun k : ℕ => su2Rate4D β * (k : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop hrate tendsto_natCast_atTop_atTop
    have hcomp := (h1.comp hmul).div_const (su2Rate4D β ^ 8)
    rw [zero_div] at hcomp
    refine hcomp.congr' ?_
    filter_upwards with k
    simp only [Function.comp_def, mul_pow, neg_mul]
    field_simp [hrate.ne']
  have hrhs_zero : Tendsto (fun k : ℕ =>
      Real.sqrt (C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k : ℕ => C_β * ((k : ℝ) ^ 8 * Real.exp (-(su2Rate4D β) * (k : ℝ))))
        atTop (𝓝 0) := by simpa using hexp_zero.const_mul C_β
    simpa [Real.sqrt_zero] using hprod.sqrt
  have htend : Tendsto (fun k : ℕ => Real.sqrt ((k : ℝ) ^ 8 * |(S k).cov (F k) (G k)|))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => Real.sqrt_nonneg _)
      (fun k => Real.sqrt_le_sqrt (hbound k)) hrhs_zero
  exact ⟨hbound, htend, smallMean_of_tendsto_zero (fun _ => Real.sqrt_nonneg _) htend⟩

theorem projDiam_cov_eighth_power_decay
    {X Y : ℕ → Type}
    [∀ k, TopologicalSpace (X k)] [∀ k, CompactSpace (X k)]
    [∀ k, SecondCountableTopology (X k)] [∀ k, MeasurableSpace (X k)] [∀ k, BorelSpace (X k)]
    [∀ k, TopologicalSpace (Y k)] [∀ k, CompactSpace (Y k)]
    [∀ k, SecondCountableTopology (Y k)] [∀ k, MeasurableSpace (Y k)] [∀ k, BorelSpace (Y k)]
    (μ : ∀ k, Measure (X k)) [∀ k, IsProbabilityMeasure (μ k)]
    (ν : ∀ k, Measure (Y k)) [∀ k, IsProbabilityMeasure (ν k)]
    (q : ∀ k, X k → Y k → ℝ) (D : ℕ → ℝ) (f : ∀ k, X k → ℝ) (g : ∀ k, Y k → ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hq_cont : ∀ k, Continuous (fun p : X k × Y k => q k p.1 p.2))
    (hq_pos : ∀ k x y, 0 < q k x y)
    (hq_sum : ∀ k, ∫ x, ∫ y, q k x y ∂(ν k) ∂(μ k) = 1)
    (hD : ∀ k, HasProjDiam (q k) (D k))
    (hf_cont : ∀ k, Continuous (f k)) (hg_cont : ∀ k, Continuous (g k))
    (hf_zero : ∀ k, ∫ x, f k x * (∫ y, q k x y ∂(ν k)) ∂(μ k) = 0)
    (hf_var : ∀ k, ∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k) ≤ M)
    (hg_var : ∀ k, ∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k) ≤ M)
    (hD_decay : Tendsto (fun k : ℕ => (k : ℝ) ^ 8 * (Real.exp (D k) - 1)) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ =>
      Real.sqrt ((k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|)) atTop (𝓝 0) ∧
    Axis.SmallMean (fun k : ℕ =>
      Real.sqrt ((k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|)) := by
  have hbd : ∀ k : ℕ, (k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)| ≤
      M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1)) := by
    intro k
    have hc := measure_centered_corr_of_projDiam (hq_cont k) (hq_pos k) (hq_sum k) (hD k)
      (hf_cont k) (hg_cont k) (hf_zero k)
    have hD_nn : 0 ≤ Real.exp (D k) - 1 := by linarith [Real.one_le_exp (hD k).1]
    have h1 : Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (hf_var k)
    have h2 : Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k)) ≤ Real.sqrt M :=
      Real.sqrt_le_sqrt (hg_var k)
    have hprod : Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) *
        Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k)) ≤ M := by
      have hm := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rwa [Real.mul_self_sqrt hM] at hm
    have hcov : |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)| ≤ (Real.exp (D k) - 1) * M := by
      calc
        |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|
            ≤ (Real.exp (D k) - 1) *
              Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) *
              Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k)) := hc
        _ = (Real.exp (D k) - 1) *
              (Real.sqrt (∫ x, (f k x) ^ 2 * (∫ y, q k x y ∂(ν k)) ∂(μ k)) *
               Real.sqrt (∫ y, (g k y) ^ 2 * (∫ x, q k x y ∂(μ k)) ∂(ν k))) := by ring
        _ ≤ (Real.exp (D k) - 1) * M := mul_le_mul_of_nonneg_left hprod hD_nn
    calc
      (k : ℝ) ^ 8 * |∫ x, ∫ y, f k x * g k y * q k x y ∂(ν k) ∂(μ k)|
          ≤ (k : ℝ) ^ 8 * ((Real.exp (D k) - 1) * M) :=
            mul_le_mul_of_nonneg_left hcov (by positivity)
      _ = M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1)) := by ring
  have hrhs_zero : Tendsto (fun k : ℕ =>
      Real.sqrt (M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1)))) atTop (𝓝 0) := by
    have hprod : Tendsto (fun k : ℕ => M * ((k : ℝ) ^ 8 * (Real.exp (D k) - 1))) atTop (𝓝 0) := by
      simpa using hD_decay.const_mul M
    simpa [Real.sqrt_zero] using hprod.sqrt
  have htend := squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun k => Real.sqrt_le_sqrt (hbd k)) hrhs_zero
  exact ⟨htend, smallMean_of_tendsto_zero (fun _ => Real.sqrt_nonneg _) htend⟩

end YMMassGap.RotationShear
