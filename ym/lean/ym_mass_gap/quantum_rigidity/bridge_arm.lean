module

public import ym_mass_gap.quantum_rigidity.bridge_integer

/-! Propagating a continuous real marked sheet across an empty arm,
stress-shortening.md §2. Only the initial mark bound is required. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgeArm
open Shift Shift.Sheet BridgeProduct BridgeInteger StressTransfer RigidityStep
variable {X : Type} [TopologicalSpace X] [CompactSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] [Nonempty X]
    {F : ℕ → X → X → ℝ} (L : Transfer μ F) (A : Sheet X)

def arm : ℕ → Sheet X
  | 0 => A
  | n+1 => glue μ (arm n) (slab L 1 one_pos)

def energy (n : ℕ) := size μ (arm L A n)

theorem propagate {n : ℕ} (p : 0 < n) :
    arm L A n = glue μ A (slab L n p) := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [arm, ih (by omega), glue_assoc, BridgeInteger.product]

theorem decrease (i j : ℕ) (h : i ≤ j) : energy L A j ≤ energy L A i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact ((ordinary L one_pos (arm L A n)).1).trans ih

theorem schwarz (n : ℕ) :
    energy L A (n+1)^2 ≤ energy L A n * energy L A (n+2) := by
  have sym : flip (slab L 1 one_pos) = slab L 1 one_pos := by
    ext ⟨x,y⟩
    exact L.glued.sym 1 one_pos y x
  have a : energy L A (n+1) = scalar μ (arm L A n) (arm L A (n+2)) := by
    change scalar μ (glue μ (arm L A n) (slab L 1 one_pos)) (arm L A (n+1)) = _
    rw [right_adjoint, sym]
    rfl
  rw [a]
  exact schwarz_scalar _ _

theorem positive {r : ℕ} (hr : 0 < r) (pos : 0 < energy L A r) (n : ℕ) :
    0 < energy L A n := by
  have a : 0 < energy L A 1 := pos.trans_le (decrease L A 1 r hr)
  suffices h : ∀ i, 0 < energy L A (i+1) from (h n).trans_le (decrease L A n (n+1) (by omega))
  intro i
  induction i with
  | zero => exact a
  | succ i ih =>
    have b := (pow_pos ih 2).trans_le (schwarz L A i)
    exact pos_of_mul_pos_right b (size_nonneg μ _)

theorem convex {r : ℕ} (hr : 0 < r) (pos : 0 < energy L A r) (n : ℕ) :
    2 * log (energy L A (n+1)) ≤ log (energy L A n) + log (energy L A (n+2)) := by
  have p := positive L A hr pos
  have e := log_le_log (pow_pos (p (n+1)) 2) (schwarz L A n)
  rw [log_pow, log_mul (p n).ne' (p (n+2)).ne'] at e
  simpa using e

theorem bound {t : ℕ} (p : 0 < t) {M : ℝ} (h : ∀ x y, |A (x,y)| ≤ M * L.power t x y)
    (n : ℕ) (x y : X) : |arm L A n (x,y)| ≤ M * L.power (t+n) x y := by
  by_cases a : n = 0
  · subst n
    exact h x y
  have q : 0 < n := by omega
  rw [propagate L A q, glue_apply, ← L.compose p q, ← integral_const_mul, ← Real.norm_eq_abs]
  have c := (A.continuous.comp (continuous_const (y := x) |>.prodMk (continuous_id (X := X))))
  have d : Continuous (fun z => L.power n z y) :=
    (L.glued.cont n q).comp (continuous_id.prodMk continuous_const)
  have f : Continuous (fun z => L.power t x z) :=
    (L.glued.cont t p).comp (continuous_const.prodMk continuous_id)
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono (ci (c.mul d).norm) ((ci (f.mul d)).const_mul _)
  intro z
  change ‖A (x,z)*L.power n z y‖ ≤ M*(L.power t x z * L.power n z y)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (L.glued.pos _ q z y),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x z) (L.glued.pos _ q z y).le

theorem cap {t : ℕ} (p : 0 < t) {M : ℝ} (h : ∀ x y, |A (x,y)| ≤ M * L.power t x y) :
    energy L A 0 ≤ M^2 * H L t := by
  rw [← size_slab L p]
  change size μ A ≤ _
  unfold size scalar dot
  rw [← integral_const_mul]
  apply integral_mono (ci (A.continuous.mul A.continuous))
    ((ci ((slab L t p).continuous.mul (slab L t p).continuous)).const_mul _)
  intro z
  have b := pow_le_pow_left₀ (abs_nonneg _) (h z.1 z.2) 2
  rw [sq_abs,mul_pow, sq (A _),sq (L.power _ _ _)] at b
  exact b

def moved (T r s : ℕ) :=
  ∫ z : X × X, (arm L A (r+s) z)^2 *
    (BridgeAssembled.kernel L (T-s) z / BridgeAssembled.kernel L (T+s) z) ∂μ.prod μ

/-- Relative norm loss in (2). The common partition denominator cancels,
so both squared norms here are unnormalized. -/
theorem far {t r s k : ℕ} (ht : 0 < t) (hs : 0 < s) (hr : s ≤ r)
    (hk : 0 < k) (hb : 8*s ≤ (t+r+s)/k) {δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (mark : ∀ x y, |A (x,y)| ≤ M * L.power t x y) (pos : 0 < energy L A r) :
    let b := (t+r+s)/k
    let j := ⌈(k:ℝ)*δ/4⌉₊
    (energy L A r - moved L A (t+r) r s) / energy L A r ≤
      δ + (s:ℝ)/r * log (M^2 * H L t / energy L A r) +
      M^2 * (4/δ * k.choose j * (8*(2*(s:ℝ))*√(H L (b/2))/(δ*b))^j)^2 / energy L A r := by
  let m := t+r+s
  have pm : 2*s < m := by unfold m; omega
  let p := BridgeAssembled.kernel L m
  let q := BridgeAssembled.kernel L (m-2*s)
  let B (z : X × X) : ℂ := arm L A (r+s) z
  have pn (z) : 0 < p z := L.glued.pos m (by omega) _ _
  have qn (z) : 0 ≤ q z := (L.glued.pos (m-2*s) (by omega) _ _).le
  have bnd (z) : ‖B z‖ ≤ M*p z := by
    simp only [B,Complex.norm_real,Real.norm_eq_abs]
    simpa only [m, Nat.add_assoc, p, BridgeAssembled.kernel] using bound L A ht mark (r+s) z.1 z.2
  have c : Continuous (fun z => ‖B z‖^2) := (arm L A (r+s)).continuous.ofReal.norm.pow 2
  have cp : Continuous p := L.glued.cont m (by omega)
  have cq : Continuous q := L.glued.cont _ (by omega)
  have rem : energy L A (r+s) = ∫ z, ‖B z‖^2 ∂μ.prod μ := by
    simp only [B,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    simp only [sq]
    rfl
  have pred : moved L A (t+r) r s * 1 = ∫ z, ‖B z‖^2*(q z/p z) ∂μ.prod μ := by
    simp only [B,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_one,q,show m-2*s = t+r-s by omega]
    rfl
  have e := BridgeLoss.far_pin p q B (energy L A) hd.le hd' (by omega : 0 < r)
    pos one_pos pn qn bnd (ci c) (ci (c.mul (cq.div cp fun z => (pn z).ne')))
    (BridgeAssembled.finite L pm δ) (shortening L hk hs hb hd)
    (positive L A (by omega : 0 < r) pos) (convex L A (by omega : 0 < r) pos)
    (cap L A ht mark) (decrease L A 0 r (Nat.zero_le _)) (mul_one _).symm rem pred
  simpa only [mul_one] using e

end YMMassGap.BridgeArm
