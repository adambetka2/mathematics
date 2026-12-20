module

public import ym_mass_gap.quantum_rigidity.bridge_arm
public import ym_mass_gap.quantum_rigidity.stress_projection

/-! The two readings in stress-shortening.md §2 on the original periodic
Wilson tape. Local continuous real observables include all outgoing links. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option linter.unusedSectionVars false
open MeasureTheory Real Gromov.Quantum.ThermalScale
namespace YMMassGap.BridgeReading
open Torus Shift Shift.Cycle Shift.Sheet StressTransfer StressProjection
open BridgeArm BridgeInteger BridgeAssembled

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (ν : Measure G)
  [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure] (A : Action G)
  {t m s : ℕ} [NeZero t] (F : Observable G t)

abbrev W (t : ℕ) [NeZero t] := wilson ν A (spatial t)

def J (m : ℕ) (p : 0 < m) : Sheet (Surface G t) := ⟨_, StressMark.cont ν A F p⟩
def reading (m : ℕ) (p : 0 < m) : Observable G t := read m (J ν A F m p)
def sheetAt (m : ℕ) : Sheet (Surface G t) :=
  ⟨fun z => marked ν A m F z / (W ν A t).r^m, (marked ν A m F).continuous.div_const _⟩

theorem local_read (p : 0 < m) : Local m (reading ν A F m p) := by
  intro u v a b
  have e := a 0 p
  simp only [Nat.cast_zero] at e
  simp only [reading,StressProjection.read,ContinuousMap.coe_mk,e,b]

theorem replace (p : 0 < m) (q : m < 2*t) :
    marked ν A m (reading ν A F m p) = marked ν A m F := by
  ext ⟨x,y⟩
  let k := fun u : Loop G t => pin m x y u
  have e (u : Loop G t) : reading ν A F m p (k u) = StressMark.avg ν A F m x y := by
    simp only [reading,StressProjection.read,ContinuousMap.coe_mk,k,pin_zero,
      pin_end p q.le (x := x) (y := y) (by omega),J,Function.uncurry]
  have z : (∫ u, Cycle.weight A t m (k u) ∂law ν t) = emptySheet ν A t m (x,y) := by
    rw [← marked_one ν A p q]
    change _ = ∫ u, Cycle.weight A t m (k u) * 1 ∂law ν t
    simp
  change (∫ u, Cycle.weight A t m (k u) * reading ν A F m p (k u) ∂law ν t) = _
  simp_rw [e, integral_mul_const, z, StressMark.avg]
  exact mul_div_cancel₀ _ (StressMark.positive ν A p x y).ne'

theorem tower (p : 0 < m) (q : m < 2*t) (loc : Local m F)
    (hs : 0 < s) (h : m+s < 2*t) (H : Sheet (Surface G t)) :
    mean ν A (fun u => reading ν A F m p u * read (m+s) H u) =
    mean ν A (fun u => reading ν A F (m+s) (by omega) u * read (m+s) H u) := by
  have l := local_read ν A F p
  rw [test ν A _ (by omega) h (l.pad s), test ν A _ (by omega) h
    (local_read ν A F (by omega : 0 < m+s)), replace ν A F _ h,
    marked_after ν A p hs h l, replace ν A F p q, ← marked_after ν A p hs h loc]

theorem square_loss (p : 0 < m) (q : m < 2*t) (loc : Local m F)
    (hs : 0 < s) (h : m+s < 2*t) :
    let U := reading ν A F m p
    let V := reading ν A F (m+s) (by omega)
    mean ν A (fun u => (U u - V u)^2) =
      mean ν A (fun u => (U u)^2) - mean ν A (fun u => (V u)^2) := by
  intro U V
  have e : mean ν A (fun u => U u * V u) = mean ν A (fun u => V u * V u) :=
    tower ν A F p q loc hs h (J ν A F _ _)
  let w := Cycle.weight A t (2*t)
  have i (B : Observable G t) : Integrable (fun u => w u * B u) (law ν t) :=
    ci (w.continuous.mul B.continuous)
  have z : mean ν A (fun u => (U u - V u)^2) =
      mean ν A (fun u => U u * U u) - 2*mean ν A (fun u => U u * V u) +
        mean ν A (fun u => V u * V u) := by
    unfold mean
    rw [← mul_div_assoc, ← sub_div, ← add_div]
    congr 1
    erw [← integral_const_mul, ← integral_sub (i (U*U)) ((i (U*V)).const_mul _),
      ← integral_add ((i (U*U)).sub ((i (U*V)).const_mul _)) (i (V*V))]
    apply integral_congr_ae
    filter_upwards with u
    simp only [Pi.sub_apply,mul_apply,w]
    ring
  rw [z,e]
  simp only [sq]
  ring

theorem extend (p : 0 < m) (loc : Local m F) (h : m+s < 2*t) :
    arm (W ν A t) (sheetAt ν A F m) s = sheetAt ν A F (m+s) := by
  by_cases a : s = 0
  · subst s; rfl
  have q : 0 < s := by omega
  rw [propagate _ _ q]
  ext ⟨x,y⟩
  rw [glue_apply]
  change (∫ z, marked ν A m F (x,z) / (W ν A t).r^m *
    (emptySheet ν A t s (z,y) / (W ν A t).r^s) ∂slices ν t) =
    marked ν A (m+s) F (x,y) / (W ν A t).r^(m+s)
  rw [marked_after ν A p q h loc, glue_apply, pow_add]
  simp_rw [div_mul_div_comm, integral_div]

theorem cap (p : 0 < m) (q : m < 2*t) {M : ℝ} (hb : ∀ u, |F u| ≤ M)
    (x y : Surface G t) :
    |sheetAt ν A F m (x,y)| ≤ M * (W ν A t).power m x y := by
  have a := StressMark.bounded ν A F p q hb x y
  rw [StressMark.avg,abs_div,abs_of_pos (StressMark.positive ν A p x y),
    div_le_iff₀ (StressMark.positive ν A p x y)] at a
  change |marked ν A m F (x,y) / (W ν A t).r^m| ≤ M *
    (emptySheet ν A t m (x,y) / (W ν A t).r^m)
  rw [abs_div,abs_of_pos (pow_pos (W ν A t).pos m), ← mul_div_assoc]
  exact div_le_div_of_nonneg_right a (pow_pos (W ν A t).pos m).le

def mass (m : ℕ) (p : 0 < m) := mean ν A (fun u => (reading ν A F m p u)^2)

theorem weighted (p : 0 < m) (q : m < 2*t) :
    mass ν A F m p * H (W ν A t) t =
    ∫ z, (sheetAt ν A F m z)^2 * (kernel (W ν A t) (2*t-m) z /
      kernel (W ν A t) m z) ∂(slices ν t).prod (slices ν t) := by
  let R := W ν A t
  let f := fun z : Surface G t × Surface G t =>
    (sheetAt ν A F m z)^2 * (kernel R (2*t-m) z / kernel R m z)
  have i : Continuous f := ((sheetAt ν A F m).continuous.pow 2).mul
    ((R.glued.cont (2*t-m) (by omega)).div (R.glued.cont m p)
      (fun z => (R.glued.pos _ p z.1 z.2).ne'))
  have n : H R t = Cycle.total ν A t / (R.r^t)^2 := by
    rw [← total_stack ν A t 0]
    change H R t = size (slices ν t) (emptySheet ν A t t) / _
    rw [size_eq]
    exact R.scale t
  have e := test ν A (reading ν A F m p) p q (local_read ν A F p) (J ν A F m p)
  rw [replace ν A F p q] at e
  have z : 0 < Cycle.total ν A t := by
    rw [← total_stack ν A t 0]
    exact stack_Z ν A (NeZero.pos t) 0
  unfold mass
  simp only [sq (reading ν A F m p _)]
  rw [show W ν A t = R by rfl, n, integral_prod f (ci i)]
  change mean ν A (fun u => reading ν A F m p u * read m (J ν A F m p) u) * _ = _
  rw [e, div_mul_div_cancel₀ z.ne', ← integral_div]
  apply integral_congr_ae
  filter_upwards with x
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with y
  change marked ν A m F (x,y) * (marked ν A m F (x,y) / emptySheet ν A t m (x,y)) *
    emptySheet ν A t (2*t-m) (x,y) / (R.r^t)^2 =
    (marked ν A m F (x,y) / R.r^m)^2 * ((emptySheet ν A t (2*t-m) (x,y) / R.r^(2*t-m)) /
      (emptySheet ν A t m (x,y) / R.r^m))
  have g : R.r^(2*t-m)*R.r^m = (R.r^t)^2 := by
    rw [← pow_add,Nat.sub_add_cancel q.le,← pow_mul]
    exact congrArg (fun n : ℕ => R.r^n) (Nat.mul_comm 2 t)
  rw [← g]
  have r := R.pos
  have b := StressMark.positive ν A p x y
  field_simp

theorem initial (p : 0 < m) (loc : Local m F) {r : ℕ} (e : m+r = t) :
    energy (W ν A t) (sheetAt ν A F m) r =
      mass ν A F t (NeZero.pos _) * H (W ν A t) t := by
  have ht := NeZero.pos t
  rw [BridgeArm.energy, extend ν A F p loc (by omega), e, weighted ν A F ht (by omega),
    show 2*t-t = t by omega]
  unfold size scalar dot
  apply integral_congr_ae
  filter_upwards with z
  have a : 0 < kernel (W ν A t) t z := (W ν A t).glued.pos _ ht _ _
  rw [div_self a.ne',mul_one,sq]

theorem later (p : 0 < m) (loc : Local m F) {r : ℕ} (e : m+r = t)
    (hs : s < t) :
    moved (W ν A t) (sheetAt ν A F m) t r s =
      mass ν A F (t+s) (by omega) * H (W ν A t) t := by
  rw [moved, extend ν A F p loc (by omega : m+(r+s) < 2*t),
    show m+(r+s) = t+s by omega, weighted ν A F _ (by omega : t+s < 2*t),
    show 2*t-(t+s) = t-s by omega]

theorem prediction (p : 0 < m) (q : m < 2*t) (loc : Local m F) (D : Sheet (Surface G t)) :
    mean ν A (fun u => F u * read m D u) =
    mean ν A (fun u => reading ν A F m p u * read m D u) := by
  rw [test ν A F p q loc, test ν A _ p q (local_read ν A F p), replace ν A F p q]

/-- Equation (2) in the original path norm. The trace at b uses the
largest even length at most b. The same torus and mark occur in both readings. -/
theorem relative {r k : ℕ} (p : 0 < m) (e : m+r = t) (loc : Local m F)
    (hs : 0 < s) (hr : s ≤ r) (hk : 0 < k) (hb : 8*s ≤ (t+s)/k)
    {δ M : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1) (mark : ∀ u, |F u| ≤ M)
    (pos : 0 < mass ν A F t (NeZero.pos _)) :
    let b := (t+s)/k
    let j := ⌈(k:ℝ)*δ/4⌉₊
    let P := mass ν A F t (NeZero.pos _) * H (W ν A t) t
    mean ν A (fun u => (reading ν A F t (NeZero.pos _) u -
      reading ν A F (t+s) (by omega) u)^2) / mass ν A F t (NeZero.pos _) ≤
      δ + (s:ℝ)/r * log (M^2 * H (W ν A t) m / P) +
      M^2 * (4/δ * k.choose j * (8*(2*(s:ℝ))*√(H (W ν A t) (b/2))/(δ*b))^j)^2 / P := by
  have ht := NeZero.pos t
  have h : 0 < H (W ν A t) t := StressEvenConvex.positive (W ν A t).glued t ht
  have a := initial ν A F p loc e
  have z := BridgeArm.far (W ν A t) (sheetAt ν A F m) p hs hr hk
    (by simpa only [e] using hb : 8*s ≤ (m+r+s)/k) hd hd'
    (cap ν A F p (by omega) mark) (a.symm ▸ mul_pos pos h)
  have f := loc.pad r
  rw [e] at f
  simp only [e, a, later ν A F p loc e (by omega : s < t),
    ← sub_mul, mul_div_mul_right _ _ h.ne'] at z
  rw [square_loss ν A F ht (by omega) f hs (by omega)]
  exact z

end YMMassGap.BridgeReading
