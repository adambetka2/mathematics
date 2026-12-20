module

public import ym_mass_gap.holonomy.partition
public import ym_mass_gap.thermal_bridge.trajectory

/-!
# Topological obstruction to the thermal test

The box table in this repository uses units of two links.
An independent sign factor can force the same residual contribution in
arbitrarily large physical boxes. The interaction in the other factor
is arbitrary. It is enough that its transfer trace has nonnegative defect.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Real Function Filter Topology
open YMMassGap.ThermalBridge Gromov.Quantum.Thermal
namespace YMMassGap.Holonomy

abbrev Rect (a b c t : ℕ) := ZMod a × ZMod b × ZMod c × ZMod t

def box (a b c t : ℕ) : Cover →+ Rect a b c t where
  toFun z := (z 0,z 1,z 2,z 3)
  map_zero' := by simp
  map_add' x y := by simp

theorem box_surj (a b c t : ℕ) : Surjective (box a b c t) := by
  rintro ⟨x,y,z,s⟩
  obtain ⟨u,rfl⟩ := ZMod.intCast_surjective x
  obtain ⟨v,rfl⟩ := ZMod.intCast_surjective y
  obtain ⟨w,rfl⟩ := ZMod.intCast_surjective z
  obtain ⟨r,rfl⟩ := ZMod.intCast_surjective s
  exact ⟨![u,v,w,r], rfl⟩

/-- Only the positive sides enter the comparisons. -/
def signTable (q : ℝ) : Table := fun a b c t =>
  if h : 0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < t then
    let _ : NeZero (2*a) := ⟨by have := h.1; omega⟩
    let _ : NeZero (2*b) := ⟨by have := h.2.1; omega⟩
    let _ : NeZero (2*c) := ⟨by have := h.2.2.1; omega⟩
    let _ : NeZero (2*t) := ⟨by have := h.2.2.2; omega⟩
    log (signZ (box (2*a) (2*b) (2*c) (2*t)) q)
  else 0

variable {q : ℝ}

theorem log_box (hq : 0 ≤ q) {a b c t : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) :
    let V : ℝ := 16*a*b*c*t
    (3-3*V)*log 2 ≤ signTable q a b c t ∧
      signTable q a b c t ≤ (3-3*V)*log 2 + 6*V*q := by
  let _ : NeZero (2*a) := ⟨by omega⟩
  let _ : NeZero (2*b) := ⟨by omega⟩
  let _ : NeZero (2*c) := ⟨by omega⟩
  let _ : NeZero (2*t) := ⟨by omega⟩
  have v : (Fintype.card (Rect (2*a) (2*b) (2*c) (2*t)) : ℝ) = 16*a*b*c*t := by
    simp [Rect, Fintype.card_prod, ZMod.card]
    ring
  have z := log_sign (box_surj (2*a) (2*b) (2*c) (2*t)) hq
  dsimp only at z ⊢
  rw [v] at z
  rw [signTable, dite_eq_left ⟨ha,hb,hc,ht⟩]
  exact z

/-- In the absence of any defects the purity tends to 1/8. -/
theorem defect_error (hq : 0 ≤ q) {t : ℕ} (ht : 0 < t) :
    |defect (signTable q) t - 3*log 2| ≤ 5184*(t:ℝ)^4*q := by
  have h3 : 0 < 3*t := by omega
  have h2 : 0 < 2*t := by omega
  have v := log_box hq h3 h3 h3 ht
  have w := log_box hq h3 h3 h3 h2
  dsimp only at v w
  push_cast at v w
  unfold defect
  rw [abs_le]
  constructor <;> linarith only [v.1,v.2,w.1,w.2]

theorem pressure_error (hq : 0 ≤ q) {t : ℕ} (ht : 0 < t) :
    |pressure (signTable q) t - 240*log 2| ≤ 7776*(t:ℝ)^4*q := by
  have h3 : 0 < 3*t := by omega
  have v := log_box hq ht ht ht ht
  have w := log_box hq h3 h3 h3 h3
  dsimp only at v w
  push_cast at v w
  unfold pressure cube
  rw [abs_le]
  constructor <;> linarith only [v.1,v.2,w.1,w.2]

theorem defect_product {Z : Table} (H : Tori Z) (hq : 0 ≤ q)
    {t : ℕ} (ht : 3 ≤ t) :
    3*log 2 - 5184*(t:ℝ)^4*q ≤ defect (Z + signTable q) t := by
  have dp : 0 ≤ defect Z t := by
    have := (H.box.first (3*t) (3*t) (by omega) (by omega)).pos (3*t) t (by omega) ht
    exact this.trans (partition H ht).1
  have eq : defect (Z + signTable q) t = defect Z t + defect (signTable q) t := by
    simp only [defect, Pi.add_apply]
    ring
  rw [eq]
  linarith only [dp,(abs_le.mp (defect_error hq (show 0 < t by omega))).1]

def withSign (Z : Run) (q : ℕ → ℕ → ℝ) : Run := fun p n => Z p n + signTable (q p n)

/-- With D⁴ q → 0 no physical time budget, however large, contains a
successful thermal seed. The quantifiers here are the actual thermal ones. -/
theorem no_thermal {D : ℕ → ℕ} {Z : Run} {w : ℕ → ℕ → ℝ}
    (law : Transfer Z) (hw : ∀ p n, 0 ≤ w p n)
    (tail : ∀ p, Tendsto (fun n => (D n:ℝ)^4 * w p n) atTop (𝓝 0)) :
    thermal D (withSign Z w) = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro h ⟨hh,hpass⟩
  obtain ⟨p,hp,hN⟩ := (law.and hpass).exists
  have cost : Tendsto (fun n => (5184*h^4)*((D n:ℝ)^4*w p n)) atTop (𝓝 0) := by
    simpa using (tail p).const_mul (5184*h^4)
  obtain ⟨n,⟨t,ht,hu,low⟩,⟨H⟩,small⟩ :=
    (hN.and_eventually (hp.and (cost.eventually (gt_mem_nhds one_pos)))).exists
  have e := (defect_product H (hw p n) ht).trans low
  have hg := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg t) hu 4)
      (by norm_num : (0:ℝ) ≤ 5184)) (hw p n)
  have he := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [log_inv] at he
  linarith only [he,e,hg,small]

end YMMassGap.Holonomy
