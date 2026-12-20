import ShiftDecode

/-!
# Integer lifts of separated insertions in ordered limits

Integer coordinates are chosen independently of volume. At each
sufficiently large period, every fixed finite list is eventually
strictly inside the centered fundamental region.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {p : ℕ → ℕ} {m n : ℕ} {D : WilsonData B C}

abbrev den (C : WilsonFamily g) (N : ℕ) := (C.denominator N).val

theorem den_pos (C : WilsonFamily g) (N : ℕ) : (0:ℝ) < den C N :=
  Nat.cast_pos.mpr (C.denominator N).pos

theorem mesh_pos (C : WilsonFamily g) (N : ℕ) : 0 < C.mesh N :=
  inv_pos.mpr (den_pos C N)

theorem mesh_den (C : WilsonFamily g) (N : ℕ) : C.mesh N * den C N = 1 :=
  inv_mul_cancel₀ (den_pos C N).ne'

theorem mesh_zero (C : WilsonFamily g) : Tendsto C.mesh atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp C.denominatorStrict.tendsto_atTop)

theorem mesh_floor (C : WilsonFamily g) (x : ℝ) :
    Tendsto (fun N => C.mesh N * (⌊x * den C N⌋ : ℤ)) atTop (𝓝 x) := by
  have a : Tendsto (fun N => x - C.mesh N) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).sub (mesh_zero C)
  have e (N) : C.mesh N * (x * den C N) = x := by rw [mul_left_comm,mesh_den,mul_one]
  refine a.squeeze tendsto_const_nhds (fun N => ?_) (fun N => ?_)
  · have h := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x * den C N)) (mesh_pos C N)
    rw [e,mul_add,mul_one] at h
    exact (sub_lt_iff_lt_add.mpr h).le
  · exact (mul_le_mul_of_nonneg_left (Int.floor_le _) (mesh_pos C N).le).trans (e N).le

theorem mesh_ceil (C : WilsonFamily g) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun N => C.mesh N * (⌈x * den C N⌉₊ : ℕ)) atTop (𝓝 x) := by
  have a : Tendsto (fun N => x + C.mesh N) atTop (𝓝 x) := by
    simpa using (tendsto_const_nhds (x:=x)).add (mesh_zero C)
  have e (N) : C.mesh N * (x * den C N) = x := by rw [mul_left_comm,mesh_den,mul_one]
  refine tendsto_const_nhds.squeeze a (fun N => ?_) (fun N => ?_)
  · exact (e N).symm.le.trans (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (mesh_pos C N).le)
  · have h := mul_lt_mul_of_pos_left (Nat.ceil_lt_add_one
      (mul_nonneg hx (den_pos C N).le)) (mesh_pos C N)
    rw [mul_add,mul_one,e] at h
    exact h.le

/-- Number of lattice steps with a fixed physical limit. -/
structure Length (C : WilsonFamily g) where
  steps : ℕ → ℕ
  unit : ℝ
  scale : Tendsto (fun N => C.mesh N * steps N) atTop (𝓝 unit)

namespace Length

def whole (C : WilsonFamily g) (a : ℕ) : Length C where
  steps N := a * den C N
  unit := a
  scale := by
    simp only [Nat.cast_mul,mul_left_comm (C.mesh _) (a:ℝ),mesh_den,mul_one]
    exact tendsto_const_nhds

def lead (C : WilsonFamily g) (n : ℕ) : Length C where
  steps N := ⌈(n:ℝ)/2 * den C N⌉₊
  unit := n/2
  scale := mesh_ceil _ (by positivity)

variable (d : Length C)

def pad : Length C where
  steps N := d.steps N + 1
  unit := d.unit
  scale := by simpa [mul_add] using d.scale.add (mesh_zero C)

def double : Length C where
  steps N := 2 * d.steps N
  unit := 2 * d.unit
  scale := by simpa [mul_left_comm] using d.scale.const_mul 2

theorem small (hp : StrictMono p) (e : EvenPeriods C) :
    ∀ᶠ u in iterated, d.steps u.2 < ticks C p u := by
  have h : Tendsto (fun i => ((C.period (p i)).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.comp hp).tendsto_atTop
  rw [iterated,eventually_curry_iff]
  filter_upwards [h.eventually (eventually_gt_atTop (2*d.unit))] with i hi
  filter_upwards [(d.scale.const_mul 2).eventually (gt_mem_nhds hi)] with N hN
  have a : (2:ℝ) * ticks C p (i,N) = (C.period (p i)).val * (den C N:ℝ) := by
    exact_mod_cast twice C e (p i) N
  have b : 2 * (C.mesh N * (ticks C p (i,N) : ℝ)) = (C.period (p i)).val := by
    rw [mul_left_comm,a,mul_left_comm,mesh_den,mul_one]
  change 2 * (C.mesh N * (d.steps N:ℝ)) < ((C.period (p i)).val:ℝ) at hN
  rw [← b] at hN
  exact Nat.cast_lt.mp (lt_of_mul_lt_mul_left
    (lt_of_mul_lt_mul_left hN (by norm_num)) (mesh_pos C N).le)

end Length

/-- One lifted point, with no modulo operation until a period is specified. -/
structure Track (C : WilsonFamily g) where
  z : Spacetime
  grid : ℕ → Axis → ℤ
  path (j : Axis) : Tendsto (fun N => C.mesh N * grid N j) atTop (𝓝 (z j))

namespace Track

def floor (C : WilsonFamily g) (z : Spacetime) : Track C where
  z := z
  grid N j := ⌊z j * den C N⌋
  path _ := mesh_floor _ _

def turn (x : Track C) : Track C where
  z := WithLp.toLp 2 fun j => if j = timeAxis then -x.z j else x.z j
  grid N j := if j = timeAxis then -x.grid N j else x.grid N j
  path j := by
    by_cases h : j = timeAxis
    · simpa [h] using (x.path timeAxis).neg
    simpa [h] using x.path j

def addTime (x : Track C) (d : Length C) : Track C where
  z := x.z + clock d.unit
  grid N j := x.grid N j + (if j = timeAxis then (d.steps N:ℤ) else 0)
  path j := by
    by_cases h : j = timeAxis
    · simpa [h,clock,mul_add] using (x.path timeAxis).add d.scale
    simpa [h,clock] using x.path j

def addSpace (x : Track C) (d : Length C) : Track C where
  z := x.z + space (-d.unit)
  grid N j := x.grid N j + (if j = 0 then -(d.steps N:ℤ) else 0)
  path j := by
    by_cases h : j = 0
    · simpa [h,space,mul_add] using (x.path 0).add d.scale.neg
    simpa [h,space] using x.path j

variable (x : Track C)

def site (a N : ℕ) : Site (C.period a * C.denominator N) := fun j => x.grid N j

theorem site_turn (a N : ℕ) : x.turn.site a N = timeMirror (x.site a N) := by
  funext j
  by_cases h : j = timeAxis <;> simp [site,turn,timeMirror,h]
  exact Int.cast_neg _

theorem site_time (a N : ℕ) (d : Length C) :
    (x.addTime d).site a N = x.site a N + tick _ (d.steps N) := by
  funext j
  rw [site_add]
  by_cases h : j = timeAxis <;> simp [site,addTime,tick,h]
  · erw [Int.cast_add,Int.cast_natCast]
    rfl
  exact (add_zero _).symm

theorem site_space (a N : ℕ) (d : Length C) :
    (x.addSpace d).site a N = x.site a N + left _ (d.steps N) := by
  funext j
  rw [site_add]
  by_cases h : j = 0 <;> simp [site,addSpace,left,h]
  · erw [Int.cast_add,Int.cast_neg,Int.cast_natCast]
    rfl
  exact (add_zero _).symm

theorem box (hp : StrictMono p) :
    ∀ᶠ i in atTop, Tendsto (fun N => C.place N (p i) (x.site (p i) N)) atTop (𝓝 x.z) := by
  have h : Tendsto (fun i => ((C.period (p i)).val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (C.periodStrict.comp hp).tendsto_atTop
  have hh : ∀ᶠ i in atTop, ∀ j, 2 * |x.z j| < ((C.period (p i)).val:ℝ) :=
    eventually_all.mpr fun j => h.eventually (eventually_gt_atTop _)
  filter_upwards [hh] with i hi
  refine ((PiLp.continuous_toLp 2 (fun _ : Axis => ℝ)).tendsto x.z.ofLp).comp
    (tendsto_pi_nhds.mpr (fun j => ?_) :
      Tendsto (fun N j => C.mesh N * ((x.site (p i) N j).valMinAbs:ℝ)) atTop (𝓝 x.z.ofLp))
  refine (x.path j).congr' ?_
  filter_upwards [((x.path j).abs.const_mul 2).eventually (gt_mem_nhds (hi j))] with N hN
  have b : C.mesh N * ((C.period (p i) * C.denominator N).val:ℝ) =
      (C.period (p i)).val := by
    change C.mesh N * (((C.period (p i)).val * den C N:ℕ):ℝ) = _
    rw [Nat.cast_mul,mul_left_comm,mesh_den,mul_one]
  change 2 * |C.mesh N * (x.grid N j:ℝ)| < _ at hN
  rw [← b,abs_mul,abs_of_pos (mesh_pos C N),mul_left_comm] at hN
  have z : 2 * |x.grid N j| < ((C.period (p i) * C.denominator N).val : ℤ) := by
    exact_mod_cast lt_of_mul_lt_mul_left hN (mesh_pos C N).le
  have e : (x.site (p i) N j).valMinAbs = x.grid N j := by
    have := neg_le_abs (x.grid N j)
    have := le_abs_self (x.grid N j)
    refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl,?_,?_⟩ <;> omega
  rw [e]

end Track
