module

public import ym_mass_gap.shift.slices
public import Mathlib.Analysis.Complex.Convex

/-!
# From purely Euclidean configurations to the ordered time tube

The separation is any nondecreasing real profile e, in particular
the indicator of the suffix of a word. The internal real times q
are reached by one complex parameter on a thin horizontal strip.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Complex Set Filter MeasureTheory Metric
open scoped Topology

namespace YMMassGap.Shift.Wave

variable {n : ℕ}

def ordered (n : ℕ) := {u : Fin n → ℂ | StrictMono fun j => (u j).im}

def levels (j : Fin n) : ℝ := j.val

def times (q e : Fin n → ℝ) (w z : ℂ) : Fin n → ℂ :=
  fun i => q i + (w * (levels i:ℂ) + z * e i) * I

theorem im_time (q e : Fin n → ℝ) (w z : ℂ) (i : Fin n) :
    (times q e w z i).im = w.re*levels i + z.re*e i := by
  simp [times]

theorem spaced {q e : Fin n → ℝ} (he : Monotone e) {w z : ℂ} (hw : w ∈ half)
    (hz : z ∈ closed) (i j : Fin n) (hij : i < j) :
    min 1 w.re ≤ (times q e w z j).im - (times q e w z i).im := by
  have t : levels i + 1 ≤ levels j := by unfold levels; exact_mod_cast hij
  rw [im_time,im_time]
  have hw' : 0 < w.re := hw
  linarith only [mul_le_mul_of_nonneg_left t hw'.le,
    mul_le_mul_of_nonneg_left (he hij.le) (show 0 ≤ z.re from hz),min_le_right 1 w.re]

theorem times_mem {q e : Fin n → ℝ} (he : Monotone e) {w z : ℂ} (hw : w ∈ half)
    (hz : z ∈ closed) : times q e w z ∈ ordered n :=
  fun i j h => sub_pos.mp (lt_of_lt_of_le (lt_min zero_lt_one hw) (spaced he hw hz i j h))

theorem levels_strict : StrictMono (levels (n:=n)) :=
  fun _ _ h => Nat.cast_lt.mpr h

def Pure (F : (Fin n → ℂ) → ℂ) (e : Fin n → ℝ) (γ : ℝ) :=
  ∀ a : Fin n → ℝ, StrictMono a → ∃ C : ℝ, ∀ᶠ t : ℝ in atTop,
    Real.exp (γ*t) * ‖F (fun i => (↑(a i + t*e i):ℂ)*I)‖ ≤ C

def Growth (F : (Fin n → ℂ) → ℂ) (m : ℕ) (K : ℝ) :=
  ∀ y : Fin n → ℂ, ∀ g ∈ Ioc (0:ℝ) 1, (∀ i j, i < j → g ≤ (y j).im - (y i).im) →
    ‖F y‖ ≤ K * g⁻¹ ^ m

theorem flat_strip (q : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x : ℝ, |x| < ε → ∀ i j : Fin n, i < j →
      r/2 ≤ (x*q j + r*levels j) - (x*q i + r*levels i) := by
  have o : ∀ᶠ x in 𝓝 (0:ℝ), ∀ i j : Fin n, i < j →
      r/2 ≤ (x*q j + r*levels j) - (x*q i + r*levels i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i < j
    · have hq : levels i + 1 ≤ levels j := by unfold levels; exact_mod_cast h
      have l : r/2 < ((0:ℝ)*q j + r*levels j) - (0*q i + r*levels i) := by
        linarith only [hr,mul_le_mul_of_nonneg_left hq hr.le]
      have c : Continuous (fun x => (x*q j + r*levels j) - (x*q i + r*levels i)) := by fun_prop
      exact ((c.tendsto 0).eventually (lt_mem_nhds l)).mono fun _ hx _ => le_of_lt hx
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨ε,hε,u⟩ := Metric.eventually_nhds_iff.mp o
  exact ⟨ε,hε,fun x hx => u (by simpa [Real.dist_eq] using hx)⟩


theorem pure_rate {F : (Fin n → ℂ) → ℂ} {e : Fin n → ℝ} {γ r K : ℝ} {m : ℕ}
    (hγ : 0 ≤ γ) (he : Monotone e) (hr : 0 < r)
    (d : DifferentiableOn ℂ F (ordered n)) (b : Growth F m K)
    (a : Pure F e γ) (q : Fin n → ℝ) :
    Fast γ (fun z => F (times q e r z)) := by
  obtain ⟨ε,hε,width⟩ := flat_strip q hr
  let U := {u : ℂ | -ε < u.im} ∩ {u : ℂ | u.im < ε}
  have o : IsOpen U := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have conn : IsPreconnected U := ((convex_halfSpace_im_gt (-ε)).inter
    (convex_halfSpace_im_lt ε)).isPreconnected
  let Y := fun (u z : ℂ) (i : Fin n) => u*q i + ((r:ℂ)*levels i + z*e i)*I
  let A := fun u z => F (Y u z)
  have yi (u z : ℂ) (i : Fin n) : (Y u z i).im = u.im*q i + r*levels i + z.re*e i := by
    simp [Y,add_assoc]
  have sep (u) (hu : u ∈ U) (z) (hz : z ∈ closed) (i j) (hij : i < j) :
      min 1 (r/2) ≤ (Y u z j).im - (Y u z i).im := by
    rw [yi,yi]
    linarith only [width u.im (abs_lt.mpr hu) i j hij, min_le_right 1 (r/2),
      mul_le_mul_of_nonneg_left (he hij.le) (show 0 ≤ z.re from hz)]
  have gp : 0 < min 1 (r/2) := by positivity
  have inside (u) (hu : u ∈ U) (z) (hz : z ∈ closed) : Y u z ∈ ordered n :=
    fun i j h => sub_pos.mp (gp.trans_le (sep u hu z hz i j h))
  have da (z) (hz : z ∈ closed) : DifferentiableOn ℂ (fun u => A u z) U :=
    d.comp (show DifferentiableOn ℂ (fun u => Y u z) U by unfold Y; fun_prop)
      (fun u hu => inside u hu z hz)
  have ca (u) (hu : u ∈ U) : DiffContOnCl ℂ (A u) half := by
    have dh : DifferentiableOn ℂ (A u) closed :=
      d.comp (show DifferentiableOn ℂ (Y u) closed by unfold Y; fun_prop) (inside u hu)
    exact ⟨dh.mono sub_closed,by rw [close_half]; exact dh.continuousOn⟩
  have ba (u) (hu : u ∈ U) (z) (hz : z ∈ closed) :
      ‖A u z‖ ≤ K * (min 1 (r/2))⁻¹ ^ m :=
    b _ _ ⟨gp,min_le_left _ _⟩ (sep u hu z hz)
  have seed (x : ℝ) (hx : |x| < ε) : Fast γ (A (x*I)) := by
    have hu : (x:ℂ)*I ∈ U := by simpa [U] using abs_lt.mp hx
    let l := fun i => x*q i+r*levels i
    have hl : StrictMono l := fun i j h =>
      sub_pos.mp (lt_of_lt_of_le (by positivity : 0 < r/2) (width x hx i j h))
    have ea (t : ℝ) : Y (x*I) t = (fun i => (↑(l i + t*e i):ℂ)*I) := by
      funext i
      simp only [Y,l,ofReal_add,ofReal_mul]
      ring
    obtain ⟨C,hC⟩ := a l hl
    have eu : ∃ M : ℝ, ∀ᶠ t : ℝ in atTop, Real.exp (γ*t)*‖A (x*I) t‖ ≤ M := by
      refine ⟨C,?_⟩
      filter_upwards [hC] with t ht
      simpa only [A,ea] using ht
    exact ⟨ca _ hu,_,fun _ hz => sharpen (ca _ hu) hγ (ba _ hu)
      (fun y => ba _ hu _ (by simp [closed])) eu hz⟩
  have start (R : ℝ) (hR : 0 < R) : (ball (0:ℂ) R ∩ {u | Fast γ (A u)}).Infinite := by
    have hh := infinite_of_mem_nhds (0:ℝ) (ball_mem_nhds _ (lt_min hR hε))
    have inj : Function.Injective (fun x : ℝ => (x:ℂ)*I) :=
      fun x y h => ofReal_injective (mul_right_cancel₀ I_ne_zero h)
    apply Set.Infinite.mono _ (hh.image inj.injOn)
    rintro u ⟨x,hx,rfl⟩
    have hw : |x| < min R ε := by simpa [mem_ball,Real.dist_eq] using hx
    exact ⟨by simpa [mem_ball,norm_mul] using (lt_min_iff.mp hw).1,
      seed x (lt_min_iff.mp hw).2⟩
  have h := propagate o conn hγ da ca ba (by simp [U,hε]) start 1 (by simp [U,hε])
  simpa only [A,Y,one_mul] using! h

end YMMassGap.Shift.Wave
