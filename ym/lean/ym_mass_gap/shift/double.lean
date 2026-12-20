module

public import ym_mass_gap.shift.lift
public import ym_mass_gap.shift.slices
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Two independent ordered profiles and a joint tempered boundary

The extra common profile regularizes the wave even when both gap
variables are on the imaginary axis. The first and second profiles
may have zero increments individually.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open Complex Set Filter MeasureTheory
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.Wave

section Gram

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g h : ℝ → H} {a b : ℂ}

def Pairing (f g : ℝ → H) := Lift (fun x y => inner ℂ (f x) (g y))

theorem Pairing.adjoint (p : Pairing f g a) : Pairing g f (conj a) := by
  simpa only [inner_conj_symm,Pairing] using Lift.star p

theorem Pairing.add_left (p : Pairing f h a) (q : Pairing g h b) :
    Pairing (f+g) h (a+b) := by
  simpa only [Pairing,Pi.add_apply,inner_add_left] using Lift.add p q

theorem Pairing.add_right (p : Pairing h f a) (q : Pairing h g b) :
    Pairing h (f+g) (a+b) := by
  simpa only [Pairing,Pi.add_apply,inner_add_right] using Lift.add p q

theorem Pairing.sub_left (p : Pairing f h a) (q : Pairing g h b) :
    Pairing (f-g) h (a-b) := by
  simpa only [Pairing,Pi.sub_apply,inner_sub_left] using Lift.sub p q

theorem Pairing.sub_right (p : Pairing h f a) (q : Pairing h g b) :
    Pairing h (f-g) (a-b) := by
  simpa only [Pairing,Pi.sub_apply,inner_sub_right] using Lift.sub p q

theorem Pairing.smul_left (p : Pairing f g a) (c : ℂ) :
    Pairing (c • f) g (conj c * a) := by
  simpa only [Pairing,Pi.smul_apply,inner_smul_left] using Lift.mul p (conj c)

theorem Pairing.smul_right (p : Pairing f g a) (c : ℂ) :
    Pairing f (c • g) (c * a) := by
  simpa only [Pairing,Pi.smul_apply,inner_smul_right] using Lift.mul p c

theorem Pairing.unique (p : Pairing f g a) (q : Pairing f g b) : a = b :=
  Lift.unique p q (fun _ _ => rfl)

theorem Pairing.positive (p : Pairing f f a) : 0 ≤ a.re := by
  apply Lift.positive p
  intro L
  have row (x : H) (M : List ℝ) :
      (M.map fun y => (inner ℂ x (f y)).re).sum = (inner ℂ x (M.map f).sum).re := by
    induction M with
    | nil => simp
    | cons t M ih => simp only [List.map_cons,List.sum_cons,inner_add_right,add_re,ih]
  have sum (x : H) (M : List ℝ) :
      (M.map fun y => (inner ℂ (f y) x).re).sum = (inner ℂ (M.map f).sum x).re := by
    induction M with
    | nil => simp
    | cons t M ih => simp only [List.map_cons,List.sum_cons,inner_add_left,add_re,ih]
  simpa only [total,row,sum] using! (inner_self_nonneg (𝕜:=ℂ) (x:=(L.map f).sum))

end Gram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

theorem back_twin (F : ℕ → ℝ → Plane) {r : ℝ} (t : ∀ k, Twin (F k r)) (m : ℕ) :
    Twin (fun w => back (fun k s => F k s w) m r) := by
  induction m with
  | zero => exact t 0
  | succ n ih => exact ih.add ((t _).mul _)

theorem lift_jets (F : ℕ → ℝ → Plane) {B : Edge} {v : ℂ} {m : ℕ} {C : ℝ}
    (t : ∀ r, 0 < r → ∀ k, Twin (F k r))
    (d : ∀ w ∈ closed, ∀ k r, 0 < r → ∀ z ∈ closed,
      HasDerivAt (fun s => F k s w z) (F (k+1) r w z) r)
    (b : ∀ w ∈ closed, ∀ r ∈ Ioc (0:ℝ) 1, ∀ z ∈ closed, r^m * ‖F (m+1) r w z‖ ≤ C)
    (lim : ∀ x y, ∃ a : ℕ → ℂ, a 0 = B x y ∧
      ∀ k, Tendsto (fun r => F k r (conj (axis x)) (axis y)) (𝓝[>] 0) (𝓝 (a k)))
    (int : ∃ a : ℕ → ℂ, a 0 = v ∧
      ∀ k, Tendsto (fun r => F k r 1 1) (𝓝[>] 0) (𝓝 (a k))) :
    Lift B v := by
  intro ε he
  obtain ⟨a,ha,la⟩ := int
  have t₀ : Tendsto (fun r : ℝ => C / m.factorial * r) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_const.mul continuous_id' :
      Continuous (fun r : ℝ => C / m.factorial * r)).continuousWithinAt
        (x:=0) (s:=Ioi 0) |>.tendsto
  have lim₁ := back_boundary (fun k r => F k r 1) la m
  rw [ha] at lim₁
  obtain ⟨r,⟨hr,hr'⟩,hr''⟩ := (((eventually_mem_set.mpr
    (Ioc_mem_nhdsGT zero_lt_one)).and (t₀.eventually (gt_mem_nhds he))).and
    (Metric.tendsto_nhds.mp lim₁ ε he)).exists
  refine ⟨_,back_twin F (t r hr.1) m,fun x y => ?_,by rw [← dist_eq_norm]; exact hr''.le⟩
  obtain ⟨f,hf,lf⟩ := lim x y
  have e := boundary_error (F:=fun k s => F k s (conj (axis x)))
    (d _ (conj_mem (axis_mem x))) (b _ (conj_mem (axis_mem x))) hr (axis_mem y) lf
  rw [norm_sub_rev,← hf]
  exact e.trans hr'.le

variable (W : ℂ → ℂ → ℂ → E → ℂ) (μ : Measure E) [μ.HasTemperateGrowth] [μ.IsAddRightInvariant]
    {h : E} {m : ℕ} {K : ℝ}

def Side (U : ℂ → ℂ → E → ℂ) (h : E) (m : ℕ) (K : ℝ) :=
  ∃ S : Slices E 0, S.W = U ∧ S.h = h ∧ S.m = m ∧ S.K = K

def pairIntegral (f : SchwartzMap E ℂ) (r : ℝ) : Plane :=
  fun w z => ∫ x, W r w z x * f x ∂μ

omit [μ.IsAddRightInvariant] in
theorem pair_twin (left : ∀ z ∈ closed, Side (fun u w => W u w z) h m K)
    (right : ∀ w ∈ closed, Side (fun u z => W u w z) h m K)
    (f : SchwartzMap E ℂ) {r : ℝ} (hr : 0 < r) : Twin (pairIntegral W μ f r) := by
  refine ⟨fun z hz => ?_,fun w hw => ?_,
    K * (min 1 r)⁻¹ ^ m * ∫ x, ‖f x‖ ∂μ,fun w hw z hz => ?_⟩
  · obtain ⟨S,hS,_⟩ := left z hz
    have e := S.fast μ le_rfl f hr
    unfold Slices.read at e
    rw [hS] at e
    exact e
  · obtain ⟨S,hS,_⟩ := right w hw
    have e := S.fast μ le_rfl f hr
    unfold Slices.read at e
    rw [hS] at e
    exact e
  · obtain ⟨S,hS,_,hm,hk⟩ := right w hw
    have bd (x) := S.broad r (show (r:ℂ) ∈ half from hr) z hz x
    simp only [hS,hm,hk,ofReal_re] at bd
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (f.integrable.norm.const_mul _) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (bd x) (norm_nonneg _)

theorem pair_lift (left : ∀ z ∈ closed, Side (fun u w => W u w z) h m K)
    (right : ∀ w ∈ closed, Side (fun u z => W u w z) h m K)
    (B : SchwartzMap E ℂ → Edge) (V : SchwartzMap E ℂ → ℂ)
    (lim : ∀ x y f, Tendsto (fun r => pairIntegral W μ f r (conj (axis x)) (axis y))
      (𝓝[>] 0) (𝓝 (B f x y)))
    (inside : ∀ f, Tendsto (fun r => pairIntegral W μ f r 1 1) (𝓝[>] 0) (𝓝 (V f)))
    (f : SchwartzMap E ℂ) : Lift (B f) (V f) := by
  let tests := fun k : ℕ => (normal h)^[k] f
  let F := fun (k : ℕ) => pairIntegral W μ (tests k)
  apply lift_jets F (m:=m) (C:=K * ∫ x, ‖tests (m+1) x‖ ∂μ)
    (fun _ hr _ => pair_twin W μ left right _ hr)
  · intro w hw k r hr z hz
    obtain ⟨S,hS,hh,_⟩ := right w hw
    have q : tests (k+1) = normal h (tests k) := Function.iterate_succ_apply' ..
    unfold F
    rw [q]
    simpa only [Slices.read,hS,hh,pairIntegral] using S.derivative μ (tests k) hr hz
  · intro w hw r hr z hz
    obtain ⟨S,hS,_,hm,hk⟩ := right w hw
    simpa only [Slices.read,hS,hm,hk,pairIntegral,F] using S.growth μ (tests (m+1)) hr hz
  · intro x y
    exact ⟨fun k => B (tests k) x y,rfl,fun _ => lim x y _⟩
  · exact ⟨fun k => V (tests k),rfl,fun _ => inside _⟩

end YMMassGap.Shift.Wave
