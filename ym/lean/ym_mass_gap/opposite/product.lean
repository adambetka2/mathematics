module

public import ym_mass_gap.opposite.coordinates

/-! A microscopic bound with a sum of squares over links. Each outcome
must respect link exchanges, as for product masks. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
open MeasureTheory Real
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
open scoped Classical
variable {G V I : Type} [Group G] [TopologicalSpace G] [Fintype V] [Fintype I]
  {A : Action G} {s : Fin 3 → V → V} {t : ℕ}

def StepClose (A : Action G) (s : Fin 3 → V → V) (x x' : Slice G V) (d : ℝ) :=
  ∀ y g, |stepEnergy A s x y g - stepEnergy A s x' y g| ≤ d

structure ProductMesh (A : Action G) (s : Fin 3 → V → V)
    (I : Type) [Fintype I] (d : V × Fin 3 → ℝ) where
  obs : Observation (Slice G V) I
  exchange : ∀ i j x y, obs.mask i (replaceOn {j} x y) * obs.mask i (replaceOn {j} y x)
    = obs.mask i x * obs.mask i y
  near : ∀ i j x y, 0 < obs.mask i x → 0 < obs.mask i y →
    StepClose A s (replaceOn {j} x y) x (d j)

variable [IsTopologicalGroup G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (ν : Measure G) [IsProbabilityMeasure ν]
  [ν.IsOpenPosMeasure] [ν.IsInvInvariant] {d : V × Fin 3 → ℝ}

omit [ν.IsInvInvariant] in
theorem close_slab {x x' : Slice G V} {b : ℝ} (h : StepClose A s x x' b) (y : Slice G V) :
    slab A ν s t x y ≤ exp b * slab A ν s t x' y := by
  refine extend_row (links ν _) (kern_cont A s) (kern_pos A s) ?_ (t-1) y
  intro z
  unfold kern
  rw [← integral_const_mul]
  have c (w : Slice G V) : Continuous (fun g => exp (-stepEnergy A s w z g)) :=
    (step_cont A s continuous_const continuous_const continuous_id).neg.rexp
  apply integral_mono (ci (c _)) (ci ((c _).const_mul _))
  intro g
  dsimp
  rw [← exp_add,exp_le_exp]
  linarith only [(abs_le.mp (h z g)).1]

theorem amplitudes {x x' y y' : Slice G V} {b : ℝ} (ht : 0 < t)
    (a : StepClose A s x x' b) (c : StepClose A s y y' b) :
    let K := slab A ν s t
    let μ := links ν (V × Fin 3)
    joint μ K (x,y) ≤ exp (2*b) * joint μ K (x',y') ∧
    independent μ K (x,y) ≤ exp (2*b) * independent μ K (x',y') := by
  have gl := slab_gluing (ν := ν) A s
  have u := close_slab (t := t) ν a
  have v := close_slab (t := t) ν c
  simp only [joint,independent,two_mul,exp_add,← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    apply (u y).trans
    rw [mul_assoc,gl.sym t ht x' y,gl.sym t ht x' y']
    exact mul_le_mul_of_nonneg_left (v x') (exp_pos _).le
  · apply div_le_div_of_nonneg_right _ (by unfold hs; exact integral_nonneg fun _ => dot_nn _ _)
    rw [mul_mul_mul_comm (exp b) (exp b)]
    exact mul_le_mul (root_le _ (gl.cont t ht) (gl.pos t ht) (exp_pos _).le u)
      (root_le _ (gl.cont t ht) (gl.pos t ht) (exp_pos _).le v)
      (sqrt_nonneg _) (mul_nonneg (exp_pos _).le (sqrt_nonneg _))

variable (M : ProductMesh A s I d)

include M in
theorem exchange_bound (ht : 0 < t) (i : I × I) (j : V × Fin 3)
    (p : Ends G (V × Fin 3) × Ends G (V × Fin 3)) :
    let K := slab A ν s t
    let μ := links ν (V × Fin 3)
    let F := Switches.pair (masked (twins M.obs) i (joint μ K))
      (masked (twins M.obs) i (independent μ K))
    F (flip {j} p) ≤ exp (4*d j) * F p := by
  let K := slab A ν s t
  let μ := links ν (V × Fin 3)
  let w := fun q : Ends G (V × Fin 3) × Ends G (V × Fin 3) =>
    √((twins M.obs).mask i q.1) * √((twins M.obs).mask i q.2)
  have eq : w (flip {j} p) = w p := by
    unfold w
    rw [← sqrt_mul ((twins M.obs).nn _ _),← sqrt_mul ((twins M.obs).nn _ _)]
    dsimp only [twins,flip]
    rw [mul_mul_mul_comm,M.exchange,M.exchange,mul_mul_mul_comm]
  dsimp only [Switches.pair,masked]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√((twins M.obs).mask i p.1))]
  change w (flip {j} p) * _ ≤ _ * (w p * _)
  rw [eq]
  rcases (show 0 ≤ w p by unfold w; positivity).eq_or_lt with hz | hw
  · rw [← hz,zero_mul,zero_mul,mul_zero]
  have r := (sqrt_pos.mp (pos_of_mul_pos_left hw (sqrt_nonneg _)))
  have l := (sqrt_pos.mp (pos_of_mul_pos_right hw (sqrt_nonneg _)))
  change 0 < M.obs.mask i.1 p.1.1 * M.obs.mask i.2 p.1.2 at r
  change 0 < M.obs.mask i.1 p.2.1 * M.obs.mask i.2 p.2.2 at l
  have a := pos_of_mul_pos_left r (M.obs.nn _ _)
  have b := pos_of_mul_pos_right r (M.obs.nn _ _)
  have c := pos_of_mul_pos_left l (M.obs.nn _ _)
  have e := pos_of_mul_pos_right l (M.obs.nn _ _)
  have ac := (amplitudes ν ht (M.near _ j _ _ a c) (M.near _ j _ _ b e)).1
  have ca := (amplitudes ν ht (M.near _ j _ _ c a) (M.near _ j _ _ e b)).2
  rw [mul_left_comm (exp _), show 4*d j = 2*d j + 2*d j by ring,exp_add,
    mul_mul_mul_comm (exp _) (exp _)]
  apply mul_le_mul_of_nonneg_left _ hw.le
  exact mul_le_mul ac ca
    (div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
      (integral_nonneg fun _ => dot_nn _ _))
    (mul_nonneg (exp_pos _).le (div_nonneg ((slab_gluing (ν := ν) A s).pos _ ht _ _).le
      (sqrt_nonneg _)))

omit [Group G] [TopologicalSpace G] [Fintype V] [Fintype I] [IsTopologicalGroup G]
    [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [IsProbabilityMeasure ν] [ν.IsOpenPosMeasure] [ν.IsInvInvariant] in
private theorem contrast {x y a : ℝ} (u : x ≤ a*y) (v : y ≤ a*x)
    (hx : 0 ≤ x) (hy : 0 ≤ y) : (x-y)^2 ≤ (a-1)^2 * (x*x) := by
  rcases le_total x y with h | h
  · have l := pow_le_pow_left₀ (sub_nonneg.mpr h) (show y-x ≤ (a-1)*x by linarith) 2
    rw [mul_pow] at l
    linarith only [l]
  · have l := residual hx hy (e:=a-1) (by linarith) (by linarith)
    exact l.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hx) (sq_nonneg _))

variable [ν.IsMulLeftInvariant]

theorem product_bound (M : ProductMesh A s I d) (ht : 0 < t) :
    let K := slab A ν s t
    let μ := links ν (V × Fin 3)
    1 - affinity μ K ≤ (twins M.obs).visible (μ.prod μ) (joint μ K) (independent μ K) +
      (∑ j, (exp (4*d j)-1)^2)/2 := by
  let K := slab A ν s t
  let μ := links ν (V × Fin 3)
  have gl := slab_gluing (ν := ν) A s
  have hc := gl.cont t ht
  have hk := gl.pos t ht
  obtain ⟨_,l,hl,lev⟩ := gl.levels
  have hp : 0 < hs μ K := (pow_pos (pow_pos hl t) 2).trans_le (lev t ht).lower
  have f (p) : 0 ≤ joint μ K p := div_nonneg (hk _ _).le (sqrt_nonneg _)
  have g (p) : 0 ≤ independent μ K p :=
    div_nonneg (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)) hp.le
  dsimp only
  rw [← affinity_dot hc]
  apply coordinate_bound (twins M.obs) (linkSwitches ν _) (joint_cont hc)
    (independent_cont hc) (joint_norm hc hp) (independent_norm hp)
    (fun p => mul_nonneg (f p) (g p)) (e := fun j => exp (4*d j)-1)
  intro i j p
  let F := Switches.pair (masked (twins M.obs) i (joint μ K))
    (masked (twins M.obs) i (independent μ K))
  have nn (q) : 0 ≤ F q := mul_nonneg (mul_nonneg (sqrt_nonneg _) (f _))
    (mul_nonneg (sqrt_nonneg _) (g _))
  have h : F (flip {j} (flip {j} p)) ≤ exp (4*d j) * F (flip {j} p) :=
    exchange_bound ν M ht i j _
  rw [flip_twice] at h
  exact contrast h (exchange_bound ν M ht i j p) (nn _) (nn _)

end YMMassGap.Opposite
