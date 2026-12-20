module

public import ym_mass_gap.shift.wilson
public import ym_mass_gap.shift.interpolate

/-!
# Cutoff-by-cutoff Wilson kernels and their nested limits

In this version there is no spectral matching at finite cutoff. The
local input consists solely of reflected periodic correlators of a
translated difference and bounds on ordinary unshifted copies.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Filter
open YMMassGap.RigidityStep YMMassGap.Torus

namespace YMMassGap.Shift

abbrev Grid (t : ℕ) := Cube (2*t) (2*t) (2*t)

abbrev Surface (G : Type) (t : ℕ) := Torus.Slice G (Grid t)

abbrev spatial (t : ℕ) := shift₃ (2*t) (2*t) (2*t)

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsInvInvariant] [ν.IsOpenPosMeasure]
  (A : Action G)

abbrev slices (t : ℕ) := links ν (Grid t × Fin 3)

def emptySheet (t n : ℕ) : Sheet (Surface G t) :=
  ⟨fun p => slab A ν (spatial t) n p.1 p.2, iter_cont (kern_cont A (spatial t)) (n-1)⟩

def stack (t h : ℕ) : Stack (slices ν t) where
  s := ⟨⟨move (roll (2*t) (2*t) (2*t) h), move_cont _⟩, move_preserving _⟩
  P := emptySheet ν A t
  sym n hn := by
    ext ⟨x,y⟩
    exact (slab_gluing (ν:=ν) A (spatial t)).sym n hn y x
  slide n _ := slab_move _ (roll_commute _ _ _ h) A n
  join m n hm hn := by
    ext ⟨x,y⟩
    have d := slab_gluing (ν:=ν) A (spatial t)
    change (∫ z, slab A ν (spatial t) m x z * slab A ν (spatial t) n z y ∂slices ν t) =
      slab A ν (spatial t) (m+n) x y
    rw [d.join _ _ hm hn]
    exact integral_congr_ae (Eventually.of_forall fun z => by
      change slab A ν (spatial t) m x z * slab A ν (spatial t) n z y =
        slab A ν (spatial t) n y z * slab A ν (spatial t) m x z
      rw [d.sym n hn z y, mul_comm])

theorem stack_Z {t : ℕ} (ht : 0 < t) (h : ℕ) :
    0 < (stack ν A t h).Z t := by
  obtain ⟨_,_,_,d⟩ := (slab_gluing (ν:=ν) A (spatial t)).levels
  unfold Stack.Z
  rw [Sheet.size_eq]
  exact (pow_pos (d t ht).lp 2).trans_le (d t ht).lower

theorem stack_defect (t h : ℕ) :
    defect A ν t h = (stack ν A t h).loss t / (stack ν A t h).Z t := by
  unfold Stack.loss Stack.Z
  rw [Sheet.size_eq, Sheet.size_eq]
  unfold defect drift
  congr 1
  unfold hs Gromov.Quantum.ThermalScale.dot
  refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae
    (Eventually.of_forall fun y => ?_))
  let P := slab A ν (spatial t) t
  let S := move (G:=G) (roll (2*t) (2*t) (2*t) h)
  change (P x y - P (S x) y) * (P x y - P (S x) y) =
    (P (S x) y - P x y) * (P (S x) y - P x y)
  ring

/-- t counts pairs of links. 'shift' counts single links. All lengths
and couplings may depend on the period index and mesh. -/
structure Run (G : Type) [Group G] [TopologicalSpace G] where
  R : ℕ → ℝ
  t : ℕ → ℕ → ℕ
  shift : ℕ → ℕ → ℕ
  action : ℕ → ℕ → Action G
  tp : ∀ p N, 0 < t p N

namespace Run

variable (b : Run G)

def cost (p N : ℕ) := defect (b.action p N) ν (b.t p N) (b.shift p N)

def Q (p N : ℕ) := stack ν (b.action p N) (b.t p N) (b.shift p N)

/-- The actual two-link spacing. -/
def step (p N : ℕ) := b.R p / b.t p N

/-- Each complex word contributes two real squares. The same compact
kernel and same physical box are used for every reading. -/
def Samples (k : ℕ) (u : ℕ → ℝ) :=
  ∃ C : ℝ, ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ p in atTop, ∀ᶠ N in atTop,
    ∃ (i j w : ℕ) (B B' : Sheet (Surface G (b.t p N))),
      i+j+w+2 = b.t p N ∧ 0 < b.R p ∧ (n:ℝ) ≤ b.step p N*i ∧ (n:ℝ) ≤ b.step p N*j ∧
      (b.Q ν p N).Local (b.t p N) w k C B ∧ (b.Q ν p N).Local (b.t p N) w k C B' ∧
      |u n - ((b.Q ν p N).reading (b.t p N) B i j +
              (b.Q ν p N).reading (b.t p N) B' i j)| ≤ ε

variable {ν b} {γ : ℝ} {k : ℕ} {u : ℕ → ℝ}

theorem Samples.bounded (h : b.Samples ν k u) (hp : 0 ≤ γ) (p : Pass b.R (b.cost ν) γ) :
    ∃ M, ∀ n : ℕ, exp (rate γ k * n) * u n ≤ M := by
  obtain ⟨C,c⟩ := h
  obtain ⟨A,a⟩ := p
  let M := max 0 (max A (4*C))
  have hm : 0 ≤ M := le_max_left _ _
  have ha : A ≤ M := le_max_of_le_right (le_max_left _ _)
  have hc : 4*C ≤ M := le_max_of_le_right (le_max_right _ _)
  refine ⟨8*M, fun n => ?_⟩
  let e := exp (rate γ k * n)
  have he : 0 < e := exp_pos _
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨p,hp',hC⟩ := (a.and_eventually (c n (ε/e) (div_pos hε he))).exists
  obtain ⟨N,hN,i,j,w,B,B',len,hr,hi,hj,h₁,h₂,hu⟩ := (hp'.and_eventually hC).exists
  let t := b.t p N
  let q := b.Q ν p N
  have ht := b.tp p N
  have hz : 0 < q.Z t := stack_Z ν (b.action p N) ht (b.shift p N)
  have test : exp (γ*b.R p) * q.loss t ≤ M * q.Z t := by
    rw [← div_le_iff₀ hz, mul_div_assoc]
    unfold cost at hN
    rw [stack_defect] at hN
    exact hN.trans ha
  have hstep : 0 ≤ b.step p N := div_nonneg hr.le (Nat.cast_nonneg _)
  have bnd : b.step p N * ↑(i+j) ≤ b.R p := by
    refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : i+j ≤ b.t p N)) hstep).trans ?_
    exact (div_mul_cancel₀ _ (by positivity : (b.t p N:ℝ) ≠ 0)).le
  have v := h₁.estimate len hstep bnd hi hj hz hp hm hc test
  have v' := h₂.estimate len hstep bnd hi hj hz hp hm hc test
  have d := (le_div_iff₀ he).mp (abs_le.mp hu).2
  unfold e at d
  linarith only [v,v',d]

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] {α : Measure A}
    [α.IsOpenPosMeasure] {ρ : A → Measure ℝ}

theorem Samples.exclusion (h : b.Samples ν k (mix α ρ))
    (hf : Family α ρ) (hp : 0 ≤ γ) (p : Pass b.R (b.cost ν) γ) (a : A) :
    ρ a (Set.Iio (rate γ k)) = 0 := by
  have := hf.finite
  let v := fun n a => tilt (ρ a) (rate γ k) n
  obtain ⟨M,hM⟩ := h.bounded hp p
  have hv (n) : (∫ a, v n a ∂α) ≤ M := by
    unfold v tilt
    rw [integral_const_mul]
    exact hM n
  exact no_low (hf.nonneg a) (bounded_phases (u:=v)
    (fun n => (hf.integ n).const_mul _) (fun n => continuous_const.mul (hf.cont n))
    (fun i => convex (hf.nonneg i) _) hv a)

end Run

end YMMassGap.Shift
