import ShiftHierarchy

/-!
# An interface with identities of finite words as input

All endpoint bounds and averaged convergence are deduced from the
published limit, once the finite change of variables and the analytic
identification of positive-time vectors are supplied.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson MeasureTheory Filter Set
open scoped Topology
open YMMassGap.Shift.Sheet

namespace YMMassGap.Shift.OpenAI

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {q : ℕ → ℕ} {B : Maxwell.Reference g} {lat : WilsonData B C}
    {F : PeriodPointTable C}

abbrev ticks (C : WilsonFamily g) (q : ℕ → ℕ) (u : ℕ × ℕ) := half C (q u.1) u.2

abbrev side (C : WilsonFamily g) (q : ℕ → ℕ) (u : ℕ × ℕ) :=
  Surface g.image (ticks C q u)

def slabs (C : WilsonFamily g) (q : ℕ → ℕ) (u : ℕ × ℕ) :=
  stack C.haar (action g (C.beta u.2 (q u.1))) (ticks C q u) (C.denominator u.2).val

theorem norm_pos (he : EvenPeriods C) (q : ℕ → ℕ) (u : ℕ × ℕ) :
    0 < (slabs C q u).Z (ticks C q u) :=
  stack_Z _ _ ((model C he q).tp u.1 u.2) _

/-- A fixed word represented on the actual finite boxes. -/
structure Placed (C : WilsonFamily g) (q : ℕ → ℕ) where
  width : ℕ × ℕ → ℕ
  ker : (u : ℕ × ℕ) → Sheet (side C q u)

namespace Placed
variable (W : Placed C q)

def double : Placed C q where
  width u := 2*W.width u
  ker u := Stack.repeatWord (μ:=slices C.haar _) (W.ker u)

def mirror : Placed C q where
  width := W.width
  ker u := flip (W.ker u)

def pad : Placed C q where
  width u := W.width u + 1
  ker u := glue (slices C.haar _) (W.ker u) ((slabs C q u).P 1)

/-- This identity involves only the original finite moments. It has no
bound or reference to the continuum spectral laws. -/
def closed : Prop :=
  ∃ f : Formula C q, ∀ᶠ u in iterated,
    W.width u < ticks C q u ∧
    size (slices C.haar _) ((slabs C q u).endSheet (ticks C q u) (W.width u) (W.ker u)) /
      (slabs C q u).Z (ticks C q u) = f.finite u

def copies (W : Placed C q) : ℕ → Prop
  | 0 => W.closed
  | k+1 => W.closed ∧ W.double.copies k

def ends (k : ℕ) := W.pad.copies k ∧ W.mirror.pad.copies k

variable {W}

theorem closed.bounded (h : W.closed) (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ u in iterated,
      W.width u < ticks C q u ∧
      size (slices C.haar _) ((slabs C q u).endSheet (ticks C q u) (W.width u) (W.ker u)) ≤
        M * (slabs C q u).Z (ticks C q u) := by
  obtain ⟨f,eq⟩ := h
  filter_upwards [eventually_gt_atTop (f.value T none)] with M hM
  filter_upwards [eq, (f.limit hq fixed lim).eventually (gt_mem_nhds hM)] with u h₁ h₂
  exact ⟨h₁.1,(div_le_iff₀ (norm_pos he q u)).mp (h₁.2.le.trans (le_of_lt h₂))⟩

theorem copies.bounded {k : ℕ} (h : W.copies k) (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ u in iterated,
      (slabs C q u).Copies (ticks C q u) M k (W.width u) (W.ker u) := by
  induction k generalizing W with
  | zero => exact closed.bounded h he hq fixed lim
  | succ k ih =>
    rw [copies] at h
    filter_upwards [h.1.bounded he hq fixed lim,ih h.2] with M h₁ h₂
    filter_upwards [h₁,h₂] with u hu hv
    exact ⟨hu,hv⟩

theorem ends.bounded {k : ℕ} (h : W.ends k) (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T) :
    ∀ᶠ M : ℝ in atTop, ∀ᶠ u in iterated,
      (slabs C q u).Local (ticks C q u) (W.width u) k M (W.ker u) := by
  filter_upwards [h.1.bounded he hq fixed lim,h.2.bounded he hq fixed lim] with M h₁ h₂
  exact h₁.and h₂

end Placed

/-- Glue two real slabs giving the real and imaginary parts of the
same complex insertion. The gap indices may depend on the separation. -/
structure LocalData (C : WilsonFamily g) (q : ℕ → ℕ) (k : ℕ) where
  re : Placed C q
  im : Placed C q
  widths : im.width = re.width
  left : re.ends k
  right : im.ends k
  expr : ℕ → Formula C q
  glue (n : ℕ) : ∀ᶠ u in iterated, ∃ i j : ℕ,
    i+j+re.width u+2 = ticks C q u ∧
    (n:ℝ) ≤ ((C.period (q u.1)).val:ℝ) / ticks C q u * i ∧
    (n:ℝ) ≤ ((C.period (q u.1)).val:ℝ) / ticks C q u * j ∧
    (slabs C q u).reading (ticks C q u) (re.ker u) i j +
      (slabs C q u).reading (ticks C q u) (im.ker u) i j = (expr n).finite u

variable {k : ℕ}

/-- The token identification is an equality at finite cutoff. The
published point limits supply both convergence and the uniform ordinary
moments needed in the shifted estimate. -/
theorem LocalData.samples (W : LocalData C q k) (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T) :
    (model C he q).Samples C.haar k (fun n => (W.expr n).value T none) := by
  obtain ⟨M,hM,hM'⟩ := ((W.left.bounded he hq fixed lim).and
    (W.right.bounded he hq fixed lim)).exists
  refine ⟨M, fun n ε hε => ?_⟩
  have v := Metric.tendsto_nhds.mp ((W.expr n).limit hq fixed lim) ε hε
  have combine {P : ℕ → ℕ → Prop} (d : ∀ᶠ u : ℕ × ℕ in iterated, P u.1 u.2) :
      ∀ᶠ p in atTop, ∀ᶠ N in atTop, P p N :=
    (eventually_curry_iff (p:=fun x : ℕ × ℕ => P x.1 x.2)).mp d
  apply combine
  filter_upwards [hM,hM',W.glue n,v] with u h₁ h₂ r hv
  obtain ⟨i,j,len,hi,hj,e⟩ := r
  rw [W.widths] at h₂
  refine ⟨i,j,W.re.width u,W.re.ker u,W.im.ker u,len,
    Nat.cast_pos.mpr (C.period (q u.1)).pos,hi,hj,h₁,h₂,?_⟩
  rw [dist_comm, Real.dist_eq, ← e] at hv
  exact hv.le

/-- Positive-time identification in each phase. A kernel reading is a
linear combination of separated formulae supplied by LocalData. -/
def Identified (T : Hierarchy C) (q : ℕ → ℕ) (k : ℕ) :=
  ∃ D : Set T.H.carrier, Dense (Submodule.span ℂ D : Set T.H.carrier) ∧
    ∀ u ∈ D, ∃ (W : LocalData C q k) (ρ : T.Character → Measure ℝ),
      (∀ a, IsFiniteMeasure (ρ a)) ∧ (∀ a, ∀ᵐ E ∂ρ a, 0 ≤ E) ∧
      ρ T.selected = (T.theory.energyMomentum.diagonal (diff T.theory 1 u)).map time ∧
      ∀ n a, laplace (ρ a) n = (W.expr n).value T (some a)

theorem Identified.matching (h : Identified T q k) (he : EvenPeriods C) (hq : StrictMono q)
    (fixed : FixedPointReturns C F) (lim : ContinuumLimit lat F q T) :
    Matching T.theory T.phaseMeasure T.selected C he q k := by
  obtain ⟨D,d,t⟩ := h
  have recn := lim.reconstruction
  have := recn.normalized
  refine ⟨D,d,fun u hu => ?_⟩
  obtain ⟨W,ρ,fin,nn,eq,f⟩ := t u hu
  have c (n) : Continuous (fun a => laplace (ρ a) n) := by
    simp_rw [f]
    exact (W.expr n).cont recn
  refine ⟨ρ,⟨fin,nn,fun n => (c n).integrable_of_hasCompactSupport
    (.of_compactSpace _),c⟩,eq,?_⟩
  have e : mix T.phaseMeasure ρ = fun n => (W.expr n).value T none := by
    funext n
    unfold mix
    simp_rw [f]
    exact (W.expr n).mixture recn
  rw [e]
  exact W.samples he hq fixed lim

end YMMassGap.Shift.OpenAI
