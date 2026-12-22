module

public import Gromov.Quantum.ThermalScale.Center
public import Gromov.Quantum.ThermalScale.Crossing

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open YMMassGap MeasureTheory Filter Topology Set
namespace Gromov.Quantum.ThermalScale

abbrev Interior (n r : ℕ) :=
  ((Fin r × Edge n) → SU2) × ((Fin (r+1) × Vertex n) → SU2)

variable {n r : ℕ}

def timeLink (u : Interior n r) : Gauge n := fun p => u.2 (0,p)
def middle (u : Interior n (r+1)) : Space n := fun e => u.1 (0,e)
def rest (u : Interior n (r+1)) : Interior n r :=
  (fun e => u.1 (e.1.succ,e.2), fun e => u.2 (e.1.succ,e.2))

def flipInterior (a : Fin 3) (u : Interior n r) : Interior n r :=
  (fun e => sign a e.2 * u.1 e, u.2)

variable [NeZero n]

def action : (r : ℕ) → Space n → Space n → Interior n r → ℝ
  | 0, x, y, u => step x y (timeLink u)
  | r+1, x, y, u => step x (middle u) (timeLink u) + action r (middle u) y (rest u)

theorem action_nn (r : ℕ) (x y : Space n) (u : Interior n r) : 0 ≤ action r x y u := by
  induction r generalizing x with
  | zero => exact step_nonneg x y (timeLink u)
  | succ r ih => exact add_nonneg (step_nonneg _ _ _) (ih _ _)

theorem action_id (r : ℕ) : action r (1 : Space n) 1 1 = 0 := by
  induction r with
  | zero => exact step_identity
  | succ r ih => exact (congrArg₂ (· + ·) (step_identity (n := n)) ih).trans (zero_add _)

theorem action_zero (r : ℕ) {x y : Space n} {u : Interior n r}
    (h : action r x y u = 0) : Flat x ∧ Rel x y := by
  induction r generalizing x with
  | zero => exact step_zero (g := timeLink u) h
  | succ r ih =>
    rw [action] at h
    obtain ⟨e,f⟩ := (add_eq_zero_iff_of_nonneg (step_nonneg _ _ _) (action_nn _ _ _ _)).mp h
    exact ⟨(step_zero e).1,rel_trans (step_zero e).2 (ih f).2⟩

theorem action_flip (r : ℕ) (a : Fin 3) (x y : Space n) (u : Interior n r) :
    action r (twist a x) (twist a y) (flipInterior a u) = action r x y u := by
  induction r generalizing x with
  | zero => exact step_twist a x y (timeLink u)
  | succ r ih =>
    exact congrArg₂ (· + ·) (step_twist a x (middle u) (timeLink u)) (ih (middle u) (rest u))

theorem action_cont (r : ℕ) : Regular (action (n := n) r) := by
  have hc : Regular (step (n := n)) := step_cont
  induction r with
  | zero =>
    unfold Regular
    simp only [action]
    refine hc.cost continuous_fst (continuous_fst.comp continuous_snd) ?_
    unfold timeLink
    fun_prop
  | succ r ih =>
    unfold Regular
    simp only [action]
    refine Continuous.add (hc.cost ?_ ?_ ?_) (ih.cost ?_ ?_ ?_)
    all_goals
      try unfold middle
      try unfold rest
      try unfold timeLink
      fun_prop

theorem joined_rel (r : ℕ) {x y : Space n} (j : Joined (action r) x y) :
    Flat x ∧ Rel x y := by
  obtain ⟨z,u,v,hu,hv⟩ := j
  have a := action_zero r hu
  have b := action_zero r hv
  exact ⟨a.1,rel_trans a.2 (rel_reverse b.2)⟩

theorem no_three (r : ℕ) (x y : Space n)
    (j : Joined (action r) x y) (f : Joined (action r) (twist 0 x) y)
    (g : Joined (action r) (twist 1 x) y) : False := by
  obtain ⟨hx,hr⟩ := joined_rel r j
  exact incompatible hx (rel_trans (joined_rel r f).2 (rel_reverse hr))
    (rel_trans (joined_rel r g).2 (rel_reverse hr))

abbrev outside (n : ℕ) [NeZero n] : Measure (Space n) := piHaar (Edge n)

abbrev inside (n r : ℕ) [NeZero n] : Measure (Interior n r) :=
  (piHaar (Fin r × Edge n)).prod (piHaar (Fin (r+1) × Vertex n))

omit [NeZero n] in
theorem preserve {ι : Type} [Fintype ι] (a : ι → SU2) :
    MeasurePreserving (fun x i => a i * x i) (piHaar ι) (piHaar ι) := by
  have h : (fun x i => a i * x i) = ⇑(piMulEquiv a 1) := by
    funext x i
    change a i * x i = a i * x i * 1
    rw [mul_one]
  rw [h]
  exact measurePreserving_piHaar_mul _ _

theorem preserve_twist (a : Fin 3) :
    MeasurePreserving (twist a) (outside n) (outside n) :=
  preserve (sign a)

theorem preserve_inside (a : Fin 3) :
    MeasurePreserving (flipInterior a) (inside n r) (inside n r) :=
  (preserve (fun e : Fin r × Edge n => sign a e.2)).prod (MeasurePreserving.id _)

theorem diag (r : ℕ) (a : Fin 3) (b : ℝ) (x : Space n) :
    gram (outside n) (inside n r) (action r) b (twist a x) (twist a x) =
    gram (outside n) (inside n r) (action r) b x x :=
  (action_cont r).flip b (preserve_twist a) (preserve_inside a) (action_flip r a) x

def Z (n r : ℕ) [NeZero n] := short (outside n) (inside n r) (action r)
def Z₂ (n r : ℕ) [NeZero n] := long (outside n) (inside n r) (action r)

local instance haar_open (ι : Type) [Fintype ι] : (piHaar ι).IsOpenPosMeasure := by
  unfold piHaar
  infer_instance

theorem wilson_tune (n r : ℕ) [NeZero n] {q : ℝ}
    (low : 2/3 < q) (high : q < 1) :
    ∃ b > 0, Z₂ n r b = q * Z n r b ^ 2 :=
  crossing (action_cont r) (action_nn r) (action_id (n := n) r)
    (twist_cont 0) (twist_cont 1) (preserve_twist 0) (preserve_twist 1)
    (diag r 0) (diag r 1) (no_three r) low high

theorem partition_pos (n r : ℕ) [NeZero n] (b : ℝ) : 0 < Z n r b :=
  (action_cont r).short_pos b

theorem wilson_defect (n r : ℕ) [NeZero n] {d : ℝ} (hd : 0 < d) (hu : d < 1/3) :
    ∃ b > 0, 2 * Real.log (Z n r b) - Real.log (Z₂ n r b) = d := by
  obtain ⟨b,hb,hq⟩ := wilson_tune n r (q := Real.exp (-d))
    (by linarith [Real.add_one_le_exp (-d)]) (Real.exp_lt_one_iff.mpr (by linarith))
  have hz := partition_pos n r b
  refine ⟨b,hb,?_⟩
  rw [hq,Real.log_mul (Real.exp_pos _).ne' (pow_pos hz _).ne',Real.log_exp, Real.log_pow]
  push_cast
  ring

end Gromov.Quantum.ThermalScale
