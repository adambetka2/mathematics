module
public import wave3.center_symmetry.statement
public import wave3.center_symmetry.geometry
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology

lemma line_cont (t n : ℕ) : Continuous (line t n) := by
  induction n with
  | zero => simp only [show line t 0 = fun _ => 1 by rfl]; exact continuous_const
  | succ n ih => exact ih.mul (continuous_apply _)

def component (t n : ℕ) (i : Fin 4) (U : ConfigZ4) := (line t n U).val i

lemma component_cont (t n : ℕ) (i : Fin 4) : Continuous (component t n i) :=
  (continuous_su2_coord i).comp (line_cont t n)

lemma line_local (n : ℕ) : Local 0 n (line 0 n) := by
  induction n with
  | zero => intro U V _; rfl
  | succ n ih =>
    intro U V h
    have q : ∀ l, strip 0 n l → U l = V l := by
      intro l hl
      apply h
      unfold strip at *
      by_cases e : l.2 = 3 <;> simp [e] at * <;> constructor <;> omega
    rw [line,line,ih U V q,Nat.zero_add,h (vertical n) (by simp [strip,vertical,time])]

lemma component_local (n : ℕ) (i : Fin 4) : Local 0 n (component 0 n i) := by
  intro U V h
  unfold component
  rw [line_local n U V h]

lemma line_shift (t n : ℕ) (U : ConfigZ4) : line 0 n (shift t U) = line t n U := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [line,line,ih]
    simp [shift,vertical,time,add_comm]

lemma line_flip {n : ℕ} (hn : 1 ≤ n) (U : ConfigZ4) :
    line 0 n (flip U) = minus * line 0 n U := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      simp [line,flip,vertical,time]
    rw [line,line,ih (by omega),mul_assoc]
    simp [flip,vertical,time,h]

lemma odd_component {n : ℕ} (hn : 1 ≤ n) (i : Fin 4) :
    component 0 n i ∘ flip = -component 0 n i := by
  funext U
  simp only [Function.comp_apply,component,line_flip hn,Pi.neg_apply]
  change SU2.qmul minus.val (line 0 n U).val i = _
  fin_cases i <;> simp [SU2.qmul,minus]

lemma mean_cont {f : Obs} (h : Continuous f) : Continuous (fun μ : Law => mean μ f) :=
  ProbabilityMeasure.continuous_integral_of_continuous_of_compactSpace h

lemma symmetric_zero {N : ℕ} {S : Spec N} (hn : 1 ≤ N) (hs : Unbroken S)
    {δ μ} (h : SlabGibbs S δ μ) (i : Fin 4) : mean μ (component 0 N i) = 0 := by
  have he := hs δ μ h _ (component_cont 0 N i)
  simp only [odd_component hn,mean,Pi.neg_apply,integral_neg] at he
  unfold mean
  linarith
end Wave3.Center
