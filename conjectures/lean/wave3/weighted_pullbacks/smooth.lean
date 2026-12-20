module
public import wave3.weighted_pullbacks.proof
public import wave3.jet_dimension.smooth
@[expose] public section
noncomputable section
namespace Wave3.Pullbacks
open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring
open Wave3.JetDimension (total product)
variable {a d n k : ℕ} (c : Assignment a d) {O : Set (Space n)} {p : O}
  {W : Fin a → O → ℝ} {Z : Fin d → O → ℝ}

lemma row_field (hO : IsOpen O) (hw : ∀ i, Smooth p (W i)) (hz : ∀ j, Smooth p (Z j))
    (t : SymSlotP n 2) :
    ScalarField (calculus p) (fun x => rows c (liftAll p W x) (liftAll p Z x) t) := by
  unfold rows
  apply total hO
  intro r
  have hr := lift_regular (hz r) hO
  cases h : c r with
  | none => exact product hO (hr.delta _) (hr.delta _)
  | some i => exact product hO (lift_regular (hw i) hO) (product hO (hr.delta _) (hr.delta _))

def metric (p : O) (W : Fin a → O → ℝ) (Z : Fin d → O → ℝ) (x : O) (t : SymSlotP n 2) :=
  ∑ r, (match c r with | none => 1 | some i => W i x) *
    (partialD p (repT t 0) (Z r) x * partialD p (repT t 1) (Z r) x)

lemma value (hO : IsOpen O) (hw : ∀ i, Smooth p (W i)) (hz : ∀ j, Smooth p (Z j)) (x : O) (t : SymSlotP n 2) :
    rows c (liftAll p W x) (liftAll p Z x) t 0 = metric c p W Z x t := by
  have one (i : Fin n) (r : Fin d) : delta i (liftAll p Z x r) 0 = partialD p i (Z r) x := by
    have e := lift_word (hz r) hO [i] x
    rw [order_cons,show order ([] : List (Fin n)) = 0 by funext j; simp [order]] at e
    exact e
  unfold rows metric
  apply Finset.sum_congr rfl
  intro r _
  cases h : c r <;> simp only [term,times_zero,one,one_mul]
  congr 1
  exact lift_zero (hw _) hO x

def actual (p x : O) (k : ℕ) (W : Fin a → O → ℝ) (Z : Fin d → O → ℝ) : Data n k :=
  fun i => lift p (fun y => metric c p W Z y i.1) x (coord i.2)

theorem prolongation (hO : IsOpen O) (hw : ∀ i, Smooth p (W i)) (hz : ∀ j, Smooth p (Z j))
    (x : O) (k : ℕ) :
    actual c p x k W Z = observe c n k (liftAll p W x,liftAll p Z x) := by
  have h : Holonomic (calculus p) (fun y => rows c (liftAll p W y) (liftAll p Z y)) :=
    ⟨fun t => (row_field c hO hw hz t).good,fun i t => (row_field c hO hw hz t).deriv i⟩
  funext ⟨t,b⟩
  have e := test_word h t (word_exists (coord b)).choose
  rw [show order (word_exists (coord b)).choose = coord b from
    funext (word_exists (coord b)).choose_spec] at e
  simp_rw [value c hO hw hz] at e
  exact congrFun e x

abbrev Fields (p : O) (r : ℕ) := {u : Fin r → O → ℝ // ∀ j, Smooth p (u j)}

theorem smooth_bound (hO : IsOpen O) (p x : O) (hk : (a+d+1)*n*2 < k)
    (hi : (interior (Set.range (fun u : Fields p a × Fields p d =>
      actual c p x k u.1.val u.2.val))).Nonempty) : symDim n 2 ≤ a+d := by
  apply gromov75 a d n k c hk
  apply hi.mono
  apply interior_mono
  rintro _ ⟨u,rfl⟩
  exact ⟨_,(prolongation c hO u.1.property u.2.property x k).symm⟩

theorem square_bound (hO : IsOpen O) (p x : O) (hk : (a+d+1)*n*2 < k)
    (hi : (interior (Set.range (fun u : Fields p a × Fields p d =>
      actual c p x k (fun i y => u.1.val i y ^ 2) u.2.val))).Nonempty) : symDim n 2 ≤ a+d := by
  apply smooth_bound c hO p x hk
  apply hi.mono
  apply interior_mono
  rintro _ ⟨u,rfl⟩
  exact ⟨(⟨fun i y => u.1.val i y ^ 2,fun i y => (u.1.property i y).pow 2⟩,u.2),rfl⟩
end Wave3.Pullbacks
