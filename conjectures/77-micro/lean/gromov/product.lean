module

public import gromov.tests

@[expose] public section

/-! Unnormalized jets. Multiplication is defined by the iterated Leibniz rule.
A permutation proof avoids choosing an ordering of the source coordinates. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Jets

abbrev Scalar (n : ℕ) (K : Type) := MI n → K
variable {n : ℕ} {K : Type} [Field K]

def delta (i : Fin n) (f : Scalar n K) : Scalar n K := fun a => f (a + unitMI i)

omit [Field K] in
lemma delta_comm (i j : Fin n) (z : Scalar n K) :
    delta i (delta j z) = delta j (delta i z) := by
  funext a
  exact congrArg z (add_right_comm _ _ _)

def wordMul : List (Fin n) → Scalar n K → Scalar n K → K
  | [], f, z => f 0 * z 0
  | i :: l, f, z => wordMul l (delta i f) z + wordMul l f (delta i z)

lemma word_invariant {l m : List (Fin n)} (h : l.Perm m) (f z : Scalar n K) :
    wordMul l f z = wordMul m f z := by
  induction h generalizing f z with
  | nil => rfl
  | cons i _ ih => simp only [wordMul, ih]
  | swap i j l =>
    simp only [wordMul, delta_comm i j]
    ac_rfl
  | trans _ _ ih ih' => exact (ih f z).trans (ih' f z)

theorem word_exists (a : MI n) : ∃ l : List (Fin n), ∀ i, l.count i = a i := by
  induction a using mi_induction with
  | base => exact ⟨[], by simp⟩
  | step a i ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨i :: l, fun j => ?_⟩
    by_cases h : i = j
    · subst j; simp [hl, unitMI]
    · simp [hl, unitMI, h, Ne.symm h]

def times (f z : Scalar n K) (a : MI n) : K :=
  wordMul (word_exists a).choose f z

lemma times_word (f z : Scalar n K) (a : MI n) (l : List (Fin n))
    (h : ∀ i, l.count i = a i) : times f z a = wordMul l f z :=
  word_invariant (List.perm_iff_count.mpr fun i => ((word_exists a).choose_spec i).trans
    (h i).symm) f z

@[simp] theorem times_zero (f z : Scalar n K) : times f z 0 = f 0 * z 0 := by
  rw [times_word f z 0 [] (by simp)]
  rfl

theorem times_next (f z : Scalar n K) (a : MI n) (i : Fin n) :
    times f z (a + unitMI i) = times (delta i f) z a + times f (delta i z) a := by
  rw [times_word f z _ (i :: (word_exists a).choose) (by
    intro j
    by_cases h : i = j
    · subst j; simp [(word_exists a).choose_spec, unitMI]
    · simp [(word_exists a).choose_spec, unitMI, h, Ne.symm h])]
  rfl

lemma times_add (f z y : Scalar n K) (a : MI n) :
    times f (z+y) a = times f z a + times f y a := by
  induction a using mi_induction generalizing f z y with
  | base => simp [mul_add]
  | step a i ih =>
    have e : delta i (z+y) = delta i z + delta i y := rfl
    simp only [times_next, e, ih]
    ac_rfl

lemma times_scale (f z : Scalar n K) (c : K) (a : MI n) :
    times f (c • z) a = c * times f z a := by
  induction a using mi_induction generalizing f z with
  | base => simp [mul_left_comm]
  | step a i ih =>
    have e : delta i (c • z) = c • delta i z := rfl
    simp only [times_next, e, ih, mul_add]

lemma times_local (f z : Scalar n K) (a : MI n) (h : ∀ b, b ≤ a → z b = 0) :
    times f z a = 0 := by
  induction a using mi_induction generalizing f z with
  | base => simp [h _ le_rfl]
  | step a i ih =>
    rw [times_next, ih (delta i f) z, ih f (delta i z), add_zero]
    · intro b hb
      exact h (b + unitMI i) fun j => Nat.add_le_add_right (hb j) _
    · intro b hb
      exact h b fun j => (hb j).trans (Nat.le_add_right _ _)

variable {U : Type} {C : Calculus n U K}

structure ScalarField (C : Calculus n U K) (f : U → Scalar n K) : Prop where
  good : ∀ a, C.good (fun y => f y a)
  deriv : ∀ i a x, C.d i (fun y => f y a) x = f x (a + unitMI i)

variable {f z : U → Scalar n K}

lemma ScalarField.delta (hf : ScalarField C f) (j : Fin n) :
    ScalarField C (fun y => Jets.delta j (f y)) := by
  refine ⟨fun a => hf.good _, ?_⟩
  intro i a x
  unfold Jets.delta
  rw [hf.deriv, add_right_comm]

def defect (C : Calculus n U K) (j : Fin n) (z : U → Scalar n K)
    (x : U) (a : MI n) : K :=
  C.d j (fun y => z y a) x - z x (a + unitMI j)

theorem regular_product (E : Coordinates C) (hf : ScalarField C f)
    (hz : ∀ a, C.good (fun y => z y a)) (a : MI n) :
    C.good (fun y => times (f y) (z y) a) := by
  induction a using mi_induction generalizing f z with
  | base =>
    simp only [times_zero]
    exact E.good_mul _ _ (hf.good _) (hz _)
  | step a i ih =>
    simp only [times_next]
    exact E.good_add _ _ (ih (hf.delta i) hz)
      (ih (z := fun y => delta i (z y)) hf (fun _ => hz _))

theorem defect_product (E : Coordinates C) (hf : ScalarField C f)
    (hz : ∀ a, C.good (fun y => z y a)) (j : Fin n) (x : U) (a : MI n) :
    defect C j (fun y => times (f y) (z y)) x a = times (f x) (defect C j z x) a := by
  induction a using mi_induction generalizing f z with
  | base =>
    unfold defect
    simp only [times_next, times_zero, delta]
    rw [E.product _ _ _ (hf.good _) (hz _), hf.deriv]
    ring
  | step a i ih =>
    have hz' : ∀ a, C.good (fun y => delta i (z y) a) := fun _ => hz _
    have eq : delta i (defect C j z x) = defect C j (fun y => delta i (z y)) x := by
      funext b
      unfold delta defect
      rw [add_right_comm b]
    have h₁ := ih (hf.delta i) hz
    have h₂ := ih hf hz'
    unfold defect at h₁ h₂
    rw [times_next (f x) (defect C j z x), eq]
    unfold defect
    rw [← h₁, ← h₂, add_right_comm a (unitMI i)]
    simp only [times_next]
    rw [E.sum _ _ _ (regular_product E (hf.delta i) hz a) (regular_product E hf hz' a)]
    ring

end Gromov.Jets
end
