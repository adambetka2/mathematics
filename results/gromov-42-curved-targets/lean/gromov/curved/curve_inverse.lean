module

public import gromov.curved.curve_variation

@[expose] public section

/-! Exact inversion everywhere along a curve meeting the open third-order test. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

variable {X : R 1 → R q} {x : R 1} {f : R 1 → ℝ}

def Good (G : R q × R q → R q) (X : R 1 → R q) := ∀ x, d G (state X x) ≠ 0

def output (G : R q × R q → R q) (X : R 1 → R q) (f : R 1 → ℝ) :=
  prime (fun y => f y • Q G (state X y)) + fun y => f y • A G (state X y)

lemma output_smooth (hg : ContDiff ℝ ∞ G) (hx : ContDiff ℝ ∞ X) (hX : Good G X)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (output G X f) := by
  have hQ : ContDiff ℝ ∞ (Q G ∘ state X) :=
    contDiff_iff_contDiffAt.mpr fun x => (smooth_Q hg (hX x)).comp x (state_smooth hx).contDiffAt
  have hA : ContDiff ℝ ∞ (A G ∘ state X) :=
    contDiff_iff_contDiffAt.mpr fun x => (smooth_A hg (hX x)).comp x (state_smooth hx).contDiffAt
  exact (prime_smooth (hf.smul hQ)).add (hf.smul hA)

lemma velocity_pair (hg : ContDiff ℝ ∞ G) (hx : ContDiff ℝ ∞ X) (hX : Good G X)
    (hf : ContDiff ℝ ∞ f) (x : R 1) :
    dot (prime X x) (output G X f x) =
      dot (wz G (state X x)) (f x • Q G (state X x)) := by
  let P := fun y => f y • Q G (state X y)
  have hp : ContDiff ℝ ∞ P := hf.smul (contDiff_iff_contDiffAt.mpr fun y =>
    (smooth_Q hg (hX y)).comp y (state_smooth hx).contDiffAt)
  have hzero : (fun y => dot (prime X y) (P y)) = 0 := by
    funext y
    rw [show P y = _ from rfl,dot_smul]
    exact mul_eq_zero_of_right _ (solve _ (hX y)).1
  have hz := prime_dot (prime_smooth hx) hp x
  rw [hzero,show prime (0 : R 1 → ℝ) x = 0 by simp [prime],show P x = f x • _ from rfl,dot_smul] at hz
  have he : dot (prime X x) (A G (state X x)) =
      dot (wz G (state X x)) (Q G (state X x)) + dot (prime (prime X) x) (Q G (state X x)) :=
    (solve _ (hX x)).2.1.trans (add_dot _ _ _)
  change dot (prime X x) (prime P x + f x • A G (state X x)) = _
  rw [dot_add,dot_smul,he,dot_smul]
  linarith

theorem inverse (m : Metric h) (hx : ContDiff ℝ ∞ X) (hX : Good (gamma h) X)
    (hf : ContDiff ℝ ∞ f) (x : R 1) :
    change h X (raiseAlong h X (output (gamma h) X f)) x 0 0 = 2 * f x := by
  let G := gamma h
  have hg := m.gamma_smooth
  let P := fun y => f y • Q G (state X y)
  have hp : ContDiff ℝ ∞ P := hf.smul (contDiff_iff_contDiffAt.mpr fun y =>
    (smooth_Q hg (hX y)).comp y (state_smooth hx).contDiffAt)
  have hr : ContDiff ℝ ∞ (wz G ∘ state X) :=
    (prime_smooth (prime_smooth hx)).add (hg.comp (hx.prodMk (prime_smooth hx)))
  rw [variation m hx (output_smooth hg hx hX hf)]
  have he : (fun y => dot (prime X y) (output (gamma h) X f y)) =
      fun y => dot ((wz G ∘ state X) y) (P y) := funext (velocity_pair hg hx hX hf)
  rw [he,prime_dot hr hp,prime_wz hg hx]
  change 2 * (dot (wc G (state X x)) (f x • Q G (state X x)) +
    dot (wz G (state X x)) (prime P x) -
    dot (wz G (state X x)) (prime P x + f x • A G (state X x))) = _
  rw [dot_add,dot_smul,dot_smul,add_comm (dot _ (prime P x)) _,add_sub_add_right_eq_sub,← mul_sub,(solve _ (hX x)).2.2,mul_one]

end Gromov.Curved.Curve
end
