module

public import gromov.curved.curve_algebra

@[expose] public section

/-! Differentiating a variation in divergence form along a curve. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X W : R 1 → R q} {x : R 1} {f : R 1 → ℝ}

def e : R 1 := basisVector 0
def prime (f : R 1 → E) (x : R 1) := fderiv ℝ f x e

lemma prime_smooth {u : R 1 → E} (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (prime u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

def state (X : R 1 → R q) (x : R 1) : J q :=
  ((X x,prime X x),(prime (prime X) x,prime (prime (prime X)) x))

lemma state_smooth (hx : ContDiff ℝ ∞ X) : ContDiff ℝ ∞ (state X) :=
  (hx.prodMk (prime_smooth hx)).prodMk
    ((prime_smooth (prime_smooth hx)).prodMk (prime_smooth (prime_smooth (prime_smooth hx))))

lemma prime_dot (hx : ContDiff ℝ ∞ X) (hw : ContDiff ℝ ∞ W) (x : R 1) :
    prime (fun y => dot (X y) (W y)) x =
      dot (prime X x) (W x) + dot (X x) (prime W x) := by
  have hd {Y : R 1 → R q} (hy : ContDiff ℝ ∞ Y) :
      HasDerivAt (fun t : ℝ => Y (x+t • e)) (prime Y x) 0 :=
    (hy.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line _ _) (by simp)
  have he := HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    (apply_component (hd hx) a).mul (apply_component (hd hw) a)
  have hs : ContDiff ℝ ∞ (fun y => dot (X y) (W y)) := by unfold dot; fun_prop
  have hh := (hs.differentiable (by simp) x).hasFDerivAt.comp_hasDerivAt_of_eq 0 (line x e) (by simp)
  simp only [zero_smul,add_zero,Finset.sum_add_distrib] at he
  exact hh.unique he

lemma add_dot (u v w : R q) : dot (u+v) w = dot u w + dot v w := by
  simp [dot,add_mul,Finset.sum_add_distrib]

lemma prime_wz (hg : ContDiff ℝ ∞ G) (hx : ContDiff ℝ ∞ X) (x : R 1) :
    prime (wz G ∘ state X) x = wc G (state X x) := by
  let Z := fun y => (X y,prime X y)
  have hz : ContDiff ℝ ∞ Z := hx.prodMk (prime_smooth hx)
  change fderiv ℝ (prime (prime X) + G ∘ Z) x e = _
  rw [fderiv_add ((prime_smooth (prime_smooth hx)).differentiable (by simp) _)
    ((hg.comp hz).differentiable (by simp) _),fderiv_comp _ (hg.differentiable (by simp) _)
    (hz.differentiable (by simp) _)]
  have he : fderiv ℝ Z x e = (prime X x,prime (prime X) x) := by
    rw [(((hx.differentiable (by simp) x).hasFDerivAt).prodMk
      (((prime_smooth hx).differentiable (by simp) x).hasFDerivAt)).fderiv]
    rfl
  change prime (prime (prime X)) x + fderiv ℝ G (Z x) (fderiv ℝ Z x e) = _
  rw [he]
  rfl

def raiseAlong (h : R q → Mat q) (X W : R 1 → R q) (x : R 1) := sharp h (X x) (W x)

lemma variation (m : Metric h) (hx : ContDiff ℝ ∞ X) (hw : ContDiff ℝ ∞ W) (x : R 1) :
    change h X (raiseAlong h X W) x 0 0 = 2 *
      (prime (fun y => dot (prime X y) (W y)) x - dot (wz (gamma h) (state X x)) (W x)) := by
  have hv : ContDiff ℝ ∞ (raiseAlong h X W) := (m.raise.comp hx).clm_apply hw
  have hl : lowered h X (raiseAlong h X W) = W := funext fun y => m.dual _ _
  rw [normal_form (m.smooth.differentiable (by simp) _) (hx.differentiable (by simp) _)
    (hv.differentiable (by simp) _) (m.sym _),hl,raiseAlong,gamma_eq,
    prime_dot (prime_smooth hx) hw,wz,add_dot]
  have he : Targets.variation X W x 0 0 = dot (prime X x) (prime W x) + dot (prime X x) (prime W x) :=
    Finset.sum_add_distrib
  rw [he]
  simp only [state,prime,e]
  ring

end Gromov.Curved.Curve
end
