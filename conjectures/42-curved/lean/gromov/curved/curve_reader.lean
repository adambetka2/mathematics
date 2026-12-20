module

public import gromov.curved.curve_inverse
public import gromov.curved.jet

@[expose] public section

/-! The first four entries of a curve jet, including the value, and the smooth rule of order (4,1). -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Curve

variable {n q : ℕ}

variable {G : R q × R q → R q} {h : R q → Mat q}

variable {X : R 1 → R q} {x : R 1} {f : R 1 → ℝ}

variable {E F₀ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] {k : ℕ}

def shift (L : Tower 1 k E →L[ℝ] F₀) := L.comp (rate 1 k E e)

lemma shift_jet (L : Tower 1 k E →L[ℝ] F₀) {Y : R 1 → E} (hy : ContDiff ℝ ∞ Y)
    (x : R 1) : shift L (jet (k+1) Y x) = prime (L ∘ jet k Y) x := by
  rw [shift,ContinuousLinearMap.comp_apply,← rate_jet hy.contDiffAt,prime,
    fderiv_comp _ (L.differentiableAt) ((jet_smooth hy.contDiffAt k).differentiableAt (by simp)),
    L.fderiv]
  rfl

def read (q : ℕ) : Tower 1 3 (R q) →L[ℝ] J q :=
  let u := value 1 0 (R q)
  ((u.comp (truncateTower (by decide : 0 ≤ 3))).prod
    ((shift u).comp (truncateTower (by decide : 1 ≤ 3)))).prod
    (((shift (shift u)).comp (truncateTower (by decide : 2 ≤ 3))).prod (shift (shift (shift u))))

lemma read_jet (hx : ContDiff ℝ ∞ X) (x : R 1) : read q (jet 3 X x) = state X x := by
  let L := value 1 0 (R q)
  have he : L ∘ jet 0 X = X := funext fun _ => value_jet _ _ _
  have hu : shift L ∘ jet 1 X = prime X := funext fun y => by
    rw [Function.comp_apply,shift_jet _ hx,he]
  have hv : shift (shift L) ∘ jet 2 X = prime (prime X) := funext fun y => by
    rw [Function.comp_apply,shift_jet _ hx,hu]
  change ((L (jet 0 X x),shift L (jet 1 X x)),
    (shift (shift L) (jet 2 X x),shift (shift (shift L)) (jet 3 X x))) = state X x
  rw [shift_jet _ hx,shift_jet _ hx,shift_jet _ hx,he,hu,hv,show L (jet 0 X x) = X x from congrFun he _]
  rfl

def pos (q : ℕ) : Inputs 1 q 4 →L[ℝ] J q :=
  ((read q).comp (truncateTower (by decide : 3 ≤ 4))).comp (ContinuousLinearMap.snd ℝ _ _)

def speed (q : ℕ) : Inputs 1 q 4 →L[ℝ] J q :=
  (shift (read q)).comp (ContinuousLinearMap.snd ℝ _ _)

lemma speed_jet (hx : ContDiff ℝ ∞ X) (x : R 1) :
    speed q (x,jet 4 X x) = prime (state X) x := by
  change shift (read q) (jet 4 X x) = _
  rw [shift_jet _ hx,show read q ∘ jet 3 X = state X from funext (read_jet hx)]

def half : Tower 1 0 (Mat 1) →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • (slot (Sym2.mk (0 : Fin 1) 0)).comp (value 1 0 (Mat 1))

def datum (g : R 1 → Mat 1) : R 1 → ℝ := half ∘ jet 0 g

lemma datum_eq (g : R 1 → Mat 1) (x : R 1) : 2 * datum g x = g x 0 0 := by
  have he (s : Sym2 (Fin 1)) : slot s (g x) = g x 0 0 := by
    change g x s.out.1 s.out.2 = _
    rw [Subsingleton.elim s.out.1 0,Subsingleton.elim s.out.2 0]
  change 2 * ((2 : ℝ)⁻¹ * slot _ (value 1 0 (Mat 1) (jet 0 g x))) = _
  rw [value_jet,he,mul_inv_cancel_left₀ (by norm_num : (2 : ℝ) ≠ 0)]

def times (L : Tower 1 1 (Mat 1) →L[ℝ] ℝ) : R q →L[ℝ] Tower 1 1 (Mat 1) →L[ℝ] R q :=
  ContinuousLinearMap.smulRightL ℝ ℝ ℝ _ _ L

def rule (h : R q → Mat q) : Rule 1 q 4 1 := fun z =>
  let b := pos q z
  let L := half.comp (truncateTower (by decide : 0 ≤ 1))
  (sharp h b.1.1).comp
    (times L (fderiv ℝ (Q (gamma h)) b (speed q z)) +
      times (shift half) (Q (gamma h) b) + times L (A (gamma h) b))

def region (G : R q × R q → R q) := {z : Inputs 1 q 4 | d G (pos q z) ≠ 0}

lemma regular_formula (m : Metric h) {z : Inputs 1 q 4} (hz : d (gamma h) (pos q z) ≠ 0) :
    ContDiffAt ℝ ∞ (rule h) z := by
  let L := half.comp (truncateTower (by decide : 0 ≤ 1))
  have hQ := smooth_Q m.gamma_smooth hz
  have hA := smooth_A m.gamma_smooth hz
  have hd : ContDiffAt ℝ ∞ (fun w : Inputs 1 q 4 =>
      fderiv ℝ (Q (gamma h)) (pos q w) (speed q w)) z :=
    ((hQ.fderiv_right (m := ∞) (by simp)).comp z (pos q).contDiff.contDiffAt).clm_apply
      (speed q).contDiff.contDiffAt
  have hs : ContDiff ℝ ∞ (fun w : Inputs 1 q 4 => sharp h (pos q w).1.1) :=
    m.raise.comp (pos q).contDiff.fst.fst
  have timesSmooth (a : Tower 1 1 (Mat 1) →L[ℝ] ℝ) :
      ContDiff ℝ ∞ (fun w : R q => times a w) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := R q) (F := Tower 1 1 (Mat 1) →L[ℝ] R q) (times a)
  unfold rule
  dsimp only
  apply ContDiffAt.clm_comp hs.contDiffAt
  apply ContDiffAt.add
  · apply ContDiffAt.add
    · exact (timesSmooth L).contDiffAt.comp z hd
    · exact (timesSmooth (shift half)).contDiffAt.comp z
        (hQ.comp z (pos q).contDiff.contDiffAt)
  · exact (timesSmooth L).contDiffAt.comp z (hA.comp z (pos q).contDiff.contDiffAt)

theorem smooth_rule (m : Metric h) :
    IsOpen (region (gamma h)) ∧ ContDiffOn ℝ ∞ (rule h) (region (gamma h)) := by
  refine ⟨?_,fun z hz => (regular_formula m (z := z) hz).contDiffWithinAt⟩
  exact isOpen_ne_fun ((smooth_d m.gamma_smooth).continuous.comp (pos q).continuous)
    continuous_const

theorem read_rule (m : Metric h) (hx : ContDiff ℝ ∞ X) (hX : Good (gamma h) X)
    {g : R 1 → Mat 1} (hg : ContDiff ℝ ∞ g) (x : R 1) :
    rule h (x,jet 4 X x) (jet 1 g x) =
      raiseAlong h X (output (gamma h) X (datum g)) x := by
  have ht : pos q (x,jet 4 X x) = state X x := read_jet hx x
  have hq := (smooth_Q m.gamma_smooth (hX x)).differentiableAt (by simp)
  have hw := (state_smooth hx).differentiable (by simp) x
  have hf : ContDiff ℝ ∞ (datum g) := half.contDiff.comp
    (contDiff_iff_contDiffAt.mpr fun _ => jet_smooth hg.contDiffAt 0)
  rw [rule]
  dsimp only
  rw [ht,speed_jet hx]
  change sharp h (X x) (datum g x • (fderiv ℝ (Q (gamma h)) (state X x) (prime (state X) x)) +
    shift half (jet 1 g x) • Q (gamma h) (state X x) + datum g x • A (gamma h) (state X x)) =
    sharp h (X x) (fderiv ℝ (fun y => datum g y • (Q (gamma h) ∘ state X) y) x e + _)
  rw [shift_jet half hg,fderiv_fun_smul (hf.differentiable (by simp) _) (hq.comp x hw),
    fderiv_comp _ hq hw]
  rfl

end Gromov.Curved.Curve
end
