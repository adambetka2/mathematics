module

public import gromov.curved.variation

@[expose] public section

/-! Prolong a pointwise operation on two fields. Linearity in a jet is read by differentiating in that input. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}
  {k : ℕ} {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f : R n → E} {g : R n → F} {x : R n}

abbrev PairJet (n k : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] := Tower n k E × Tower n k F

def value (n k : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Tower n k E →L[ℝ] E := probe k []

lemma value_jet (f : R n → E) (x : R n) (k : ℕ) : value n k E (jet k f x) = f x := by
  rw [value,probe,dite_eq_left (show ([] : List (Fin n)).length ≤ k from Nat.zero_le _)]
  exact iteratedFDeriv_zero_apply (𝕜 := ℝ) (f := f) (x := x) (axes [])

def both (k : ℕ) (f : R n → E) (g : R n → F) (x : R n) : PairJet n k E F :=
  (jet k f x,jet k g x)

def trim (a : ℕ) (ha : a ≤ k) : PairJet n k E F →L[ℝ] PairJet n a E F :=
  (truncateTower ha).prodMap (truncateTower ha)

def diff (n k : ℕ) (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    PairJet n (k+1) E F →L[ℝ] R n →L[ℝ] PairJet n k E F :=
  (ContinuousLinearMap.prodₗᵢ (𝕜 := ℝ) (E := R n) (F := Tower n k E) (G := Tower n k F) ℝ).toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((rate n k E).flip.prodMap (rate n k F).flip)

lemma diff_jet (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (k : ℕ) :
    fderiv ℝ (both k f g) x = diff n k E F (both (k+1) f g x) := by
  have he := ((jet_smooth hf k).differentiableAt (by simp)).hasFDerivAt.prodMk
    ((jet_smooth hg k).differentiableAt (by simp)).hasFDerivAt
  unfold both
  rw [he.fderiv]
  apply ContinuousLinearMap.ext
  intro v
  change (fderiv ℝ (jet k f) x v,fderiv ℝ (jet k g) x v) = _
  rw [rate_jet hf,rate_jet hg]
  rfl

theorem single_layer (n : ℕ) {a : E × F → G} (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ∃ B : PairJet n k E F → Layer n G k, ContDiff ℝ ∞ B ∧
      ∀ {f : R n → E} {g : R n → F} {x}, Nash.Reg f x → Nash.Reg g x →
        B (both k f g x) = iteratedFDeriv ℝ k (fun y => a (f y,g y)) x := by
  induction k with
  | zero =>
    let C := (continuousMultilinearCurryFin0 ℝ (R n) G).symm.toContinuousLinearEquiv
    let B := (value n 0 E).prodMap (value n 0 F)
    refine ⟨C ∘ a ∘ B,C.contDiff.comp (ha.comp B.contDiff),?_⟩
    intro f g x _ _
    rw [iteratedFDeriv_zero_eq_comp]
    change C (a (value n 0 E (jet 0 f x),value n 0 F (jet 0 g x))) = _
    rw [value_jet,value_jet]
    rfl
  | succ k ih =>
    obtain ⟨B,hB,H⟩ := ih
    let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) => R n)
      G).symm.toContinuousLinearEquiv
    let T : PairJet n (k+1) E F →L[ℝ] PairJet n k E F := trim k (Nat.le_succ k)
    refine ⟨fun z => C ((fderiv ℝ B (T z)).comp (diff n k E F z)),
      ?_,?_⟩
    · have hC : ContDiff ℝ ∞ (fun w => C w) :=
        ContinuousLinearEquiv.contDiff (𝕜 := ℝ) (E := R n →L[ℝ] Layer n G k)
          (F := Layer n G (k+1)) C
      have hd : ContDiff ℝ ∞ (fun z => diff n k E F z) :=
        ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := PairJet n (k+1) E F)
          (F := R n →L[ℝ] PairJet n k E F) (diff n k E F)
      exact hC.comp (((hB.fderiv_right (m := ∞) (by simp)).comp T.contDiff).clm_comp
        hd)
    intro f g x hf hg
    rw [iteratedFDeriv_succ_eq_comp_left,Function.comp_apply]
    have he : B ∘ both k f g =ᶠ[𝓝 x] iteratedFDeriv ℝ k (fun y => a (f y,g y)) := by
      filter_upwards [eventually_eventually_nhds.mpr hf,eventually_eventually_nhds.mpr hg] with y hy hz
      exact H hy hz
    rw [← he.fderiv_eq,fderiv_comp (f := both k f g) _ (hB.differentiable (by simp) _)
      (((jet_smooth hf.atPt k).prodMk (jet_smooth hg.atPt k)).differentiableAt (by simp)),diff_jet hf.atPt hg.atPt]
    rfl

theorem pair_jet (n : ℕ) {a : E × F → G} (ha : ContDiff ℝ ∞ a) (k : ℕ) :
    ∃ B : PairJet n k E F → Tower n k G, ContDiff ℝ ∞ B ∧
      ∀ {f : R n → E} {g : R n → F} {x}, Nash.Reg f x → Nash.Reg g x →
        B (both k f g x) = jet k (fun y => a (f y,g y)) x := by
  choose B hB H using single_layer n ha
  have le (i : Fin (k+1)) := Nat.le_of_lt_succ i.isLt
  refine ⟨fun z i => B i.val (trim _ (le i) z),
    contDiff_pi.mpr fun i => (hB i.val).comp (ContinuousLinearMap.contDiff (𝕜 := ℝ) (trim (n := n) (E := E) (F := F) _ (le i))),?_⟩
  intro f g x hf hg
  exact funext fun i => H i.val hf hg

lemma jet_const_smul {c : ℝ} (hg : Nash.Reg g x) (k : ℕ) :
    jet k (c • g) x = c • jet k g x :=
  funext fun _ => iteratedFDeriv_const_smul_apply (hg.atPt.of_le (by simp))

theorem multiply_jet (n k : ℕ) (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) :
    ∃ B : Tower n k E → Tower n k F →L[ℝ] Tower n k F, ContDiff ℝ ∞ B ∧
      ∀ {f : R n → E} {g : R n → F} {x}, Nash.Reg f x → Nash.Reg g x →
        B (jet k f x) (jet k g x) = jet k (fun y => a (f y) • g y) x := by
  let op := fun z : E × F => a z.1 • z.2
  obtain ⟨B,hB,H⟩ := pair_jet n
    (show ContDiff ℝ ∞ op from (ha.comp contDiff_fst).smul contDiff_snd) k
  let I := ContinuousLinearMap.inr ℝ (Tower n k E) (Tower n k F)
  let Z := ContinuousLinearMap.inl ℝ (Tower n k E) (Tower n k F)
  refine ⟨fun z => (fderiv ℝ B (Z z)).comp I,
    ((hB.fderiv_right (m := ∞) (by simp)).comp Z.contDiff).clm_comp contDiff_const,?_⟩
  intro f g x hf hg
  have hu := (hB.differentiable (by simp) (Z (jet k f x))).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line (Z (jet k f x)) (I (jet k g x))) (by simp)
  have he : B ∘ (fun t : ℝ => Z (jet k f x) + t • I (jet k g x)) =
      (fun t : ℝ => 0 + t • jet k (fun y => a (f y) • g y) x) := by
    funext t
    have H₁ : Z (jet k f x) + t • I (jet k g x) = both k f (t • g) x := by
      ext1
      · change jet k f x + t • (0 : Tower n k E) = jet k f x
        rw [smul_zero,add_zero]
      · change 0 + t • jet k g x = jet k (t • g) x
        rw [jet_const_smul hg,zero_add]
    rw [Function.comp_apply,H₁,H (g := t • g) hf (hg.mono fun _ hy => hy.const_smul t),zero_add]
    have hr : Nash.Reg (fun y => a (f y) • g y) x :=
      (hf.and hg).mono fun y hy => (ha.contDiffAt.comp (f := f) y hy.1).smul hy.2
    rw [← jet_const_smul hr]
    exact congrArg (fun h => jet k h x) (funext fun y => smul_comm (a (f y)) t (g y))
  rw [he] at hu
  exact hu.unique (line 0 _)

end Gromov.Curved
end
