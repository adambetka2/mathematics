module

public import gromov.localized

@[expose] public section

/-! Compact-open smooth dependence. Derivatives are taken only in the spatial coordinates. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {F G H : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f h : P → R n → F} {g : P → R n → G} {x : R n} {p : P}

def JointAt (j : ℕ) (f : P → R n → F) (p : P) (x : R n) : Prop :=
  ContinuousAt (fun z : P × R n => iteratedFDeriv ℝ j (f z.1) z.2) (p,x)

structure Family (f : P → R n → F) (p : P) (x : R n) : Prop where
  reg : ∀ᶠ z : P × R n in 𝓝 (p,x), ContDiffAt ℝ ∞ (f z.1) z.2
  joint : ∀ j, JointAt j f p x

namespace JointAt

lemma zero : JointAt 0 f p x ↔ ContinuousAt (Function.uncurry f) (p,x) := by
  let E := continuousMultilinearCurryFin0 ℝ (R n) F
  simp only [JointAt,iteratedFDeriv_zero_eq_comp,Function.comp_apply]
  constructor
  · intro h
    change ContinuousAt (fun z : P × R n => f z.1 z.2) (p,x)
    simpa only [E,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      E.continuous.continuousAt.comp h
  · exact fun h => E.symm.continuous.continuousAt.comp h

lemma succ : JointAt (j+1) f p x ↔ JointAt j (fun a => fderiv ℝ (f a)) p x := by
  let E := continuousMultilinearCurryRightEquiv' ℝ j (R n) F
  simp only [JointAt,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply]
  constructor
  · intro h
    simpa only [E,Function.comp_def,LinearIsometryEquiv.apply_symm_apply] using
      E.continuous.continuousAt.comp h
  · exact fun h => E.symm.continuous.continuousAt.comp h

lemma congr (hf : JointAt j f p x)
    (he : ∀ᶠ z : P × R n in 𝓝 (p,x), f z.1 =ᶠ[𝓝 z.2] h z.1) : JointAt j h p x :=
  ContinuousAt.congr hf (he.mono fun _ hz => (hz.iteratedFDeriv ℝ j).eq_of_nhds)

lemma add (hf : JointAt j f p x) (hh : JointAt j h p x)
    (hr : ∀ᶠ z : P × R n in 𝓝 (p,x), ContDiffAt ℝ ∞ (f z.1) z.2)
    (hs : ∀ᶠ z : P × R n in 𝓝 (p,x), ContDiffAt ℝ ∞ (h z.1) z.2) :
    JointAt j (fun a => f a + h a) p x :=
  (ContinuousAt.add hf hh).congr ((hr.and hs).mono fun _ hz =>
    (iteratedFDeriv_add_apply (hz.1.of_le (by simp)) (hz.2.of_le (by simp))).symm)

end JointAt


structure ToOrder (j : ℕ) (f : P → R n → F) (p : P) (x : R n) : Prop where
  reg : ∀ᶠ z : P × R n in 𝓝 (p,x), ContDiffAt ℝ ∞ (f z.1) z.2
  joint : ∀ i ≤ j, JointAt i f p x

namespace ToOrder

lemma value (hf : ToOrder j f p x) : ContinuousAt (Function.uncurry f) (p,x) :=
  JointAt.zero.mp (hf.joint 0 (Nat.zero_le _))

lemma lower (hf : ToOrder (j+1) f p x) : ToOrder j f p x :=
  ⟨hf.reg,fun _ hi => hf.joint _ (Nat.le_succ_of_le hi)⟩

lemma deriv (hf : ToOrder (j+1) f p x) : ToOrder j (fun a => fderiv ℝ (f a)) p x :=
  ⟨hf.reg.mono fun _ hz => hz.fderiv_right (by simp),
    fun _ hi => JointAt.succ.mp (hf.joint _ (Nat.succ_le_succ hi))⟩

lemma bilin (hf : ToOrder j f p x) (hg : ToOrder j g p x) (L : Lin F (Lin G H)) :
    JointAt j (fun a y => L (f a y) (g a y)) p x := by
  induction j generalizing F G H with
  | zero =>
    exact JointAt.zero.mpr ((L.continuous.continuousAt.comp hf.value).clm_apply hg.value)
  | succ j ih =>
    apply JointAt.succ.mpr
    have H₁ := ih hf.lower hg.deriv (L.precompR (R n))
    have H₂ := ih hf.deriv hg.lower (L.precompL (R n))
    have step {A B C : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
        [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
        {u : P → R n → A} {v : P → R n → B}
        (hu : ToOrder j u p x) (hv : ToOrder j v p x) (B₀ : Lin A (Lin B C)) :
        ∀ᶠ z : P × R n in 𝓝 (p,x), ContDiffAt ℝ ∞
          (fun y => B₀ (u z.1 y) (v z.1 y)) z.2 :=
      (hu.reg.and hv.reg).mono fun z hz =>
        (B₀.contDiff.contDiffAt.comp (f := u z.1) z.2 hz.1).clm_apply hz.2
    refine (H₁.add H₂ (step hf.lower hg.deriv _) (step hf.deriv hg.lower _)).congr ?_
    have ht := eventually_eventually_nhds.mpr (hf.reg.and hg.reg)
    filter_upwards [ht] with z hz
    have hu := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
    filter_upwards [hu.eventually hz] with y hy
    exact (L.fderiv_of_bilinear (hy.1.differentiableAt (by simp))
      (hy.2.differentiableAt (by simp))).symm

end ToOrder

namespace Family

lemma atPt (hf : Family f p x) : ContDiffAt ℝ ∞ (f p) x := hf.reg.self_of_nhds

lemma value (hf : Family f p x) : ContinuousAt (Function.uncurry f) (p,x) :=
  JointAt.zero.mp (hf.joint 0)

lemma jets (hf : Family f p x) (k : ℕ) :
    ContinuousAt (fun z : P × R n => jet k (f z.1) z.2) (p,x) :=
  continuousAt_pi.mpr fun i => hf.joint i.val

lemma const {v : R n → F} (hv : Reg v x) : Family (fun _ : P => v) p x :=
  ⟨continuousAt_snd.eventually hv,fun j =>
    (hv.atPt.continuousAt_iteratedFDeriv (by simp)).comp continuousAt_snd⟩

lemma reparam (hf : Family f p x) {u : Q → P} {b : Q} (hu : ContinuousAt u b) (he : u b = p) :
    Family (fun a => f (u a)) b x := by
  subst p
  have H : ContinuousAt (fun z : Q × R n => (u z.1,z.2)) (b,x) :=
    (hu.comp continuousAt_fst).prodMk_nhds continuousAt_snd
  exact ⟨H.eventually hf.reg,fun j => (ContinuousAt.tendsto (hf.joint j)).comp H.tendsto⟩

lemma congr (hf : Family f p x) (he : ∀ᶠ y in 𝓝 x, ∀ a, f a y = h a y) :
    Family h p x := by
  have H : ∀ᶠ z : P × R n in 𝓝 (p,x), f z.1 =ᶠ[𝓝 z.2] h z.1 :=
    (continuousAt_snd.eventually (eventually_eventually_nhds.mpr he)).mono
      fun z hz => hz.mono fun _ hu => hu z.1
  exact ⟨(hf.reg.and H).mono fun _ hz => hz.1.congr_of_eventuallyEq hz.2.symm,
    fun j => (hf.joint j).congr H⟩

lemma deriv (hf : Family f p x) : Family (fun a => fderiv ℝ (f a)) p x :=
  ⟨hf.reg.mono fun _ hz => hz.fderiv_right (by simp),
    fun _ => JointAt.succ.mp (hf.joint _)⟩

lemma add (hf : Family f p x) (hh : Family h p x) : Family (fun a => f a + h a) p x :=
  ⟨(hf.reg.and hh.reg).mono fun _ hz => hz.1.add hz.2,
    fun j => (hf.joint j).add (hh.joint j) hf.reg hh.reg⟩

lemma sub (hf : Family f p x) (hh : Family h p x) : Family (fun a => f a - h a) p x :=
  ⟨(hf.reg.and hh.reg).mono fun _ hz => hz.1.sub hz.2,fun j =>
    (ContinuousAt.sub (hf.joint j) (hh.joint j)).congr ((hf.reg.and hh.reg).mono fun _ hz =>
      (iteratedFDeriv_sub_apply (hz.1.of_le (by simp)) (hz.2.of_le (by simp))).symm)⟩

lemma toOrder (hf : Family f p x) (j : ℕ) : ToOrder j f p x :=
  ⟨hf.reg, fun i _ => hf.joint i⟩

lemma bilin (hf : Family f p x) (hg : Family g p x) (L : Lin F (Lin G H)) :
    Family (fun a y => L (f a y) (g a y)) p x :=
  ⟨(hf.reg.and hg.reg).mono fun z hz =>
    (L.contDiff.contDiffAt.comp (f := f z.1) z.2 hz.1).clm_apply hz.2,
    fun j => (hf.toOrder j).bilin (hg.toOrder j) L⟩

lemma pull (hf : Family f p x) {u : R n → R n} {y : R n} (hu : Reg u y) (he : u y = x) :
    Family (fun a => f a ∘ u) p y := by
  subst x
  have hc : ContinuousAt (fun z : P × R n => (z.1,u z.2)) (p,y) :=
    continuousAt_fst.prodMk_nhds (hu.atPt.continuousAt.comp continuousAt_snd)
  have h := (hc.eventually hf.reg).and (continuousAt_snd.eventually hu)
  constructor
  · exact h.mono fun z hz => hz.1.comp z.2 hz.2
  intro j
  clear h
  induction j using Nat.strong_induction_on generalizing F with
  | ind j ih =>
    cases j with
    | zero => exact JointAt.zero.mpr (hf.value.tendsto.comp hc.tendsto)
    | succ j =>
      apply JointAt.succ.mpr
      have h := (hc.eventually hf.reg).and (continuousAt_snd.eventually hu)
      have H₁ : ToOrder j (fun a => fderiv ℝ (f a) ∘ u) p y :=
        ⟨h.mono fun z hz => (hz.1.fderiv_right (by simp)).comp z.2 hz.2,
          fun i hi => ih i (Nat.lt_succ_of_le hi) hf.deriv⟩
      refine (H₁.bilin ((Family.const hu.deriv).toOrder j)
        (ContinuousLinearMap.compL ℝ _ _ _)).congr ?_
      filter_upwards [eventually_eventually_nhds.mpr h] with z hz
      have hv := (continuousAt_const (y := z.1) |>.prodMk_nhds (continuousAt_id (x := z.2)))
      filter_upwards [hv.eventually hz] with w hw
      exact (fderiv_comp w (hw.1.differentiableAt (by simp)) (hw.2.differentiableAt (by simp))).symm

lemma metric {X : P → R n → R q} (hX : Family X p x) :
    Family (fun a => phi (X a)) p x := hX.deriv.bilin hX.deriv (gram n q)

end Family

end Gromov.Lifting
end
