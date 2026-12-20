module

public import gromov.lifting.uniform
public import gromov.lifting.smoothing

@[expose] public section

/-! Joint continuity of the full solution. Exact input is fixed at every step. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Nash

namespace Gromov.Lifting

variable {n q k j : ℕ} {P Q : Type} [TopologicalSpace P] [TopologicalSpace Q]
  {m i : ℕ} {S : Machine n q k} {c : Clock m}
  {X : P → R n → R q} {g : P → R n → Mat n} {Z : Setup S m}

namespace Batch

lemma next (H : Batch Z c X g) {v : P → R n → R q}
    (hv : ∀ a x, Family v a x) (hi : ∀ a, Stage Z c i (v a)) (p : P) (x : R n) :
    Family (fun a => c.update i (S.correction (X a + v a) (g a))) p x := by
  apply smooth_family (K := zone Z.K Z.δ i) Z.compact.cthickening
    (fun a => (H.run a).toInput.smooth (hi a)) (fun a => (H.run a).toInput.vanish (hi a))
    _ (c.pos i)
  intro a y hy
  have hw := Z.sub i hy
  have hx := (H.base a y hw).add (hv a y)
  have he := (H.target a y hw).sub hx.metric
  have hd := Z.P.inside ((H.run a).guard y hw (v a) (hi a).smooth.contDiffAt ((hi a).small y))
  exact ((S.coeff_reg hd).atPt.continuousAt.comp (f := fun z : P × R n => jet k (X z.1 + v z.1) z.2) (hx.jets k)).clm_apply (he.jets k)

lemma stages (H : Batch Z c X g) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => path S c (X a) (g a) i) p x := by
  induction i generalizing p x with
  | zero =>
    exact Family.const (v := (0 : R n → R q)) (Reg.of_global contDiff_const)
  | succ i ih =>
    exact (ih p x).add (H.next ih (fun a => (H.run a).valid i) p x)

lemma term (H : Batch Z c X g) (i : ℕ) (p : P) (x : R n) :
    Family (fun a => increment S c (X a) (g a) i) p x :=
  H.next (H.stages i) (fun a => (H.run a).valid i) p x

theorem limit [CompactSpace P] (H : Batch Z c X g) (p : P) (x : R n) :
    Family (fun a => solution S c (X a) (g a)) p x := by
  refine ⟨Eventually.of_forall fun z => (H.run z.1).limit_smooth.contDiffAt,fun j => ?_⟩
  choose v hv h using H.majorant
  have hc : Continuous (fun z : P × R n =>
      ∑' i, iteratedFDeriv ℝ j (increment S c (X z.1) (g z.1) i) z.2) :=
    continuous_tsum (fun i => continuous_iff_continuousAt.mpr fun z =>
      (H.term i z.1 z.2).joint j) (hv j) (fun i z => h j i z.1 z.2)
  apply ContinuousAt.congr hc.continuousAt
  filter_upwards with z
  exact (iteratedFDeriv_tsum_apply (N := ⊤) ((H.run z.1).smooth)
    (fun a _ => hv a) (fun a i y _ => h a i z.1 y) (by simp) (x := z.2) (k := j)).symm

end Batch

lemma stationary (S : Machine n q k) (c : Clock m) (Y : R n → R q) :
    solution S c Y (phi Y) = 0 := by
  have hu (i : ℕ) : path S c Y (phi Y) i = 0 ∧ increment S c Y (phi Y) i = 0 := by
    have e (i : ℕ) (h : path S c Y (phi Y) i = 0) : increment S c Y (phi Y) i = 0 := by
      funext x
      rw [increment,h,add_zero]
      exact smooth_local (c.pos i) _ _ (fun y _ => S.correction_zero (EventuallyEq.refl _ _))
    induction i with
    | zero => exact ⟨rfl,e 0 rfl⟩
    | succ i ih =>
      have h : path S c Y (phi Y) (i+1) = 0 := by rw [path_next,ih.1,ih.2,add_zero]
      exact ⟨h,e _ h⟩
  funext x
  unfold solution
  have h (i : ℕ) : increment S c Y (phi Y) i x = 0 := congrFun (hu i).2 x
  simp only [h,tsum_zero,Pi.zero_apply]

end Gromov.Lifting
end
