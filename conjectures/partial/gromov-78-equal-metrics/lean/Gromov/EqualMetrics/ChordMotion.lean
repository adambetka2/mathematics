module

public import Gromov.EqualMetrics.CenterWeights

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped Manifold ContDiff
variable {T J : Type} [Fintype T] [Fintype J] {d : ℕ}
variable {B : Set (Set (A T))} {Z : Shift T → A T} {W : Set (Shift T)}
  (s : Scheme T J B Z W)


abbrev Adjustments (J : Type) (d : ℕ) := J → (ℝ × R d) →L[ℝ] ℝ
abbrev Params (T J : Type) (d : ℕ) := Shift T × Adjustments J d

def Scheme.base (w : Shift T) : A T := ∑ i, s.r i w • s.u i

def Scheme.dir (i : J) : A T := s.v i - s.u i

def Scheme.column (h : R n → Shift T) (τ : R n → R d) (b : Shift T)
    (i : J) (x : R n) : ℝ × R d := s.β i (h x + b) • (1,τ x)

def Scheme.hull (I : Set J) := Submodule.span ℝ (s.dir '' I)

def Scheme.profile (h : R n → Shift T) (τ : R n → R d) (p : Params T J d) (x : R n) : A T :=
  s.base (h x + p.1) + ∑ i, p.2 i (s.column h τ p.1 i x) • s.dir i

lemma Scheme.base_smooth : ContDiff ℝ ∞ s.base :=
  ContDiff.sum (f := fun i w => s.r i w • s.u i) fun i _ =>
    (s.smooth_r i).smul contDiff_const

variable {h : R n → Shift T} {τ : R n → R d} {x l : R n}

lemma Scheme.column_diff (hh : DifferentiableAt ℝ h x) (ht : DifferentiableAt ℝ τ x)
    (b : Shift T) (i : J) : DifferentiableAt ℝ (s.column h τ b i) x := by
  have hc := ((s.smooth_β i).differentiable (by simp) _).comp x (hh.add_const b)
  exact hc.smul ((differentiableAt_const (1:ℝ)).prodMk ht)

lemma Scheme.column_live (hh : DifferentiableAt ℝ h x) (ht : DifferentiableAt ℝ τ x)
    (hit : Function.Injective (fderiv ℝ τ x)) (hl : l ≠ 0) {b : Shift T} {i : J}
    (hi : s.β i (h x + b) ≠ 0) : fderiv ℝ (s.column h τ b i) x l ≠ 0 := by
  let c (y) := s.β i (h y + b)
  have hc : DifferentiableAt ℝ c x :=
    ((s.smooth_β i).differentiable (by simp) _).comp x (hh.add_const b)
  have hd := hc.hasFDerivAt.fun_smul
    ((hasFDerivAt_const (𝕜 := ℝ) (1:ℝ) x).prodMk ht.hasFDerivAt)
  intro hz
  change fderiv ℝ (fun y => c y • ((1:ℝ),τ y)) x l = 0 at hz
  rw [hd.fderiv] at hz
  have he : c x • ((0:ℝ),fderiv ℝ τ x l) + fderiv ℝ c x l • ((1:ℝ),τ x) = 0 := hz
  have he₁ : fderiv ℝ c x l = 0 := by simpa using congrArg Prod.fst he
  rw [he₁,zero_smul,add_zero] at he
  have he₂ := (smul_eq_zero.mp he).resolve_left hi
  exact hl (hit ((congrArg Prod.snd he₂).trans (map_zero _).symm))

lemma Scheme.profile_deriv (hh : DifferentiableAt ℝ h x) (ht : DifferentiableAt ℝ τ x)
    (p : Params T J d) (l : R n) :
    fderiv ℝ (s.profile h τ p) x l =
      fderiv ℝ (fun y => s.base (h y + p.1)) x l +
      ∑ i, p.2 i (fderiv ℝ (s.column h τ p.1 i) x l) • s.dir i := by
  have hc : DifferentiableAt ℝ (fun y => s.base (h y + p.1)) x :=
    (s.base_smooth.differentiable (by simp) _).comp x (hh.add_const _)
  have hd := hc.hasFDerivAt.fun_add (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun i _ => ((p.2 i).hasFDerivAt.comp x
      (s.column_diff hh ht p.1 i).hasFDerivAt).smul_const (s.dir i)))
  have he := congrArg (ContinuousLinearMap.apply ℝ (A T) l) hd.fderiv
  rw [map_add,map_sum] at he
  exact he

lemma Scheme.profile_smooth (hh : ContDiffAt ℝ ∞ h x) (ht : ContDiffAt ℝ ∞ τ x)
    (p : Params T J d) :
    ContDiffAt ℝ ∞ (Function.uncurry (s.profile h τ)) (p,x) := by
  have hb : ContDiffAt ℝ ∞ (fun z : Params T J d × R n => h z.2 + z.1.1) (p,x) :=
    (hh.comp (p,x) contDiffAt_snd).add (contDiffAt_fst.comp _ contDiffAt_fst)
  refine (s.base_smooth.contDiffAt.comp (p,x) hb).add ?_
  refine ContDiffAt.sum (f := fun i (z : Params T J d × R n) =>
    z.1.2 i (s.column h τ z.1.1 i z.2) • s.dir i) ?_
  intro i _
  have ha : ContDiffAt ℝ ∞ (fun z : Params T J d × R n => z.1.2 i) (p,x) :=
    (contDiff_apply ℝ _ i).contDiffAt.comp _ (contDiffAt_snd.comp _ contDiffAt_fst)
  have hp : ContDiffAt ℝ ∞ (fun z : Params T J d × R n => s.column h τ z.1.1 i z.2) (p,x) :=
    ((s.smooth_β i).contDiffAt.comp _ hb).smul
      (contDiffAt_const.prodMk (ht.comp _ contDiffAt_snd))
  exact (ha.clm_apply hp).smul contDiffAt_const


lemma Scheme.profile_free (hh : DifferentiableAt ℝ h x) (ht : DifferentiableAt ℝ τ x)
    (hit : Function.Injective (fderiv ℝ τ x)) (hl : l ≠ 0) {p : Params T J d}
    {i : J} (hi : s.β i (h x + p.1) ≠ 0) :
    ∃ D : Adjustments J d, ∀ t : ℝ,
      fderiv ℝ (s.profile h τ (p + t • ((0 : Shift T),D))) x l =
        fderiv ℝ (s.profile h τ p) x l + t • s.dir i := by
  classical
  let L (j : J) := fderiv ℝ (s.column h τ p.1 j) x l
  obtain ⟨a,ha⟩ := SeparatingDual.exists_eq_one (R := ℝ)
    (show L i ≠ 0 from s.column_live hh ht hit hl hi)
  let D : Adjustments J d := Pi.single i a
  refine ⟨D,fun t => ?_⟩
  have he : (p + t • ((0 : Shift T),D)).1 = p.1 := by simp
  rw [s.profile_deriv hh ht,s.profile_deriv hh ht,he,add_assoc]
  apply congrArg (_ + ·)
  change ∑ j, (p.2 j + t • D j) (L j) • s.dir j =
    (∑ j, p.2 j (L j) • s.dir j) + t • s.dir i
  change ∑ j, (p.2 j (L j) + t * D j (L j)) • s.dir j = _
  simp only [add_smul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single i]
  · simp [D,ha]
  · intro j _ hj
    simp [D,hj]
  · simp

lemma line_deriv {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x v : E} {w : F}
    (h : DifferentiableAt ℝ f x) (he : ∀ t : ℝ, f (x + t • v) = f x + t • w) :
    fderiv ℝ f x v = w := by
  have hd (a b : E) : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
  have hf : HasFDerivAt f (fderiv ℝ f x) (x + (0:ℝ) • v) := by simpa using h.hasFDerivAt
  have hl := hf.comp_hasDerivAt 0 (hd x v)
  have he' : f ∘ (fun t : ℝ => x + t • v) = fun t => f x + t • w := funext he
  rw [he'] at hl
  exact hl.unique (by simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (f x))
end Gromov.EqualMetrics.Folding
end
