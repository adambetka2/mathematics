module

public import Gromov.EqualMetrics.ChordMotion
public import Gromov.Avoid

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
variable {h : R n → Shift T} {τ : R n → R d} {x l : R n} {I : Set J}
  {p : Params T J d}


abbrev Probe (n d : ℕ) (I : Set J) :=
  Params T J d × R n × R n × (s.hull I) × ℝ

abbrev Tests (q : ℕ) (I : Set J) := (R (q+1) × ℝ) × (s.hull I)

def Scheme.grid_test (h : R n → Shift T) (e : Pick T q) (z : Fin (q+1) → ℤ)
    (j : J) (a : Fin n) (w : Probe s n d I) : R (q+1) × ℝ :=
  (fun i => (h w.2.1 (e i) + w.1.1 (e i)) -
    ((z i : ℝ) + 1/2 + 2 * w.2.2.2.2 *
      ((s.u j + (w.2.2.2.1.val : A T)) (e i) - (z i : ℝ) - 1/2)),
    w.2.2.1 a - 1)

def Scheme.tests (h : R n → Shift T) (τ : R n → R d) (e : Pick T q)
    (z : Fin (q+1) → ℤ) (j : J) (a : Fin n) (I : Set J) (w : Probe s n d I) : Tests s q I :=
  (s.grid_test h e z j a w, (s.hull I).orthogonalProjectionOnto
    (fderiv ℝ (s.profile h τ w.1) w.2.1 w.2.2.1))

variable {e : Pick T q} {z : Fin (q+1) → ℤ} {j : J} {a : Fin n} {w : Probe s n d I}

lemma Scheme.grid_smooth (hh : ContDiffAt ℝ ∞ h w.2.1) (e : Pick T q)
    (z : Fin (q+1) → ℤ) (j : J) (a : Fin n) :
    ContDiffAt ℝ ∞ (s.grid_test (d := d) (I := I) h e z j a) w := by
  have hc : ContDiffAt ℝ ∞ (fun w : Probe s n d I => h w.2.1) w :=
    hh.comp w (contDiffAt_fst.comp w contDiffAt_snd)
  unfold grid_test
  refine ContDiffAt.prodMk (contDiffAt_pi.mpr fun i => ?_) ?_
  · have h₁ : ContDiffAt ℝ ∞ (fun w : Probe s n d I => h w.2.1 (e i)) w :=
      (contDiff_apply ℝ _ _).contDiffAt.comp w hc
    have h₂ : ContDiffAt ℝ ∞ (fun w : Probe s n d I =>
        (s.u j + (w.2.2.2.1.val : A T)) (e i)) w := by
      exact (PiLp.proj 2 (𝕜 := ℝ) (fun _ : T => ℝ) (e i)).contDiff.contDiffAt.comp w
        (contDiffAt_const.add ((s.hull I).subtypeL.contDiff.contDiffAt.comp w
          (by fun_prop : ContDiffAt ℝ ∞ (fun w : Probe s n d I => w.2.2.2.1) w)))
    exact (h₁.add (by fun_prop)).sub (contDiffAt_const.add
      ((contDiffAt_const.mul (by fun_prop)).mul ((h₂.sub contDiffAt_const).sub contDiffAt_const)))
  · fun_prop

lemma Scheme.tests_smooth (hh : ContDiffAt ℝ ∞ h w.2.1) (ht : ContDiffAt ℝ ∞ τ w.2.1)
    (e : Pick T q) (z : Fin (q+1) → ℤ) (j : J) (a : Fin n) :
    ContDiffAt ℝ ∞ (s.tests h τ e z j a I) w := by
  let g (w : Probe s n d I) := w.2.1
  let f (w : Probe s n d I) := s.profile h τ w.1
  have hc : ContDiffAt ℝ ∞ (Function.uncurry f) (w,g w) := by
    have hser := (s.profile_smooth hh ht w.1).comp (w,g w)
      (by fun_prop : ContDiffAt ℝ ∞ (fun z : Probe s n d I × R n => (z.1.1,z.2)) (w,g w))
    exact hser
  have hg : ContDiffAt ℝ ∞ g w := by unfold g; fun_prop
  have hd : ContDiffAt ℝ ∞ (fun w => fderiv ℝ (f w) (g w)) w :=
    hc.fderiv hg (by simp)
  have he : ContDiffAt ℝ ∞ (fun w : Probe s n d I => w.2.2.1) w := by fun_prop
  exact (s.grid_smooth hh e z j a).prodMk
    ((s.hull I).orthogonalProjectionOnto.contDiff.contDiffAt.comp w (hd.clm_apply he))

lemma Scheme.grid_onto (hh : ContDiffAt ℝ ∞ h w.2.1) (e : Pick T q)
    (z : Fin (q+1) → ℤ) (j : J) (a : Fin n) :
    Function.Surjective (fderiv ℝ (s.grid_test (d := d) (I := I) h e z j a) w) := by
  rintro ⟨r,c⟩
  obtain ⟨b,hb⟩ := e.injective.surjective_comp_right r
  let v : Probe s n d I := ((b,0),0,(fun _ => c),0,0)
  refine ⟨v,line_deriv ((s.grid_smooth hh e z j a).differentiableAt (by simp)) ?_⟩
  intro t
  apply Prod.ext
  · funext i
    have he : b (e i) = r i := congrFun hb i
    simp [grid_test,v,he]
    ring
  · simp [grid_test,v]
    ring


omit [Fintype J] in
lemma triangular {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : J → A T) (I : Set J)
    (K : Submodule ℝ (A T)) (hK : K = Submodule.span ℝ (u '' I))
    {f : E → F × K} {x : E} (hf : DifferentiableAt ℝ f x)
    (h₁ : Function.Surjective (fderiv ℝ (fun y => (f y).1) x))
    (h₂ : ∀ i ∈ I, ∃ v, ∀ t : ℝ, f (x + t • v) =
      f x + t • ((0 : F),K.orthogonalProjectionOnto (u i))) :
    Function.Surjective (fderiv ℝ f x) := by
  let L := fderiv ℝ f x
  let C : A T →L[ℝ] F × K := (0 : A T →L[ℝ] F).prod K.orthogonalProjectionOnto
  have he : K ≤ L.toLinearMap.range.comap C.toLinearMap := by
    conv_lhs => rw [hK]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    obtain ⟨v,hv⟩ := h₂ i hi
    exact ⟨v,line_deriv hf hv⟩
  rintro ⟨a,b⟩
  obtain ⟨v,hv⟩ := h₁ a
  rw [hf.hasFDerivAt.fst.fderiv] at hv
  have hv' : (L v).1 = a := hv
  let c := b - (L v).2
  obtain ⟨w,hw⟩ : ∃ w, L w = C c := he c.property
  have hw' : L w = (0,c) := by
    rw [hw]
    exact Prod.ext rfl (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self c)
  refine ⟨v+w,?_⟩
  change L (v+w) = _
  rw [map_add,hw']
  exact Prod.ext (by simp [hv']) (by simp [c])

lemma Scheme.tests_onto (hh : ContDiffAt ℝ ∞ h w.2.1) (ht : ContDiffAt ℝ ∞ τ w.2.1)
    (hit : Function.Injective (fderiv ℝ τ w.2.1)) (hl : w.2.2.1 ≠ 0)
    (hI : ∀ i ∈ I, s.β i (h w.2.1 + w.1.1) ≠ 0)
    (e : Pick T q) (z : Fin (q+1) → ℤ) (j : J) (a : Fin n) :
    Function.Surjective (fderiv ℝ (s.tests h τ e z j a I) w) := by
  refine triangular s.dir I (s.hull I) rfl
    ((s.tests_smooth hh ht e z j a).differentiableAt (by simp))
    (s.grid_onto hh e z j a) ?_
  intro i hi
  obtain ⟨D,hD⟩ := s.profile_free (hh.differentiableAt (by simp)) (ht.differentiableAt (by simp))
    hit hl (p := w.1) (hI i hi)
  let v : Probe s n d I := ((0,D),0,0,0,0)
  refine ⟨v,fun t => Prod.ext ?_ ?_⟩
  · simp [tests,grid_test,v]
  · change (s.hull I).orthogonalProjectionOnto
      (fderiv ℝ (s.profile h τ (w.1 + t • ((0:Shift T),D))) (w.2.1 + t • (0:R n))
        (w.2.2.1 + t • (0:R n))) = _
    rw [smul_zero,add_zero,add_zero,hD t,map_add,map_smul]
    rfl
end Gromov.EqualMetrics.Folding
end
