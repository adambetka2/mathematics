module

public import Gromov.Physics.Transition.Joint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Scaling

variable {w : Q} {δ : ℝ} {ι κ : Type}

structure SmoothAt (B : P → DiffOp3 3 ι κ) (w : Q) : Prop where
  c0 : ∀ a e, ContDiffAt ℝ ∞ (fun z : Q => (B z.1).c0 z.2 a e) w
  c1 : ∀ i a e, ContDiffAt ℝ ∞ (fun z : Q => (B z.1).c1 i z.2 a e) w
  c2 : ∀ i j a e, ContDiffAt ℝ ∞ (fun z : Q => (B z.1).c2 i j z.2 a e) w
  c3 : ∀ i j k a e, ContDiffAt ℝ ∞ (fun z : Q => (B z.1).c3 i j k z.2 a e) w

def op (p : P) := rescaled p.1 p.2

theorem smooth_op (h : Healthy δ) (hw : w ∈ region δ) : SmoothAt op w := by
  have hh := joint_combined h hw
  have hr (m : ℕ) : ContDiffAt ℝ ∞ (fun z : Q => z.1.2^m) w := by fun_prop
  exact ⟨fun a e => (hr (4-degree e)).mul (hh.c0 a e),
    fun i a e => (hr (3-degree e)).mul (hh.c1 i a e),
    fun i j a e => (hr (2-degree e)).mul (hh.c2 i j a e),
    fun i j k a e => hh.c3 i j k a e⟩

theorem smooth_slice {p : P} {x : Vec 3} {f : Q → ℝ} (h : ContDiffAt ℝ ∞ f (p,x)) :
    ContDiffAt ℝ ∞ (fun y => f (p,y)) x :=
  h.comp (f := fun y => (p,y)) x (by fun_prop)

theorem slice_op {p : P} {U : Set (Vec 3)} {B : P → DiffOp3 3 ι κ}
    (h : ∀ x ∈ U, SmoothAt B (p,x)) : (B p).SmoothOn U := by
  intro x hx
  have hh := h x hx
  exact ⟨fun a e => smooth_slice (hh.c0 a e),fun i a e => smooth_slice (hh.c1 i a e),
    fun i j a e => smooth_slice (hh.c2 i j a e), fun i j k a e => smooth_slice (hh.c3 i j k a e)⟩

theorem pd (i : Fin 3) {f : Q → ℝ} (hf : ContDiffAt ℝ ∞ f w) :
    ContDiffAt ℝ ∞ (fun z : Q => pderiv i (fun x => f (z.1,x)) z.2) w := by
  have hh : ContDiffAt ℝ ∞ (fderiv ℝ f) w := hf.fderiv_right (by simp)
  have he := hh.clm_apply (contDiffAt_const (c := ((0:P),eVec i)))
  apply he.congr_of_eventuallyEq
  have hf' : ContDiffAt ℝ 1 f w := hf.of_le (by simp)
  filter_upwards [hf'.eventually (by simp)] with z hz
  have ha := ((hz.differentiableAt (by simp)).hasFDerivAt.comp (f := fun x => (z.1,x)) z.2
    ((hasFDerivAt_const (𝕜 := ℝ) z.1 z.2).prodMk (hasFDerivAt_id z.2)))
  change fderiv ℝ (f ∘ fun x => (z.1,x)) z.2 (eVec i) = _
  rw [ha.fderiv]
  rfl

theorem SmoothAt.transpose {B : P → DiffOp3 3 ι κ} (h : SmoothAt B w) :
    SmoothAt (fun p => (B p).adj) w := by

  obtain ⟨h0,h1,h2,h3⟩ := h
  refine ⟨fun a b => ?_, fun p a b => ?_, fun p q a b => ?_, fun p q r a b => (h3 r q p b a).neg⟩
  · exact (((h0 b a).sub (ContDiffAt.sum fun i _ => pd i (h1 i b a))).add
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => pd j (pd i (h2 i j b a)))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ =>
        pd l (pd j (pd i (h3 i j l b a))))
  · exact (((((h1 p b a).neg.add
      (ContDiffAt.sum fun j _ => pd j (h2 j p b a))).add
      (ContDiffAt.sum fun i _ => pd i (h2 p i b a))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => pd j (pd i (h3 i j p b a)))).sub
      (ContDiffAt.sum fun i _ => ContDiffAt.sum fun l _ => pd l (pd i (h3 i p l b a)))).sub
      (ContDiffAt.sum fun j _ => ContDiffAt.sum fun l _ => pd l (pd j (h3 p j l b a)))
  · exact (((h2 q p b a).sub
      (ContDiffAt.sum fun i _ => pd i (h3 i q p b a))).sub
      (ContDiffAt.sum fun j _ => pd j (h3 q j p b a))).sub
      (ContDiffAt.sum fun l _ => pd l (h3 q p l b a))

theorem SmoothAt.apply [Fintype ι] [Fintype κ] {B : P → DiffOp3 3 ι κ} (h : SmoothAt B w)
    {f : Vec 3 → ι → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (fun z : Q => (B z.1).apply f z.2) w := by
  refine contDiffAt_pi.mpr fun b => ContDiffAt.sum fun a _ => ?_
  have h₀ := contDiff_pi.mp hf a
  exact ((((h.c0 b a).mul (h₀.contDiffAt.comp w contDiffAt_snd)).add
    (ContDiffAt.sum fun i _ => (h.c1 i b a).mul ((pderiv_contDiff i h₀).contDiffAt.comp w
      contDiffAt_snd))).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (h.c2 i j b a).mul ((pderiv_contDiff i (pderiv_contDiff j h₀)).contDiffAt.comp w
        contDiffAt_snd))).add (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
         ContDiffAt.sum fun l _ => (h.c3 i j l b a).mul
           ((pderiv_contDiff i (pderiv_contDiff j (pderiv_contDiff l h₀))).contDiffAt.comp w
             contDiffAt_snd))

end Gromov.Physics.Transition
