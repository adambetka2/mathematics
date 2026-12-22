module

public import MassGap.Vacuum.Magnetic

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YMMassGap.ContinuumTarget YMMassGap.Bending YMMassGap.Response

namespace YMMassGap.Vacuum.Magnetic

variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]

abbrev Axis (L : Type) := L × Fin 3

namespace Core
variable (C : Core (Axis L) A)

def comm (f : A) (i j : Axis L) := C.X i (C.X j f) - C.X j (C.X i f)

structure Frame : Prop where
  separate : ∀ f i j, i.1 ≠ j.1 → C.comm f i j = 0
  xy : ∀ f e, C.comm f (e,0) (e,1) = C.X (e,2) f
  yz : ∀ f e, C.comm f (e,1) (e,2) = C.X (e,0) f
  zx : ∀ f e, C.comm f (e,2) (e,0) = C.X (e,1) f

theorem swap (f : A) (i j : Axis L) : C.comm f i j = -C.comm f j i := by
  unfold comm
  ring

theorem casimir (frame : C.Frame) (f : A) :
    ∑ i, ∑ j, C.comm f i j ^ 2 = grad C.X f f + grad C.X f f := by
  classical
  unfold grad
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  have step (i : Fin 3) :
      ∑ j, C.comm f (e,i) j ^ 2 = ∑ j : Fin 3, C.comm f (e,i) (e,j) ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_eq_single e ?_ (by simp)
    intro k _ h
    exact Finset.sum_eq_zero fun j _ => by
      rw [frame.separate f (e,i) (k,j) (Ne.symm h),zero_pow (by decide : 2 ≠ 0)]
  have self (i : Axis L) : C.comm f i i = 0 := sub_self _
  simp only [step,Fin.sum_univ_three,self,frame.xy,frame.yz,frame.zx]
  rw [C.swap f (e,0) (e,2),C.swap f (e,1) (e,0),C.swap f (e,2) (e,1),
    frame.zx,frame.xy,frame.yz]
  ring

def bending (f : A) := (∑ i, ∑ j,
  C.avg ((C.X i (C.X j f) + C.X j (C.X i f)) *
         (C.X i (C.X j f) + C.X j (C.X i f)))) / 4

theorem bending_pos (f : A) : 0 ≤ C.bending f :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => C.pos _) (by norm_num)

theorem ordered (frame : C.Frame) (f : A) :
    ∑ i, C.raw f i = C.bending f + C.avg (grad C.X f f)/2 := by
  let d := fun i j => C.X i (C.X j f)
  have he : ∀ i j, C.avg ((d i j + d j i)*(d i j + d j i)) + C.avg (C.comm f i j ^ 2) =
      2*C.avg (d i j*d i j) + 2*C.avg (d j i*d j i) := by
    intro i j
    rw [← map_add,show (d i j + d j i)*(d i j+d j i)+C.comm f i j ^ 2 =
        (d i j*d i j+d i j*d i j)+(d j i*d j i+d j i*d j i) by
          unfold d comm; ring,map_add,map_add,map_add]
    ring
  have hh := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ =>
    Finset.sum_congr (s₁:=Finset.univ) rfl fun j _ => he i j
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have hs : ∑ i, ∑ j, C.avg (C.comm f i j ^ 2) = C.avg (grad C.X f f) + C.avg (grad C.X f f) := by
    rw [← map_add,← C.casimir frame]
    simp only [map_sum]
  have hr : ∑ i, ∑ j, C.avg (d j i * d j i) = ∑ i, C.raw f i := by
    simp only [raw,grad,map_sum,d]
  have hr' : ∑ i, ∑ j, C.avg (d i j * d i j) = ∑ i, C.raw f i := by
    rw [Finset.sum_comm]
    exact hr
  rw [hs,hr,hr'] at hh
  unfold bending
  dsimp only [d] at hh
  linarith only [hh]

theorem balance (frame : C.Frame) (f : A) :
    C.avg (C.H f * C.H f) =
    C.bending f + C.avg (grad C.X f f)/2 - 2*∑ i, C.mixed f i := by
  rw [C.bochner,Finset.sum_sub_distrib,← Finset.mul_sum,C.ordered frame]

end Core

structure Box where
  Link : Type
  Obs : Type
  [links : Fintype Link]
  [ringObs : CommRing Obs]
  [scalars : Algebra ℝ Obs]
  core : Core (Axis Link) Obs
  frame : core.Frame
  κ : ℝ
  positive : 0 < κ

attribute [instance] Box.links Box.ringObs Box.scalars

structure Probe (B : Box) where
  law : Spectrum
  zero : law.cut = 0
  run : Run B.core law B.κ

namespace Probe
variable {B : Box} (P : Probe B)

def filtered (t : ℝ) := P.run.state (t/2)
def bend (t : ℝ) := B.κ^2 * B.core.bending (P.filtered t) / P.law.D t
def vacuum (t : ℝ) := -2*B.κ^2 * (∑ i, B.core.mixed (P.filtered t) i) / P.law.D t

theorem half {t : ℝ} (ht : P.law.cut < t) : P.law.cut < t/2 := by
  linarith only [ht,P.zero]

theorem mean {t : ℝ} (ht : P.law.cut < t) :
    P.law.N t = B.κ * B.core.avg (grad B.core.X (P.filtered t) (P.filtered t)) := by
  have he := P.run.first (P.half ht) (P.half ht)
  rw [add_halves] at he
  rw [B.core.green]
  exact he

theorem moment {t : ℝ} (ht : P.law.cut < t) :
    second P.law t = B.κ^2 * B.core.avg (B.core.H (P.filtered t) * B.core.H (P.filtered t)) := by
  have he := P.run.second_moment (P.half ht) (P.half ht)
  rw [add_halves] at he
  exact he

theorem split {t : ℝ} (ht : P.law.cut < t) :
    second P.law t / P.law.D t =
      P.bend t + B.κ / 2 * P.law.M t + P.vacuum t := by
  rw [P.moment ht,B.core.balance B.frame,Spectrum.M,P.mean ht,bend,vacuum]
  ring

def Pass (t r : ℝ) : Prop :=
  (∀ i, 0 < B.core.stiffness i) ∧
  r * B.core.avg (grad B.core.X (P.filtered t) (P.filtered t)) ≤
    B.κ * B.core.floor (P.filtered t)

theorem net_lower {t r : ℝ} (ht : P.law.cut < t) (ok : P.Pass t r) :
    r * P.law.M t ≤ P.bend t + B.κ/2 * P.law.M t + P.vacuum t := by
  rw [← P.split ht,Spectrum.M,P.mean ht,P.moment ht,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (P.law.pos ht).le
  have hc := ok.2.trans (mul_le_mul_of_nonneg_left
    (B.core.certified (P.filtered t) ok.1) B.positive.le)
  linarith only [mul_le_mul_of_nonneg_left hc B.positive.le]

end Probe

structure Match (B : ℕ → Box) (S : Spectrum) where
  probe : ∀ n, Probe (B n)
  corr : ∀ t, S.cut < t →
    Filter.Tendsto (fun n => (probe n).law.D t) Filter.atTop (nhds (S.D t))

open Set Filter Topology
namespace Match
variable {B : ℕ → Box} {S : Spectrum} (D : Match B S)

def experiment : Experiment S where
  cutoff n := (D.probe n).law
  κ n := (B n).κ
  refinement := ⟨fun n => (D.probe n).zero.le.trans S.cut_nonneg,D.corr⟩
  split :=
    { bend := fun n => (D.probe n).bend
      vacuum := fun n => (D.probe n).vacuum
      bend_nonneg := fun n _ ht =>
        div_nonneg (mul_nonneg (sq_nonneg _) ((B n).core.bending_pos _))
          ((D.probe n).law.pos ht).le
      balance := fun n _ ht => (D.probe n).split ht }

def Control (δ : ℝ) : Prop :=
  ∀ r : ℝ, r < δ → ∃ᶠ t : ℝ in atTop, ∃ᶠ n in atTop, (D.probe n).Pass t r

theorem survives {δ : ℝ} (ok : D.Control δ) : D.experiment.Survives δ := by
  intro r hr
  apply ((ok r hr).and_eventually (eventually_gt_atTop 0)).mono
  rintro t ⟨he,ht⟩
  exact he.mono fun n hn => (D.probe n).net_lower (by rw [(D.probe n).zero]; exact ht) hn

end Match
end YMMassGap.Vacuum.Magnetic

namespace YMMassGap.Final
open Set Filter Topology YMMassGap.Vacuum.Magnetic

theorem from_magnetic {g : Gauge} {R : Reference g} (Q : Theory R)
    {P : Set Q.H} (total : Dense (Submodule.span ℂ P : Set Q.H))
    {B : ℕ → Box}
    (read : ∀ x ∈ P, ∀ h : Q.sector.center x ≠ 0, Match B (Vacuum.detector Q.sector h))
    {δ : ℝ} (hd : 0 < δ)
    (test : ∀ x hx h, (read x hx h).Control δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m := by
  apply lower_bound Q
  apply Q.sector.gap_iff_open.mp
  refine (Vacuum.gap_iff Q.sector total).mpr ⟨hd,?_⟩
  intro x hx h
  exact ((read x hx h).experiment.survives_iff (Vacuum.excited Q.sector h)).mp
    ((read x hx h).survives (test x hx h))

end YMMassGap.Final
