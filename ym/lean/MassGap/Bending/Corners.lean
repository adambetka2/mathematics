module

public import MassGap.Bending.Square
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Module

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Topology
namespace YMMassGap.Bending.Square

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def energy (a b c d : H) : ℝ := ‖a‖^2+‖b‖^2+‖c‖^2+‖d‖^2

theorem parallelograms (a b c d : H) :
    4*energy a b c d =
      ‖a-b-c+d‖^2 + ‖a+b+c+d‖^2 + ‖a+b-c-d‖^2 + ‖a-b+c-d‖^2 := by
  simp only [energy,← real_inner_self_eq_norm_sq,inner_add_left,inner_add_right,
    inner_sub_left,inner_sub_right]
  ring

theorem best (a b c d : H) :
    IsLeast (Set.range fun xyz : H × H × H =>
      energy (a-xyz.1) (b-xyz.2.1) (c-xyz.2.2) (d-(xyz.2.1+xyz.2.2-xyz.1)))
      (‖a-b-c+d‖^2/4) := by
  let v := a-b-c+d
  let z := (1/4:ℝ) • v
  constructor
  · refine ⟨(a-z,b+z,c+z),?_⟩
    change energy (a-(a-z)) (b-(b+z)) (c-(c+z)) (d-(b+z+(c+z)-(a-z))) = _
    have hl : d-(b+z+(c+z)-(a-z)) = z := by unfold z v;module
    rw [hl,sub_sub_cancel,show b-(b+z) = -z by abel,show c-(c+z) = -z by abel]
    simp only [energy,norm_neg,z,v,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/4)]
    ring
  · rintro _ ⟨⟨x,y,w⟩,rfl⟩
    change ‖a-b-c+d‖^2/4 ≤ energy (a-x) (b-y) (c-w) (d-(y+w-x))
    have hh := parallelograms (a-x) (b-y) (c-w) (d-(y+w-x))
    rw [show a-x-(b-y)-(c-w)+(d-(y+w-x)) = a-b-c+d by abel] at hh
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<4),mul_comm,hh]
    exact ((le_add_of_nonneg_right (sq_nonneg _)).trans
      (le_add_of_nonneg_right (sq_nonneg _))).trans (le_add_of_nonneg_right (sq_nonneg _))

structure Grid (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Spectrum) (t u : ℝ) where
  a : H
  b : H
  c : H
  d : H
  aa : ⟪a,a⟫ = S.D t
  bb : ⟪b,b⟫ = S.D t
  cc : ⟪c,c⟫ = S.D t
  dd : ⟪d,d⟫ = S.D t
  ab : ⟪a,b⟫ = S.D (r t u)
  ac : ⟪a,c⟫ = S.D (r t u)
  bd : ⟪b,d⟫ = S.D (r t u)
  cd : ⟪c,d⟫ = S.D (r t u)
  ad : ⟪a,d⟫ = S.D (r t (2*u))
  bc : ⟪b,c⟫ = S.D (r t (2*u))

variable {S : Spectrum} {t u b p m : ℝ}

def Grid.Δ (G : Grid H S t u) : H := G.a-G.b-G.c+G.d

theorem Grid.identity (G : Grid H S t u) :
    ‖G.Δ‖^2 = 4*(S.D t-2*S.D (r t u)+S.D (r t (2*u))) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Grid.Δ,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,
    real_inner_comm G.b G.a,real_inner_comm G.c G.a,real_inner_comm G.d G.a,
    real_inner_comm G.c G.b,real_inner_comm G.d G.b,real_inner_comm G.d G.c]
  linarith only [G.aa,G.bb,G.cc,G.dd,G.ab,G.ac,G.bd,G.cd,G.ad,G.bc,
    real_inner_comm G.a G.b,real_inner_comm G.a G.c,real_inner_comm G.a G.d,
    real_inner_comm G.b G.c,real_inner_comm G.b G.d,real_inner_comm G.c G.d]

theorem Grid.read (G : Grid H S t u) :
    contrast S t u = ‖G.Δ‖^2/(4*S.D t) := by
  rw [contrast,G.identity]
  ring

theorem Grid.trial (G : Grid H S t u) (ht : S.cut < t) (y : H) (hy : y ≠ 0)
    (h : 4*p*S.D t*‖y‖^2 ≤ ⟪G.Δ,y⟫^2) : p ≤ contrast S t u := by
  have hc : ⟪G.Δ,y⟫^2 ≤ ‖G.Δ‖^2*‖y‖^2 := by
    rw [← mul_pow,← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _
  have hd := S.pos ht
  rw [G.read,le_div_iff₀ (by positivity)]
  exact le_of_mul_le_mul_right (by linarith only [h,hc]) (sq_pos_of_pos (norm_pos_iff.mpr hy))

theorem trial_gap (hm : 0 ≤ m) (hw : Ward.Packets m S.edge)
    (hb : 0 < b) (hp : 0 < p) (hu : p < 1)
    (hs : ∃ᶠ t in atTop, ∃ (G : Grid H S t (b*t)) (y : H),
      y ≠ 0 ∧ 4*p*S.D t*‖y‖^2 ≤ ⟪G.Δ,y⟫^2) :
    -Real.log (1-√p)/b ≤ m := by
  apply certificate S hm hw hb hp hu
  refine (hs.and_eventually (eventually_gt_atTop S.cut)).mono ?_
  rintro t ⟨⟨G,y,hy,hh⟩,ht⟩
  exact G.trial ht y hy hh

end YMMassGap.Bending.Square
