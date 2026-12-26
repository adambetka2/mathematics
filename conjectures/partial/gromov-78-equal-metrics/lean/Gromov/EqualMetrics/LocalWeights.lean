module

public import Gromov.EqualMetrics.SmoothChords

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}
open Set Gromov.Targets
open scoped ContDiff
variable {T J : Type} [Fintype T] {B : Set (Set (A T))} {hT : q < Fintype.card T}


namespace Fine
namespace Weights

variable (s : Weights hT B J) {w : Shift T} {S : Finset J} {N : ℕ}

def denom (S : Finset J) (N : ℕ) (w : Shift T) :=
  s.mass S w + Real.smoothTransition (1 / ((N:ℝ) + 1) - s.mass S w)

def coeff (S : Finset J) (N : ℕ) (i : S) (w : Shift T) := s.r i w / s.denom S N w

def window (S : Finset J) (N : ℕ) :=
  {w | s.Hosts S w ∧ 0 < depth hT w ∧ 1 / ((N:ℝ) + 1) < s.mass S w}

lemma windows_cover (hw : 0 < depth hT w) :
    ∃ (S : Finset J) (N : ℕ), s.window S N ∈ 𝓝 w := by
  obtain ⟨S,hS⟩ := s.hosts_near hw
  obtain ⟨N,hN⟩ := exists_nat_one_div_lt (s.mass_pos hw hS.self_of_nhds).2
  exact ⟨S,N,hS.and (((continuous_depth hT).continuousAt.eventually (lt_mem_nhds hw)).and
    ((s.mass_smooth S).continuous.continuousAt.eventually (lt_mem_nhds hN)))⟩

lemma denom_eq (hw : w ∈ s.window S N) : s.denom S N w = s.mass S w := by
  rw [denom,Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hw.2.2.le),add_zero]

lemma denom_pos (S : Finset J) (N : ℕ) (w : Shift T) : 0 < s.denom S N w := by
  have hp := s.mass_nonneg S w
  unfold denom
  rcases hp.eq_or_lt with he|hl
  · rw [← he,zero_add,sub_zero]
    exact Real.smoothTransition.pos_of_pos (by positivity)
  · exact add_pos_of_pos_of_nonneg hl (Real.smoothTransition.nonneg _)

lemma coeff_smooth (S : Finset J) (N : ℕ) (i : S) : ContDiff ℝ ∞ (s.coeff S N i) :=
  (s.smooth i).div ((s.mass_smooth S).add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (s.mass_smooth S))))
      fun w => (s.denom_pos S N w).ne'

lemma coeff_pos (S : Finset J) (N : ℕ) (i : S) (w : Shift T) : 0 ≤ s.coeff S N i w :=
  div_nonneg (s.pos _ _) (s.denom_pos _ _ _).le

lemma coeff_live (i : S) (h : s.coeff S N i w ≠ 0) : Good B (travel hT w) (s.u i) (s.v i) :=
  ((s.active _ _).mp (fun he => h (by rw [coeff,he,zero_div]))).2

def scheme (S : Finset J) (N : ℕ) : Scheme T S B (travel hT) (s.window S N) where
  u i := s.u i
  v i := s.v i
  r := s.coeff S N
  β := s.coeff S N
  smooth_r := s.coeff_smooth S N
  smooth_β := s.coeff_smooth S N
  pos_r := s.coeff_pos S N
  pos_β := s.coeff_pos S N
  total w hw := by
    simp only [coeff,← Finset.sum_div]
    exact (congrArg (· / s.denom S N w) (s.denom_eq hw).symm).trans
      (div_self (s.denom_pos _ _ _).ne')
  near i w hi := by
    have hg := s.coeff_live i hi
    exact ⟨hg.1,hg.2.2.trans (by norm_num)⟩
  live i w hi := ⟨(s.coeff_live i hi).1,(s.coeff_live i hi).2.1⟩
  reaches w hw := by
    obtain ⟨i,I,hI,hi⟩ := s.full (travel hT w) S
      fun j hj => hw.1 j ((s.active j w).mpr ⟨hw.2.1,hj⟩)
    exact ⟨i,I,fun j hj => div_ne_zero ((s.active j w).mpr ⟨hw.2.1,hI j hj⟩)
      (s.denom_pos _ _ _).ne',hi⟩

end Weights

end Fine

end Gromov.EqualMetrics.Folding
end
