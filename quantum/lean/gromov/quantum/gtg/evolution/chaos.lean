module

public import gromov.quantum.gtg.evolution.balance
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace Topology
open Finset Set Real
namespace Gromov.Quantum.GTG.Evolution

def tent (x : ℝ) := 1 - |2*x-1|

theorem tent_unit {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : tent x ∈ Icc (0:ℝ) 1 := by
  unfold tent
  exact ⟨sub_nonneg.mpr (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    sub_le_self _ (abs_nonneg _)⟩

/-- Lost squared separation when two points cross the fold. -/
def foldLoss (x y : ℝ) := 2*(|(2*x-1)*(2*y-1)| - (2*x-1)*(2*y-1))

theorem fold (x y : ℝ) :
    Step ((x-y)^2) ((tent x-tent y)^2) 4 (foldLoss x y) ∧ 0 ≤ foldLoss x y := by
  constructor
  · unfold Step tent foldLoss
    rw [abs_mul]
    nlinarith only [sq_abs (2*x-1), sq_abs (2*y-1)]
  · exact mul_nonneg (by norm_num) (sub_nonneg.mpr (le_abs_self _))

theorem separation (x y : ℝ) (n : ℕ) :
    (tent^[n] x - tent^[n] y)^2 ≤ 4^n*(x-y)^2 := by
  apply Step.iterate (E := fun i => (tent^[i] x-tent^[i] y)^2)
    (D := fun i => foldLoss (tent^[i] x) (tent^[i] y)) (by norm_num) _
    (fun _ => (fold _ _).2)
  intro i
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  exact (fold _ _).1

/-- A contracting inverse branch through each base point. -/
def Branches (F : ℝ → ℝ) (q : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1,
    ∃ z ∈ Icc (0:ℝ) 1, F z = y ∧ |z-x| ≤ q * |y-F x|

theorem tent_branches : Branches tent (1/2) := by
  intro x hx y hy
  obtain ⟨a,b⟩ := hy
  rcases le_total (2*x) 1 with h|h
  · refine ⟨y/2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · unfold tent
      rw [abs_of_nonpos (by linarith : 2*(y/2)-1 ≤ 0)]
      ring
    · unfold tent
      rw [abs_of_nonpos (by linarith : 2*x-1 ≤ 0),
        show y/2-x = 1/2*(y-(1- -(2*x-1))) by ring, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  · refine ⟨1-y/2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · unfold tent
      rw [abs_of_nonneg (by linarith : 0 ≤ 2*(1-y/2)-1)]
      ring
    · unfold tent
      rw [abs_of_nonneg (by linarith : 0 ≤ 2*x-1),
        show 1-y/2-x = -(1/2*(y-(1-(2*x-1)))) by ring, abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0:ℝ) < 1/2)]

variable {F : ℝ → ℝ} {q : ℝ}

theorem Branches.onto (h : Branches F q) (hq : 0 ≤ q)
    (unit : MapsTo F (Icc 0 1) (Icc 0 1)) (n : ℕ)
    {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    ∃ z ∈ Icc (0:ℝ) 1, F^[n] z = y ∧ |z-x| ≤ q^n := by
  induction n generalizing x with
  | zero =>
    refine ⟨y,hy,rfl,?_⟩
    rw [pow_zero]
    exact abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩
  | succ n ih =>
    obtain ⟨v,hv,he,hb⟩ := ih (unit hx)
    obtain ⟨z,hz,hf,hl⟩ := h x hx v hv
    refine ⟨z,hz,by rw [Function.iterate_succ_apply,hf,he],?_⟩
    rw [pow_succ']
    exact hl.trans (mul_le_mul_of_nonneg_left hb hq)

/-- Every sufficiently long iterate maps each relative neighborhood onto
the entire interval. This implies topological mixing. -/
theorem Branches.exact (h : Branches F q) (hq : 0 ≤ q) (hs : q < 1)
    (unit : MapsTo F (Icc 0 1) (Icc 0 1)) {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Icc (0:ℝ) 1, ∃ z ∈ Icc (0:ℝ) 1,
      F^[n] z = y ∧ |z-x| < ε := by
  obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he hs
  refine ⟨N,fun n hn y hy => ?_⟩
  obtain ⟨z,hz,hf,hl⟩ := h.onto hq unit n hx hy
  exact ⟨z,hz,hf,hl.trans_lt ((pow_le_pow_of_le_one hq hs.le hn).trans_lt hN)⟩


theorem tent_exact {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ y ∈ Icc (0:ℝ) 1, ∃ z ∈ Icc (0:ℝ) 1,
      tent^[n] z = y ∧ |z-x| < ε :=
  tent_branches.exact (by norm_num) (by norm_num) (fun _ => tent_unit) hx he

theorem sensitive {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ z ∈ Icc (0:ℝ) 1,
      |z-x| < ε ∧ 1/2 ≤ |tent^[n] z - tent^[n] x| := by
  obtain ⟨N,h⟩ := tent_exact hx he
  refine ⟨N,fun n hn => ?_⟩
  rcases le_total (tent^[n] x) (1/2) with hl|hl
  · obtain ⟨z,hz,hf,hs⟩ := h n hn 1 (right_mem_Icc.mpr zero_le_one)
    exact ⟨z,hz,hs,by rw [hf]; exact le_trans (by linarith) (le_abs_self _)⟩
  · obtain ⟨z,hz,hf,hs⟩ := h n hn 0 (left_mem_Icc.mpr zero_le_one)
    exact ⟨z,hz,hs,by rw [hf]; exact le_trans (by linarith) (neg_le_abs _)⟩

theorem periodic_dense {x ε : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ z ∈ Icc (0:ℝ) 1, tent^[n] z = z ∧ |z-x| < ε := by
  obtain ⟨N,h⟩ := tent_exact hx he
  let n := N+1
  obtain ⟨a,ha,fa,sa⟩ := h n (Nat.le_succ N) 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨b,hb,fb,sb⟩ := h n (Nat.le_succ N) 1 (right_mem_Icc.mpr zero_le_one)
  let f := fun y => tent^[n] y - y
  have ct : Continuous tent := by unfold tent; fun_prop
  have cf : Continuous f := (ct.iterate n).sub continuous_id
  have lo : f a ≤ 0 := sub_nonpos.mpr (fa.le.trans ha.1)
  have hi : 0 ≤ f b := sub_nonneg.mpr (hb.2.trans fb.ge)
  refine ⟨n,Nat.succ_pos _,?_⟩
  rw [abs_lt] at sa sb
  rcases le_total a b with hab|hab
  · obtain ⟨z,hz,e⟩ := intermediate_value_Icc hab cf.continuousOn (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨lo,hi⟩)
    exact ⟨z,⟨ha.1.trans hz.1,hz.2.trans hb.2⟩,sub_eq_zero.mp e,
      abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩
  · obtain ⟨z,hz,e⟩ := intermediate_value_Icc' hab cf.continuousOn (show (0:ℝ) ∈ Icc (f a) (f b) from ⟨lo,hi⟩)
    exact ⟨z,⟨hb.1.trans hz.1,hz.2.trans ha.2⟩,sub_eq_zero.mp e,
      abs_lt.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩⟩

end Gromov.Quantum.GTG.Evolution
