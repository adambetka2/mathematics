module

public import Gromov.Physics.Freedom.Joint

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Freedom
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Curvature
open scoped Topology
open Filter
open Modes Obstruction
open scoped NNReal

open CostLaw WeakConstraint

variable {U : Submodule ℝ Out} {P : Out →L[ℝ] U} {t r C D K ε : ℝ}
  {S : Y × U →L[ℝ] X}

structure System (t r K ε : ℝ) (P : Out →L[ℝ] U) (S : Y × U →L[ℝ] X) : Prop where
  proj : Projection U P
  right : ∀ y, joint t r P (S y) = y
  pay : ∀ y, ‖S y‖ ≤ K*price t r y
  force : ∀ x, price t r (joint t r P x) ≤ K*‖x‖
  worst : ∀ y : Y × U, d t r * price t r y ≤ K*‖y‖
  err : ∀ u, ‖tensor (S (0,u)) - u.val‖ ≤ ε*‖u‖

theorem System.control (h : System t r K ε P S) (hk : 0 < K) (hr : 0 < r) (y : Y × U) :
    d t r * ‖S y‖ ≤ K^2*‖y‖ := by
  refine (mul_le_mul_of_nonneg_left (h.pay y) (d_pos t hr).le).trans ?_
  rw [mul_left_comm,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.worst y) hk.le

theorem worst_price (hC : 1 ≤ C) (hD : 0 < D) (hr : 0 < r) (hd : d t r ≤ 1)
    {R : Y →L[ℝ] X} (hR : Projected.Transfer.Solves (L t r) (Q t r) R C)
    {G : Y →L[ℝ] X} (hg : ∀ f, L t r (G f) = f) (hn : ∀ f, d t r * ‖G f‖ ≤ D*‖f‖)
    (y : Y × U) : d t r * price t r y ≤ (2*C*D+1)*‖y‖ := by
  have hc : 0 < C := lt_of_lt_of_le one_pos hC
  have hu : profile t r (L t r (G y.1)) ≤ 2*C*‖G y.1‖ := hR.lower _
  rw [hg] at hu
  rw [price,mul_add,add_mul,one_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left hu (d_pos t hr).le).trans ?_)
    ((mul_le_of_le_one_left (norm_nonneg _) hd).trans (norm_snd_le _))
  rw [mul_left_comm, mul_assoc (2*C)]
  exact mul_le_mul_of_nonneg_left ((hn y.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le y) hD.le)) (by positivity)

theorem linear :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
    ∃ η : ℝ, 0 < η ∧ η ≤ 1/2 ∧ ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
      [FiniteDimensional ℝ F] (A : Out →L[ℝ] F), ∃ (U : Submodule ℝ Out) (P : Out →L[ℝ] U),
      Window A U P ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
        ∃ S : Y × U →L[ℝ] X, System t r K ε P S := by
  obtain ⟨C,D,hC,hD,h⟩ := fixed_space
  obtain ⟨b,N,hb,_,hN,H⟩ := Transition.upper
  let K := max 1 (max (rate C D) (max (2*C+‖tensor‖) (2*C*N+1)))
  have he : rate C D ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have he' : max (2*C+‖tensor‖) (2*C*N+1) ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,le_max_left _ _,fun ε hε => ?_⟩
  obtain ⟨a,ha,ha',h'⟩ := h _ hε
  refine ⟨min a b,by positivity,(min_le_left _ _).trans ha',fun F _ _ _ A => ?_⟩
  obtain ⟨U,P,hw,hg⟩ := h' F A
  refine ⟨U,P,hw,fun t r ht hr hr' => ?_⟩
  have hr₀ := hr'.trans (min_le_left _ _)
  obtain ⟨G,hG,hn,_⟩ := H t r ht hr (hr'.trans (min_le_right _ _))
  obtain ⟨R,J,hR,hJ⟩ := hg t r ht hr hr₀
  refine ⟨assemble R J P,hw.toProjection,combined hR.right hJ,fun y => ?_,
    fun x => ?_,fun y => ?_,pickup hJ⟩
  · exact (high hC hD hR hw.toProjection hJ y).trans
      (mul_le_mul_of_nonneg_right he (nonneg t r y))
  · exact (low hR hw.toProjection x).trans
      (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans he') (norm_nonneg _))
  · exact (worst_price hC hN hr (d_le ht hr (hr₀.trans ha')) hR hG hn y).trans
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans he') (norm_nonneg _))

end Gromov.Physics.Freedom
