module

public import Gromov.Physics.WeakConstraint.Cost

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.WeakConstraint
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking Gromov.Physics.Dilation Sobolev
open scoped NNReal ENNReal Topology

open Filter

def Solves (t r s : ℝ) (x : X) (f : Y) : Prop :=
  ∃ (v : ℕ → Tests) (y : ℕ → Y),
    Tendsto (fun n => Dilation.insert (v n)) atTop (𝓝 (s • x)) ∧
    Tendsto y atTop (𝓝 (s • f)) ∧
    ∀ᶠ n in atTop, (∀ z ∈ ball, IsMetricAt (flatMetric + field (v n).1) z) ∧
      Represents (y n) (geometric t r (v n))

variable {δ A B K c η t r s : ℝ} {g f : Y} {x : X}

theorem Regular.iff (h : Regular t r δ A) (hs : 0 < s) (hx : ‖s • x‖ < δ) :
    Solves t r s x f ↔ scaled t r s x = f := by
  constructor
  · rintro ⟨v,y,hv,hy,he⟩
    have hu := tendsto_nhds_unique
      (h.identifies hx v hv y (he.mono fun _ h' => h'.2)) hy
    rw [scaled,hu,inv_smul_smul₀ hs.ne']
  · intro he
    obtain ⟨v,hv⟩ := approximation dense (s • x)
    refine ⟨v,fun n => constraint t r (Dilation.insert (v n)),hv,?_,?_⟩
    · have hq : s • f = constraint t r (s • x) := by
        rw [← he,scaled,smul_inv_smul₀ hs.ne']
      rw [hq]
      exact (h.continuous hx).tendsto.comp hv
    · filter_upwards [hv.norm.eventually (gt_mem_nhds hx)] with n hn
      exact h.test hn

namespace Family
variable (H : Family δ A B K c η g) (ht : |t| ≤ 1) (hr : 0 < r) (hr' : r ≤ η) (hs : 0 < s)

include H ht hr hr' hs

theorem iff_of_small (hx : ‖x‖ ≤ region t r s B) : Solves t r s x f ↔ scaled t r s x = f := by
  obtain ⟨_,_,_,h⟩ := H.coordinates t r ht hr hr'
  exact (H.regular t r ht hr hr').iff hs ((h s hs).2 x hx)

theorem lift (u : X) (hu : L t r u = f) (hn : 2*‖u‖ ≤ region t r s B) :
    ∃ y, Solves t r s y f ∧ ‖y‖ ≤ 2*‖u‖ := by
  obtain ⟨y,hy,hb,hm⟩ := H.solve ht hr hr' hs u hu hn
  exact ⟨y,((H.regular t r ht hr hr').iff hs hm).mpr hy,hb⟩

theorem project (hx : Solves t r s x f) (hn : ‖x‖ ≤ region t r s B) :
    ∃ y, L t r y = f ∧ ‖y‖ ≤ 2*‖x‖ :=
  H.reverse ht hr hr' hs x ((H.iff_of_small ht hr hr' hs hn).mp hx) hn

theorem compare (u : X) (hu : L t r u = f) (hn : 2*‖u‖ ≤ region t r s B)
    (hx : Solves t r s x f) : ∃ y, L t r y = f ∧ ‖y‖ ≤ 2*‖x‖ := by
  by_cases hh : ‖x‖ ≤ region t r s B
  · exact H.project ht hr hr' hs hx hh
  · exact ⟨u,hu,by linarith [norm_nonneg x]⟩

theorem repair (hf : 2*B*K*s*‖f‖ ≤ (d t r)^2) :
    ∃ x, Solves t r s x f ∧ d t r*‖x‖ ≤ 2*K*‖f‖ ∧ ‖s • x‖ < δ := by
  obtain ⟨x,hx,hb,hm⟩ := H.upper ht hr hr' hs hf
  exact ⟨x,((H.regular _ _ ht hr hr').iff hs hm).mpr hx,hb,hm⟩

theorem force {ε : ℝ} (hε : 0 < ε) (he : 2*B*K*s*ε ≤ (d t r)^2)
    (hx : Solves t r s x (ε • g)) : (c/2)*ε ≤ d t r*‖x‖ := by
  obtain ⟨R,hR,hu,_⟩ := H.coordinates t r ht hr hr'
  have hn : 2*‖R (ε • g)‖ ≤ region t r s B := by
    apply (mem_region _ _ H.Bpos hs).mpr
    apply le_of_mul_le_mul_left _ (d_pos t hr)
    have hB := H.Bpos
    have hh := hu (ε • g)
    rw [norm_smul,H.unit,mul_one,Real.norm_eq_abs,abs_of_pos hε] at hh
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2*B*s),he]
  obtain ⟨y,hy,hb⟩ := H.compare ht hr hr' hs _ (hR _) hn hx
  have hh : L t r (ε⁻¹ • y) = g := by rw [map_smul,hy,inv_smul_smul₀ hε.ne']
  have hu' := H.lower _ _ ht hr hr' _ hh
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hε),mul_left_comm,inv_mul_eq_div,
    le_div_iff₀ hε] at hu'
  linarith only [hu',mul_le_mul_of_nonneg_left hb (d_pos t hr).le]

end Family

theorem weak_sharp :
    ∃ η D K c : ℝ, ∃ g : Y, 0 < η ∧ 0 < D ∧ 0 < K ∧ 0 < c ∧ ‖g‖ = 1 ∧
    (∃ j : CcInfB EuclVec, g = (0, embedL2B j) ∧ tsupport j.1 ⊆ closedBallE (1/2)) ∧
    ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    (∀ f : Y, D*Real.sqrt r*‖f‖ ≤ (d t r)^2 →
      ∃ x, Solves t r (Real.sqrt r) x f ∧ d t r*‖x‖ ≤ K*‖f‖) ∧
    ∀ ε : ℝ, 0 < ε → D*Real.sqrt r*ε ≤ (d t r)^2 →
      ∀ x, Solves t r (Real.sqrt r) x (ε • g) → c*ε ≤ d t r*‖x‖ := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  have hB := H.Bpos
  have hK := H.Kpos
  have hc := H.cpos
  refine ⟨η,2*B*K,2*K,c/2,g,H.cut,by positivity,by positivity,by positivity,H.unit,H.smooth,
    fun t r ht hr hr' => ⟨fun f hf => ?_,fun ε hε he x =>
      H.force ht hr hr' (Real.sqrt_pos.mpr hr) hε he⟩⟩
  obtain ⟨x,hx,hb,_⟩ := H.repair ht hr hr' (Real.sqrt_pos.mpr hr) hf
  exact ⟨x,hx,hb⟩

theorem fibres :
    ∃ B η : ℝ, 0 < B ∧ 0 < η ∧ ∀ t r : ℝ, |t| ≤ 1 → 0 < r → r ≤ η →
    ∃ R : Y →L[ℝ] X, (∀ f, L t r (R f) = f) ∧ ∀ s : ℝ, 0 < s →
    ∀ f k, L t r k = 0 → 2*‖k+R f‖ ≤ region t r s B →
      ∃! x, ‖x‖ ≤ region t r s B ∧ Solves t r s x f ∧ hidden (L t r) R x = k := by
  obtain ⟨δ,A,B,K,c,η,g,H⟩ := family
  refine ⟨B,η,H.Bpos,H.cut,fun t r ht hr hr' => ?_⟩
  obtain ⟨R,hR,_,h⟩ := H.coordinates t r ht hr hr'
  refine ⟨R,hR,fun s hs f k hk hx => ?_⟩
  have he (x : X) (hn : ‖x‖ ≤ region t r s B) :
      Solves t r s x f ↔ L t r x + nonlinear t r s x = f := by
    rw [H.iff_of_small ht hr hr' hs hn,split t r hs]
  obtain ⟨x,⟨hn,hx,hk⟩,hu⟩ := (h s hs).1.fibre hR f k hk hx
  exact ⟨x,⟨hn,(he _ hn).mpr hx,hk⟩,fun y hy => hu y ⟨hy.1,(he _ hy.1).mp hy.2.1,hy.2.2⟩⟩

end Gromov.Physics.WeakConstraint
