module

public import Gromov.Physics.NonlinearCost.Compare

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.NonlinearCost
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Shrinking WeakConstraint

open Gromov.Physics.CostLaw

def Possible (f : Y) (M r t : ℝ) : Prop := ∃ x, Solves t r (Real.sqrt r) x f ∧ ‖x‖ ≤ M

variable {f : Y} {r t M K u v : ℝ}

theorem feasible (he : Equivalent t r (Real.sqrt r) f) (h : Possible f M r t) :
    Feasible f (2*M) r t := by
  obtain ⟨x,hx,hb⟩ := h
  obtain ⟨y,hy,hu⟩ := he.down x hx
  exact ⟨y,hy,hu.trans (by gcongr)⟩

theorem three :
    ∃ B K η : ℝ, 0 < B ∧ 0 < K ∧ 0 < η ∧
    ∀ r : ℝ, 0 < r → r ≤ η → ∀ f : Y, B*Real.sqrt r*‖f‖ ≤ r^8 →
    ∀ M : ℝ, sampled r (Possible f M r) → ∀ t : ℝ, |t| ≤ 1 → Possible f (K*M) r t := by
  obtain ⟨B,η,hB,hη,hη',h⟩ := uniform
  obtain ⟨K,δ,hK,hδ,_,hl⟩ := CostLaw.three
  refine ⟨B,4*K,min η δ,hB,by positivity,by positivity,fun r hr hr' f hf M hM t ht => ?_⟩
  have he (u : ℝ) (hu : |u| ≤ 1) := (h r _ hr (hr'.trans (min_le_left _ _))
    (Real.sqrt_pos.mpr hr) f hf u hu).1
  have hs : |Real.sqrt r| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]
    exact (hr'.trans (min_le_left _ _)).trans (hη'.trans (by norm_num))
  have hg : sampled r (Feasible f (2*M) r) :=
    ⟨feasible (he 0 (by simp)) hM.1,feasible (he 1 (by simp)) hM.2.1,feasible (he _ hs) hM.2.2⟩
  obtain ⟨R,hR,hu⟩ := hl r hr (hr'.trans (min_le_right _ _)) t ht
  obtain ⟨y,hy,hb⟩ := (he _ ht).up _ (hR f)
  exact ⟨y,hy,by linarith only [hb,hu f _ hg]⟩

def Fails (K r u v : ℝ) (f : Y) : Prop :=
  (∀ t, |t| ≤ 1 → ∃ x, Solves t r (Real.sqrt r) x (r^8 • f)) ∧
  ∃ M t : ℝ, 0 < M ∧ |t| ≤ 1 ∧ Possible (r^8 • f) M r u ∧ Possible (r^8 • f) M r v ∧
    ¬Possible (r^8 • f) (K*M) r t

theorem fails (hr : 0 < r) (hu : |u| ≤ 1) (hv : |v| ≤ 1) (he : Probes f r)
    (h : Miss (4*K) r u v f) : Fails K r u v f := by
  obtain ⟨M,t,hM,ht,h₁,h₂,h₃⟩ := h
  have hd : 0 < r^8 := by positivity
  have lift (z : ℝ) (hz : |z| ≤ 1) (h : Feasible f M r z) :
      Possible (r^8 • f) (2*(r^8*M)) r z := by
    obtain ⟨x,hx,hb⟩ := h
    obtain ⟨y,hy,hy'⟩ := (he z hz).1.up (r^8 • x) (by rw [map_smul,hx])
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hd] at hy'
    exact ⟨y,hy,hy'.trans (by gcongr)⟩
  refine ⟨fun z hz => (he z hz).2,2*(r^8*M),t,by positivity,ht,lift u hu h₁,lift v hv h₂,?_⟩
  intro hp
  obtain ⟨y,hy,hb⟩ := feasible (he _ ht).1 hp
  apply h₃
  refine ⟨(r^8)⁻¹ • y,by rw [map_smul,hy,inv_smul_smul₀ hd.ne'],?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_le_iff₀ hd]
  linarith only [hb]

theorem no_two :
    ∃ f g h : Y, SmoothSource f ∧ SmoothSource g ∧ SmoothSource h ∧
      ∀ K : ℝ, 0 < K → ∃ η : ℝ, 0 < η ∧
      ∀ r : ℝ, 0 < r → r ≤ η → ∀ u v : ℝ, |u| ≤ 1 → |v| ≤ 1 →
        Fails K r u v f ∨ Fails K r u v g ∨ Fails K r u v h := by
  obtain ⟨f,g,h,hf,hg,hh,hl⟩ := CostLaw.no_two
  obtain ⟨a,ha,_,h₁⟩ := probes f
  obtain ⟨b,hb,_,h₂⟩ := probes g
  obtain ⟨c,hc,_,h₃⟩ := probes h
  refine ⟨f,g,h,hf,hg,hh,fun K hK => ?_⟩
  obtain ⟨δ,hδ,ho⟩ := hl (4*K) (by positivity)
  refine ⟨min (min a b) (min c δ),by positivity,fun r hr hr' u v hu hv => ?_⟩
  simp only [le_min_iff] at hr'
  exact (ho _ hr hr'.2.2 _ _ hu hv).imp (fails hr hu hv (h₁ _ hr hr'.1.1))
    (Or.imp (fails hr hu hv (h₂ _ hr hr'.1.2)) (fails hr hu hv (h₃ _ hr hr'.2.1)))

end Gromov.Physics.NonlinearCost
