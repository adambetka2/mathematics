module

public import Gromov.Physics.Projected.Dipole
public import Gromov.Physics.Projected.Solver

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Projected.Bridge

open Gromov.Physics.Einstein.SharpCost
open Transfer MomentTable Measurements Module

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {L : ℝ → ℝ → X →L[ℝ] Y} {E : ℝ → ℝ → Y →L[ℝ] State}
  {μ : Y →ₗ[ℝ] Source} {ε C : ℝ}

def HasTests (L : ℝ → ℝ → X →L[ℝ] Y) (E : ℝ → ℝ → Y →L[ℝ] State)
    (ε C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ ε → ∀ t : ℝ, |t| ≤ 1 →
    ∃ (L₀ : X →L[ℝ] Y) (S : Y →L[ℝ] X) (B : State →L[ℝ] Y)
      (M : Y →L[ℝ] State) (U V : State →L[ℝ] X),
      Tests (L t (s^2)) L₀ S B M (E t (s^2)) U V (Channels.weights t) (s^2) C

def Matches (E : ℝ → ℝ → Y →L[ℝ] State) (μ : Y →ₗ[ℝ] Source) (ε : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ ε → ∀ t : ℝ, |t| ≤ 1 → ∀ f i,
    s^2 * E t (s^2) f i = Dipole.polynomial (raw (μ f)) i s t

def Cost (L : ℝ → ℝ → X →L[ℝ] Y) (f : Y) (d : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
      ∃ x, L t (s^2) x = f ∧ s^d * ‖x‖ ≤ D

def measureAt (E : ℝ → ℝ → Y →L[ℝ] State) (s t : ℝ) :=
  normalized (s^2) (Channels.weights t) (E t (s^2))

theorem HasTests.solvers [CompleteSpace Y] (h : HasTests L E ε C) (hc : 1 ≤ C)
    (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧
    ∀ s : ℝ, 0 < s → s ≤ δ → ∀ t : ℝ, |t| ≤ 1 →
      ∃ R : Y →L[ℝ] X, Solves (L t (s^2)) (measureAt E s t) R C := by
  have hc' : 0 < C := by linarith
  let δ := min (min ε 1) (1/(12*C^4))
  have hδε : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hδ1 : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨δ,by unfold δ; positivity,hδε,hδ1,?_⟩
  intro s hs hs' t ht
  obtain ⟨_,_,_,_,_,_,hh⟩ := h s hs (hs'.trans hδε) t ht
  apply hh.solve hc (by positivity)
  have hr : s^2 ≤ s := by nlinarith only [hs, hs'.trans hδ1]
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity : 0 < 12*C^4)).mp
    (hr.trans (hs'.trans (min_le_right _ _)))

theorem Matches.at (hm : Matches E μ ε) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ ε) (ht : |t| ≤ 1) (f : Y) (i : Fin 10) :
    Dipole.polynomial (raw (μ f)) i s t =
      s^8 * (|t|^power i + s^2) * measureAt E s t f i := by
  rw [← hm s hs hs' t ht f i]
  unfold measureAt
  have he := scale_read (by positivity : 0 < s^2) (Channels.weights t) (E t (s^2)) f i
  unfold scale at he
  rw [← power_weight,abs_pow] at he
  rw [← he]
  ring

theorem Matches.bound_iff (hm : Matches E μ ε) {s t : ℝ}
    (hs : 0 < s) (hs' : s ≤ ε) (ht : |t| ≤ 1) (f : Y) (i : Fin 10)
    (d : ℕ) (hd : d ≤ 8) (K : ℝ) :
    |Dipole.polynomial (raw (μ f)) i s t| ≤ K * s^(8-d) * (|t|^power i + s^2) ↔
      s^d * |measureAt E s t f i| ≤ K := by
  rw [hm.at hs hs' ht, abs_mul, abs_of_pos (by positivity :
    0 < s^8 * (|t|^power i + s^2))]
  have he : s^8 = s^(8-d) * s^d := by rw [← pow_add, Nat.sub_add_cancel hd]
  rw [he]
  have hp : 0 < s^(8-d) * (|t|^power i + s^2) := by positivity
  conv_rhs => rw [← mul_le_mul_iff_right₀ hp]
  constructor <;> intro hh <;> linarith only [hh]

theorem HasTests.cost_iff [CompleteSpace Y] (h : HasTests L E ε C) (hc : 1 ≤ C)
    (he : 0 < ε) (hm : Matches E μ ε) (f : Y) (d : ℕ) (hd : d ≤ 8) :
    Cost L f d ↔ Bounded addr (raw (μ f)) d := by
  obtain ⟨η,hη,hηε,hη1,H⟩ := h.solvers hc he
  have hc' : 0 < C := by linarith
  constructor
  · rintro ⟨D,hD,δ,hδ,hl⟩ i
    refine ⟨2*C*D, by positivity,min δ η,by positivity,?_⟩
    intro s hs hs' t ht
    have hu := hs'.trans (min_le_right _ _)
    obtain ⟨R,hR⟩ := H s hs hu t ht
    obtain ⟨x,hx,hb⟩ := hl s hs (hs'.trans (min_le_left _ _)) t ht
    apply (hm.bound_iff hs (hu.trans hηε) ht f i d hd _).mpr
    have hh := hR.lower x
    rw [hx] at hh
    have hi : |measureAt E s t f i| ≤ 2*C*‖x‖ := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ _).trans ((le_add_of_nonneg_left (norm_nonneg f)).trans hh)
    calc
      _ ≤ s^d * (2*C*‖x‖) := mul_le_mul_of_nonneg_left hi (by positivity)
      _ = 2*C*(s^d*‖x‖) := by ring
      _ ≤ _ := by gcongr
  · intro hB
    unfold Bounded Weight.Uniform at hB
    choose D hD δ hδ hbound using hB
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ D Finset.univ_nonempty
    obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
    have hdi := hD i
    have hdj := hδ j
    refine ⟨14*C^3*(‖f‖+D i),by positivity,min (δ j) η,by positivity,?_⟩
    intro s hs hs' t ht
    have hu := hs'.trans (min_le_right _ _)
    obtain ⟨R,hR⟩ := H s hs hu t ht
    have hq : s^d * ‖measureAt E s t f‖ ≤ D i := by
      rw [mul_comm]
      apply (le_div_iff₀ (pow_pos hs d)).mp
      refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ D i / s^d)).mpr fun l => ?_
      rw [Real.norm_eq_abs, le_div_iff₀ (pow_pos hs d), mul_comm]
      have hδl := (hs'.trans (min_le_left _ _)).trans (hj l (Finset.mem_univ _))
      exact ((hm.bound_iff hs (hu.trans hηε) ht f l d hd _).mp
        (hbound l s hs hδl t ht)).trans (hi l (Finset.mem_univ _))
    refine ⟨R f,hR.right f,?_⟩
    have h1 := mul_le_of_le_one_left (norm_nonneg f) (pow_le_one₀ hs.le (hu.trans hη1) (n := d))
    calc
      _ ≤ s^d * (14*C^3*(‖f‖+‖measureAt E s t f‖)) :=
        mul_le_mul_of_nonneg_left (hR.upper f) (by positivity)
      _ = 14*C^3*(s^d*‖f‖+s^d*‖measureAt E s t f‖) := by ring
      _ ≤ _ := by gcongr

end Gromov.Physics.Projected.Bridge
