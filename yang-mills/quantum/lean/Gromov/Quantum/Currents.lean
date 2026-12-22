module

public import Gromov.Quantum.Transfer

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Filter Topology YMMassGap
namespace Gromov.Quantum.Transfer

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {T : H →L[ℝ] H} {Ω : H} {a C ε : ℝ}

structure Edge (T : H →L[ℝ] H) (K : Type*) [NormedAddCommGroup K]
    [InnerProductSpace ℝ K] where
  left : H →ₗᵢ[ℝ] K
  right : H →ₗᵢ[ℝ] K
  cross : ∀ x y, ⟪left x,right y⟫ = ⟪T x,y⟫

def Current (T : H →L[ℝ] H) (h : H) (price : ℝ) : Prop :=
  ∀ g, ⟪h,g⟫^2 ≤ price * (‖g‖^2 - ‖T g‖^2)

theorem Edge.current (E : Edge T K) {Y : K} {h : H}
    (pair : ∀ g, ⟪Y,E.left g⟫ = ⟪h,g⟫)
    (null : ∀ g, ⟪Y,E.right g⟫ = 0) : Current T h (‖Y‖^2) := by
  intro g
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm Y
    (E.left g - E.right (T g))) 2
  rw [sq_abs, inner_sub_right, pair, null, sub_zero, mul_pow, norm_sub_sq_real,
    E.cross, real_inner_self_eq_norm_sq, E.left.norm_map, E.right.norm_map] at hc
  linarith only [hc]

theorem Edge.unique_min (E : Edge T K) {Y Z : K}
    (left : ∀ g, ⟪Y,E.left g⟫ = ⟪Z,E.left g⟫)
    (right : ∀ g, ⟪Y,E.right g⟫ = ⟪Z,E.right g⟫)
    (minY : ∀ W : K, (∀ g, ⟪W,E.left g⟫ = 0) → (∀ g, ⟪W,E.right g⟫ = 0) →
      ‖Y‖ ≤ ‖Y + W‖)
    (minZ : ∀ W : K, (∀ g, ⟪W,E.left g⟫ = 0) → (∀ g, ⟪W,E.right g⟫ = 0) →
      ‖Z‖ ≤ ‖Z + W‖) : Y = Z := by
  have aux (f : H →ₗᵢ[ℝ] K) (h : ∀ g, ⟪Y,f g⟫ = ⟪Z,f g⟫) (g : H) :
      ⟪(2:ℝ)⁻¹ • (Y-Z),f g⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_left, h, sub_self, mul_zero]
  have hl := aux _ left
  have hr := aux _ right
  have hu := minY (-((2:ℝ)⁻¹ • (Y-Z))) (fun g => by rw [inner_neg_left, hl, neg_zero])
    (fun g => by rw [inner_neg_left, hr, neg_zero])
  have hv := minZ _ hl hr
  rw [show Y + -((2:ℝ)⁻¹ • (Y-Z)) = (2:ℝ)⁻¹ • (Y+Z) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] at hu
  rw [show Z + (2:ℝ)⁻¹ • (Y-Z) = (2:ℝ)⁻¹ • (Y+Z) by module,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] at hv
  have hh := pow_le_pow_left₀ (norm_nonneg _) hu 2
  have hi := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [mul_pow, norm_add_sq_real] at hh hi
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  have he : ‖Y-Z‖^2 ≤ 0 := by rw [norm_sub_sq_real]; linarith only [hh,hi]
  nlinarith [norm_nonneg (Y-Z)]

def Corrected (T : H →L[ℝ] H) (f : H) (a C ε : ℝ) : Prop :=
  ∃ (h : H) (p : ℝ), Current T h p ∧ 0 ≤ p ∧
    2 * a * p ≤ C * ‖f‖^2 ∧ ‖f-h‖ ≤ ε * ‖f‖

theorem Edge.three_slice (E : Edge T K) {f h : H} {u v : K}
    (hu : ∀ g, ⟪u,E.left g⟫ = 0) (hv : ∀ g, ⟪v,E.left g⟫ = 0)
    (huv : ⟪u,v⟫ = 0) (hs : ‖u‖ = ‖v‖)
    (null : ∀ g, ⟪E.left h + v,E.right g⟫ = 0)
    (he : 0 ≤ ε)
    (fit : ‖E.left h + v + u‖^2 - ‖u-v‖^2 + (1-ε^2)*‖f‖^2 ≤
      2 * ⟪E.left h + v + u,E.left f⟫)
    (budget : a * (2 * ‖E.left h + v + u‖^2 - ‖u-v‖^2) ≤ C * ‖f‖^2) :
    Corrected T f a C ε := by
  have pair (g : H) : ⟪E.left h + v,E.left g⟫ = ⟪h,g⟫ := by
    rw [inner_add_left, hv, add_zero, E.left.inner_map_map]
  refine ⟨h,_,E.current pair null,sq_nonneg _,?_,?_⟩
  · rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm u (E.left h + v), inner_add_right, hu,
      huv, hs] at budget
    linarith only [budget]
  · rw [inner_add_left, pair, hu, norm_add_sq_real, norm_sub_sq_real,
      real_inner_comm u (E.left h + v), inner_add_right, hu, huv, hs, norm_add_sq_real,
      real_inner_comm v (E.left h), hv, E.left.norm_map] at fit
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg he (norm_nonneg _)),
      norm_sub_sq_real, real_inner_comm h f, mul_pow]
    linarith only [fit]

theorem Block.loss_decreases (B : Block T Ω) (f : H) :
    ‖T f‖^2 - ‖T (T f)‖^2 ≤ ‖f‖^2 - ‖T f‖^2 := by
  have h := sq_nonneg ‖f - T (T f)‖
  rw [norm_sub_sq_real, ← B.symm, real_inner_self_eq_norm_sq] at h
  linarith only [h]

theorem Block.loss_iter (B : Block T Ω) (f : H) (n : ℕ) :
    (n:ℝ) * (‖T^[n] f‖^2 - ‖T (T^[n] f)‖^2) ≤ ‖f‖^2 - ‖T^[n] f‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    linarith only [ih, mul_le_mul_of_nonneg_left (B.loss_decreases (T^[n] f))
      (show 0 ≤ (n:ℝ)+1 by positivity)]

theorem Block.iter_contract (B : Block T Ω) (f : H) (n : ℕ) :
    ‖T^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (B.contract _).trans ih

theorem Block.correlation (B : Block T Ω) {f : H} {n : ℕ} {r : ℝ}
    (ha : 0 < a) (hc : 0 ≤ C) (he : 0 ≤ ε) (hr : ε < r)
    (hcost : C * (1-r) < a * n * (r-ε)^2)
    (test : Corrected T f a C ε) :
    ⟪f,T^[n] f⟫ ≤ r * ‖f‖^2 := by
  obtain ⟨h,p,hu,hp,hb,hres⟩ := test
  by_contra! hbad
  have hf : 0 < ‖f‖ := norm_pos_iff.mpr (by rintro rfl; simp at hbad)
  let g := T^[n] f
  have hcs := (le_abs_self _).trans (abs_real_inner_le_norm (f-h) g)
  have he' := hcs.trans (mul_le_mul hres (B.iter_contract f n) (norm_nonneg _)
    (mul_nonneg he hf.le))
  rw [inner_sub_left] at he'
  have hl : (r-ε)*‖f‖^2 ≤ ⟪h,g⟫ := by linarith only [he', hbad]
  have hi := (pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hr.le) (sq_nonneg _))
    hl 2).trans (hu g)
  have hd : 0 ≤ ‖g‖^2 - ‖T g‖^2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (B.contract _) 2)
  have hg : (n:ℝ) * (‖g‖^2 - ‖T g‖^2) ≤ 2*(1-r)*‖f‖^2 := by
    have hh := sq_nonneg ‖f-g‖
    rw [norm_sub_sq_real] at hh
    exact (B.loss_iter f n).trans (by linarith only [hh,hbad])
  have h₁ := mul_le_mul_of_nonneg_left hi (show 0 ≤ 2*a*(n:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hb (mul_nonneg (Nat.cast_nonneg n) hd)
  have h₃ := mul_le_mul_of_nonneg_left hg (mul_nonneg hc (sq_nonneg ‖f‖))
  linarith only [h₁,h₂,h₃,mul_lt_mul_of_pos_right hcost (pow_pos hf 4)]

end Gromov.Quantum.Transfer

namespace Gromov.Quantum.Transfer

def Tested (S : ContinuousOSSystem) (A : ℕ → DiscreteOSSystem) (τ C ε : ℝ) : Prop :=
  ∀ F : S.Obs,
    let x := center (osContVac S) (osContEmbed S F)
    ∃ (v : ∀ k, OSHilbert (A k)) (n : ℕ → ℕ) (a c e : ℕ → ℝ),
      Tendsto (fun k => ‖v k‖) atTop (𝓝 ‖x‖) ∧
      Tendsto (fun k => ⟪v k, (osTransfer (A k))^[n k] (v k)⟫) atTop
        (𝓝 ⟪x, osContSemigroup S τ x⟫) ∧
      Tendsto (fun k => a k * (n k : ℝ)) atTop (𝓝 τ) ∧
      Tendsto c atTop (𝓝 C) ∧ Tendsto e atTop (𝓝 ε) ∧
      ∃ᶠ k in atTop, 0 < a k ∧ 0 ≤ c k ∧ 0 ≤ e k ∧
        Corrected (osTransfer (A k)) (v k) (a k) (c k) (e k)

variable {S : ContinuousOSSystem} {A : ℕ → DiscreteOSSystem} {τ C ε m : ℝ}

theorem Tested.gap (h : Tested S A τ C ε) (ht : 0 < τ) (hm : 0 < m)
    (hr : ε < Real.exp (-m*τ))
    (hcost : C * (1-Real.exp (-m*τ)) < τ * (Real.exp (-m*τ)-ε)^2) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m := by
  let r := Real.exp (-m*τ)
  let P := center (osContVac S)
  let T := osContSemigroup S τ
  have hall (z : OSContHilbert S) : ⟪P z, T (P z)⟫ ≤ r * ‖P z‖^2 := by
    refine UniformSpace.Completion.induction_on z
      (isClosed_le (P.continuous.inner (𝕜 := ℝ) (T.continuous.comp P.continuous))
        (continuous_const.mul (P.continuous.norm.pow 2))) ?_
    intro u
    obtain ⟨F,rfl⟩ := osContQuot_surjective S u
    change ⟪P (osContEmbed S F), T (P (osContEmbed S F))⟫ ≤ r * ‖P (osContEmbed S F)‖^2
    obtain ⟨v,n,a,c,e,hv,hv',ha,hc,he,hgood⟩ := h F
    by_contra! hbad
    have hh := (tendsto_const_nhds.mul (hv.pow 2)).eventually_lt hv' hbad
    have bh := (hc.mul (tendsto_const_nhds (x := 1-r))).eventually_lt
      (ha.mul (((tendsto_const_nhds (x := r)).sub he).pow 2)) hcost
    apply hgood
    filter_upwards [hh, bh, he.eventually_lt_const hr] with k hk hb hk'
    rintro ⟨hak,hck,hek,test⟩
    exact hk.not_ge ((blockOS (A k)).correlation hak hck hek hk' hb test)
  rw [continuous_iff_block S hm ht]
  intro x hx
  have hh := hall x
  rw [show P x = x from center_eq hx] at hh
  rw [inner_sub_right, real_inner_self_eq_norm_sq]
  linarith only [hh]

theorem Tested.below (h : ∀ τ > 0, Tested S A τ C ε)
    (hc : 0 ≤ C) (he : ε < 1) (hm : 0 < m) (hm' : C*m < (1-ε)^2) :
    HasContinuousGap (osContSemigroup S) (osContVac S) m := by
  have ht : Tendsto (fun t : ℝ => Real.exp (-m*t)) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa using ((continuous_const.mul continuous_id' :
      Continuous (fun t : ℝ => -m*t)).rexp.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
  have hp : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨τ,hτ,hr,hq⟩ := (hp.and
    ((ht.eventually_const_lt he).and
    (((ht.sub_const ε).pow 2).eventually_const_lt hm'))).exists
  change 0 < τ at hτ
  apply (h τ hτ).gap hτ hm hr
  have hb : 1 - Real.exp (-m*τ) ≤ m*τ := by linarith only [Real.add_one_le_exp (-m*τ)]
  linarith only [mul_le_mul_of_nonneg_left hb hc, mul_lt_mul_of_pos_left hq hτ]

theorem continuous_of_currents (hc : 0 < C) (he : ε < 1)
    (h : ∀ τ > 0, Tested S A τ C ε) :
    HasContinuousGap (osContSemigroup S) (osContVac S) ((1-ε)^2/C) := by
  let b := (1-ε)^2/C
  have hb : 0 < b := div_pos (pow_pos (sub_pos.mpr he) _) hc
  rw [continuous_iff_block S hb zero_lt_one]
  intro x hx
  have hh : Tendsto (fun m : ℝ => (1 - Real.exp (-m*1)) * ‖x‖^2) (𝓝[<] b)
      (𝓝 ((1 - Real.exp (-b*1)) * ‖x‖^2)) :=
    (show Continuous (fun m : ℝ => (1 - Real.exp (-m*1)) * ‖x‖^2) by
      fun_prop).continuousWithinAt.tendsto
  apply le_of_tendsto hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds hb)] with m hmb hm
  have hm' : C*m < (1-ε)^2 := by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hmb
  exact (continuous_iff_block S hm zero_lt_one).mp (Tested.below h hc.le he hm hm') x hx

end Gromov.Quantum.Transfer
