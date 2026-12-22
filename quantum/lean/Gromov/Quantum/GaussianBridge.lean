module

public import Gromov.Quantum.Currents
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped RealInnerProductSpace
open Gromov.Quantum.Transfer
namespace Gromov.Quantum.GaussianBridge

theorem symmetric_sample {v e : ℝ → ℝ} (hc : ContinuousOn v (Set.Icc 0 1))
    (hd : ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (e s) s) :
    ∃ s ∈ Set.Ioo (0:ℝ) 1, e s + e (1-s) = 2 * (v 1 - v 0) := by
  let f (s : ℝ) := v s - v (1-s)
  have hc' : ContinuousOn f (Set.Icc 0 1) := by
    refine hc.sub (hc.comp (f := fun s : ℝ => 1-s) (by fun_prop) ?_)
    rintro x ⟨hl,hu⟩
    exact ⟨by dsimp; linarith, by dsimp; linarith⟩
  have hd' (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt f (e s + e (1-s)) s := by
    have hs' : 1-s ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h := (hd s hs).sub ((hd _ hs').comp s ((hasDerivAt_id' s).const_sub 1))
    simpa only [f, Function.comp_def, Pi.sub_def, mul_neg_one, sub_neg_eq_add] using! h
  obtain ⟨s, hs, he⟩ := exists_hasDerivAt_eq_slope f (fun u => e u + e (1-u))
    zero_lt_one hc' hd'
  refine ⟨s, hs, ?_⟩
  simp only [f, sub_zero, sub_self, div_one] at he
  linarith only [he]

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

theorem mix {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) (u v : G) :
    ‖(1-s) • u + s • v‖^2 + ‖s • u + (1-s) • v‖^2 ≤ ‖u‖^2 + ‖v‖^2 := by
  have h := mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg ‖u-v‖)
  rw [norm_sub_sq_real] at h
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linarith only [h]

structure EdgeSpace (H K G : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [AddCommGroup K] [Module ℝ K] [NormedAddCommGroup G] [InnerProductSpace ℝ G] where
  J : K →ₗ[ℝ] H
  R : K →ₗ[ℝ] H
  left : K →ₗ[ℝ] G
  right : K →ₗ[ℝ] G
  projL : G →ₗ[ℝ] G
  projR : G →ₗ[ℝ] G
  shortL : ∀ x, ‖projL x‖ ≤ ‖x‖
  shortR : ∀ x, ‖projR x‖ ≤ ‖x‖

variable {K : Type*} [AddCommGroup K] [Module ℝ K]
variable {T : H →L[ℝ] H} {Ω : H} {β : ℝ}

namespace EdgeSpace
variable (E : EdgeSpace H K G)

def energy (g : K) : ℝ := ‖E.left g‖^2 + ‖E.right g‖^2

def Path (T : H →L[ℝ] H) (β : ℝ) (f : H) : Prop :=
  ∃ (v e : ℝ → ℝ) (g : ℝ → K) (u : ℝ → G),
    ContinuousOn v (Set.Icc 0 1) ∧ v 1 - v 0 = β * (‖f‖^2 - ‖T f‖^2) ∧
    ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (e s) s ∧ ‖u s‖^2 ≤ e s ∧
      E.J (g s) = T f ∧ E.left (g s) = (1-s) • E.projL (u s) ∧
      E.right (g s) = s • E.projR (u s) ∧
      2 * ⟪f,T f⟫ ≤ ⟪f,E.R (g s)⟫ + ⟪f,E.R (g (1-s))⟫

theorem lift {f : H} (p : E.Path T β f) :
    ∃ g, E.J g = T f ∧ ⟪f,T f⟫ ≤ ⟪f,E.R g⟫ ∧
      2 * E.energy g ≤ β * (‖f‖^2 - ‖T f‖^2) := by
  obtain ⟨v,e,g,u,hc,he,h⟩ := p
  obtain ⟨s,hs,hm⟩ := symmetric_sample hc (fun i hi => (h i hi).1)
  have hs' : 1-s ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨_,hu,hj,hl,hr,hf⟩ := h s hs
  obtain ⟨_,hu',hj',hl',hr',_⟩ := h _ hs'
  refine ⟨(2:ℝ)⁻¹ • (g s + g (1-s)), ?_, ?_, ?_⟩
  · rw [map_smul, map_add, hj, hj']
    module
  · rw [map_smul, map_add, real_inner_smul_right, inner_add_right]
    linarith only [hf]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (E.shortL ((1-s) • u s + s • u (1-s))) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (E.shortR (s • u s + (1-s) • u (1-s))) 2
  simp only [map_add, map_smul] at h₁ h₂
  rw [he] at hm
  simp only [energy, map_smul, map_add, hl, hr, hl', hr', sub_sub_cancel,
    norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)]
  linarith only [hu, hu', hm, h₁, h₂, mix (Set.Ioo_subset_Icc_self hs) (u s) (u (1-s))]

theorem stack (n : ℕ) {f : H} (p : ∀ j : ℕ, E.Path T β (T^[j] f)) :
    ∃ g : ℕ → K,
      (∑ j ∈ Finset.range n, T^[n-1-j] (E.J (g j))) = (n:ℝ) • T^[n] f ∧
      2 * (∑ j ∈ Finset.range n, E.energy (g j)) ≤ β * (‖f‖^2 - ‖T^[n] f‖^2) := by
  choose g hj _hr he using fun j => E.lift (p j)
  refine ⟨g, ?_, ?_⟩
  · have eq (j : ℕ) (h : j ∈ Finset.range n) : T^[n-1-j] (E.J (g j)) = T^[n] f := by
      have hh := Finset.mem_range.mp h
      rw [hj, ← Function.iterate_succ_apply' T j f, ← Function.iterate_add_apply,
        show n-1-j+(j+1) = n by omega]
    rw [Finset.sum_congr rfl eq, Finset.sum_const, Finset.card_range, Nat.cast_smul_eq_nsmul]
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.range n) (fun j _ => he j)).trans_eq ?_
  simp only [← Function.iterate_succ_apply' T _ f, ← Finset.mul_sum]
  rw [Finset.sum_range_sub' (fun j => ‖T^[j] f‖^2) n]
  rfl

def Slab (T : H →L[ℝ] H) (n : ℕ) (A : ℝ) : Prop :=
  ∀ g : ℕ → K, ‖∑ j ∈ Finset.range n, T^[n-1-j] (E.J (g j))‖^2 ≤
    2 * A * ∑ j ∈ Finset.range n, E.energy (g j)

theorem slab_bound {n : ℕ} {A : ℝ} (ha : 0 ≤ A) (hs : E.Slab T n A)
    {f : H} (p : ∀ j : ℕ, E.Path T β (T^[j] f)) :
    (n:ℝ)^2 * ‖T^[n] f‖^2 ≤ A * β * (‖f‖^2 - ‖T^[n] f‖^2) := by
  obtain ⟨g, hj, he⟩ := E.stack n p
  have hh := hs g
  rw [hj, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _), mul_pow] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left he ha]

theorem contraction {n : ℕ} {C A : ℝ} (hn : 0 < n) (ha : 0 ≤ A)
    (hs : E.Slab T n A) (hc : A * β ≤ C * (n:ℝ)^2)
    (B : Block T Ω) {f : H} (p : ∀ j : ℕ, E.Path T β (T^[j] f)) :
    (1+C) * ‖T^[n] f‖^2 ≤ C * ‖f‖^2 := by
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (B.iter_contract f n) 2)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)^2 by positivity)
  linarith only [E.slab_bound ha hs p, mul_le_mul_of_nonneg_right hc hd]

theorem dual {A : ℝ} (ha : 0 ≤ A) (B : Block T Ω)
    (p : ∀ f, E.Path T β f) {h : H}
    (hstat : ∀ g, ⟪h, E.J g⟫^2 ≤ 2 * A * E.energy g) :
    Current T (T h) (A * β) := by
  intro f
  obtain ⟨g, hJ, _, hE⟩ := E.lift (p f)
  rw [B.symm, ← hJ]
  rw [← hJ] at hE
  linarith only [hstat g, mul_le_mul_of_nonneg_left hE ha]

end EdgeSpace

theorem two_costs {u v x y p q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hx : x^2 ≤ u*p) (hy : y^2 ≤ v*q) :
    (x+y)^2 ≤ (u+v)*(p+q) := by
  have hh : 2*x*y ≤ u*q+v*p := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [mul_le_mul hx hy (sq_nonneg _) (mul_nonneg hu hp), sq_nonneg (u*q-v*p)]
  linarith only [hx, hy, hh]

theorem pullback (B : Block T Ω) {h : H} {p : ℝ} (hp : 0 ≤ p) (hT : Current T (T h) p) :
    Current T h (‖h‖^2+p) := by
  intro f
  have he := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm h (f - T (T f))) 2
  rw [sq_abs, mul_pow] at he
  have hh := two_costs (sq_nonneg _) hp (sq_nonneg _) (sub_nonneg.mpr (pow_le_pow_left₀
    (norm_nonneg _) (B.contract (T f)) 2)) he (hT (T f))
  rw [inner_sub_right, B.symm h (T f), sub_add_cancel, norm_sub_sq_real,
    ← B.symm f (T f), real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

theorem static_current {A : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ β) (B : Block T Ω)
    (E : EdgeSpace H K G) (p : ∀ f, E.Path T β f) {h : H}
    (hstat : ∀ g, ⟪h, E.J g⟫^2 ≤ 2 * A * E.energy g) :
    Current T h (‖h‖^2 + A * β) :=
  pullback B (mul_nonneg ha hb) (E.dual ha B p hstat)

end Gromov.Quantum.GaussianBridge

namespace Gromov.Quantum.GaussianBridge
open Filter Topology Real

variable {H G W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {K : Type*} [AddCommGroup K] [Module ℝ K]
  {T : H →L[ℝ] H} {Ω : H} {β A : ℝ}

theorem complementary (x y : H) :
    2 * ⟪x,y⟫ ≤ ‖x‖^2 + ‖y‖^2 := by
  have hh := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at hh
  linarith

theorem susceptibility {U Y : ℕ → W} {a d b : ℝ}
    (hu : ∀ᶠ n in atTop, ‖U n‖^2 = d)
    (hy : ∀ᶠ n in atTop, ‖Y n‖^2 ≤ b)
    (hc : Tendsto (fun n => ⟪U n,Y n⟫) atTop (𝓝 a)) : a^2 ≤ b*d := by
  apply le_of_tendsto (hc.pow 2)
  filter_upwards [hu,hy] with n hn hm
  have hh := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (U n) (Y n)) 2
  rw [sq_abs, mul_pow, mul_comm] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans_eq (by rw [hn]))

namespace EdgeSpace
variable (E : EdgeSpace H K G)

def Repeated (T : H →L[ℝ] H) (A : ℝ) (f : H) : Prop :=
  ∀ g, ⟪f, E.J g + E.R g⟫^2 ≤ 2 * A * E.energy g * (‖f‖^2 - ‖T f‖^2)

theorem repeated_bound (ha : 0 ≤ A) (B : Block T Ω) {f : H}
    (hp : E.Path T β f) (hs : E.Repeated T A f) :
    (2 * ⟪f,T f⟫)^2 ≤ A * β * (‖f‖^2 - ‖T f‖^2)^2 := by
  obtain ⟨g,hl,hr,he⟩ := E.lift hp
  have hh : 2 * ⟪f,T f⟫ ≤ ⟪f,E.J g + E.R g⟫ := by
    rw [inner_add_right, hl]
    linarith only [hr]
  have hd := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) (B.contract f) 2)
  apply (pow_le_pow_left₀ (mul_nonneg (by norm_num) (B.pos f)) hh 2).trans
  apply (hs g).trans
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he ha) hd]

theorem quotient (ha : 0 ≤ A) (hb : 0 ≤ β) (B : Block T Ω) {f : H}
    (hp : E.Path T β f) (hs : E.Repeated T A f)
    {r : ℝ} (hf : ‖f‖ = 1) (hr : ⟪f,T f⟫ = r) :
    2*r ≤ √(A*β) * (1-r^2) := by
  have hh := E.repeated_bound ha B hp hs
  rw [hf, one_pow, hr] at hh
  have hc := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm f (T f)) 2
  rw [sq_abs, hf, one_mul, hr] at hc
  have hd : 0 ≤ 1 - ‖T f‖^2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) (B.contract f) 2
    rw [hf, one_pow] at h
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sub_le_sub_left hc 1) (sqrt_nonneg (A*β)))
  apply le_of_sq_le_sq _ (mul_nonneg (sqrt_nonneg _) hd)
  rw [mul_pow (√(A*β))]
  rwa [Real.sq_sqrt (mul_nonneg ha hb)]

end EdgeSpace
end Gromov.Quantum.GaussianBridge

namespace Gromov.Quantum.GaussianBridge

theorem deficit {r b : ℝ} (hb : 0 ≤ b) (h : 2*r ≤ b*(1-r^2)) :
    1/(1+b) ≤ 1-r := by
  rw [div_le_iff₀ (by positivity)]
  linarith only [h, mul_nonneg hb (sq_nonneg (1-r))]

theorem innovation_sum (u : ℕ → ℝ) (c : ℝ) (j : ℕ) :
    c - u 1 + ∑ i ∈ Finset.range j, (u i - u (i+2)) =
      c + u 0 - (u j + u (j+1)) := by
  have hh := Finset.sum_range_sub' (fun i => u i + u (i+1)) j
  have he : (∑ i ∈ Finset.range j, (u i - u (i+2))) =
      ∑ i ∈ Finset.range j, (u i + u (i+1) - (u (i+1) + u (i+2))) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [he, hh]
  ring

end Gromov.Quantum.GaussianBridge

namespace Gromov.Quantum.GaussianBridge.Exterior

theorem by_parts (S M : ℕ → ℝ) (hz : S 0 = 0) (n : ℕ) :
    ∑ j ∈ Finset.range n, (S (j+1)^2 - S j^2) * M (j+1) =
      S n^2 * M n + ∑ j ∈ Finset.range n, S j^2 * (M j - M (j+1)) := by
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

def Bound (B : ℝ) (n : ℕ) (S M : ℕ → ℝ) : Prop :=
  ∑ j ∈ Finset.range n, (S (j+1)^2 - S j^2) * M (j+1) ≤
    B * ∑ j ∈ Finset.range n, (S (j+1) - S j)^2 * (M j - M (j+1))

theorem weighted {S M : ℕ → ℝ} {B : ℝ} {n : ℕ} (hz : S 0 = 0)
    (hm : ∀ j < n, M (j+1) ≤ M j) (hs : Bound B n S M)
    (hc : ∀ j < n, B * (S (j+1) - S j)^2 ≤ 1 + S j^2) :
    (1 + S n^2) * M n ≤ M 0 := by
  unfold Bound at hs
  rw [by_parts S M hz, Finset.mul_sum] at hs
  have hw := Finset.sum_le_sum (s := Finset.range n) (fun j hj =>
    mul_le_mul_of_nonneg_right (hc j (Finset.mem_range.mp hj))
      (sub_nonneg.mpr (hm j (Finset.mem_range.mp hj))))
  simp only [mul_assoc B, add_mul, one_mul, Finset.sum_add_distrib, Finset.sum_range_sub'] at hw
  linarith only [hs, hw]

def profile (r : ℝ) (j : ℕ) : ℝ := (r^j - (r^j)⁻¹) / 2

theorem increment {r : ℝ} (hr : 1 ≤ r) (j : ℕ) :
    profile r (j+1) - profile r j = (r - 1) * ((r^j + (r^j)⁻¹ / r) / 2) := by
  have : 0 < r := by linarith
  unfold profile
  rw [pow_succ]
  field_simp
  ring

theorem profile_cost {r B : ℝ} (hr : 1 ≤ r) (hc : B * (r-1)^2 ≤ 1) (j : ℕ) :
    B * (profile r (j+1) - profile r j)^2 ≤ 1 + profile r j^2 := by
  have : 0 < r := by linarith
  have hi : (r^j)⁻¹ / r ≤ (r^j)⁻¹ := div_le_self (by positivity) hr
  rw [increment hr, mul_pow, ← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
  rw [one_mul]
  have h : (r^j + (r^j)⁻¹ / r) / 2 ≤ (r^j + (r^j)⁻¹) / 2 := by linarith only [hi]
  apply (pow_le_pow_left₀ (by positivity) h 2).trans_eq
  unfold profile
  field_simp
  ring

theorem propagation {r B : ℝ} {M : ℕ → ℝ} {n : ℕ}
    (hr : 1 ≤ r) (hc : B * (r-1)^2 ≤ 1) (hn : 0 ≤ M n)
    (hm : ∀ j < n, M (j+1) ≤ M j) (hs : Bound B n (profile r) M) :
    (r^n)^2 * M n ≤ 4 * M 0 := by
  have hh := weighted (by simp [profile]) hm hs (fun j _ => profile_cost hr hc j)
  have he : (r^n)^2 ≤ 4 * (1 + profile r n^2) := by
    have hr' : 0 < r := by linarith
    have h := mul_inv_cancel₀ (show r^n ≠ 0 by positivity)
    unfold profile
    linarith only [h, sq_nonneg ((r^n)⁻¹)]
  linarith only [hh, mul_le_mul_of_nonneg_right he hn]

end Gromov.Quantum.GaussianBridge.Exterior

namespace Gromov.Quantum.GaussianBridge
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem symm_energy {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) {u v l r : W}
    {e : ℝ} (hu : ‖u‖^2 ≤ e) (hv : ‖v‖^2 ≤ e)
    (hl : 2 * ‖l‖ ≤ ‖(1-s) • u + s • v‖)
    (hr : 2 * ‖r‖ ≤ ‖s • u + (1-s) • v‖) :
    2 * (‖l‖^2 + ‖r‖^2) ≤ e := by
  linarith only [hu, hv, mix hs u v, pow_le_pow_left₀ (by positivity) hl 2,
    pow_le_pow_left₀ (by positivity) hr 2]

theorem reciprocal {v e : ℝ → ℝ} {q D : ℝ}
    (hc : ContinuousOn v (Set.Icc 0 1)) (h : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 < q + v s)
    (hd : ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (e s) s)
    (he : ∀ s ∈ Set.Ioo (0:ℝ) 1, (q + v s)^2 ≤ D * e s) :
    (q+v 0)*(q+v 1) ≤ D*(v 1-v 0) := by
  let f (s : ℝ) := -(q+v s)⁻¹
  have hc' : ContinuousOn f (Set.Icc 0 1) :=
    ((continuousOn_const.add hc).inv₀ (fun s hs => (h s hs).ne')).neg
  have hd' (s : ℝ) (hs : s ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt f (e s / (q+v s)^2) s := by
    have hh := (((hd s hs).const_add q).inv (h s (Set.Ioo_subset_Icc_self hs)).ne').neg
    convert hh using 1
    ring
  obtain ⟨s,hs,hm⟩ := exists_hasDerivAt_eq_slope f (fun t => e t / (q+v t)^2)
    zero_lt_one hc' hd'
  have h₀ := h 0 ⟨le_rfl, zero_le_one⟩
  have h₁ := h 1 ⟨zero_le_one, le_rfl⟩
  have hh : 1 ≤ D*(e s/(q+v s)^2) := by
    rw [← mul_div_assoc, le_div_iff₀ (pow_pos (h s (Set.Ioo_subset_Icc_self hs)) 2), one_mul]
    exact he s hs
  rw [hm] at hh
  simp only [f, sub_zero, div_one] at hh
  field_simp at hh
  linarith only [hh]

theorem sharp {v e : ℝ → ℝ} {q B : ℝ} (hb : 0 ≤ B) (hq : 0 < q)
    (hc : ContinuousOn v (Set.Icc 0 1)) (h : ∀ s ∈ Set.Icc (0:ℝ) 1, 0 ≤ v s)
    (hd : ∀ s ∈ Set.Ioo 0 1, HasDerivAt v (e s) s)
    (he : ∀ s ∈ Set.Ioo (0:ℝ) 1, (q+v s)^2 ≤ B * (1-v 0) * e s)
    (h₁ : v 1 = 1) (hl : q^2 ≤ v 0) (hu : v 0 ≤ 1) :
    q ≤ B * (1-q)^2 := by
  have hh := reciprocal hc (fun i hi => add_pos_of_pos_of_nonneg hq (h i hi)) hd he
  rw [h₁] at hh
  have ht := mul_le_mul_of_nonneg_right (add_le_add_right hl q) (show 0 ≤ q+1 by positivity)
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hu)
    (sub_le_sub_left hl 1) 2) hb
  apply le_of_mul_le_mul_right _ (show 0 < (q+1)^2 by positivity)
  linarith only [hh, ht, hw]

end Gromov.Quantum.GaussianBridge

namespace Gromov.Quantum.GaussianBridge.Exterior
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

theorem gram {g : ℕ → W} {S M : ℕ → ℝ} {n : ℕ}
    (hz : S 0 = 0) (hw : ∀ i < n, S i ≤ S (i+1))
    (h : ∀ j < n, ∀ i ≤ j, M (j+1) ≤ ⟪g i,g j⟫) :
    ∑ j ∈ Finset.range n, (S (j+1)^2 - S j^2) * M (j+1) ≤
      ‖∑ j ∈ Finset.range n, (S (j+1) - S j) • g j‖^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    let w (j : ℕ) := S (j+1) - S j
    have hc : 0 ≤ w n := sub_nonneg.mpr (hw n (by omega))
    have cross : S n * M (n+1) ≤ ⟪∑ i ∈ Finset.range n, w i • g i, g n⟫ := by
      rw [sum_inner]
      simp only [real_inner_smul_left]
      have ht : ∑ i ∈ Finset.range n, w i = S n := by
        simp only [w, Finset.sum_range_sub, hz, sub_zero]
      rw [← ht, Finset.sum_mul]
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi' := Finset.mem_range.mp hi
      exact mul_le_mul_of_nonneg_left (h n (by omega) i (by omega))
        (sub_nonneg.mpr (hw i (by omega)))
    have diag := h n (by omega) n le_rfl
    rw [real_inner_self_eq_norm_sq] at diag
    have induct := ih (fun i hi => hw i (by omega)) (fun j hj => h j (by omega))
    have a := mul_le_mul_of_nonneg_left cross hc
    have b := mul_le_mul_of_nonneg_left diag (sq_nonneg (w n))
    dsimp only [w] at a b
    rw [Finset.sum_range_succ, Finset.sum_range_succ, norm_add_sq_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    linarith only [induct, a, b]

theorem from_static {r B : ℝ} {M : ℕ → ℝ} {n : ℕ} (g : ℕ → W)
    (hr : 1 ≤ r) (hc : B * (r-1)^2 ≤ 1) (hn : 0 ≤ M n)
    (hm : ∀ j < n, M (j+1) ≤ M j) (h : ∀ j < n, ∀ i ≤ j, M (j+1) ≤ ⟪g i,g j⟫)
    (hs : ∀ c : ℕ → ℝ, ‖∑ j ∈ Finset.range n, c j • g j‖^2 ≤
      B * ∑ j ∈ Finset.range n, (c j)^2 * (M j - M (j+1))) :
    (r^n)^2 * M n ≤ 4 * M 0 := by
  have hw (i : ℕ) (_hi : i < n) : profile r i ≤ profile r (i+1) := by
    have : 0 < r := by linarith
    apply sub_nonneg.mp
    rw [increment hr]
    exact mul_nonneg (sub_nonneg.mpr hr) (by positivity)
  exact propagation hr hc hn hm ((gram (by simp [profile]) hw h).trans (hs _))

end Gromov.Quantum.GaussianBridge.Exterior
