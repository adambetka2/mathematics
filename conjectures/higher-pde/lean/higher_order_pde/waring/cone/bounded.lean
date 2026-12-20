module

public import higher_order_pde.waring.cone.global

@[expose] public section

/-! Bounded-data universal pointwise Waring realization in ALL dimensions `n ≥ 1` and ALL
odd degrees `p ≥ 3` with width `(p + 1) * s_{n,p} + 1` (saving `p` coordinates over the
global unbounded formula `(p + 1) * (s_{n,p} + 1)` and recovering the sharp 1D strip width
`p + 2` at `n = 1`). -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Cone

open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets
open HigherOrderPDE.Waring.Exact HigherOrderPDE.Waring.Exact.Lower

variable {n p q : ℕ}

/-- Bounded-data universal realization width: `s_{n,p} * (p + 1) + 1`.
Equals `p + 2` for `n = 1`, `17` for `(2, 3)`, `41` for `(3, 3)`, `81` for `(4, 3)`. -/
abbrev boundedWidth (n p : ℕ) : ℕ := symDim n p * (p + 1) + 1

lemma boundedWidth_lt_size (hp : 0 < p) : boundedWidth n p < size n p := by
  unfold boundedWidth size
  nlinarith

lemma boundedWidth_one (p : ℕ) : boundedWidth 1 p = p + 2 := by
  unfold boundedWidth symDim
  simp

/-- Bounded pointwise realization predicate: smooth on `{z | ‖z.2‖ < rad}` and realizing every
differentiable symmetric `p`-tensor field whose values stay in the open ball `‖c x‖ < rad`. -/
def BoundedSectionAt (p : ℕ) (rad : ℝ) (H : Input n p → R q) : Prop :=
  (∀ z : Input n p, ‖z.2‖ < rad → ContDiffAt ℝ ∞ H z) ∧
  ∀ (c : R n → TenP n p) (x : R n),
    DifferentiableAt ℝ c x → IsSymTen (c x) → ‖c x‖ < rad →
      PhiP p (H ∘ along c) x = c x

section Construction

variable {B : Frame n p} (E : Extra B) (K : Knots p)

/-- Constant amplitude margin `M ≥ 1` ensuring `B.amplitude i c + M^p * E.b i ≠ 0`
for all `‖c‖ < rad` and all `i : Index n p`. -/
def Extra.constMargin (rad : ℝ) : ℝ :=
  1 + max 0 rad * ∑ i : Index n p, ‖B.amplitude i‖ / |E.b i|

lemma Extra.one_le_constMargin (rad : ℝ) : 1 ≤ E.constMargin rad := by
  unfold constMargin
  have h1 : 0 ≤ max 0 rad := le_max_left 0 rad
  have h2 : 0 ≤ ∑ i : Index n p, ‖B.amplitude i‖ / |E.b i| :=
    Finset.sum_nonneg fun i _ => div_nonneg (norm_nonneg _) (abs_nonneg _)
  linarith [mul_nonneg h1 h2]

lemma Extra.constMargin_pos (rad : ℝ) : 0 < E.constMargin rad :=
  lt_of_lt_of_le one_pos (E.one_le_constMargin rad)

/-- Constant-shifted weight on the `i`-th Veronese frame direction. -/
def Extra.constWeight (rad : ℝ) (i : Index n p) (c : TenP n p) : ℝ :=
  B.amplitude i c + (E.constMargin rad) ^ p * E.b i

lemma Extra.constWeight_smooth (rad : ℝ) (i : Index n p) :
    ContDiff ℝ ∞ (E.constWeight rad i) :=
  (B.amplitude i).contDiff.add contDiff_const

lemma Extra.constWeight_ne (hp : 1 ≤ p) (rad : ℝ) (i : Index n p)
    {c : TenP n p} (hc : ‖c‖ < rad) :
    E.constWeight rad i c ≠ 0 := by
  have hb : E.b i ≠ 0 := E.good i
  have hM1 : 1 ≤ E.constMargin rad := E.one_le_constMargin rad
  have hMp : E.constMargin rad ≤ (E.constMargin rad) ^ p :=
    le_self_pow₀ hM1 (by omega)
  have hrad_pos : 0 < rad := lt_of_le_of_lt (norm_nonneg c) hc
  have hamp : |B.amplitude i c / E.b i| ≤ max 0 rad * (‖B.amplitude i‖ / |E.b i|) := by
    rw [abs_div, ← Real.norm_eq_abs]
    have hle1 : ‖B.amplitude i c‖ ≤ ‖B.amplitude i‖ * ‖c‖ :=
      ContinuousLinearMap.le_opNorm (B.amplitude i) c
    have hle2 : ‖B.amplitude i‖ * ‖c‖ ≤ ‖B.amplitude i‖ * max 0 rad :=
      mul_le_mul_of_nonneg_left (le_trans hc.le (le_max_right 0 rad)) (norm_nonneg _)
    have hdiv : ‖B.amplitude i c‖ / |E.b i| ≤ (‖B.amplitude i‖ * max 0 rad) / |E.b i| :=
      div_le_div_of_nonneg_right (hle1.trans hle2) (abs_nonneg _)
    simpa [mul_div_assoc, mul_comm] using hdiv
  have hsum_le : max 0 rad * (‖B.amplitude i‖ / |E.b i|) ≤
      max 0 rad * ∑ j : Index n p, ‖B.amplitude j‖ / |E.b j| :=
    mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun j => ‖B.amplitude j‖ / |E.b j|)
        (fun j _ => div_nonneg (norm_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
      (le_max_left 0 rad)
  have hlt : |B.amplitude i c / E.b i| < (E.constMargin rad) ^ p := by
    have h1 : |B.amplitude i c / E.b i| < E.constMargin rad := by
      unfold constMargin; linarith
    exact lt_of_lt_of_le h1 hMp
  have hpos : 0 < B.amplitude i c / E.b i + (E.constMargin rad) ^ p := by
    linarith [(abs_lt.mp hlt).1]
  unfold constWeight
  rw [← div_mul_cancel₀ (B.amplitude i c) hb, ← add_mul]
  exact mul_ne_zero hpos.ne' hb

abbrev FrameKeys (n p : ℕ) := Index n p × Fin (p + 1)

def frameKey (n p : ℕ) : Fin (symDim n p * (p + 1)) ≃ FrameKeys n p :=
  (Fintype.equivFinOfCardEq (by simp [FrameKeys, Index])).symm

def Extra.constPoint (rad : ℝ) (i : Index n p) (z : Input n p) : Plane :=
  (covector (B.vector i) z.1, E.constWeight rad i z.2)

lemma Extra.constPoint_smooth (rad : ℝ) (i : Index n p) :
    ContDiff ℝ ∞ (E.constPoint rad i) :=
  ((covector (B.vector i)).contDiff.comp contDiff_fst).prodMk
    ((E.constWeight_smooth rad i).comp contDiff_snd)

def Extra.constBlock (rad : ℝ) (i : Index n p) : Input n p → R (p + 1) :=
  K.realize ∘ E.constPoint rad i

lemma Extra.constBlock_smooth (hp : 2 ≤ p) (rad : ℝ) (i : Index n p)
    {z : Input n p} (hz : ‖z.2‖ < rad) :
    ContDiffAt ℝ ∞ (E.constBlock K rad i) z :=
  (K.realize_smooth hp (z := E.constPoint rad i z)
    (E.constWeight_ne (by omega) rad i hz)).comp z (E.constPoint_smooth rad i).contDiffAt

/-- The `(p + 1) * s_{n,p} + 1`-component bounded-data Waring formula:
coordinate `0` is the single constant-shifted linear form `-M * ⟨E.w, x⟩`, and the remaining
`s_{n,p} * (p + 1)` coordinates are the `K.realize` blocks on the `s_{n,p}` frame directions. -/
def Extra.boundedFormula (rad : ℝ) (z : Input n p) : R (boundedWidth n p) :=
  Fin.cons (-(E.constMargin rad) * covector E.w z.1)
    (fun a : Fin (symDim n p * (p + 1)) =>
      E.constBlock K rad (frameKey n p a).1 z (frameKey n p a).2)

lemma Extra.boundedFormula_smooth (hp : 2 ≤ p) (rad : ℝ) {z : Input n p} (hz : ‖z.2‖ < rad) :
    ContDiffAt ℝ ∞ (E.boundedFormula K rad) z := by
  rw [contDiffAt_pi]
  intro a
  cases a using Fin.cases with
  | zero =>
    have hfun : (fun w : Input n p => E.boundedFormula K rad w 0) =
        fun w => -(E.constMargin rad) * covector E.w w.1 := rfl
    rw [hfun]
    exact contDiffAt_const.mul ((covector E.w).contDiff.comp contDiff_fst).contDiffAt
  | succ a =>
    have hfun : (fun w : Input n p => E.boundedFormula K rad w a.succ) =
        fun w => E.constBlock K rad (frameKey n p a).1 w (frameKey n p a).2 := rfl
    rw [hfun]
    exact contDiffAt_pi.mp (E.constBlock_smooth K hp rad (frameKey n p a).1 hz) (frameKey n p a).2

private lemma Extra.constPoint_fst {c : R n → TenP n p} {x : R n}
    (hc : DifferentiableAt ℝ c x) (rad : ℝ) (i : Index n p) (j : Fin n) :
    (d1 j (E.constPoint rad i ∘ along c) x).1 = B.vector i j := by
  have hh := (((E.constPoint_smooth rad i).differentiable (by simp) _).comp x
    (along_deriv hc)).hasFDerivAt
  have he := hh.fst.unique (covector (B.vector i)).hasFDerivAt
  exact (DFunLike.congr_fun he (basisVector j)).trans
    (by simpa only [d1, ContinuousLinearMap.fderiv] using d_covector (B.vector i) x j)

private lemma Extra.constBlock_pullback (hp : 2 ≤ p) (ho : Odd p) (rad : ℝ)
    {c : R n → TenP n p} {x : R n} (hc : DifferentiableAt ℝ c x) (hcx : ‖c x‖ < rad)
    (i : Index n p) (I : Fin p → Fin n) :
    (∑ r : Fin (p + 1), ∏ k : Fin p, d1 (I k) (E.constBlock K rad i ∘ along c) x r) =
      E.constWeight rad i (c x) * ∏ k : Fin p, B.vector i (I k) := by
  let G := E.constPoint rad i ∘ along c
  have hh := ((E.constPoint_smooth rad i).differentiable (by simp) _).comp x (along_deriv hc)
  have hz : (G x).2 ≠ 0 := E.constWeight_ne (by omega) rad i hcx
  have hd := (K.realize_smooth hp hz).differentiableAt (by simp)
  have he := K.identity hp ho hz (fun k => d1 (I k) G x)
  have hv (k : Fin p) : (d1 (I k) G x).1 = B.vector i (I k) := E.constPoint_fst hc rad i _
  simp_rw [hv] at he
  change (∑ r, ∏ k, fderiv ℝ (K.realize ∘ G) x (basisVector (I k)) r) = _
  rw [fderiv_comp _ hd hh]
  exact he

private lemma Extra.bounded_d1_zero (hp : 2 ≤ p) (rad : ℝ)
    {c : R n → TenP n p} {x : R n} (hc : DifferentiableAt ℝ c x) (hcx : ‖c x‖ < rad) (j : Fin n) :
    d1 j (E.boundedFormula K rad ∘ along c) x 0 = -(E.constMargin rad) * E.w j := by
  have hh := (((E.boundedFormula_smooth K hp rad hcx).differentiableAt (by simp)).comp x
    (along_deriv hc)).hasFDerivAt
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0 : Fin (boundedWidth n p))).hasFDerivAt.comp x hh
  have hlin : HasFDerivAt (fun y : R n => -(E.constMargin rad) * covector E.w y)
      ((-(E.constMargin rad)) • covector E.w) x :=
    (covector E.w).hasFDerivAt.const_mul (-(E.constMargin rad))
  have heq : (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) (0 : Fin (boundedWidth n p)) ∘
      (E.boundedFormula K rad ∘ along c)) =
      fun y : R n => -(E.constMargin rad) * covector E.w y := rfl
  rw [heq] at hproj
  have hu := hproj.unique hlin
  change fderiv ℝ (E.boundedFormula K rad ∘ along c) x (basisVector j) 0 = _
  have hv := DFunLike.congr_fun hu (basisVector j)
  simpa [ContinuousLinearMap.comp_apply, covector_apply, basisVector, Pi.single_apply,
    d_covector] using hv

private lemma Extra.bounded_d1_succ (hp : 2 ≤ p) (rad : ℝ)
    {c : R n → TenP n p} {x : R n} (hc : DifferentiableAt ℝ c x) (hcx : ‖c x‖ < rad)
    (a : Fin (symDim n p * (p + 1))) (j : Fin n) :
    d1 j (E.boundedFormula K rad ∘ along c) x a.succ =
      d1 j (E.constBlock K rad (frameKey n p a).1 ∘ along c) x (frameKey n p a).2 := by
  let i := frameKey n p a
  have hh := (((E.boundedFormula_smooth K hp rad hcx).differentiableAt (by simp)).comp x
    (along_deriv hc)).hasFDerivAt
  have hg := (((E.constBlock_smooth K hp rad i.1 hcx).differentiableAt (by simp)).comp x
    (along_deriv hc)).hasFDerivAt
  have he := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) a.succ).hasFDerivAt.comp x hh).unique
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) i.2).hasFDerivAt.comp x hg)
  exact DFunLike.congr_fun he (basisVector j)

theorem Extra.boundedSectionAt (hp : 2 ≤ p) (ho : Odd p) (rad : ℝ) :
    BoundedSectionAt p rad (E.boundedFormula K rad) := by
  refine ⟨fun z hz => E.boundedFormula_smooth K hp rad hz, fun c x hc hs hcx => ?_⟩
  funext I
  change (∑ a : Fin (boundedWidth n p), ∏ k : Fin p,
    d1 (I k) (E.boundedFormula K rad ∘ along c) x a) = c x I
  rw [Fin.sum_univ_succ]
  simp_rw [E.bounded_d1_zero K hp rad hc hcx, E.bounded_d1_succ K hp rad hc hcx]
  rw [Equiv.sum_comp (frameKey n p) (fun a =>
    ∏ k, d1 (I k) (E.constBlock K rad a.1 ∘ along c) x a.2), Fintype.sum_prod_type]
  simp_rw [E.constBlock_pullback K hp ho rad hc hcx]
  have hfirst : (∏ k : Fin p, (-(E.constMargin rad) * E.w (I k))) =
      -((E.constMargin rad) ^ p) * ∏ k : Fin p, E.w (I k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ho.neg_pow]
  rw [hfirst]
  let t : SymSlotP n p := symOfTuple I
  have hprod_eq (v : R n) : (∏ k : Fin p, v (I k)) = veronese p v t :=
    (tensor_product v I).symm
  simp_rw [hprod_eq, Extra.constWeight, Extra.b, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, B.expand]
  have hrec : ∑ i : Index n p, B.amplitude i (c x) * veronese p (B.vector i) t = c x (repT t) :=
    B.reconstruct (c x) t
  rw [hrec]
  have hsym : c x (repT t) = c x I := by
    obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq (I := repT t) (J := I) (symOfTuple_repT t)
    exact (hs σ _).symm.trans (congrArg (c x) hσ)
  rw [hsym]
  ring

end Construction

/-- **Bounded-data universal Waring realization in ALL dimensions `n ≥ 1` and ALL odd `p ≥ 3`**:
for every bound `rad : ℝ`, there exists a smooth pointwise formula
`H : ℝ^n × Ten^p(ℝ^n) → ℝ^{s_{n,p}(p+1)+1}` realizing EVERY differentiable symmetric
`p`-tensor field `c` with `‖c x‖ < rad`. -/
theorem bounded_odd (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) (rad : ℝ) :
    ∃ H : Input n p → R (boundedWidth n p), BoundedSectionAt p rad H := by
  obtain ⟨B⟩ := frame_exists hn p
  obtain ⟨E⟩ := extra_exists B
  obtain ⟨K⟩ := knots ho
  exact ⟨E.boundedFormula K rad, E.boundedSectionAt K hp ho rad⟩

end HigherOrderPDE.Waring.Cone
end
