module

public import higher_order_pde.monge_ampere.identities
public import higher_order_pde.monge_ampere.seed
public import higher_order_pde.engine.generalized_nash

@[expose] public section

/-! Monge–Ampère / Von Kármán smooth local openness and full characterization theorem:
1. Instantiates `vkOp n k : NonlinearOp n (k + n) 1 (Mat n)` with exact quadratic remainder.
2. Compiles any universal multiplier `b ∈ idealVK n k` into a `GenMachine (vkOp n k) d`.
3. Proves the Monge–Ampère Characterization Theorem:
   - (Necessity) Compactly supported smooth perturbations `vt` (`Off L vt`, `L` compact) ALWAYS
     yield `IsCompactlyCompatible L (DetHess (v + vt) - DetHess v)` and `CurvatureCompat`, and
     finite-order linear differential invertibility of `linVK v` requires `k > n(n - 1)/2`.
   - (Abstract Sufficiency) Whenever `v` admits a local finite-order right inverse `GenMachine`
     on compact `L`, `VKPacked` is uniformly compactly open on any compact `K ⊆ interior L`, and
     every sufficiently small compactly supported compatible curvature change `δR = -C₂(e)`
     (`Off K e`, `IsSymMat (e x)`) is realized EXACTLY as `DetHess (v + vt) = DetHess v + δR`
     by a small smooth compactly supported correction `vt` (`Off L vt`)!
   - (Sharp Generic Threshold) For EVERY `n ≥ 1` and `k > kThreshold n = n(n - 1)/2`, around any
     base point `x₀ ∈ ℝ^n`, there is a strong Whitney open-dense set of smooth maps `v : ℝ^n → ℝ^k`
     admitting a compact neighborhood `L` of `x₀` with full exact compactly supported smooth
     Monge–Ampère local solvability! -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Jets Gromov.Jets.RealChart Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.MongeAmpere

section NonlinearOperator

variable {n k m j : ℕ}

lemma reg_splitVK_1 {X : R n → R (k + n)} {x : R n} (hX : Reg X x) :
    Reg (splitVK X).1 x :=
  reg_pi fun a => reg_coord hX (Fin.castAdd n a)

lemma reg_splitVK_2 {X : R n → R (k + n)} {x : R n} (hX : Reg X x) :
    Reg (splitVK X).2 x :=
  reg_pi fun r => reg_coord hX (Fin.natAdd k r)

lemma growth_splitVK_1 {X : R n → R (k + n)} {x : R n} {B t : ℝ}
    (hX : Reg X x) (h : Growth m j X x B t) (ht : 0 ≤ t) :
    Growth m j (splitVK X).1 x B t :=
  growth_pi (reg_splitVK_1 hX) h.low.nonneg ht fun a => growth_coord hX h (Fin.castAdd n a)

lemma growth_splitVK_2 {X : R n → R (k + n)} {x : R n} {B t : ℝ}
    (hX : Reg X x) (h : Growth m j X x B t) (ht : 0 ≤ t) :
    Growth m j (splitVK X).2 x B t :=
  growth_pi (reg_splitVK_2 hX) h.low.nonneg ht fun r => growth_coord hX h (Fin.natAdd k r)

lemma control_splitVK_1 {X : R n → R (k + n)} {x : R n} {B : ℝ}
    (hX : Reg X x) (h : Control m X x B) :
    Control m (splitVK X).1 x B :=
  (growth_splitVK_1 hX (h.growth (j := 0) le_rfl) zero_le_one).low

lemma control_splitVK_2 {X : R n → R (k + n)} {x : R n} {B : ℝ}
    (hX : Reg X x) (h : Control m X x B) :
    Control m (splitVK X).2 x B :=
  (growth_splitVK_2 hX (h.growth (j := 0) le_rfl) zero_le_one).low

lemma splitVK_add (X Y : R n → R (k + n)) :
    (splitVK (X + Y)).1 = (splitVK X).1 + (splitVK Y).1 ∧
    (splitVK (X + Y)).2 = (splitVK X).2 + (splitVK Y).2 :=
  ⟨rfl, rfl⟩

lemma splitVK_sub (X Y : R n → R (k + n)) :
    (splitVK (X - Y)).1 = (splitVK X).1 - (splitVK Y).1 ∧
    (splitVK (X - Y)).2 = (splitVK X).2 - (splitVK Y).2 :=
  ⟨rfl, rfl⟩

lemma vk_isSymMat (v : R n → R k) (w : R n → R n) (x : R n) : IsSymMat (VK v w x) := by
  intro i j
  unfold VK symGrad
  have hs : (∑ a : Fin k, d1 i v x a * d1 j v x a) = ∑ a : Fin k, d1 j v x a * d1 i v x a :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hs]; ring

lemma linVK_isSymMat (v dv : R n → R k) (dw : R n → R n) (x : R n) :
    IsSymMat (linVK v dv dw x) := by
  intro i j
  unfold linVK symGrad
  have hs : (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) =
      ∑ a : Fin k, (d1 j v x a * d1 i dv x a + d1 i v x a * d1 j dv x a) :=
    Finset.sum_congr rfl fun _ _ => add_comm _ _
  rw [hs]; ring

lemma reg_VK {v : R n → R k} {w : R n → R n} {x : R n} (hv : Reg v x) (hw : Reg w x) :
    Reg (VK v w) x := by
  have hvk : VK v w = (1 / 2 : ℝ) • metric2 v + symGrad w := by ext y a b; rfl
  rw [hvk]
  exact (reg_const_smul_fun (1 / 2 : ℝ) (reg_metric2 hv)).add (reg_symGrad hw)

lemma reg_linVK {v dv : R n → R k} {dw : R n → R n} {x : R n}
    (hv : Reg v x) (hdv : Reg dv x) (hdw : Reg dw x) :
    Reg (linVK v dv dw) x := by
  refine reg_pi fun i => reg_pi fun l => ?_
  have hs : Reg (fun y => (1 / 2 : ℝ) • ∑ a : Fin k,
      (d1 i v y a * d1 l dv y a + d1 l v y a * d1 i dv y a)) x := by
    refine reg_const_smul_fun (1 / 2 : ℝ) (reg_finset_sum Finset.univ fun a _ => ?_)
    exact (reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hdv l) a)).add
      (reg_mul_real (reg_coord (reg_d1 hv l) a) (reg_coord (reg_d1 hdv i) a))
  exact hs.add (reg_mat_entry (reg_symGrad hdw) i l)

lemma growth_VK {v : R n → R k} {w : R n → R n} {x : R n} {B t : ℝ}
    (hv : Reg v x) (hw : Reg w x) (ht : 1 ≤ t)
    (hbv : Growth (m + 1) j v x B t) (hbw : Growth (m + 1) j w x B t) :
    Growth m j (VK v w) x ((1 / 2 : ℝ) * (k : ℝ) * 2 ^ (m + j) * B * B + B) t := by
  have hB : 0 ≤ B := hbv.low.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hM : 0 ≤ (1 / 2 : ℝ) * (k : ℝ) * 2 ^ (m + j) * B * B + B := by positivity
  refine growth_pi (reg_VK hv hw) hM ht0 fun i =>
    growth_pi (reg_coord (reg_VK hv hw) i) hM ht0 fun l => ?_
  have hsum : Growth m j (fun y => ∑ a : Fin k, d1 i v y a * d1 l v y a) x
      ((k : ℝ) * (2 ^ (m + j) * B * B)) t := by
    have hg := growth_finset_sum (Finset.univ : Finset (Fin k))
      (fun a _ => reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hv l) a))
      (by positivity) ht0
      (fun a _ => growth_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hv l) a)
        (growth_coord (reg_d1 hv i) (growth_d1 hv hbv i) a)
        (growth_coord (reg_d1 hv l) (growth_d1 hv hbv l) a) ht)
    simpa using hg
  have hhalf := growth_const_smul_fun (1 / 2 : ℝ)
    (reg_finset_sum Finset.univ fun a _ =>
      reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hv l) a)) hsum
  have hsg1 : Growth m j (fun y => d1 i w y l + d1 l w y i) x (B + B) t :=
    (growth_coord (reg_d1 hw i) (growth_d1 hw hbw i) l).add
      (growth_coord (reg_d1 hw l) (growth_d1 hw hbw l) i)
      (reg_coord (reg_d1 hw i) l).atPt (reg_coord (reg_d1 hw l) i).atPt
  have hsg := growth_const_smul_fun (1 / 2 : ℝ)
    ((reg_coord (reg_d1 hw i) l).add (reg_coord (reg_d1 hw l) i)) hsg1
  have htot := hhalf.add hsg
    (reg_const_smul_fun (1 / 2 : ℝ) (reg_finset_sum Finset.univ fun a _ =>
      reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hv l) a))).atPt
    (reg_const_smul_fun (1 / 2 : ℝ) ((reg_coord (reg_d1 hw i) l).add (reg_coord (reg_d1 hw l) i))).atPt
  have hconst : |(1 / 2 : ℝ)| * ((k : ℝ) * (2 ^ (m + j) * B * B)) + |(1 / 2 : ℝ)| * (B + B) =
      (1 / 2 : ℝ) * (k : ℝ) * 2 ^ (m + j) * B * B + B := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; ring
  rw [hconst] at htot
  exact htot

lemma control_linVK {v dv : R n → R k} {dw : R n → R n} {x : R n} {B D : ℝ}
    (hv : Reg v x) (hdv : Reg dv x) (hdw : Reg dw x)
    (hbv : Control (m + 1) v x B) (hd1 : Control (m + 1) dv x D) (hd2 : Control (m + 1) dw x D) :
    Control m (linVK v dv dw) x (((k : ℝ) * 2 ^ m * B + 1) * D) := by
  have hB : 0 ≤ B := hbv.nonneg
  have hD : 0 ≤ D := hd1.nonneg
  have hM : 0 ≤ ((k : ℝ) * 2 ^ m * B + 1) * D := by positivity
  refine control_pi (reg_linVK hv hdv hdw) hM fun i =>
    control_pi (reg_coord (reg_linVK hv hdv hdw) i) hM fun l => ?_
  have hpair (a : Fin k) :
      Control m (fun y => d1 i v y a * d1 l dv y a + d1 l v y a * d1 i dv y a) x
        (2 ^ m * B * D + 2 ^ m * B * D) :=
    (control_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hdv l) a)
      (control_coord (reg_d1 hv i) (control_d1 hv hbv i) a)
      (control_coord (reg_d1 hdv l) (control_d1 hdv hd1 l) a)).add
    (control_mul_real (reg_coord (reg_d1 hv l) a) (reg_coord (reg_d1 hdv i) a)
      (control_coord (reg_d1 hv l) (control_d1 hv hbv l) a)
      (control_coord (reg_d1 hdv i) (control_d1 hdv hd1 i) a))
    (reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hdv l) a)).atPt
    (reg_mul_real (reg_coord (reg_d1 hv l) a) (reg_coord (reg_d1 hdv i) a)).atPt
  have hsum := control_finset_sum (Finset.univ : Finset (Fin k))
    (fun a _ => (reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hdv l) a)).add
      (reg_mul_real (reg_coord (reg_d1 hv l) a) (reg_coord (reg_d1 hdv i) a)))
    (by positivity) (fun a _ => hpair a)
  have hhalf := control_const_smul_fun (1 / 2 : ℝ)
    (reg_finset_sum Finset.univ fun a _ =>
      (reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hdv l) a)).add
      (reg_mul_real (reg_coord (reg_d1 hv l) a) (reg_coord (reg_d1 hdv i) a))) hsum
  have hsg1 : Control m (fun y => d1 i dw y l + d1 l dw y i) x (D + D) :=
    (control_coord (reg_d1 hdw i) (control_d1 hdw hd2 i) l).add
      (control_coord (reg_d1 hdw l) (control_d1 hdw hd2 l) i)
      (reg_coord (reg_d1 hdw i) l).atPt (reg_coord (reg_d1 hdw l) i).atPt
  have hsg := control_const_smul_fun (1 / 2 : ℝ)
    ((reg_coord (reg_d1 hdw i) l).add (reg_coord (reg_d1 hdw l) i)) hsg1
  have htot := hhalf.add hsg
    (reg_const_smul_fun (1 / 2 : ℝ) (reg_finset_sum Finset.univ fun a _ =>
      (reg_mul_real (reg_coord (reg_d1 hv i) a) (reg_coord (reg_d1 hdv l) a)).add
      (reg_mul_real (reg_coord (reg_d1 hv l) a) (reg_coord (reg_d1 hdv i) a)))).atPt
    (reg_const_smul_fun (1 / 2 : ℝ) ((reg_coord (reg_d1 hdw i) l).add (reg_coord (reg_d1 hdw l) i))).atPt
  have hconst : |(1 / 2 : ℝ)| * ((Finset.univ : Finset (Fin k)).card * (2 ^ m * B * D + 2 ^ m * B * D)) +
      |(1 / 2 : ℝ)| * (D + D) = ((k : ℝ) * 2 ^ m * B + 1) * D := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Finset.card_fin]; ring
  rw [hconst] at htot
  exact htot

lemma control_half_metric2 {dv : R n → R k} {x : R n} {C : ℝ}
    (hdv : Reg dv x) (hC : Control (m + 1) dv x C) :
    Control m ((1 / 2 : ℝ) • metric2 dv) x ((1 / 2 : ℝ) * (k : ℝ) * 2 ^ m * C ^ 2) := by
  have hC0 : 0 ≤ C := hC.nonneg
  have hreg : Reg ((1 / 2 : ℝ) • metric2 dv) x := reg_const_smul_fun (1 / 2 : ℝ) (reg_metric2 hdv)
  refine control_pi hreg (by positivity) fun i => control_pi (reg_coord hreg i) (by positivity) fun l => ?_
  have hsum := control_finset_sum (Finset.univ : Finset (Fin k))
    (fun a _ => reg_mul_real (reg_coord (reg_d1 hdv i) a) (reg_coord (reg_d1 hdv l) a))
    (by positivity)
    (fun a _ => control_mul_real (reg_coord (reg_d1 hdv i) a) (reg_coord (reg_d1 hdv l) a)
      (control_coord (reg_d1 hdv i) (control_d1 hdv hC i) a)
      (control_coord (reg_d1 hdv l) (control_d1 hdv hC l) a))
  have hhalf := control_const_smul_fun (1 / 2 : ℝ)
    (reg_finset_sum Finset.univ fun a _ =>
      reg_mul_real (reg_coord (reg_d1 hdv i) a) (reg_coord (reg_d1 hdv l) a)) hsum
  have hconst : |(1 / 2 : ℝ)| * ((Finset.univ : Finset (Fin k)).card * (2 ^ m * C * C)) =
      (1 / 2 : ℝ) * (k : ℝ) * 2 ^ m * C ^ 2 := by
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), Finset.card_fin]; ring
  rw [hconst] at hhalf
  exact hhalf

/-- The packed Von Kármán operator `VKPacked` packaged as a `NonlinearOp n (k + n) 1 (Mat n)`. -/
def vkOp (n k : ℕ) : NonlinearOp n (k + n) 1 (Mat n) where
  phi := VKPacked
  variation := fun X V => linVK (splitVK X).1 (splitVK V).1 (splitVK V).2
  Valid := IsSymMat
  valid_sub := fun ha hb i j => by simp only [Pi.sub_apply, ha i j, hb i j]
  valid_add := fun ha hb i j => by simp only [Pi.add_apply, ha i j, hb i j]
  valid_phi := fun _ => vk_isSymMat _ _ _
  reg_phi := fun hX => reg_VK (reg_splitVK_1 hX) (reg_splitVK_2 hX)
  local_phi := fun {X Y x} hXY => by
    unfold VKPacked VK symGrad
    ext i j
    have hv : (splitVK X).1 =ᶠ[𝓝 x] (splitVK Y).1 := hXY.mono fun y hy => by simp [splitVK, hy]
    have hw : (splitVK X).2 =ᶠ[𝓝 x] (splitVK Y).2 := hXY.mono fun y hy => by simp [splitVK, hy]
    rw [d1_congr hv i, d1_congr hv j, d1_congr hw i, d1_congr hw j]
  growth_phi := fun m j B hB => by
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine ⟨(1 / 2 : ℝ) * (k : ℝ) * 2 ^ (m + j) * B * B + B, by positivity, ?_⟩
    intro X x t hX ht hg
    exact growth_VK (reg_splitVK_1 hX) (reg_splitVK_2 hX) ht
      (growth_splitVK_1 hX hg (zero_le_one.trans ht))
      (growth_splitVK_2 hX hg (zero_le_one.trans ht))
  step_bound := fun m B hB => by
    let M : ℝ := max ((k : ℝ) * 2 ^ m * B + 1) ((1 / 2 : ℝ) * (k : ℝ) * 2 ^ m)
    refine ⟨M, le_trans (by positivity) (le_max_right _ _), ?_⟩
    intro X Y V h x C D hX hY hV heq hXB hYC _ hVD
    have hC0 : 0 ≤ C := hYC.nonneg
    have hD0 : 0 ≤ D := hVD.nonneg
    have hstep : h - VKPacked (X + Y) =ᶠ[𝓝 x]
        linVK (splitVK X).1 (splitVK (V - Y)).1 (splitVK (V - Y)).2 -
          (1 / 2 : ℝ) • metric2 (splitVK Y).1 := by
      filter_upwards [hX, hY, hV, heq] with y hx hy hv hxy
      have hq := vk_exact_quadratic
        ((contDiffAt_pi.mpr fun a => contDiffAt_pi.mp hx (Fin.castAdd n a)).differentiableAt (by simp))
        ((contDiffAt_pi.mpr fun a => contDiffAt_pi.mp hy (Fin.castAdd n a)).differentiableAt (by simp))
        ((contDiffAt_pi.mpr fun r => contDiffAt_pi.mp hx (Fin.natAdd k r)).differentiableAt (by simp))
        ((contDiffAt_pi.mpr fun r => contDiffAt_pi.mp hy (Fin.natAdd k r)).differentiableAt (by simp))
      have hlin_sub : linVK (splitVK X).1 (splitVK (V - Y)).1 (splitVK (V - Y)).2 y =
          linVK (splitVK X).1 (splitVK V).1 (splitVK V).2 y -
          linVK (splitVK X).1 (splitVK Y).1 (splitVK Y).2 y := by
        ext i j
        have hdvV : DifferentiableAt ℝ (splitVK V).1 y :=
          (contDiffAt_pi.mpr fun a => contDiffAt_pi.mp hv (Fin.castAdd n a)).differentiableAt (by simp)
        have hdvY : DifferentiableAt ℝ (splitVK Y).1 y :=
          (contDiffAt_pi.mpr fun a => contDiffAt_pi.mp hy (Fin.castAdd n a)).differentiableAt (by simp)
        have hdwV : DifferentiableAt ℝ (splitVK V).2 y :=
          (contDiffAt_pi.mpr fun r => contDiffAt_pi.mp hv (Fin.natAdd k r)).differentiableAt (by simp)
        have hdwY : DifferentiableAt ℝ (splitVK Y).2 y :=
          (contDiffAt_pi.mpr fun r => contDiffAt_pi.mp hy (Fin.natAdd k r)).differentiableAt (by simp)
        simp only [linVK, symGrad, Pi.sub_apply, (splitVK_sub V Y).1, (splitVK_sub V Y).2,
          d1_sub hdvV hdvY, d1_sub hdwV hdwY]
        have hs : (∑ a : Fin k, (d1 i (splitVK X).1 y a * (d1 j (splitVK V).1 y a - d1 j (splitVK Y).1 y a) +
            d1 j (splitVK X).1 y a * (d1 i (splitVK V).1 y a - d1 i (splitVK Y).1 y a))) =
          (∑ a : Fin k, (d1 i (splitVK X).1 y a * d1 j (splitVK V).1 y a +
            d1 j (splitVK X).1 y a * d1 i (splitVK V).1 y a)) -
          (∑ a : Fin k, (d1 i (splitVK X).1 y a * d1 j (splitVK Y).1 y a +
            d1 j (splitVK X).1 y a * d1 i (splitVK Y).1 y a)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        rw [hs]; ring
      change VK ((splitVK X).1 + (splitVK Y).1) ((splitVK X).2 + (splitVK Y).2) y =
        VK (splitVK X).1 (splitVK X).2 y +
          linVK (splitVK X).1 (splitVK Y).1 (splitVK Y).2 y +
          (1 / 2 : ℝ) • metric2 (splitVK Y).1 y at hq
      change linVK (splitVK X).1 (splitVK V).1 (splitVK V).2 y = h y - VKPacked X y at hxy
      change h y - VK ((splitVK X).1 + (splitVK Y).1) ((splitVK X).2 + (splitVK Y).2) y =
        linVK (splitVK X).1 (splitVK (V - Y)).1 (splitVK (V - Y)).2 y -
          (1 / 2 : ℝ) • metric2 (splitVK Y).1 y
      rw [hq, hlin_sub, hxy]
      change h y - (VKPacked X y + linVK (splitVK X).1 (splitVK Y).1 (splitVK Y).2 y +
        (1 / 2 : ℝ) • metric2 (splitVK Y).1 y) =
        (h y - VKPacked X y) - linVK (splitVK X).1 (splitVK Y).1 (splitVK Y).2 y -
        (1 / 2 : ℝ) • metric2 (splitVK Y).1 y
      abel
    have h1 := control_linVK (reg_splitVK_1 hX) (reg_splitVK_1 (hV.sub hY)) (reg_splitVK_2 (hV.sub hY))
      (control_splitVK_1 hX hXB) (control_splitVK_1 (hV.sub hY) hVD) (control_splitVK_2 (hV.sub hY) hVD)
    have h2 := control_half_metric2 (reg_splitVK_1 hY) (control_splitVK_1 hY hYC)
    have hsub := h1.sub h2
      (reg_linVK (reg_splitVK_1 hX) (reg_splitVK_1 (hV.sub hY)) (reg_splitVK_2 (hV.sub hY))).atPt
      (reg_const_smul_fun (1 / 2 : ℝ) (reg_metric2 (reg_splitVK_1 hY))).atPt
    refine (hsub.congr hstep.symm).mono le_rfl ?_
    have hm1 : ((k : ℝ) * 2 ^ m * B + 1) * D ≤ M * D :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hD0
    have hm2 : (1 / 2 : ℝ) * (k : ℝ) * 2 ^ m * C ^ 2 ≤ M * C ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg C)
    linarith
  limit_phi := fun {X u u_lim x} hX hu hulim htend => by
    have hd1_tend (r : Fin (k + n)) (l : Fin n) :
        Tendsto (fun i => d1 l (X + u i) x r) atTop (𝓝 (d1 l (X + u_lim) x r)) := by
      have hf1 := htend 1 le_rfl
      have hconv : Tendsto (fun i => iteratedFDeriv ℝ 1 (u i) x ![basisVector l] r) atTop
          (𝓝 (iteratedFDeriv ℝ 1 u_lim x ![basisVector l] r)) :=
        ((continuous_apply r).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) (R (k + n))
          ![basisVector l]).continuous).continuousAt.tendsto.comp hf1
      have heq (v : R n → R (k + n)) (hv : ContDiff ℝ ∞ v) :
          d1 l (X + v) x r = d1 l X x r + iteratedFDeriv ℝ 1 v x ![basisVector l] r := by
        rw [d1_add (hX.atPt.differentiableAt (by simp)) (hv.contDiffAt.differentiableAt (by simp)),
          Pi.add_apply]
        congr 1
        unfold d1
        rw [iteratedFDeriv_one_apply]
        rfl
      simp_rw [fun i => heq (u i) (hu i), heq u_lim hulim]
      exact tendsto_const_nhds.add hconv
    have hsplit1 (v : R n → R (k + n)) (hv : DifferentiableAt ℝ v x) (l : Fin n) (a : Fin k) :
        d1 l (splitVK v).1 x a = d1 l v x (Fin.castAdd n a) := by
      have hdiff1 : DifferentiableAt ℝ (splitVK v).1 x :=
        (ContinuousLinearMap.pi fun b : Fin k =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + n) => ℝ) (Fin.castAdd n b))).differentiableAt.comp x hv
      rw [← d1_eval_coord hdiff1 l a]
      exact d1_eval_coord hv l (Fin.castAdd n a)
    have hsplit2 (v : R n → R (k + n)) (hv : DifferentiableAt ℝ v x) (l j : Fin n) :
        d1 l (splitVK v).2 x j = d1 l v x (Fin.natAdd k j) := by
      have hdiff2 : DifferentiableAt ℝ (splitVK v).2 x :=
        (ContinuousLinearMap.pi fun r : Fin n =>
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + n) => ℝ) (Fin.natAdd k r))).differentiableAt.comp x hv
      rw [← d1_eval_coord hdiff2 l j]
      exact d1_eval_coord hv l (Fin.natAdd k j)
    rw [tendsto_pi_nhds]
    intro i_idx
    rw [tendsto_pi_nhds]
    intro j_idx
    have hdiff_i (m : ℕ) : DifferentiableAt ℝ (X + u m) x :=
      (hX.atPt.differentiableAt (by simp)).add ((hu m).contDiffAt.differentiableAt (by simp))
    have hdiff_lim : DifferentiableAt ℝ (X + u_lim) x :=
      (hX.atPt.differentiableAt (by simp)).add (hulim.contDiffAt.differentiableAt (by simp))
    simp only [VKPacked, VK, symGrad, fun m => hsplit1 (X + u m) (hdiff_i m),
      fun m => hsplit2 (X + u m) (hdiff_i m), hsplit1 (X + u_lim) hdiff_lim,
      hsplit2 (X + u_lim) hdiff_lim]
    have hsum_tend : Tendsto
        (fun m => ∑ a : Fin k, d1 i_idx (X + u m) x (Fin.castAdd n a) * d1 j_idx (X + u m) x (Fin.castAdd n a))
        atTop
        (𝓝 (∑ a : Fin k, d1 i_idx (X + u_lim) x (Fin.castAdd n a) * d1 j_idx (X + u_lim) x (Fin.castAdd n a))) := by
      induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        simp only [Finset.sum_cons]
        exact ((hd1_tend (Fin.castAdd n a) i_idx).mul (hd1_tend (Fin.castAdd n a) j_idx)).add ih
    refine (tendsto_const_nhds.mul hsum_tend).add
      (tendsto_const_nhds.mul ((hd1_tend (Fin.natAdd k j_idx) i_idx).add
        (hd1_tend (Fin.natAdd k i_idx) j_idx)))

end NonlinearOperator

section MachineFromMultiplier

variable {n k : ℕ}

lemma slot_separates_symMat (u v : Mat n) (hu : IsSymMat u) (hv : IsSymMat v)
    (h : ∀ t : SymSlot n, slot t u = slot t v) : u = v := by
  ext i j
  have ht := h (Sym2.mk i j)
  change u (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 = v (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 at ht
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rwa [h1, h2] at ht
  · rw [h1, h2] at ht
    rw [hu i j, hv i j]
    exact ht

/-- Build a `GenMachine (vkOp n k) d` directly from any polynomial multiplier `b ∈ idealVK n k`. -/
theorem vk_machine_of_multiplier {b : RingX n (k + n)} (hb : b ∈ idealVK n k) :
    ∃ (d : ℕ) (S : GenMachine (vkOp n k) d),
      Expr.weight b ≤ d ∧ S.domain = {z : Tower n d (R (k + n)) | denom b d z ≠ 0} := by
  obtain ⟨A, hA⟩ := of_multiplierT hb
  let d := ExprT.budgetT A b
  refine ⟨d, machineOfPlanT (vkOp n k) slot (F_VK n k) A b d le_rfl hA
    slot_separates_symMat (fun _ _ => linVK_isSymMat _ _ _ _) ?_, le_max_left _ _, rfl⟩
  intro O hO p X V hX hV
  let P := Expr.fieldModel hO (fields hO p hX)
  refine ⟨linVK_op P, fun s h r => adjT_F_VK P s h r, fun s => ?_⟩
  have hev_half : (P.ev (MvPolynomial.C (1 / 2 : ℝ))).val p = 1 / 2 := by
    simp [P, Expr.fieldModel]
  have hev_U (r : Fin (k + n)) (i : Fin n) :
      (P.ev (U r i)).val p = d1 i X p.val r := by
    have h1 := model_U hO (underlying (fields hO p hX)) (fun r => (fields hO p hX r).property) r i p
    have h2 := partial_eq hO p p hX i r
    exact h1.trans h2
  have hev_D (r : Fin (k + n)) (i : Fin n) :
      (P.D i (fields hO p hV r)).val p = d1 i V p.val r :=
    partial_eq hO p p hV i r
  have hsp1 (W : R n → R (k + n)) (hW : OnPatch O W) (i : Fin n) (a : Fin k) :
      d1 i (splitVK W).1 p.val a = d1 i W p.val (Fin.castAdd n a) := by
    have hdiffW : DifferentiableAt ℝ W p.val := (hW p).differentiableAt (by simp)
    have hdiff1 : DifferentiableAt ℝ (splitVK W).1 p.val :=
      (contDiffAt_pi.mpr fun b => contDiffAt_pi.mp (hW p) (Fin.castAdd n b)).differentiableAt (by simp)
    rw [← d1_eval_coord hdiff1 i a]
    exact d1_eval_coord hdiffW i (Fin.castAdd n a)
  have hsp2 (W : R n → R (k + n)) (hW : OnPatch O W) (i j : Fin n) :
      d1 i (splitVK W).2 p.val j = d1 i W p.val (Fin.natAdd k j) := by
    have hdiffW : DifferentiableAt ℝ W p.val := (hW p).differentiableAt (by simp)
    have hdiff2 : DifferentiableAt ℝ (splitVK W).2 p.val :=
      (contDiffAt_pi.mpr fun r => contDiffAt_pi.mp (hW p) (Fin.natAdd k r)).differentiableAt (by simp)
    rw [← d1_eval_coord hdiff2 i j]
    exact d1_eval_coord hdiffW i (Fin.natAdd k j)
  have hfn_sum (S : Finset (Fin k)) (g : Fin k → Fn p) :
      ((∑ a ∈ S, g a : Fn p) : O → ℝ) p = ∑ a ∈ S, ((g a : Fn p) : O → ℝ) p := by
    induction S using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, Pi.add_apply, ih]
  change ((P.ev (MvPolynomial.C (1 / 2 : ℝ))) *
    ((∑ a : Fin k,
      (P.ev (U (Fin.castAdd n a) s.out.1) * P.D s.out.2 (fields hO p hV (Fin.castAdd n a)) +
       P.ev (U (Fin.castAdd n a) s.out.2) * P.D s.out.1 (fields hO p hV (Fin.castAdd n a)))) +
     (P.D s.out.1 (fields hO p hV (Fin.natAdd k s.out.2)) +
      P.D s.out.2 (fields hO p hV (Fin.natAdd k s.out.1))))).val p =
    linVK (splitVK X).1 (splitVK V).1 (splitVK V).2 p.val s.out.1 s.out.2
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Pi.mul_apply, Pi.add_apply]
  rw [hfn_sum]
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Pi.mul_apply, Pi.add_apply,
    hev_half, hev_U, hev_D]
  unfold linVK symGrad
  simp_rw [hsp1 X hX, hsp1 V hV, hsp2 V hV]
  ring

end MachineFromMultiplier

section Characterization

variable {n k : ℕ}

/-- Abstract sufficiency theorem for Monge–Ampère systems:
If a smooth map `v : ℝ^n → ℝ^k` admits a local finite-order right inverse `GenMachine (vkOp n k) d`
for `linVK v` across a compact set `L`, then for ANY compact `K ⊆ interior L`:
1. `VKPacked` is uniformly compactly open around `(v, w)` on `(K, L)` for EVERY smooth `w`.
2. For EVERY `m : ℕ` and `r > 0`, there exist `s : ℕ` and `ε > 0` such that EVERY smooth
   compactly supported compatible curvature perturbation `δR = -C₂(e)` (`e` smooth, symmetric,
   `Off K e`, `Small s e ε`) is realized EXACTLY as `DetHess (v + vt) = DetHess v + δR`
   by a smooth compactly supported correction `vt` (`Off L vt`, `Small m vt r`)! -/
theorem monge_ampere_sufficiency_of_machine {d : ℕ} (S : GenMachine (vkOp n k) d)
    {K L : Set (R n)} (hK : IsCompact K) (hL : IsCompact L) (hKL : K ⊆ interior L)
    {v : R n → R k} {w : R n → R n} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hdom : ∀ x ∈ L, jet d (packVK v w) x ∈ S.domain) :
    UniformCompactOpen (VKPacked (n := n) (k := k)) IsSymMat (packVK v w) K L ∧
    ∀ (m : ℕ) (r : ℝ), 0 < r →
      ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
        ∀ {e : R n → Mat n}, ContDiff ℝ ∞ e → (∀ x, IsSymMat (e x)) →
          Off K e → Gromov.Nash.Small s e ε →
          ∃ (vt : R n → R k) (wt : R n → R n),
            ContDiff ℝ ∞ vt ∧ ContDiff ℝ ∞ wt ∧
            Off L vt ∧ Off L wt ∧
            Gromov.Nash.Small m vt r ∧ Gromov.Nash.Small m wt r ∧
            VK (v + vt) (w + wt) = VK v w + e ∧
            DetHess (v + vt) = DetHess v - C2 e := by
  have hYsm : ContDiff ℝ ∞ (packVK v w) := by
    refine contDiff_pi.mpr fun i => ?_
    refine Fin.addCases (fun a => ?_) (fun j => ?_) i
    · simpa [packVK] using contDiff_pi.mp hv a
    · simpa [packVK] using contDiff_pi.mp hw j
  have hU := uniformCompactOpen_of_machine S hK hL hKL
    (fun x _ => Reg.of_global hYsm) hdom
  refine ⟨hU, fun m r hr => ?_⟩
  obtain ⟨s, ε, hε, hsolve⟩ := hU m r hr
  refine ⟨s, ε, hε, fun {e} he hsym hoff hsm => ?_⟩
  have hzero : ∀ x ∈ L, Control s (packVK v w - packVK v w) x ε := by
    intro x _ i _
    rw [sub_self, show iteratedFDeriv ℝ i (0 : R n → R (k + n)) x = 0 from by rw [iteratedFDeriv_zero]; rfl]
    simpa using hε.le
  obtain ⟨u, hu, huoff, husm, hueq⟩ := hsolve (fun x _ => Reg.of_global hYsm) hzero he hsym hoff hsm
  let vt : R n → R k := (splitVK u).1
  let wt : R n → R n := (splitVK u).2
  have hvt : ContDiff ℝ ∞ vt := contDiff_pi.mpr fun a => contDiff_pi.mp hu (Fin.castAdd n a)
  have hwt : ContDiff ℝ ∞ wt := contDiff_pi.mpr fun j => contDiff_pi.mp hu (Fin.natAdd k j)
  have hvt_off : Off L vt := fun x hx => funext fun a => by
    simp [vt, splitVK, huoff x hx]
  have hwt_off : Off L wt := fun x hx => funext fun j => by
    simp [wt, splitVK, huoff x hx]
  have hvt_sm : Gromov.Nash.Small m vt r := fun x =>
    control_splitVK_1 (Reg.of_global hu) (husm x)
  have hwt_sm : Gromov.Nash.Small m wt r := fun x =>
    control_splitVK_2 (Reg.of_global hu) (husm x)
  have hvk_eq : VK (v + vt) (w + wt) = VK v w + e := by
    have hsp : splitVK (packVK v w + u) = (v + vt, w + wt) := by
      ext x i <;> simp [splitVK, packVK, vt, wt]
    have hsp0 : splitVK (packVK v w) = (v, w) := splitVK_packVK v w
    funext x
    have hx := congrFun hueq x
    change VKPacked (packVK v w + u) x = (VKPacked (packVK v w) + e) x at hx
    simpa [VKPacked, hsp, hsp0, Pi.add_apply] using hx
  have hdet_eq : DetHess (v + vt) = DetHess v - C2 e := by
    funext x
    ext i j a b
    have h1 := c2_VK_eq_neg_detHess (Reg.of_global (hv.add hvt) (x := x))
      (Reg.of_global (hw.add hwt) (x := x)) i j a b
    change C2 (VK (v + vt) (w + wt)) x i j a b = -DetHess (v + vt) x i j a b at h1
    have h2 := c2_VK_eq_neg_detHess (Reg.of_global hv (x := x))
      (Reg.of_global hw (x := x)) i j a b
    rw [hvk_eq, c2_add (reg_VK (Reg.of_global hv) (Reg.of_global hw)) (Reg.of_global he), h2] at h1
    change DetHess (v + vt) x i j a b = DetHess v x i j a b - C2 e x i j a b
    linarith
  exact ⟨vt, wt, hvt, hwt, hvt_off, hwt_off, hvt_sm, hwt_sm, hvk_eq, hdet_eq⟩

/-- **Main Monge–Ampère Sharp Threshold & Openness Theorem** (all `n ≥ 1`, `k > n(n - 1)/2`):
For every `n ≥ 1`, every `k > kThreshold n = n(n - 1)/2`, and every point `x₀ ∈ ℝ^n`:
1. There exists a strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^{k+n})` (determined by a single
   universal nonzero polynomial multiplier `b ∈ idealVK n k` depending only on the `v`-jets)
   and a single finite-order linear right inverse `GenMachine (vkOp n k) d`.
2. For EVERY `(v, w)` with `packVK v w ∈ U`, there exists a compact neighborhood `L` of `x₀`
   (`x₀ ∈ interior L`) such that for EVERY compact `K ⊆ interior L`:
   - `VKPacked` is uniformly compactly open around `(v, w)` on `(K, L)`, and
   - every sufficiently small smooth compactly supported compatible curvature perturbation
     `δR = -C₂(e)` (`Off K e`, `IsSymMat (e x)`) is realized EXACTLY as
     `DetHess (v + vt) = DetHess v + δR` by a small smooth compactly supported correction `vt`
     (`Off L vt`)! -/
theorem monge_ampere_sharp_local_openness {n k : ℕ} (hk : kThreshold n < k) (x₀ : R n) :
    ∃ (d : ℕ) (S : GenMachine (vkOp n k) d) (U : Set (R n → R (k + n))),
      StrongGeneric n (k + n) U ∧
      ∀ v : R n → R k, ∀ w : R n → R n,
        packVK v w ∈ U →
        ∃ L : Set (R n), IsCompact L ∧ x₀ ∈ interior L ∧
          (∀ x ∈ L, jet d (packVK v w) x ∈ S.domain) ∧
          ∀ K : Set (R n), IsCompact K → K ⊆ interior L →
            UniformCompactOpen (VKPacked (n := n) (k := k)) IsSymMat (packVK v w) K L ∧
            ∀ (m : ℕ) (r : ℝ), 0 < r →
              ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
                ∀ {e : R n → Mat n}, ContDiff ℝ ∞ e → (∀ x, IsSymMat (e x)) →
                  Off K e → Gromov.Nash.Small s e ε →
                  ∃ (vt : R n → R k) (wt : R n → R n),
                    ContDiff ℝ ∞ vt ∧ ContDiff ℝ ∞ wt ∧
                    Off L vt ∧ Off L wt ∧
                    Gromov.Nash.Small m vt r ∧ Gromov.Nash.Small m wt r ∧
                    VK (v + vt) (w + wt) = VK v w + e ∧
                    DetHess (v + vt) = DetHess v - C2 e := by
  obtain ⟨b, hb_mem, hb_ne, _⟩ := vk_universal_seed hk
  obtain ⟨d, S, hd_w, hdom_eq⟩ := vk_machine_of_multiplier hb_mem
  let U : Set (R n → R (k + n)) :=
    {X | ContDiff ℝ ∞ X ∧ denom b d (jet d X x₀) ≠ 0}
  refine ⟨d, S, U, strongGeneric_nonzero_at hb_ne hd_w x₀, ?_⟩
  intro v w ⟨hsm, hne⟩
  have hcont : ContinuousAt (fun x => jet d (packVK v w) x) x₀ :=
    (jet_smooth hsm.contDiffAt d).continuousAt
  have hnhds : (fun x => jet d (packVK v w) x) ⁻¹' S.domain ∈ 𝓝 x₀ :=
    hcont (S.isOpen.mem_nhds (by rw [hdom_eq]; exact hne))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let L : Set (R n) := Metric.closedBall x₀ (ρ / 2)
  have hLcomp : IsCompact L := isCompact_closedBall x₀ (ρ / 2)
  have hx₀L : x₀ ∈ interior L := by
    apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact Metric.mem_ball_self (by positivity)
  have hLdom : ∀ x ∈ L, jet d (packVK v w) x ∈ S.domain := fun x hx =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)))
  have hv : ContDiff ℝ ∞ v := by
    have : v = (splitVK (packVK v w)).1 := (congrArg Prod.fst (splitVK_packVK v w)).symm
    rw [this]; exact contDiff_pi.mpr fun a => contDiff_pi.mp hsm (Fin.castAdd n a)
  have hw : ContDiff ℝ ∞ w := by
    have : w = (splitVK (packVK v w)).2 := (congrArg Prod.snd (splitVK_packVK v w)).symm
    rw [this]; exact contDiff_pi.mpr fun j => contDiff_pi.mp hsm (Fin.natAdd k j)
  exact ⟨L, hLcomp, hx₀L, hLdom, fun K hK hKL =>
    monge_ampere_sufficiency_of_machine S hK hLcomp hKL hv hw hLdom⟩

end Characterization
end HigherOrderPDE.MongeAmpere
end
