module

public import Gromov.Physics.Transition.Dilation

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Transition
open Finset MeasureTheory
open Gromov.Physics Einstein Einstein.FlatCorrection
open scoped ContDiff RealInnerProductSpace
open Einstein.Augmented Gromov.Targets Gromov.Nash
open scoped Matrix Topology

open Filter Shrinking

variable {ι : Type}

def weighted (B : DiffOp3 3 Entry ι) (r : ℝ) : DiffOp3 3 Entry ι where
  c0 x a e := r^(4-degree e) * B.c0 (r • x) a e
  c1 i x a e := r^(3-degree e) * B.c1 i (r • x) a e
  c2 i j x a e := r^(2-degree e) * B.c2 i j (r • x) a e
  c3 i j k x a e := B.c3 i j k (r • x) a e

lemma weighted_zero (B : DiffOp3 3 Entry ι)
    (ht : ∀ i j k, B.c3 i j k 0 = 0)
    (hs : ∀ i j a p, B.c2 i j 0 a (Sum.inl p) = 0) : weighted B 0 = DiffOp3.zero := by
  have hc : (weighted B 0).c0 = 0 := by
    funext x a e
    rcases e with p|p <;> simp [weighted, degree]
  have h₁ : (weighted B 0).c1 = 0 := by
    funext i x a e
    rcases e with p|p <;> simp [weighted, degree]
  have h₂ : (weighted B 0).c2 = 0 := by
    funext i j x a e
    rcases e with p|p <;> simp [weighted, degree, hs]
  have h₃ : (weighted B 0).c3 = 0 := by
    funext i j k x a e
    simp [weighted, ht]
  exact congrArg₂ (fun f g => DiffOp3.mk f g (weighted B 0).c2 (weighted B 0).c3) hc h₁ |>.trans
    (congrArg₂ (fun f g => DiffOp3.mk 0 0 f g) h₂ h₃)

def rescaled (t : ℝ) := weighted (combined t)

lemma rescaled_zero (t : ℝ) : rescaled t 0 = DiffOp3.zero :=
  weighted_zero _ (top_at_zero t) (second_at_zero t)

structure Scaled (r c : ℝ) (x : Vec 3) (f g : Vec 3 → ℝ) : Prop where
  eq : f =ᶠ[𝓝 x] fun y => c * g (r • y)
  smooth : ∀ᶠ z in 𝓝 (r • x), ContDiffAt ℝ ∞ g z

lemma Scaled.next {r c : ℝ} {x : Vec 3} {f g : Vec 3 → ℝ} (h : Scaled r c x f g)
    (i : Fin 3) : Scaled r (c*r) x (pderiv i f) (pderiv i g) := by
  refine ⟨?_, h.smooth.mono fun _ hy => pderiv_contDiffAt i hy⟩
  have hnear : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ g (r • y) :=
    (show ContinuousAt (fun y : Vec 3 => r • y) x by fun_prop).eventually h.smooth
  filter_upwards [eventually_eventually_nhds.mpr h.eq,hnear] with y he hg
  rw [pderiv_congr i he]
  exact scale_deriv c (hg.differentiableAt (by simp)) i

theorem weighted_apply (B : DiffOp3 3 Entry ι)
    (hB : ∀ i j k y a p, B.c3 i j k y a (Sum.inl p) = 0) (r : ℝ) (x : Vec 3) (f g : Vec 3 → Entry → ℝ)
    (h : ∀ e, Scaled r (r^(degree e)) x (fun y => f y e) (fun y => g y e)) :
    (weighted B r).apply f x = r^4 • B.apply g (r • x) := by
  funext a
  simp only [DiffOp3.apply, Pi.smul_apply, smul_eq_mul, mul_sum, mul_add]
  refine sum_congr rfl fun e _ => ?_
  have h₀ : f x e = r^(degree e) * g (r • x) e := (h e).eq.self_of_nhds
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_
  · rw [h₀]
    rcases e with p|p <;> simp [weighted,degree] <;> ring
  · refine sum_congr rfl fun i _ => ?_
    rw [((h e).next i).eq.self_of_nhds]
    rcases e with p|p <;> simp [weighted,degree] <;> ring
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [(((h e).next j).next i).eq.self_of_nhds]
    rcases e with p|p <;> simp [weighted,degree] <;> ring
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [((((h e).next k).next j).next i).eq.self_of_nhds]
    rcases e with p|p <;> simp [weighted,degree,hB]; ring

theorem scaled_apply (t r : ℝ) (x : Vec 3) (f g : Vec 3 → Entry → ℝ)
    (h : ∀ e, Scaled r (r^(degree e)) x (fun y => f y e) (fun y => g y e)) :
    (rescaled t r).apply f x = r^4 • (combined t).apply g (r • x) :=
  weighted_apply _ (top_zero t) _ _ _ _ h

theorem rescaled_apply {t r : ℝ} {K : Tensor} (hk : Extended t r K)
    (N : Vec 3 → ℝ) (V : Vec 3 → Vec 3)
    (hn : ContDiff ℝ ∞ N) (hv : ContDiff ℝ ∞ V)
    (hr : 0 < r) (hr' : r ≤ 1/2)
    {x : Vec 3} (hx : x ∈ unitBall) (ha : AugNoKIDJet vacMetric3 (vacK3 t) vacRows (r • x)) :
    (rescaled t r).apply (adjField K N V) x = (r^4 * t) • read (N x) (V x) := by
  let n' (y : Vec 3) := N (r⁻¹ • y)
  let v' (y : Vec 3) := V (r⁻¹ • y)
  have hn' : ContDiff ℝ ∞ n' := hn.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec 3 => r⁻¹ • y))
  have hv' : ContDiff ℝ ∞ v' := hv.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec 3 => r⁻¹ • y))
  have inpatch {y : Vec 3} (hy : y ∈ unitBall) := in_chart
    ((abs_of_pos hr).le.trans hr') (unitBall_subset_closedBallE_one hy)
  have heN : (fun y => n' (r • y)) = N := by
    funext y
    simp [n',inv_smul_smul₀ hr.ne']
  have heV : (fun y => v' (r • y)) = V := by
    funext y
    simp [v',inv_smul_smul₀ hr.ne']
  have he (e : Entry) : Scaled r (r^(degree e)) x (fun y => adjField K N V y e)
      (fun z => adjField (vacK3 t) n' v' z e) := by
    constructor
    · filter_upwards [unitBall_isOpen.mem_nhds hx] with y hy
      have h := dilate_adj n' v' hn' hv' (inpatch hy) (hk.2.2.2.1 y hy) (hk.2.2.2.2 y hy) e
      rw [heN,heV] at h
      exact h
    · filter_upwards [vacPatch3_isOpen.mem_nhds (inpatch hx)] with z hz
      exact contDiffAt_pi.mp (einsteinFlat_adj_contDiffAt (flatMetric_isMetric.atPt z)
        (vacK3_contDiffAt_patch t hz) hn'.contDiffAt hv'.contDiffAt) e
  rw [scaled_apply t r x _ _ he, combined_apply t n' v' hn' hv' (inpatch hx) ha,
    show n' (r • x) = N x from congrFun heN x, show v' (r • x) = V x from congrFun heV x,
    smul_smul]

end Gromov.Physics.Transition
