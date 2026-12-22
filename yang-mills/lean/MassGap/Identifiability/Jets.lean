module

public import MassGap.Identifiability.Finite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false
open scoped ContDiff ENat
open MeasureTheory Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Identifiability

variable {f g : ℝ → ℝ} {a : ℝ} {n k : ℕ}

theorem flat (hf : ContDiffAt ℝ ∞ f a) (hg : ContDiffAt ℝ ∞ g a)
    (hz : g a = 0) (hn : n < k) :
    iteratedDeriv n (f * g ^ k) a = 0 := by
  induction k generalizing n with
  | zero => omega
  | succ k ih =>
    rw [pow_succ,← mul_assoc,iteratedDeriv_mul (f:=f*g^k) ((hf.mul (hg.pow k)).of_le
      (by simp : (n : WithTop ℕ∞) ≤ ∞)) (hg.of_le (by simp))]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hh := Finset.mem_range.mp hi
    by_cases h : i < k
    · rw [ih h, mul_zero,zero_mul]
    · rw [show n-i=0 by omega,iteratedDeriv_zero,hz,mul_zero]

def roots (g : ℝ) (T : Finset ℝ) (t : ℝ) := ∏ u ∈ T, (1-exp ((u-t)*g))

theorem smooth (x : ℝ) (T : Finset ℝ) (a : ℝ) :
    ContDiffAt ℝ ∞ (roots x T) a := by
  unfold roots
  fun_prop

def cost (b : ℝ) (T : Finset ℝ) := ∏ u ∈ T, (1+exp (u*b))

theorem cell_bounds {b t : ℝ} (hb : 0 < b) (ht : 0 < t) :
    0 < Cell 0 b t ∧ Cell 0 b t ≤ b := by
  simp only [Cell,Ref,mul_zero,exp_zero,zero_add,← sub_div]
  rw [div_le_iff₀ ht]
  exact ⟨div_pos (sub_pos.mpr (exp_lt_one_iff.mpr (by nlinarith))) ht,
    by linarith only [Real.add_one_le_exp (-t*b)]⟩

theorem uniform {b t : ℝ} (hb : 0 < b) (ht : 0 < t) (T : Finset ℝ) :
    |roots b T t| ≤ cost b T := by
  unfold cost roots
  rw [Finset.abs_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro u _
  refine (abs_sub _ _).trans ?_
  rw [abs_one,abs_of_pos (exp_pos _)]
  exact add_le_add le_rfl (exp_le_exp.mpr (by nlinarith))

theorem close {b ε t : ℝ} (hb : 0 < b) (ht : 0 < t) (hε : 0 < ε)
    (T : Finset ℝ) (k : ℕ) :
    ε*Cell 0 b t*roots b T t ^ (2*k) ∈ Icc 0 (ε*(b*cost b T^(2*k))) := by
  have hc := cell_bounds hb ht
  have hh : 0 ≤ roots b T t^(2*k) := by rw [pow_mul];positivity
  have hu : roots b T t^(2*k) ≤ cost b T^(2*k) := by
    refine le_trans (le_abs_self _) ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (uniform hb ht T) _
  exact ⟨mul_nonneg (mul_pos hε hc.1).le hh,by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hc.2 hu hh hb.le) hε.le⟩

theorem jets {b : ℝ} (hb : 0 < b) :
    ∃ S : Spectrum, S.cut = 0 ∧ S.edge = b ∧ S.Excited ∧
      (∀ t, 0 < t → S.D t = exp (-t*b)/t) ∧
      ∀ (T : Finset ℝ) (k : ℕ) (δ : ℝ), 0 < δ →
        ∃ U : Spectrum, U.cut = 0 ∧ U.edge = 0 ∧ U.Excited ∧
        (∀ t, 0 < t → S.D t ≤ U.D t ∧ U.D t ≤ S.D t + δ) ∧
        ∀ t ∈ T, 0 < t → ∀ i ≤ k, iteratedDeriv i U.D t = iteratedDeriv i S.D t := by
  obtain ⟨S,hc,he,hx,hs,h⟩ := finite_blind hb
  refine ⟨S,hc,he,hx,hs,?_⟩
  intro T k δ hδ
  let c := b*cost b T^(2*(k+1))
  have hl : ∀ᶠ ε in 𝓝[>] (0:ℝ), ε*c < δ :=
    (continuousWithinAt_id.mul continuousWithinAt_const).eventually
      (gt_mem_nhds (show id (0:ℝ)*c < δ by simpa))
  obtain ⟨ε,⟨U,hu,hv,hy,_,hw⟩,hε,hcost⟩ :=
    ((h T (2*(k+1)) (by omega)).and (eventually_mem_nhdsWithin.and hl)).exists
  refine ⟨U,hu,hv,hy,?_,?_⟩
  · intro t ht
    have hc' : U.D t-S.D t ∈ Icc 0 (ε*c) := by
      rw [hw _ ht,Finset.prod_pow]
      exact close hb ht hε T (k+1)
    exact ⟨by linarith only [hc'.1],by linarith only [hc'.2,hcost]⟩
  intro t ht hp i hi
  let F := fun s => ε*Cell 0 b s
  let P := roots b T
  have hf : ContDiffAt ℝ ∞ F t := by unfold F Cell Ref;fun_prop (disch:=positivity)
  have hg : ContDiffAt ℝ ∞ P t := smooth b T t
  have hz : P t = 0 := Finset.prod_eq_zero ht (by simp)
  have ha : S.D =ᶠ[𝓝 t] Ref b :=
    by filter_upwards [lt_mem_nhds hp] with s hh using hs s hh
  have hd : U.D =ᶠ[𝓝 t] Ref b + F * P ^ (2*(k+1)) := by
    filter_upwards [lt_mem_nhds hp] with s hsp
    rw [Pi.add_apply,Pi.mul_apply,Pi.pow_apply]
    have eq := hw s hsp
    rw [hs s hsp,Finset.prod_pow] at eq
    exact (sub_eq_iff_eq_add'.mp eq)
  have hc' : ContDiffAt ℝ ∞ (Ref b) t := by unfold Ref;fun_prop (disch:=positivity)
  rw [ha.iteratedDeriv_eq,hd.iteratedDeriv_eq,
    iteratedDeriv_add (g:=F*P^(2*(k+1))) (hc'.of_le (by simp)) ((hf.mul (hg.pow (2*(k+1)))).of_le (by simp)),
    flat hf hg hz (by omega),add_zero]

end YMMassGap.Identifiability
