module

public import MassGap.Identifiability.Layers
public import Mathlib.Algebra.Polynomial.Eval.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology Polynomial YMMassGap.Bending
namespace YMMassGap.Identifiability

variable {g ε : ℝ} {p : ℝ[X]}

def change (g ε : ℝ) (p : ℝ[X]) (t : ℝ) :=
  Ref g t + ε * Cell 0 g t * eval (exp (-t*g)) p

theorem pack (hg : 0 < g) (hp : p.coeff 0 = 1) (he : 0 < ε)
    (hu : ∀ i ∈ Finset.range p.natDegree, 0 < 1+ε*p.coeff (i+1)) :
    Realizes 0 (change g ε p) := by
  let c := fun i : ℕ => ε*p.coeff (i+1)
  have hl := layers hg.le hg p.natDegree c (fun i hi => hu i (Finset.mem_range.mpr hi))
  have hs := prepend le_rfl hg he hl
  apply Eq.mp _ hs
  congr 1
  funext t
  rw [change,eval_eq_sum_range,Finset.sum_range_succ',hp,pow_zero]
  have h₀ : Cell g g t = Cell 0 g t*exp (-t*g) := by simpa using translate 0 g t
  simp only [c,pow_succ,← mul_assoc,← Finset.sum_mul,h₀]
  simp_rw [mul_assoc ε,← Finset.mul_sum]
  unfold Cell
  simp only [zero_add]
  ring

theorem small (hg : 0 < g) (hp : p.coeff 0 = 1) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), Realizes 0 (change g ε p) := by
  have hh : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ i ∈ Finset.range p.natDegree, 0 < 1+ε*p.coeff (i+1) := by
    refine (Finset.eventually_all _).mpr ?_
    intro i _
    have hc : Continuous (fun ε : ℝ => 1+ε*p.coeff (i+1)) := by fun_prop
    exact (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).eventually
      (lt_mem_nhds (show (0:ℝ) < 1+0*p.coeff (i+1) by simp))
  filter_upwards [eventually_mem_nhdsWithin,hh] with ε he hu using pack hg hp he hu

def polynomial (g : ℝ) (T : Finset ℝ) (k : ℕ) :=
  ∏ u ∈ T, (1-C (exp (u*g))*X : ℝ[X]) ^ k

theorem const (g : ℝ) (T : Finset ℝ) (k : ℕ) : (polynomial g T k).coeff 0 = 1 := by
  simp [polynomial,coeff_zero_eq_eval_zero,eval_prod]

theorem formula (g t : ℝ) (T : Finset ℝ) (k : ℕ) :
    eval (exp (-t*g)) (polynomial g T k) =
      ∏ u ∈ T, (1-exp ((u-t)*g))^k := by
  simp only [polynomial,eval_prod,eval_pow,eval_sub,eval_one,eval_mul,eval_C,eval_X]
  apply Finset.prod_congr rfl
  intro u _
  rw [← exp_add,show u*g+ -t*g = (u-t)*g by ring]

theorem vanishes (g t : ℝ) {T : Finset ℝ} (ht : t ∈ T) {k : ℕ} (hk : k ≠ 0) :
    eval (exp (-t*g)) (polynomial g T k) = 0 := by
  rw [formula]
  exact Finset.prod_eq_zero ht (by simp [hk])

theorem finite_blind (hg : 0 < g) :
    ∃ S : Spectrum, S.cut = 0 ∧ S.edge = g ∧ S.Excited ∧
      (∀ t, 0 < t → S.D t = exp (-t*g)/t) ∧
      ∀ (T : Finset ℝ) (k : ℕ), k ≠ 0 →
        ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ U : Spectrum, U.cut = 0 ∧ U.edge = 0 ∧ U.Excited ∧
          (∀ t ∈ T, 0 < t → U.D t = S.D t) ∧
          (∀ t, 0 < t → U.D t - S.D t =
            ε * Cell 0 g t * ∏ u ∈ T, (1-exp ((u-t)*g))^k) := by
  obtain ⟨S,hc,he,hx,hs⟩ := base hg.le
  refine ⟨S,hc,he,hx,hs,?_⟩
  intro T k hk
  filter_upwards [small hg (const g T k)] with ε hh
  obtain ⟨U,hu,hv,hy,hw⟩ := hh
  refine ⟨U,hu,hv,hy,?_,?_⟩
  · intro t hT ht
    rw [hw t ht,hs t ht,change,vanishes _ _ hT hk,mul_zero,add_zero]
  · intro t ht
    rw [hw t ht,hs t ht,change,formula,add_sub_cancel_left]

end YMMassGap.Identifiability
