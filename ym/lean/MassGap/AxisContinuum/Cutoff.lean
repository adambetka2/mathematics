module

public import MassGap.ContinuumTarget.Fields
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

def bump : ContDiffBump (0 : X) := ⟨1,2,one_pos,one_lt_two⟩

def shrink (ε : ℝ) (f : Test) : Test :=
  SchwartzMap.smulLeftCLM ℂ (fun x => bump (ε • x)) f

theorem shrink_apply (ε : ℝ) (f : Test) (x : X) :
    shrink ε f x = bump (ε • x) • f x := by
  apply SchwartzMap.smulLeftCLM_apply_apply
  have hb := bump.hasCompactSupport.hasTemperateGrowth bump.contDiff
  fun_prop

theorem shrink_zero (f : Test) : shrink 0 f = f := by
  ext x
  rw [shrink_apply, zero_smul,bump.eventuallyEq_one.eq_of_nhds]
  exact one_smul ℝ _

theorem shrink_compact {ε : ℝ} (h : ε ≠ 0) (f : Test) : HasCompactSupport (shrink ε f) := by
  have he : ⇑(shrink ε f) = fun x => bump (ε • x) • f x := funext (shrink_apply ε f)
  rw [he]
  exact (bump.hasCompactSupport.comp_smul h).smul_right

def many (n : ℕ) (z : Fin n → X) : ℝ := ∏ i, bump (z i)

theorem many_smooth (n : ℕ) : ContDiff ℝ ∞ (many n) := by
  unfold many
  have hb : ContDiff ℝ ∞ (fun x => bump x) := bump.contDiff
  fun_prop

theorem many_compact (n : ℕ) : HasCompactSupport (many n) := by
  obtain ⟨C,hC⟩ := bump.hasCompactSupport.isCompact.isBounded.exists_norm_le
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (max C 0))
  intro z hz
  rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  have hi : bump (z i) ≠ 0 := by
    intro he
    exact hz (Finset.prod_eq_zero (Finset.mem_univ i) he)
  exact (hC _ (subset_closure hi)).trans (le_max_left _ _)

theorem many_one (n : ℕ) : many n =ᶠ[𝓝 0] 1 := by
  have h : ∀ᶠ z : Fin n → X in 𝓝 0, ∀ i, bump (z i) = 1 :=
    eventually_all.mpr fun i => by
      have h : Tendsto (fun z : Fin n → X => z i) (𝓝 0) (𝓝 0) := (continuous_apply i).tendsto 0
      exact h.eventually (p := fun x => bump x = 1) bump.eventuallyEq_one
  filter_upwards [h] with z hz
  exact Finset.prod_eq_one fun i _ => hz i

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} (F : Fields g S)

theorem shrink_matrix (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test) (v w : F.D) :
    Tendsto (fun ε => inner ℂ (v : H)
      (word F.Φ n B (fun i => shrink ε (f i)) w : H))
      (𝓝 0) (𝓝 (inner ℂ (v : H) (word F.Φ n B f w : H))) := by
  obtain ⟨W,hW⟩ := F.tempered n B v w
  obtain ⟨K,hK,hw⟩ := hW f
  rw [← hw]
  refine ((W.continuous.tendsto K).comp (SchwartzMap.tendsto_smulLeftCLM_comp_smul
    (many_smooth n) (many_compact n) (many_one n) K)).congr fun ε => ?_
  obtain ⟨L,hL,hv⟩ := hW (fun i => shrink ε (f i))
  rw [← hv, Function.comp_apply]
  apply congrArg W
  ext z
  have ht := (many_compact n).hasTemperateGrowth (many_smooth n)
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop), hK, hL]
  simp only [shrink_apply,many,Pi.smul_apply, Finset.prod_smul]

end YMMassGap.AxisContinuum
