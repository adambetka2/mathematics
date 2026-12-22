module

public import MassGap.ContinuumTarget.Fields

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Topology Filter

namespace YMMassGap.ContinuumTarget

def inverseScale (r : ℝ) (hr : 0 < r) : X ≃L[ℝ] X where
  toFun x := r⁻¹ • x
  invFun x := r • x
  left_inv x := smul_inv_smul₀ hr.ne' x
  right_inv x := inv_smul_smul₀ hr.ne' x
  map_add' _ _ := smul_add _ _ _
  map_smul' _ _ := smul_comm _ _ _
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def shrink (y : X) (r : ℝ) (f : Test) : Test :=
  if hr : 0 < r then
    ((r:ℂ)^4)⁻¹ • SchwartzMap.compSubConstCLM ℂ y
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (inverseScale r hr) f)
  else 0

theorem shrink_apply (y : X) {r : ℝ} (hr : 0 < r) (f : Test) (z : X) :
    shrink y r f z = ((r:ℂ)^4)⁻¹ * f (r⁻¹ • (z-y)) := by
  rw [shrink, dite_eq_left hr, smul_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, smul_eq_mul]
  rfl

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {g : Gauge} {S : Sector H} {F : Fields g S}

namespace Stress

def trace (T : Stress F) (f : Test) : F.D →ₗ[ℂ] F.D :=
  ∑ i, (sign i : ℂ) • F.Φ (T.B i i) f

def connected (T : Stress F) (f h : Test) : ℂ :=
  inner ℂ S.Ω (T.trace f (T.trace h F.vacuum) : H) -
    inner ℂ S.Ω (T.trace f F.vacuum : H) * inner ℂ S.Ω (T.trace h F.vacuum : H)

def leading (g : Gauge) (f h : Test) : ℂ :=
  (3 * (g.d : ℂ) / (Real.pi : ℂ)^4) *
    ∫ x, ∫ y, f x * h y / (mink (x-y) (x-y) : ℂ)^4

def TraceLaw (T : Stress F) : Prop :=
  (∃ f h : Test, HasCompactSupport f ∧ HasCompactSupport h ∧ Spacelike f h ∧
    leading g f h ≠ 0) ∧
  ∀ f h : Test, HasCompactSupport f → HasCompactSupport h → Spacelike f h →
    Tendsto (fun r : ℝ => (r : ℂ)^8 * (Real.log r⁻¹ : ℂ)^2 *
      T.connected (shrink 0 r f) (shrink 0 r h)) (𝓝[>] 0) (𝓝 (leading g f h))

theorem nonzero_trace (T : Stress F) (hT : T.TraceLaw) :
    ∃ f h, T.connected f h ≠ 0 := by
  obtain ⟨f,h,hf,hh,hsep,hn⟩ := hT.1
  by_contra! hz
  have he := hT.2 f h hf hh hsep
  simp only [hz,mul_zero] at he
  exact hn (tendsto_nhds_unique he tendsto_const_nhds)

end Stress
end YMMassGap.ContinuumTarget
