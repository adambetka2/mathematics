module

public import ym_mass_gap.continuum_bridge.real_time
public import ym_mass_gap.continuum_bridge.frames
public import ym_mass_gap.continuum_bridge.boost_cone
public import ym_mass_gap.continuum_bridge.joint
public import ym_mass_gap.continuum_bridge.lower_energy
public import ym_mass_gap.continuum_bridge.positive_derivative
public import ym_mass_gap.continuum_bridge.time_continuity

/-! Continuous Lorentz covariance and a common infinitesimal energy
lower bound in one frame suffice for the forward spectrum. No continuity
of translations or spectral measure is supplied. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory YMMassGap.ContinuumTarget YMMassGap.AxisContinuum

namespace YMMassGap.ContinuumBridge

structure OneFrame (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  U : X → H ≃ₗᵢ[ℂ] H
  add : ∀ a b x, U (a + b) x = U a (U b x)
  covariant : ∃ V : Lorentz → H ≃ₗᵢ[ℂ] H, (∀ Λ a x, V Λ (U a x) = U (Λ.L a) (V Λ x)) ∧
    ∀ x, Continuous (fun Λ => V Λ x)
  lower : ∃ m : ℝ, Semibounded (fun t => U (time t)) m

namespace OneFrame
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (D : OneFrame H)

omit [CompleteSpace H] in
private theorem time_law (U : X → H ≃ₗᵢ[ℂ] H) (x : H) (μ : Measure X)
    (hf : ∀ a, inner ℂ x (U a x) = ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂μ)
    (t : ℝ) : inner ℂ x (U (time t) x) = charFun (μ.map (fun p => p 0)) t := by
  rw [hf, charFun_apply_real, integral_map (measurable_pi_apply 0).aemeasurable (by fun_prop)]
  simp only [mink_time, Complex.ofReal_mul, mul_comm Complex.I, mul_comm (t : ℂ)]

/-- Reconstruct the joint laws, localize their energy marginals, and use
Lorentz covariance to turn the lower bound into the full cone. -/
theorem exists_laws : ∃ law : H → Measure X, (∀ x, IsFiniteMeasure (law x)) ∧
    (∀ x, ∀ᵐ p ∂law x, Forward p) ∧ ∀ x a, inner ℂ x (D.U a x) =
      ∫ p, Complex.exp (Complex.I * (mink p a : ℂ)) ∂law x := by
  obtain ⟨V, hV, hcont⟩ := D.covariant
  have ht := time_continuous_of_lorentz D.U D.add V hV hcont
  have hc := continuous_of_time D.U D.add ⟨V, hV⟩ ht
  choose law fin hf using joint_law D.U D.add hc
  obtain ⟨m, hm⟩ := D.lower
  have pos (x : H) : ∀ᵐ p ∂law x, m ≤ p 0 := by
    have := fin x
    apply (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ici).mp
    exact energy_lower _ m (fun a b y => by
      rw [← D.add, time, add_smul]; rfl) hm x (ht x) _ (time_law D.U x _ (hf x))
  exact ⟨law, fin, fun x => (energy_all_frames D.U V law fin hf hV m pos x).mono
    (fun p hp => forward_of_bounded_frames p m hp), hf⟩

def toTranslations : Translations H where
  U := D.U
  add := D.add
  law := D.exists_laws.choose
  finite := D.exists_laws.choose_spec.1
  cone := D.exists_laws.choose_spec.2.1
  fourier := D.exists_laws.choose_spec.2.2

omit [CompleteSpace H] in
/-- The lower bound improves to zero, regardless of the initial constant. -/
theorem energy_nonneg (S : Translations H) : Semibounded (fun t => S.U (time t)) 0 := by
  intro x v hd
  have := S.finite x
  have hp : ∀ᵐ E ∂(S.law x).map (fun p => p 0), 0 ≤ E :=
      (ae_map_iff (measurable_pi_apply 0).aemeasurable measurableSet_Ici).mpr
        ((S.cone x).mono fun _ h => h.1)
  rw [zero_mul]
  exact nonneg_derivative hp ((funext (time_law S.U x _ (S.fourier x))) ▸ hd)

variable {S : Sector H} {g : Gauge}

def ofFields (F : Fields g S) : OneFrame H where
  U := S.U
  add := S.u_add
  covariant := ⟨F.V, F.semidirect, F.v_cont⟩
  lower := ⟨0, energy_nonneg (Translations.ofSector S)⟩

/-- Fourier uniqueness removes the choice of witnesses, including at the zero vector. -/
theorem law_eq (F : Fields g S) : (ofFields F).toTranslations.law = S.law := by
  funext x
  have := (ofFields F).toTranslations.finite x
  exact S.unique_law x _ ((ofFields F).toTranslations.fourier x)

end OneFrame
end YMMassGap.ContinuumBridge
