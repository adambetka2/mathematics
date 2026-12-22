module

public import MassGap.Strings.Loops
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology Set

namespace YMMassGap.Strings

section ReflectionEngine

def reflectionTriEquiv {E : Type*}
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2)) :
    (E → SU2) ≃ᵐ ({ e // ¬isPos e ∧ ¬isNeg e } → SU2) ×
      (({ e // isPos e } → SU2) × ({ e // isPos e } → SU2)) where
  toFun U := (fun e => U e.1, (fun e => U e.1, fun e => ψ e (U (σ e).1)))
  invFun t e :=
    if hpos : isPos e then t.2.1 ⟨e, hpos⟩
    else if hneg : isNeg e then (ψ (σ.symm ⟨e, hneg⟩)).symm (t.2.2 (σ.symm ⟨e, hneg⟩))
    else t.1 ⟨e, ⟨hpos, hneg⟩⟩
  left_inv U := by
    funext e
    by_cases hpos : isPos e
    · simp [hpos]
    · by_cases hneg : isNeg e
      · simp [hpos, hneg]
      · simp [hpos, hneg]
  right_inv := fun ⟨u0, u1, u2⟩ => by
    ext e
    · have h1 : ¬isPos e.1 := e.2.1
      have h2 : ¬isNeg e.1 := e.2.2
      simp [h1, h2]
    · simp [e.2]
    · have hneg : isNeg (σ e).1 := (σ e).2
      have hnpos : ¬isPos (σ e).1 := fun hp => hdisj (σ e).1 ⟨hp, hneg⟩
      simp [hnpos, hneg]
  measurable_toFun :=
    (measurable_pi_iff.mpr fun e => measurable_pi_apply e.1).prodMk
      ((measurable_pi_iff.mpr fun e => measurable_pi_apply e.1).prodMk
        (measurable_pi_iff.mpr fun e => (ψ e).measurable.comp (measurable_pi_apply (σ e).1)))
  measurable_invFun := measurable_pi_iff.mpr fun e => by
    change Measurable (fun t : ({ e // ¬isPos e ∧ ¬isNeg e } → SU2) ×
        (({ e // isPos e } → SU2) × ({ e // isPos e } → SU2)) =>
      if hpos : isPos e then t.2.1 ⟨e, hpos⟩
      else if hneg : isNeg e then (ψ (σ.symm ⟨e, hneg⟩)).symm (t.2.2 (σ.symm ⟨e, hneg⟩))
      else t.1 ⟨e, ⟨hpos, hneg⟩⟩)
    by_cases hpos : isPos e
    · simp only [hpos, ↓reduceDIte]
      exact (measurable_pi_apply (⟨e, hpos⟩ : { e // isPos e })).comp
        (measurable_fst.comp measurable_snd)
    · by_cases hneg : isNeg e
      · simp only [hpos, hneg, ↓reduceDIte]
        exact (ψ (σ.symm ⟨e, hneg⟩)).symm.measurable.comp
          ((measurable_pi_apply (σ.symm ⟨e, hneg⟩)).comp (measurable_snd.comp measurable_snd))
      · simp only [hpos, hneg, ↓reduceDIte]
        exact (measurable_pi_apply (⟨e, ⟨hpos, hneg⟩⟩ : { e // ¬isPos e ∧ ¬isNeg e })).comp
          measurable_fst

lemma measurePreserving_reflectionTriEquiv_symm {E : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar) :
    MeasurePreserving (reflectionTriEquiv isPos isNeg hdisj σ ψ).symm
      ((piHaar { e // ¬isPos e ∧ ¬isNeg e }).prod
        ((piHaar { e // isPos e }).prod (piHaar { e // isPos e })))
      (piHaar E) := by
  classical
  let tri := reflectionTriEquiv isPos isNeg hdisj σ ψ
  let B := { e // ¬isPos e ∧ ¬isNeg e }
  let P := { e // isPos e }
  let N := { e // isNeg e }
  let μT : Measure ((B → SU2) × ((P → SU2) × (P → SU2))) :=
    (piHaar B).prod ((piHaar P).prod (piHaar P))
  refine ⟨tri.symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply tri.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : tri.symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun e : B => s e.1) ×ˢ
        ((Set.univ.pi fun e : P => s e.1) ×ˢ
          (Set.univ.pi fun e : P => (ψ e).symm ⁻¹' s (σ e).1)) := by
    ext ⟨u0, u1, u2⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · have he := h e.1
        have h1 : ¬isPos e.1 := e.2.1
        have h2 : ¬isNeg e.1 := e.2.2
        simpa [tri, reflectionTriEquiv, h1, h2] using he
      · have he := h e.1
        simpa [tri, reflectionTriEquiv, e.2] using he
      · have he := h (σ e).1
        have hneg : isNeg (σ e).1 := (σ e).2
        have hnpos : ¬isPos (σ e).1 := fun hp => hdisj (σ e).1 ⟨hp, hneg⟩
        simpa [tri, reflectionTriEquiv, hnpos, hneg] using he
    · rintro ⟨h0, h1, h2⟩ e
      by_cases hpos : isPos e
      · simpa [tri, reflectionTriEquiv, hpos] using h1 ⟨e, hpos⟩
      · by_cases hneg : isNeg e
        · have h' := h2 (σ.symm ⟨e, hneg⟩)
          simpa [tri, reflectionTriEquiv, hpos, hneg] using h'
        · simpa [tri, reflectionTriEquiv, hpos, hneg] using h0 ⟨e, ⟨hpos, hneg⟩⟩
  rw [hpre]
  dsimp only [μT, piHaar]
  rw [Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hψ_pre : ∀ e : P, su2Haar ((ψ e).symm ⁻¹' s (σ e).1) = su2Haar (s (σ e).1) := fun e =>
    (hψ e).symm.measure_preimage (hs (σ e).1).nullMeasurableSet
  simp_rw [hψ_pre]
  have hN : (∏ e : P, su2Haar (s (σ e).1)) = ∏ e : N, su2Haar (s e.1) :=
    σ.prod_comp (fun e : N => su2Haar (s e.1))
  rw [hN]
  have hpart1 : (∏ e : P, su2Haar (s e.1)) * (∏ e : N, su2Haar (s e.1)) =
      ∏ e ∈ Finset.univ.filter (fun e : E => isPos e ∨ isNeg e), su2Haar (s e) := by
    rw [← Finset.prod_subtype (Finset.univ.filter isPos) (fun _ => by simp) (fun e => su2Haar (s e)),
      ← Finset.prod_subtype (Finset.univ.filter isNeg) (fun _ => by simp) (fun e => su2Haar (s e))]
    have hdisjF : Disjoint (Finset.univ.filter isPos) (Finset.univ.filter isNeg) := by
      rw [Finset.disjoint_filter]
      intro e _ hp hn
      exact hdisj e ⟨hp, hn⟩
    rw [← Finset.prod_union hdisjF]
    congr 1
    ext e
    simp
  have hpart2 : (∏ e : B, su2Haar (s e.1)) *
      (∏ e ∈ Finset.univ.filter (fun e : E => isPos e ∨ isNeg e), su2Haar (s e)) =
      ∏ e : E, su2Haar (s e) := by
    rw [← Finset.prod_subtype (Finset.univ.filter (fun e => ¬isPos e ∧ ¬isNeg e))
      (fun _ => by simp) (fun e => su2Haar (s e))]
    have hdisjF : Disjoint (Finset.univ.filter (fun e => ¬isPos e ∧ ¬isNeg e))
        (Finset.univ.filter (fun e : E => isPos e ∨ isNeg e)) := by
      rw [Finset.disjoint_filter]
      intro e _ hb hpn
      rcases hpn with hp | hn
      · exact hb.1 hp
      · exact hb.2 hn
    rw [← Finset.prod_union hdisjF]
    have hunion : Finset.univ.filter (fun e => ¬isPos e ∧ ¬isNeg e) ∪
        Finset.univ.filter (fun e : E => isPos e ∨ isNeg e) = Finset.univ := by
      ext e
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      tauto
    rw [hunion]
  rw [hpart1, hpart2]

theorem integral_piHaar_reflection_pair {E : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar)
    (θ : (E → SU2) → (E → SU2))
    (hθ_bdry : ∀ U e, ¬isPos e → ¬isNeg e → θ U e = U e)
    (hθ_pos : ∀ U (e : { e // isPos e }), θ U e.1 = ψ e (U (σ e).1))
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (hF_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → F U = F V)
    (hG_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → G U = G V) :
    ∫ U, F U * G (θ U) ∂piHaar E =
      ∫ b, (∫ p, F ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1)))
              ∂piHaar { e // isPos e }) *
           (∫ p, G ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1)))
              ∂piHaar { e // isPos e })
        ∂piHaar { e // ¬isPos e ∧ ¬isNeg e } := by
  let tri := reflectionTriEquiv isPos isNeg hdisj σ ψ
  let B := { e // ¬isPos e ∧ ¬isNeg e }
  let P := { e // isPos e }
  let μT : Measure ((B → SU2) × ((P → SU2) × (P → SU2))) :=
    (piHaar B).prod ((piHaar P).prod (piHaar P))
  have hmp : MeasurePreserving tri.symm μT (piHaar E) :=
    measurePreserving_reflectionTriEquiv_symm isPos isNeg hdisj σ ψ hψ
  let f : (B → SU2) → (P → SU2) → ℝ := fun u0 u1 => F (tri.symm (u0, (u1, fun _ => 1)))
  let g : (B → SU2) → (P → SU2) → ℝ := fun u0 u1 => G (tri.symm (u0, (u1, fun _ => 1)))
  have hf_eq : ∀ (u0 : B → SU2) (u1 u2 : P → SU2),
      F (tri.symm (u0, (u1, u2))) = f u0 u1 := by
    intro u0 u1 u2
    refine hF_dep _ _ fun e hneg => ?_
    by_cases hpos : isPos e
    · simp [tri, reflectionTriEquiv, hpos]
    · simp [tri, reflectionTriEquiv, hpos, hneg]
  have hg_eq : ∀ (u0 : B → SU2) (u1 u2 : P → SU2),
      G (θ (tri.symm (u0, (u1, u2)))) = g u0 u2 := by
    intro u0 u1 u2
    refine hG_dep _ _ fun e hneg => ?_
    by_cases hpos : isPos e
    · have h1 := hθ_pos (tri.symm (u0, (u1, u2))) ⟨e, hpos⟩
      have hnegσ : isNeg (σ ⟨e, hpos⟩).1 := (σ ⟨e, hpos⟩).2
      have hnposσ : ¬isPos (σ ⟨e, hpos⟩).1 := fun hp => hdisj _ ⟨hp, hnegσ⟩
      rw [h1]
      simp [tri, reflectionTriEquiv, hpos, hnposσ, hnegσ]
    · rw [hθ_bdry _ e hpos hneg]
      simp [tri, reflectionTriEquiv, hpos, hneg]
  rw [← hmp.integral_comp' (fun U => F U * G (θ U))]
  have hfun : (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
        F (tri.symm t) * G (θ (tri.symm t))) =
      fun t => f t.1 t.2.1 * g t.1 t.2.2 := by
    funext ⟨u0, u1, u2⟩
    rw [hf_eq, hg_eq]
  rw [hfun]
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  have hMF_nn : 0 ≤ MF := (abs_nonneg _).trans (hMF (fun _ => 1))
  have hMG_nn : 0 ≤ MG := (abs_nonneg _).trans (hMG (fun _ => 1))
  have hf_meas : Measurable (fun p : (B → SU2) × (P → SU2) => f p.1 p.2) :=
    hF_meas.comp (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hg_meas : Measurable (fun p : (B → SU2) × (P → SU2) => g p.1 p.2) :=
    hG_meas.comp (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hprod_meas : Measurable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
      f t.1 t.2.1 * g t.1 t.2.2) :=
    (hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (hg_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hprod_int : Integrable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
      f t.1 t.2.1 * g t.1 t.2.2) μT := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (MF * MG)
      (ae_of_all _ fun ⟨u0, u1, u2⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMF _) (hMG _) (abs_nonneg _) hMF_nn
  rw [MeasureTheory.integral_prod _ hprod_int]
  refine integral_congr_ae (ae_of_all _ fun u0 => ?_)
  dsimp only
  have hslice_int : Integrable (fun q : (P → SU2) × (P → SU2) => f u0 q.1 * g u0 q.2)
      ((piHaar P).prod (piHaar P)) := by
    have hsm : Measurable (fun q : (P → SU2) × (P → SU2) => f u0 q.1 * g u0 q.2) :=
      (hf_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (hg_meas.comp (measurable_const.prodMk measurable_snd))
    refine Integrable.of_bound hsm.aestronglyMeasurable (MF * MG)
      (ae_of_all _ fun ⟨u1, u2⟩ => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hMF _) (hMG _) (abs_nonneg _) hMF_nn
  rw [MeasureTheory.integral_prod _ hslice_int]
  simp_rw [integral_const_mul, integral_mul_const]
  rfl

theorem integral_piHaar_reflection_pair_complex {E : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar)
    (θ : (E → SU2) → (E → SU2))
    (hθ_bdry : ∀ U e, ¬isPos e → ¬isNeg e → θ U e = U e)
    (hθ_pos : ∀ U (e : { e // isPos e }), θ U e.1 = ψ e (U (σ e).1))
    {F G : (E → SU2) → ℂ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∃ M : ℝ, ∀ U, ‖F U‖ ≤ M) (hG_bd : ∃ M : ℝ, ∀ U, ‖G U‖ ≤ M)
    (hF_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → F U = F V)
    (hG_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → G U = G V) :
    ∫ U, F U * star (G (θ U)) ∂piHaar E =
      ∫ b, (∫ p, F ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1)))
              ∂piHaar { e // isPos e }) *
           star (∫ p, G ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1)))
              ∂piHaar { e // isPos e })
        ∂piHaar { e // ¬isPos e ∧ ¬isNeg e } := by
  let tri := reflectionTriEquiv isPos isNeg hdisj σ ψ
  let B := { e // ¬isPos e ∧ ¬isNeg e }
  let P := { e // isPos e }
  let μT : Measure ((B → SU2) × ((P → SU2) × (P → SU2))) :=
    (piHaar B).prod ((piHaar P).prod (piHaar P))
  have hmp : MeasurePreserving tri.symm μT (piHaar E) :=
    measurePreserving_reflectionTriEquiv_symm isPos isNeg hdisj σ ψ hψ
  let f : (B → SU2) → (P → SU2) → ℂ := fun u0 u1 => F (tri.symm (u0, (u1, fun _ => 1)))
  let g : (B → SU2) → (P → SU2) → ℂ := fun u0 u1 => G (tri.symm (u0, (u1, fun _ => 1)))
  have hf_eq : ∀ (u0 : B → SU2) (u1 u2 : P → SU2),
      F (tri.symm (u0, (u1, u2))) = f u0 u1 := by
    intro u0 u1 u2
    refine hF_dep _ _ fun e hneg => ?_
    by_cases hpos : isPos e
    · simp [tri, reflectionTriEquiv, hpos]
    · simp [tri, reflectionTriEquiv, hpos, hneg]
  have hg_eq : ∀ (u0 : B → SU2) (u1 u2 : P → SU2),
      G (θ (tri.symm (u0, (u1, u2)))) = g u0 u2 := by
    intro u0 u1 u2
    refine hG_dep _ _ fun e hneg => ?_
    by_cases hpos : isPos e
    · have h1 := hθ_pos (tri.symm (u0, (u1, u2))) ⟨e, hpos⟩
      have hnegσ : isNeg (σ ⟨e, hpos⟩).1 := (σ ⟨e, hpos⟩).2
      have hnposσ : ¬isPos (σ ⟨e, hpos⟩).1 := fun hp => hdisj _ ⟨hp, hnegσ⟩
      rw [h1]
      simp [tri, reflectionTriEquiv, hpos, hnposσ, hnegσ]
    · rw [hθ_bdry _ e hpos hneg]
      simp [tri, reflectionTriEquiv, hpos, hneg]
  rw [← hmp.integral_comp' (fun U => F U * star (G (θ U)))]
  have hfun : (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
        F (tri.symm t) * star (G (θ (tri.symm t)))) =
      fun t => f t.1 t.2.1 * star (g t.1 t.2.2) := by
    funext ⟨u0, u1, u2⟩
    rw [hf_eq, hg_eq]
  rw [hfun]
  rcases hF_bd with ⟨MF, hMF⟩
  rcases hG_bd with ⟨MG, hMG⟩
  have hMF_nn : 0 ≤ MF := (norm_nonneg _).trans (hMF (fun _ => 1))
  have hf_meas : Measurable (fun p : (B → SU2) × (P → SU2) => f p.1 p.2) :=
    hF_meas.comp (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hg_meas : Measurable (fun p : (B → SU2) × (P → SU2) => g p.1 p.2) :=
    hG_meas.comp (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
  have hprod_meas : Measurable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
      f t.1 t.2.1 * star (g t.1 t.2.2)) :=
    (hf_meas.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      (continuous_star.measurable.comp
        (hg_meas.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  have hprod_int : Integrable (fun t : (B → SU2) × ((P → SU2) × (P → SU2)) =>
      f t.1 t.2.1 * star (g t.1 t.2.2)) μT := by
    refine Integrable.of_bound hprod_meas.aestronglyMeasurable (MF * MG)
      (ae_of_all _ fun ⟨u0, u1, u2⟩ => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (hMF _) (hMG _) (norm_nonneg _) hMF_nn
  rw [MeasureTheory.integral_prod _ hprod_int]
  refine integral_congr_ae (ae_of_all _ fun u0 => ?_)
  dsimp only
  have hslice_int : Integrable (fun q : (P → SU2) × (P → SU2) => f u0 q.1 * star (g u0 q.2))
      ((piHaar P).prod (piHaar P)) := by
    have hsm : Measurable (fun q : (P → SU2) × (P → SU2) => f u0 q.1 * star (g u0 q.2)) :=
      (hf_meas.comp (measurable_const.prodMk measurable_fst)).mul
        (continuous_star.measurable.comp (hg_meas.comp (measurable_const.prodMk measurable_snd)))
    refine Integrable.of_bound hsm.aestronglyMeasurable (MF * MG)
      (ae_of_all _ fun ⟨u1, u2⟩ => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul (hMF _) (hMG _) (norm_nonneg _) hMF_nn
  rw [MeasureTheory.integral_prod _ hslice_int]
  simp_rw [integral_const_mul, integral_mul_const]
  congr 1
  exact integral_conj

theorem integral_piHaar_reflection_pair_complex_bdry {E : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar)
    (θ : (E → SU2) → (E → SU2))
    (hθ_bdry : ∀ U e, ¬isPos e → ¬isNeg e → θ U e = U e)
    (hθ_pos : ∀ U (e : { e // isPos e }), θ U e.1 = ψ e (U (σ e).1))
    {H F G : (E → SU2) → ℂ}
    (hH_meas : Measurable H) (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hH_bd : ∃ M : ℝ, ∀ U, ‖H U‖ ≤ M) (hF_bd : ∃ M : ℝ, ∀ U, ‖F U‖ ≤ M)
    (hG_bd : ∃ M : ℝ, ∀ U, ‖G U‖ ≤ M)
    (hH_dep : ∀ U V, (∀ e, ¬isPos e → ¬isNeg e → U e = V e) → H U = H V)
    (hF_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → F U = F V)
    (hG_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → G U = G V) :
    ∫ U, H U * F U * star (G (θ U)) ∂piHaar E =
      ∫ b, H ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (fun _ => 1, fun _ => 1))) *
           (∫ p, F ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1)))
              ∂piHaar { e // isPos e }) *
           star (∫ p, G ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1)))
              ∂piHaar { e // isPos e })
        ∂piHaar { e // ¬isPos e ∧ ¬isNeg e } := by
  have hHF_meas : Measurable (fun U => H U * F U) := hH_meas.mul hF_meas
  have hHF_bd : ∃ M : ℝ, ∀ U, ‖H U * F U‖ ≤ M := by
    rcases hH_bd with ⟨MH, hMH⟩
    rcases hF_bd with ⟨MF, hMF⟩
    have hMH_nn : 0 ≤ MH := (norm_nonneg _).trans (hMH (fun _ => 1))
    refine ⟨MH * MF, fun U => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hMH U) (hMF U) (norm_nonneg _) hMH_nn
  have hHF_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → H U * F U = H V * F V := fun U V hUV => by
    rw [hH_dep U V (fun e _ hneg => hUV e hneg), hF_dep U V hUV]
  rw [integral_piHaar_reflection_pair_complex isPos isNeg hdisj σ ψ hψ θ hθ_bdry hθ_pos
    hHF_meas hG_meas hHF_bd hG_bd hHF_dep hG_dep]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  dsimp only
  have hH_const : ∀ p : { e // isPos e } → SU2,
      H ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (p, fun _ => 1))) =
        H ((reflectionTriEquiv isPos isNeg hdisj σ ψ).symm (b, (fun _ => 1, fun _ => 1))) := by
    intro p
    refine hH_dep _ _ fun e hnp hnn => ?_
    simp [reflectionTriEquiv, hnp, hnn]
  simp_rw [hH_const, integral_const_mul]

lemma sq_le_mul_of_quadratic_nonneg {a b c : ℝ} (ha : 0 ≤ a)
    (hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c) :
    b ^ 2 ≤ a * c := by
  by_cases ha0 : a = 0
  · subst ha0
    have hb0 : b = 0 := by
      by_contra hb
      have h := hquad (-(c + 1) / (2 * b))
      have hne : (2 * b : ℝ) ≠ 0 := mul_ne_zero two_ne_zero hb
      have hcalc : (0 : ℝ) * (-(c + 1) / (2 * b)) ^ 2 + 2 * b * (-(c + 1) / (2 * b)) + c = -1 := by
        field_simp [hne]
        ring
      linarith
    simp [hb0]
  · have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have h := hquad (-b / a)
    have hcalc : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp [ha0]
      ring
    rw [hcalc] at h
    have hnum : 0 ≤ a * c - b ^ 2 := by
      have := mul_nonneg h hapos.le
      rwa [div_mul_cancel₀ _ ha0] at this
    linarith

theorem integral_piHaar_reflection_finset_cs {E ι : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar)
    (θ : (E → SU2) → (E → SU2))
    (hθ_bdry : ∀ U e, ¬isPos e → ¬isNeg e → θ U e = U e)
    (hθ_pos : ∀ U (e : { e // isPos e }), θ U e.1 = ψ e (U (σ e).1))
    (s : Finset ι) (F G : ι → (E → SU2) → ℝ)
    (hF_meas : ∀ i ∈ s, Measurable (F i)) (hG_meas : ∀ i ∈ s, Measurable (G i))
    (hF_bd : ∀ i ∈ s, ∃ M : ℝ, ∀ U, |F i U| ≤ M)
    (hG_bd : ∀ i ∈ s, ∃ M : ℝ, ∀ U, |G i U| ≤ M)
    (hF_dep : ∀ i ∈ s, ∀ U V, (∀ e, ¬isNeg e → U e = V e) → F i U = F i V)
    (hG_dep : ∀ i ∈ s, ∀ U V, (∀ e, ¬isNeg e → U e = V e) → G i U = G i V) :
    (∑ i ∈ s, ∫ U, F i U * G i (θ U) ∂piHaar E) ^ 2 ≤
      (∑ i ∈ s, ∫ U, F i U * F i (θ U) ∂piHaar E) *
      (∑ i ∈ s, ∫ U, G i U * G i (θ U) ∂piHaar E) := by
  let tri := reflectionTriEquiv isPos isNeg hdisj σ ψ
  let B := { e // ¬isPos e ∧ ¬isNeg e }
  let P := { e // isPos e }
  let f : ι → (B → SU2) → ℝ := fun i b =>
    ∫ p, F i (tri.symm (b, (p, fun _ => 1))) ∂piHaar P
  let g : ι → (B → SU2) → ℝ := fun i b =>
    ∫ p, G i (tri.symm (b, (p, fun _ => 1))) ∂piHaar P
  have hFG : ∀ i ∈ s, ∫ U, F i U * G i (θ U) ∂piHaar E = ∫ b, f i b * g i b ∂piHaar B :=
    fun i hi => integral_piHaar_reflection_pair isPos isNeg hdisj σ ψ hψ θ hθ_bdry hθ_pos
      (hF_meas i hi) (hG_meas i hi) (hF_bd i hi) (hG_bd i hi) (hF_dep i hi) (hG_dep i hi)
  have hFF : ∀ i ∈ s, ∫ U, F i U * F i (θ U) ∂piHaar E = ∫ b, f i b * f i b ∂piHaar B :=
    fun i hi => integral_piHaar_reflection_pair isPos isNeg hdisj σ ψ hψ θ hθ_bdry hθ_pos
      (hF_meas i hi) (hF_meas i hi) (hF_bd i hi) (hF_bd i hi) (hF_dep i hi) (hF_dep i hi)
  have hGG : ∀ i ∈ s, ∫ U, G i U * G i (θ U) ∂piHaar E = ∫ b, g i b * g i b ∂piHaar B :=
    fun i hi => integral_piHaar_reflection_pair isPos isNeg hdisj σ ψ hψ θ hθ_bdry hθ_pos
      (hG_meas i hi) (hG_meas i hi) (hG_bd i hi) (hG_bd i hi) (hG_dep i hi) (hG_dep i hi)
  rw [Finset.sum_congr rfl hFG, Finset.sum_congr rfl hFF, Finset.sum_congr rfl hGG]
  have hf_sm : ∀ i ∈ s, StronglyMeasurable (f i) := fun i hi => by
    have hm : Measurable (fun bp : (B → SU2) × (P → SU2) => F i (tri.symm (bp.1, (bp.2, fun _ => 1)))) :=
      (hF_meas i hi).comp (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    exact hm.stronglyMeasurable.integral_prod_right'
  have hg_sm : ∀ i ∈ s, StronglyMeasurable (g i) := fun i hi => by
    have hm : Measurable (fun bp : (B → SU2) × (P → SU2) => G i (tri.symm (bp.1, (bp.2, fun _ => 1)))) :=
      (hG_meas i hi).comp (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    exact hm.stronglyMeasurable.integral_prod_right'
  have hf_bd : ∀ i ∈ s, ∃ M : ℝ, 0 ≤ M ∧ ∀ b, |f i b| ≤ M := fun i hi => by
    rcases hF_bd i hi with ⟨M, hM⟩
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
    refine ⟨M, hM_nn, fun b => ?_⟩
    have hnorm : ‖f i b‖ ≤ ∫ _p : P → SU2, M ∂piHaar P :=
      norm_integral_le_of_norm_le (integrable_const M)
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hM _)
    simpa [Real.norm_eq_abs] using hnorm
  have hg_bd : ∀ i ∈ s, ∃ M : ℝ, 0 ≤ M ∧ ∀ b, |g i b| ≤ M := fun i hi => by
    rcases hG_bd i hi with ⟨M, hM⟩
    have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM (fun _ => 1))
    refine ⟨M, hM_nn, fun b => ?_⟩
    have hnorm : ‖g i b‖ ≤ ∫ _p : P → SU2, M ∂piHaar P :=
      norm_integral_le_of_norm_le (integrable_const M)
        (ae_of_all _ fun p => by simpa [Real.norm_eq_abs] using hM _)
    simpa [Real.norm_eq_abs] using hnorm
  have ha_nn : 0 ≤ ∑ i ∈ s, ∫ b, f i b * f i b ∂piHaar B :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun b => mul_self_nonneg (f i b)
  refine sq_le_mul_of_quadratic_nonneg ha_nn fun t => ?_
  have hterm : ∀ i ∈ s,
      (∫ b, f i b * f i b ∂piHaar B) * t ^ 2 +
      2 * (∫ b, f i b * g i b ∂piHaar B) * t +
      (∫ b, g i b * g i b ∂piHaar B) =
      ∫ b, (t * f i b + g i b) ^ 2 ∂piHaar B := fun i hi => by
    rcases hf_bd i hi with ⟨MF, hMF_nn, hMF⟩
    rcases hg_bd i hi with ⟨MG, hMG_nn, hMG⟩
    have hff_int : Integrable (fun b => f i b * f i b) (piHaar B) :=
      Integrable.of_bound ((hf_sm i hi).mul (hf_sm i hi)).aestronglyMeasurable (MF * MF)
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMF b) (hMF b) (abs_nonneg _) hMF_nn)
    have hfg_int : Integrable (fun b => f i b * g i b) (piHaar B) :=
      Integrable.of_bound ((hf_sm i hi).mul (hg_sm i hi)).aestronglyMeasurable (MF * MG)
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMF b) (hMG b) (abs_nonneg _) hMF_nn)
    have hgg_int : Integrable (fun b => g i b * g i b) (piHaar B) :=
      Integrable.of_bound ((hg_sm i hi).mul (hg_sm i hi)).aestronglyMeasurable (MG * MG)
        (ae_of_all _ fun b => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hMG b) (hMG b) (abs_nonneg _) hMG_nn)
    have h12 : Integrable (fun b => t ^ 2 * (f i b * f i b) + 2 * t * (f i b * g i b)) (piHaar B) :=
      (hff_int.const_mul (t ^ 2)).add (hfg_int.const_mul (2 * t))
    have hexp : (fun b => (t * f i b + g i b) ^ 2) =
        fun b => (t ^ 2 * (f i b * f i b) + 2 * t * (f i b * g i b)) + (g i b * g i b) := by
      funext b; ring
    rw [hexp, integral_add h12 hgg_int,
      integral_add (hff_int.const_mul (t ^ 2)) (hfg_int.const_mul (2 * t)),
      integral_const_mul, integral_const_mul]
    ring
  have hsum : (∑ i ∈ s, ∫ b, f i b * f i b ∂piHaar B) * t ^ 2 +
      2 * (∑ i ∈ s, ∫ b, f i b * g i b ∂piHaar B) * t +
      (∑ i ∈ s, ∫ b, g i b * g i b ∂piHaar B) =
      ∑ i ∈ s, ∫ b, (t * f i b + g i b) ^ 2 ∂piHaar B := by
    rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h := hterm i hi
    linarith
  rw [hsum]
  exact Finset.sum_nonneg fun i _ => integral_nonneg fun b => sq_nonneg _

theorem integral_piHaar_reflection_cauchy_schwarz {E : Type*} [Fintype E]
    (isPos isNeg : E → Prop) [DecidablePred isPos] [DecidablePred isNeg]
    (hdisj : ∀ e, ¬(isPos e ∧ isNeg e))
    (σ : { e // isPos e } ≃ { e // isNeg e })
    (ψ : { e // isPos e } → (SU2 ≃ᵐ SU2))
    (hψ : ∀ e, MeasurePreserving (ψ e) su2Haar su2Haar)
    (θ : (E → SU2) → (E → SU2))
    (hθ_bdry : ∀ U e, ¬isPos e → ¬isNeg e → θ U e = U e)
    (hθ_pos : ∀ U (e : { e // isPos e }), θ U e.1 = ψ e (U (σ e).1))
    {F G : (E → SU2) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∃ M : ℝ, ∀ U, |F U| ≤ M) (hG_bd : ∃ M : ℝ, ∀ U, |G U| ≤ M)
    (hF_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → F U = F V)
    (hG_dep : ∀ U V, (∀ e, ¬isNeg e → U e = V e) → G U = G V) :
    (∫ U, F U * G (θ U) ∂piHaar E) ^ 2 ≤
      (∫ U, F U * F (θ U) ∂piHaar E) * (∫ U, G U * G (θ U) ∂piHaar E) := by
  have h := integral_piHaar_reflection_finset_cs isPos isNeg hdisj σ ψ hψ θ hθ_bdry hθ_pos
    ({()} : Finset Unit) (fun _ => F) (fun _ => G)
    (fun _ _ => hF_meas) (fun _ _ => hG_meas)
    (fun _ _ => hF_bd) (fun _ _ => hG_bd)
    (fun _ _ => hF_dep) (fun _ _ => hG_dep)
  simpa using h

end ReflectionEngine

section LogConvexity

private lemma prod_le_prod_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι) {u v : ι → ℝ}
    (hu : ∀ i ∈ s, 0 ≤ u i) (huv : ∀ i ∈ s, u i ≤ v i) :
    ∏ i ∈ s, u i ≤ ∏ i ∈ s, v i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hua : 0 ≤ u a := hu a (Finset.mem_insert_self a s)
    have huva : u a ≤ v a := huv a (Finset.mem_insert_self a s)
    have hus : ∀ i ∈ s, 0 ≤ u i := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have huvs : ∀ i ∈ s, u i ≤ v i := fun i hi => huv i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul huva (ih hus huvs) (Finset.prod_nonneg hus) (hua.trans huva)

private lemma discrete_log_convex_nat {M : ℕ} (hM : 1 ≤ M) {g : ℕ → ℝ}
    (hnn : ∀ a ≤ M, 0 ≤ g a)
    (hmid : ∀ a, 1 ≤ a → a < M → g a ^ 2 ≤ g (a - 1) * g (a + 1)) :
    ∀ a ≤ M, g a ^ M ≤ g 0 ^ (M - a) * g M ^ a := by
  by_cases hzero : ∃ j, j ≤ M ∧ g j = 0
  · rcases hzero with ⟨j, hjM, hgj⟩
    have hup : ∀ n, ∀ i, j ≤ i → i < M → i - j = n → g i = 0 := by
      intro n
      induction n with
      | zero =>
        intro i hji _ hdiff
        have : i = j := by omega
        subst this; exact hgj
      | succ n ih =>
        intro i hji hiM hdiff
        have hi1 : 1 ≤ i := by omega
        have hprev : g (i - 1) = 0 := ih (i - 1) (by omega) (by omega) (by omega)
        have hsq : g i ^ 2 ≤ 0 := by
          have := hmid i hi1 hiM
          rw [hprev, zero_mul] at this
          exact this
        have hsq0 : g i ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
    have hdown : ∀ n, ∀ i, 1 ≤ i → i ≤ j → j - i = n → g i = 0 := by
      intro n
      induction n with
      | zero =>
        intro i _ hij hdiff
        have : i = j := by omega
        subst this; exact hgj
      | succ n ih =>
        intro i hi1 hij hdiff
        have hiM : i < M := by omega
        have hnext : g (i + 1) = 0 := ih (i + 1) (by omega) (by omega) (by omega)
        have hsq : g i ^ 2 ≤ 0 := by
          have := hmid i hi1 hiM
          rw [hnext, mul_zero] at this
          exact this
        have hsq0 : g i ^ 2 = 0 := le_antisymm hsq (sq_nonneg _)
        exact sq_eq_zero_iff.mp hsq0
    have hint : ∀ i, 1 ≤ i → i < M → g i = 0 := fun i hi1 hiM => by
      by_cases hle : j ≤ i
      · exact hup (i - j) i hle hiM rfl
      · exact hdown (j - i) i hi1 (by omega) rfl
    intro a haM
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases haEq : a = M
      · subst haEq; simp
      · have hga : g a = 0 := hint a (by omega) (by omega)
        rw [hga, zero_pow (by omega : M ≠ 0)]
        exact mul_nonneg (pow_nonneg (hnn 0 (by omega)) _) (pow_nonneg (hnn M le_rfl) _)
  · push Not at hzero
    have hpos : ∀ j ≤ M, 0 < g j := fun j hj =>
      lt_of_le_of_ne (hnn j hj) (Ne.symm (hzero j hj))
    let h : ℕ → ℝ := fun i => g (i + 1) / g i
    have hh_pos : ∀ i < M, 0 < h i := fun i hi =>
      div_pos (hpos (i + 1) (by omega)) (hpos i (by omega))
    have hh_step : ∀ i, i + 1 < M → h i ≤ h (i + 1) := fun i hi => by
      dsimp only [h]
      have h1 := hpos i (by omega)
      have h2 := hpos (i + 1) (by omega)
      rw [div_le_div_iff₀ h1 h2]
      have hm := hmid (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at hm
      linarith [sq (g (i + 1))]
    have hh_mono : ∀ i j, i ≤ j → j < M → h i ≤ h j := by
      intro i j hij hjM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
      induction d with
      | zero => simp
      | succ d ih =>
        exact (ih (by omega) (by omega)).trans (hh_step (i + d) (by omega))
    have htele : ∀ p q, p ≤ q → q ≤ M → (∏ i ∈ Finset.Ico p q, h i) = g q / g p := by
      intro p q hpq hqM
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
      induction d with
      | zero =>
        simp [ne_of_gt (hpos p (by omega))]
      | succ d ih =>
        have h1 : Finset.Ico p (p + (d + 1)) = insert (p + d) (Finset.Ico p (p + d)) := by
          ext x
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnot : p + d ∉ Finset.Ico p (p + d) := by simp
        rw [h1, Finset.prod_insert hnot, ih (by omega) (by omega)]
        dsimp only [h]
        have hne : g (p + d) ≠ 0 := ne_of_gt (hpos (p + d) (by omega))
        have hne0 : g p ≠ 0 := ne_of_gt (hpos p (by omega))
        rw [show p + (d + 1) = p + d + 1 by omega]
        field_simp [hne, hne0]
    intro a haM
    by_cases ha0 : a = 0
    · subst ha0; simp
    · by_cases haEq : a = M
      · subst haEq; simp
      · have ha_lt : a < M := by omega
        let c : ℝ := h a
        have hc_pos : 0 < c := hh_pos a ha_lt
        have hleft : g a / g 0 ≤ c ^ a := by
          rw [← htele 0 a (by omega) haM]
          calc
            ∏ i ∈ Finset.Ico 0 a, h i ≤ ∏ _i ∈ Finset.Ico 0 a, c :=
              prod_le_prod_nonneg (Finset.Ico 0 a)
                (fun i hi => (hh_pos i (by simp only [Finset.mem_Ico] at hi; omega)).le)
                (fun i hi => hh_mono i a (by simp only [Finset.mem_Ico] at hi; omega) ha_lt)
            _ = c ^ a := by simp
        have hright : c ^ (M - a) ≤ g M / g a := by
          rw [← htele a M haM le_rfl]
          calc
            c ^ (M - a) = ∏ _i ∈ Finset.Ico a M, c := by simp
            _ ≤ ∏ i ∈ Finset.Ico a M, h i :=
              prod_le_prod_nonneg (Finset.Ico a M)
                (fun _ _ => hc_pos.le)
                (fun i hi => hh_mono a i (by simp only [Finset.mem_Ico] at hi; omega)
                  (by simp only [Finset.mem_Ico] at hi; omega))
        have hpow : (g a / g 0) ^ (M - a) ≤ (g M / g a) ^ a := by
          have h1 : (g a / g 0) ^ (M - a) ≤ (c ^ a) ^ (M - a) :=
            pow_le_pow_left₀ (div_pos (hpos a haM) (hpos 0 (by omega))).le hleft (M - a)
          have h2 : (c ^ (M - a)) ^ a ≤ (g M / g a) ^ a :=
            pow_le_pow_left₀ (pow_nonneg hc_pos.le _) hright a
          have h3 : (c ^ a) ^ (M - a) = (c ^ (M - a)) ^ a := by
            rw [← pow_mul, ← pow_mul, mul_comm]
          exact h1.trans (h3.le.trans h2)
        rw [div_pow, div_pow] at hpow
        have hd1 : 0 < g 0 ^ (M - a) := pow_pos (hpos 0 (by omega)) _
        have hd2 : 0 < g a ^ a := pow_pos (hpos a haM) _
        rw [div_le_div_iff₀ hd1 hd2] at hpow
        rw [← pow_add, show M - a + a = M by omega] at hpow
        linarith

theorem log_convex_even_odd_bound {M : ℕ} (hM : 1 ≤ M) {f : ℕ → ℝ}
    (h_even_nn : ∀ a ≤ M, 0 ≤ f (2 * a))
    (h_cs : ∀ a b, a ≤ M → b ≤ M → f (a + b) ^ 2 ≤ f (2 * a) * f (2 * b)) :
    ∀ k ≤ 2 * M, |f k| ^ (2 * M) ≤ f 0 ^ (2 * M - k) * f (2 * M) ^ k := by
  let g : ℕ → ℝ := fun a => f (2 * a)
  have hg : ∀ a ≤ M, g a ^ M ≤ g 0 ^ (M - a) * g M ^ a := by
    refine discrete_log_convex_nat hM h_even_nn fun a ha1 haM => ?_
    have hsum : a - 1 + (a + 1) = 2 * a := by omega
    have h := h_cs (a - 1) (a + 1) (by omega) (by omega)
    rwa [hsum] at h
  intro k hk
  rcases Nat.even_or_odd k with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · have ha : a ≤ M := by omega
    have hnn : 0 ≤ f (2 * a) := h_even_nn a ha
    rw [show a + a = 2 * a by omega, abs_of_nonneg hnn]
    have h1 : g a ^ M ≤ g 0 ^ (M - a) * g M ^ a := hg a ha
    have h2 : (g a ^ M) ^ 2 ≤ (g 0 ^ (M - a) * g M ^ a) ^ 2 :=
      pow_le_pow_left₀ (pow_nonneg hnn M) h1 2
    have hL : (g a ^ M) ^ 2 = f (2 * a) ^ (2 * M) := by
      dsimp only [g]; rw [← pow_mul, mul_comm M 2]
    have hR : (g 0 ^ (M - a) * g M ^ a) ^ 2 = f 0 ^ (2 * M - 2 * a) * f (2 * M) ^ (2 * a) := by
      dsimp only [g]
      rw [mul_pow, ← pow_mul, ← pow_mul, show (M - a) * 2 = 2 * M - 2 * a by omega,
        show a * 2 = 2 * a by omega, mul_zero]
    linarith
  · have ha : a < M := by omega
    have hcs := h_cs a (a + 1) (by omega) (by omega)
    rw [show a + (a + 1) = 2 * a + 1 by omega] at hcs
    have h1 : |f (2 * a + 1)| ^ (2 * M) = (f (2 * a + 1) ^ 2) ^ M := by
      rw [show 2 * M = 2 * M by rfl, pow_mul, sq_abs]
    have h2 : (f (2 * a + 1) ^ 2) ^ M ≤ (g a * g (a + 1)) ^ M :=
      pow_le_pow_left₀ (sq_nonneg _) hcs M
    have h3 : (g a * g (a + 1)) ^ M = g a ^ M * g (a + 1) ^ M := mul_pow _ _ _
    have h4 : g a ^ M * g (a + 1) ^ M ≤
        (g 0 ^ (M - a) * g M ^ a) * (g 0 ^ (M - (a + 1)) * g M ^ (a + 1)) :=
      mul_le_mul (hg a (by omega)) (hg (a + 1) (by omega))
        (pow_nonneg (h_even_nn (a + 1) (by omega)) M)
        (mul_nonneg (pow_nonneg (h_even_nn 0 (by omega)) _) (pow_nonneg (h_even_nn M le_rfl) _))
    have h5 : (g 0 ^ (M - a) * g M ^ a) * (g 0 ^ (M - (a + 1)) * g M ^ (a + 1)) =
        f 0 ^ (2 * M - (2 * a + 1)) * f (2 * M) ^ (2 * a + 1) := by
      dsimp only [g]
      calc
        (f (2 * 0) ^ (M - a) * f (2 * M) ^ a) *
            (f (2 * 0) ^ (M - (a + 1)) * f (2 * M) ^ (a + 1))
            = (f 0 ^ (M - a) * f 0 ^ (M - (a + 1))) * (f (2 * M) ^ a * f (2 * M) ^ (a + 1)) := by
              simp; ring
        _ = f 0 ^ ((M - a) + (M - (a + 1))) * f (2 * M) ^ (a + (a + 1)) := by
              rw [← pow_add, ← pow_add]
        _ = f 0 ^ (2 * M - (2 * a + 1)) * f (2 * M) ^ (2 * a + 1) := by
              rw [show (M - a) + (M - (a + 1)) = 2 * M - (2 * a + 1) by omega,
                show a + (a + 1) = 2 * a + 1 by omega]
    linarith

theorem log_convex_even_odd_rpow {M : ℕ} (hM : 1 ≤ M) {f : ℕ → ℝ}
    (h_even_nn : ∀ a ≤ M, 0 ≤ f (2 * a))
    (h_cs : ∀ a b, a ≤ M → b ≤ M → f (a + b) ^ 2 ≤ f (2 * a) * f (2 * b)) :
    ∀ k ≤ 2 * M,
      |f k| ≤ f 0 ^ (1 - (k : ℝ) / (2 * M : ℝ)) * f (2 * M) ^ ((k : ℝ) / (2 * M : ℝ)) := by
  intro k hk
  have hpow := log_convex_even_odd_bound hM h_even_nn h_cs k hk
  have h2M_pos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (2 * M : ℝ)⁻¹ := inv_nonneg.mpr h2M_pos.le
  have hf0_nn : 0 ≤ f 0 := by simpa using h_even_nn 0 (by omega)
  have hf2M_nn : 0 ≤ f (2 * M) := h_even_nn M le_rfl
  have hr := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hpow hinv_nn
  have hL : (|f k| ^ (2 * M)) ^ ((2 * M : ℝ)⁻¹) = |f k| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
      mul_inv_cancel₀ h2M_pos.ne', Real.rpow_one]
  have hR : (f 0 ^ (2 * M - k) * f (2 * M) ^ k) ^ ((2 * M : ℝ)⁻¹) =
      f 0 ^ (1 - (k : ℝ) / (2 * M : ℝ)) * f (2 * M) ^ ((k : ℝ) / (2 * M : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hf0_nn _) (pow_nonneg hf2M_nn _),
      ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul hf0_nn, ← Real.rpow_mul hf2M_nn,
      Nat.cast_sub hk, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    congr 1
    field_simp [h2M_pos.ne']
  linarith

end LogConvexity

section SiteReflections

lemma isSitePosLink_disj {L M : ℕ} (e : Link4 L (2 * M)) :
    ¬(isSitePosLink e ∧ isSiteNegLink e) := by
  rintro ⟨hp, hn⟩
  unfold isSitePosLink at hp
  unfold isSiteNegLink at hn
  omega

def siteReflect3Sigma {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)] :
    { e : Link4 L (2 * M) // isSitePosLink e } ≃ { e : Link4 L (2 * M) // isSiteNegLink e } where
  toFun := fun ⟨e, he⟩ =>
    ⟨if e.2.val < 3 then (siteTimeReflect (thetaSite hM) e.1, e.2)
      else (siteTimeReflect (thetaSite hM) (stepSite4 e.1 3), 3), by
      by_cases hμ : e.2.val < 3
      · simp only [hμ, ↓reduceIte]
        left
        refine ⟨hμ, ?_⟩
        unfold isSitePosLink at he
        have ht : 0 < e.1.2.2.2.val ∧ e.1.2.2.2.val < M := by omega
        change M < (2 * M - e.1.2.2.2.val) % (2 * M)
        rw [Nat.mod_eq_of_lt (by omega : 2 * M - e.1.2.2.2.val < 2 * M)]
        omega
      · simp only [hμ, ↓reduceIte]
        right
        refine ⟨by simp, ?_⟩
        unfold isSitePosLink at he
        have ht : e.1.2.2.2.val < M := by omega
        change M ≤ (2 * M - (e.1.2.2.2.val + 1) % (2 * M)) % (2 * M)
        rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M),
          Nat.mod_eq_of_lt (by omega : 2 * M - (e.1.2.2.2.val + 1) < 2 * M)]
        omega⟩
  invFun := fun ⟨e, he⟩ =>
    ⟨if e.2.val < 3 then (siteTimeReflect (thetaSite hM) e.1, e.2)
      else (siteTimeReflect (thetaSite hM) (stepSite4 e.1 3), 3), by
      by_cases hμ : e.2.val < 3
      · simp only [hμ, ↓reduceIte]
        left
        refine ⟨hμ, ?_⟩
        unfold isSiteNegLink at he
        have ht : M < e.1.2.2.2.val := by omega
        have hlt := e.1.2.2.2.isLt
        change 0 < (2 * M - e.1.2.2.2.val) % (2 * M) ∧
          (2 * M - e.1.2.2.2.val) % (2 * M) < M
        rw [Nat.mod_eq_of_lt (by omega : 2 * M - e.1.2.2.2.val < 2 * M)]
        omega
      · simp only [hμ, ↓reduceIte]
        right
        refine ⟨by simp, ?_⟩
        unfold isSiteNegLink at he
        have ht : M ≤ e.1.2.2.2.val := by omega
        have hlt := e.1.2.2.2.isLt
        change (2 * M - (e.1.2.2.2.val + 1) % (2 * M)) % (2 * M) < M
        by_cases hlast : e.1.2.2.2.val + 1 = 2 * M
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : e.1.2.2.2.val + 1 < 2 * M),
            Nat.mod_eq_of_lt (by omega : 2 * M - (e.1.2.2.2.val + 1) < 2 * M)]
          omega⟩
  left_inv := fun ⟨⟨x, μ⟩, _⟩ => by
    apply Subtype.ext
    by_cases hμ : μ.val < 3
    · simp [hμ, siteTimeReflect_involutive (thetaSite_involutive hM)]
    · have hμ3 : μ = 3 := Fin.ext (by omega)
      subst hμ3
      simp [stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
        siteTimeReflect_involutive (thetaSite_involutive hM)]
  right_inv := fun ⟨⟨x, μ⟩, _⟩ => by
    apply Subtype.ext
    by_cases hμ : μ.val < 3
    · simp [hμ, siteTimeReflect_involutive (thetaSite_involutive hM)]
    · have hμ3 : μ = 3 := Fin.ext (by omega)
      subst hμ3
      simp [stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
        siteTimeReflect_involutive (thetaSite_involutive hM)]

def siteReflect3Psi {L M : ℕ} (e : { e : Link4 L (2 * M) // isSitePosLink e }) : SU2 ≃ᵐ SU2 :=
  if e.1.2.val < 3 then MeasurableEquiv.refl SU2 else su2InvEquiv

lemma siteReflect3Psi_mp {L M : ℕ} (e : { e : Link4 L (2 * M) // isSitePosLink e }) :
    MeasurePreserving (siteReflect3Psi e) su2Haar su2Haar := by
  dsimp only [siteReflect3Psi]
  split_ifs
  · exact MeasurePreserving.id su2Haar
  · exact measurePreserving_su2Haar_inv

lemma thetaLinkSite_bdry {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (e : Link4 L (2 * M))
    (hnp : ¬isSitePosLink e) (hnn : ¬isSiteNegLink e) :
    thetaLinkSite hM U e = U e := by
  rcases e with ⟨x, μ⟩
  unfold isSitePosLink at hnp
  unfold isSiteNegLink at hnn
  dsimp only at hnp hnn
  have hμ : μ.val < 3 := by omega
  have ht0M : x.2.2.2.val = 0 ∨ x.2.2.2.val = M := by omega
  have hfix : thetaSite hM x.2.2.2 = x.2.2.2 := by
    apply Fin.ext
    rcases ht0M with h0 | hMeq
    · simp [thetaSite, h0]
    · simp only [thetaSite, hMeq, show 2 * M - M = M by omega,
        Nat.mod_eq_of_lt (by omega : M < 2 * M)]
  have hxs : siteTimeReflect (thetaSite hM) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteTimeReflect, hfix]
  simp [thetaLinkSite, linkTimeReflect, hμ, hxs]

lemma thetaLinkSite_pos {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (e : { e : Link4 L (2 * M) // isSitePosLink e }) :
    thetaLinkSite hM U e.1 = siteReflect3Psi e (U (siteReflect3Sigma hM e).1) := by
  rcases e with ⟨⟨x, μ⟩, he⟩
  by_cases hμ : μ.val < 3
  · simp [thetaLinkSite, linkTimeReflect, siteReflect3Psi, siteReflect3Sigma, hμ]
  · simp [thetaLinkSite, linkTimeReflect, siteReflect3Psi, siteReflect3Sigma, hμ, su2InvEquiv]

lemma continuous_exists_abs_bound {L T : ℕ} {F : Config4 L T → ℝ} (hF : Continuous F) :
    ∃ M : ℝ, ∀ U, |F U| ≤ M := by
  obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_abs.comp hF).continuousOn
  exact ⟨|F U₀|, fun U => hmax (Set.mem_univ U)⟩

lemma continuous_exists_norm_bound {L T : ℕ} {F : Config4 L T → ℂ} (hF : Continuous F) :
    ∃ M : ℝ, ∀ U, ‖F U‖ ≤ M := by
  obtain ⟨U₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_norm.comp hF).continuousOn
  exact ⟨‖F U₀‖, fun U => hmax (Set.mem_univ U)⟩

def siteReflect0 {L T : ℕ} (θ : Fin L → Fin L) (x : Site4 L T) : Site4 L T :=
  (θ x.1, x.2.1, x.2.2.1, x.2.2.2)

def linkReflect0 {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin L → Fin L) (U : Config4 L T) (e : Link4 L T) : SU2 :=
  if e.2 = 0 then (U (siteReflect0 θ (stepSite4 e.1 0), 0))⁻¹
  else U (siteReflect0 θ e.1, e.2)

lemma siteReflect0_involutive {L T : ℕ} {θ : Fin L → Fin L}
    (hinv : ∀ a, θ (θ a) = a) (x : Site4 L T) :
    siteReflect0 θ (siteReflect0 θ x) = x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  simp [siteReflect0, hinv]

lemma siteReflect0_step_transverse {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin L → Fin L) (x : Site4 L T) {μ : Fin 4} (hμ : μ ≠ 0) :
    siteReflect0 θ (stepSite4 x μ) = stepSite4 (siteReflect0 θ x) μ := by
  rcases x with ⟨x0, x1, x2, x3⟩
  fin_cases μ
  · exact absurd rfl hμ
  · rfl
  · rfl
  · rfl

lemma stepSite4_siteReflect0_step0 {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin L → Fin L} (hstep : ∀ a, finSuccMod (θ (finSuccMod a)) = θ a) (x : Site4 L T) :
    stepSite4 (siteReflect0 θ (stepSite4 x 0)) 0 = siteReflect0 θ x := by
  rcases x with ⟨x0, x1, x2, x3⟩
  simp [stepSite4, siteReflect0, hstep]

lemma plaquetteHol4_linkReflect0_transverse {L T : ℕ} [NeZero L] [NeZero T]
    (θ : Fin L → Fin L) (U : Config4 L T) (x : Site4 L T) {μ ν : Fin 4}
    (hμ : μ ≠ 0) (hν : ν ≠ 0) :
    plaquetteHol4 (linkReflect0 θ U) x μ ν = plaquetteHol4 U (siteReflect0 θ x) μ ν := by
  simp only [plaquetteHol4, linkReflect0, hμ, hν, ↓reduceIte,
    siteReflect0_step_transverse θ x hμ, siteReflect0_step_transverse θ x hν]

lemma normTrace_plaquetteHol4_linkReflect0_dir0 {L T : ℕ} [NeZero L] [NeZero T]
    {θ : Fin L → Fin L} (hstep : ∀ a, finSuccMod (θ (finSuccMod a)) = θ a)
    (U : Config4 L T) (x : Site4 L T) {ν : Fin 4} (hν : ν ≠ 0) :
    SU2.normTrace (plaquetteHol4 (linkReflect0 θ U) x 0 ν) =
      SU2.normTrace (plaquetteHol4 U (siteReflect0 θ (stepSite4 x 0)) 0 ν) := by
  let z : Site4 L T := siteReflect0 θ (stepSite4 x 0)
  have hz0 : stepSite4 z 0 = siteReflect0 θ x := stepSite4_siteReflect0_step0 hstep x
  have hzν : stepSite4 z ν = siteReflect0 θ (stepSite4 (stepSite4 x ν) 0) := by
    dsimp only [z]
    rw [← siteReflect0_step_transverse θ (stepSite4 x 0) hν, stepSite4_comm]
  have hhol : plaquetteHol4 (linkReflect0 θ U) x 0 ν =
      (U (z, 0))⁻¹ * U (z, ν) * U (stepSite4 z ν, 0) * (U (stepSite4 z 0, ν))⁻¹ := by
    simp only [plaquetteHol4, linkReflect0, hν, ↓reduceIte, inv_inv, hz0, hzν, z]
  rw [hhol, ← SU2.normTrace_inv]
  have hinv : ((U (z, 0))⁻¹ * U (z, ν) * U (stepSite4 z ν, 0) * (U (stepSite4 z 0, ν))⁻¹)⁻¹ =
      (U (stepSite4 z 0, ν) * (U (stepSite4 z ν, 0))⁻¹ * (U (z, ν))⁻¹) * U (z, 0) := by
    group
  rw [hinv, SU2.normTrace_mul_comm]
  congr 1
  simp only [plaquetteHol4, z]
  group

def thetaLinkSite0 {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T] :
    Config4 (2 * m) T → Config4 (2 * m) T :=
  linkReflect0 (thetaSite hm)

def isSitePosLink0 {m T : ℕ} (e : Link4 (2 * m) T) : Prop :=
  (e.2 ≠ 0 ∧ 0 < e.1.1.val ∧ e.1.1.val < m) ∨
  (e.2 = 0 ∧ e.1.1.val < m)

def isSiteNegLink0 {m T : ℕ} (e : Link4 (2 * m) T) : Prop :=
  (e.2 ≠ 0 ∧ m < e.1.1.val) ∨
  (e.2 = 0 ∧ m ≤ e.1.1.val)

instance decidable_isSitePosLink0 {m T : ℕ} :
    DecidablePred (isSitePosLink0 (m := m) (T := T)) :=
  fun _ => by unfold isSitePosLink0; infer_instance

instance decidable_isSiteNegLink0 {m T : ℕ} :
    DecidablePred (isSiteNegLink0 (m := m) (T := T)) :=
  fun _ => by unfold isSiteNegLink0; infer_instance

lemma isSitePosLink0_disj {m T : ℕ} (e : Link4 (2 * m) T) :
    ¬(isSitePosLink0 e ∧ isSiteNegLink0 e) := by
  rintro ⟨hp, hn⟩
  unfold isSitePosLink0 at hp
  unfold isSiteNegLink0 at hn
  rcases hp with ⟨h1, _, hlt⟩ | ⟨h1, hlt⟩ <;> rcases hn with ⟨h2, hgt⟩ | ⟨h2, hge⟩
  · omega
  · exact h1 h2
  · exact h2 h1
  · omega

def wilsonAction4SitePos0 {m T : ℕ} [NeZero (2 * m)] [NeZero T]
    (β : ℝ) (U : Config4 (2 * m) T) : ℝ :=
  β * ∑ x : Site4 (2 * m) T, ∑ p ∈ plaqPairs4,
    if p.1 ≠ 0 then
      if x.1.val = 0 ∨ x.1.val = m then
        (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
      else if x.1.val < m then
        SU2.normTrace (plaquetteHol4 U x p.1 p.2)
      else 0
    else
      if x.1.val < m then
        SU2.normTrace (plaquetteHol4 U x p.1 p.2)
      else 0

lemma wilsonAction4_eq_sitePos0_add_reflect {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T]
    (β : ℝ) (U : Config4 (2 * m) T) :
    wilsonAction4 β U =
      wilsonAction4SitePos0 β U + wilsonAction4SitePos0 β (thetaLinkSite0 hm U) := by
  unfold wilsonAction4 wilsonAction4SitePos0
  rw [← mul_add]
  congr 1
  rw [Finset.sum_comm]
  conv_rhs => arg 1; rw [Finset.sum_comm]
  conv_rhs => arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hν : ν ≠ 0 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.zero_le μ))
  by_cases hμ : μ ≠ 0
  · dsimp only
    simp_rw [ite_eq_left hμ]
    let eS : Site4 (2 * m) T ≃ Site4 (2 * m) T :=
      { toFun := siteReflect0 (thetaSite hm)
        invFun := siteReflect0 (thetaSite hm)
        left_inv := siteReflect0_involutive (thetaSite_involutive hm)
        right_inv := siteReflect0_involutive (thetaSite_involutive hm) }
    have hre : (∑ x : Site4 (2 * m) T,
        if x.1.val = 0 ∨ x.1.val = m then
          (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) x μ ν)
        else if x.1.val < m then
          SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) x μ ν)
        else 0) =
      ∑ y : Site4 (2 * m) T,
        if y.1.val = 0 ∨ y.1.val = m then
          (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U y μ ν)
        else if m < y.1.val then
          SU2.normTrace (plaquetteHol4 U y μ ν)
        else 0 := by
      simp_rw [thetaLinkSite0, plaquetteHol4_linkReflect0_transverse (thetaSite hm) U _ hμ hν]
      rw [← eS.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : eS (eS.symm y) = y := eS.apply_symm_apply y
      have hyt := y.1.isLt
      have hval : (eS.symm y).1.val = (2 * m - y.1.val) % (2 * m) := rfl
      rw [show siteReflect0 (thetaSite hm) (eS.symm y) = y from hy, hval]
      by_cases hy0 : y.1.val = 0
      · simp [hy0]
      · by_cases hym : y.1.val = m
        · have hmod : (2 * m - m) % (2 * m) = m := by
            rw [show 2 * m - m = m by omega, Nat.mod_eq_of_lt (by omega)]
          simp [hym, hmod]
        · rw [Nat.mod_eq_of_lt (by omega : 2 * m - y.1.val < 2 * m)]
          have hne0 : 2 * m - y.1.val ≠ 0 := by omega
          have hnem : 2 * m - y.1.val ≠ m := by omega
          have hiff : 2 * m - y.1.val < m ↔ m < y.1.val := by omega
          simp [hy0, hym, hne0, hnem, hiff]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx0 : x.1.val = 0
    · simp [hx0]; ring
    · by_cases hxm : x.1.val = m
      · simp [hxm]; ring
      · by_cases hxlt : x.1.val < m
        · have hngt : ¬m < x.1.val := by omega
          simp [hx0, hxm, hxlt, hngt]
        · have hgt : m < x.1.val := by omega
          simp [hx0, hxm, hxlt, hgt]
  · push Not at hμ
    subst hμ
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    let eT : Site4 (2 * m) T ≃ Site4 (2 * m) T :=
      { toFun := fun x => siteReflect0 (thetaSite hm) (stepSite4 x 0)
        invFun := fun x => siteReflect0 (thetaSite hm) (stepSite4 x 0)
        left_inv := fun x => by
          dsimp only
          rw [stepSite4_siteReflect0_step0 (thetaSite_step hm),
            siteReflect0_involutive (thetaSite_involutive hm)]
        right_inv := fun x => by
          dsimp only
          rw [stepSite4_siteReflect0_step0 (thetaSite_step hm),
            siteReflect0_involutive (thetaSite_involutive hm)] }
    have hre : (∑ x : Site4 (2 * m) T,
        if x.1.val < m then
          SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) x 0 ν)
        else 0) =
      ∑ y : Site4 (2 * m) T,
        if m ≤ y.1.val then
          SU2.normTrace (plaquetteHol4 U y 0 ν)
        else 0 := by
      simp_rw [thetaLinkSite0,
        normTrace_plaquetteHol4_linkReflect0_dir0 (thetaSite_step hm) U _ hν]
      rw [← eT.symm.sum_comp]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hy : eT (eT.symm y) = y := eT.apply_symm_apply y
      have hyt := y.1.isLt
      have hval : (eT.symm y).1.val = (2 * m - (y.1.val + 1) % (2 * m)) % (2 * m) := rfl
      rw [show siteReflect0 (thetaSite hm) (stepSite4 (eT.symm y) 0) = y from hy, hval]
      have hiff : (2 * m - (y.1.val + 1) % (2 * m)) % (2 * m) < m ↔ m ≤ y.1.val := by
        by_cases hlast : y.1.val + 1 = 2 * m
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : y.1.val + 1 < 2 * m),
            Nat.mod_eq_of_lt (by omega : 2 * m - (y.1.val + 1) < 2 * m)]
          omega
      simp [hiff]
    rw [hre, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hxlt : x.1.val < m
    · have hnge : ¬m ≤ x.1.val := by omega
      simp [hxlt, hnge]
    · have hge : m ≤ x.1.val := by omega
      simp [hxlt, hge]

lemma wilsonAction4SitePos0_dep {m T : ℕ} [NeZero (2 * m)] [NeZero T] (β : ℝ)
    (U V : Config4 (2 * m) T)
    (hUV : ∀ e, ¬isSiteNegLink0 e → U e = V e) :
    wilsonAction4SitePos0 β U = wilsonAction4SitePos0 β V := by
  unfold wilsonAction4SitePos0
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
  have hlt : μ < ν := (Finset.mem_filter.mp hp).2
  have hν : ν ≠ 0 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.zero_le μ))
  have hst_tr : ∀ (y : Site4 (2 * m) T) (α : Fin 4), α ≠ 0 →
      (stepSite4 y α).1 = y.1 := fun y α hα => by
    fin_cases α
    · exact absurd rfl hα
    · rfl
    · rfl
    · rfl
  by_cases hμ : μ ≠ 0
  · dsimp only
    rw [ite_eq_left hμ, ite_eq_left hμ]
    have hplaq_eq : x.1.val ≤ m → plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν := by
      intro hle
      have hnot : ∀ (y : Site4 (2 * m) T) (α : Fin 4), α ≠ 0 → y.1.val ≤ m →
          ¬isSiteNegLink0 (y, α) := fun y α hα hy => by
        unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
        · omega
        · exact hα h0
      simp only [plaquetteHol4,
        hUV (x, μ) (hnot x μ hμ hle),
        hUV (stepSite4 x μ, ν) (hnot _ ν hν (by rw [hst_tr x μ hμ]; exact hle)),
        hUV (stepSite4 x ν, μ) (hnot _ μ hμ (by rw [hst_tr x ν hν]; exact hle)),
        hUV (x, ν) (hnot x ν hν hle)]
    by_cases h0m : x.1.val = 0 ∨ x.1.val = m
    · simp only [h0m, ↓reduceIte, hplaq_eq (by omega)]
    · by_cases hltm : x.1.val < m
      · simp only [h0m, hltm, ↓reduceIte, hplaq_eq (by omega)]
      · simp only [h0m, hltm, ↓reduceIte]
  · push Not at hμ
    subst hμ
    simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    by_cases hltm : x.1.val < m
    · simp only [hltm, ↓reduceIte]
      have hx0_le : (stepSite4 x 0).1.val ≤ m := by
        change (x.1.val + 1) % (2 * m) ≤ m
        rw [Nat.mod_eq_of_lt (by omega : x.1.val + 1 < 2 * m)]
        omega
      have h1 : ¬isSiteNegLink0 (x, (0 : Fin 4)) := by
        unfold isSiteNegLink0; dsimp only; rintro (⟨h0, _⟩ | ⟨_, hge⟩)
        · exact h0 rfl
        · omega
      have h2 : ¬isSiteNegLink0 (stepSite4 x 0, ν) := by
        unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
        · omega
        · exact hν h0
      have h3 : ¬isSiteNegLink0 (stepSite4 x ν, (0 : Fin 4)) := by
        unfold isSiteNegLink0; dsimp only; rw [hst_tr x ν hν]
        rintro (⟨h0, _⟩ | ⟨_, hge⟩)
        · exact h0 rfl
        · omega
      have h4 : ¬isSiteNegLink0 (x, ν) := by
        unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
        · omega
        · exact hν h0
      simp only [plaquetteHol4, hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
    · simp only [hltm, ↓reduceIte]

lemma continuous_wilsonAction4SitePos0 {m T : ℕ} [NeZero (2 * m)] [NeZero T] (β : ℝ) :
    Continuous (wilsonAction4SitePos0 (m := m) (T := T) β) := by
  unfold wilsonAction4SitePos0
  refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
  split_ifs
  · exact continuous_const.mul (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))
  · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
  · exact continuous_const
  · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
  · exact continuous_const

def siteReflect0Sigma {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T] :
    { e : Link4 (2 * m) T // isSitePosLink0 e } ≃ { e : Link4 (2 * m) T // isSiteNegLink0 e } where
  toFun := fun ⟨e, he⟩ =>
    ⟨if e.2 = 0 then (siteReflect0 (thetaSite hm) (stepSite4 e.1 0), 0)
      else (siteReflect0 (thetaSite hm) e.1, e.2), by
      by_cases hμ : e.2 = 0
      · simp only [hμ, ↓reduceIte]
        right
        refine ⟨rfl, ?_⟩
        unfold isSitePosLink0 at he
        have hx : e.1.1.val < m := by
          rcases he with ⟨hne, _, _⟩ | ⟨_, hlt⟩
          · exact absurd hμ hne
          · exact hlt
        change m ≤ (2 * m - (e.1.1.val + 1) % (2 * m)) % (2 * m)
        rw [Nat.mod_eq_of_lt (by omega : e.1.1.val + 1 < 2 * m),
          Nat.mod_eq_of_lt (by omega : 2 * m - (e.1.1.val + 1) < 2 * m)]
        omega
      · simp only [hμ, ↓reduceIte]
        left
        refine ⟨hμ, ?_⟩
        unfold isSitePosLink0 at he
        have hx : 0 < e.1.1.val ∧ e.1.1.val < m := by
          rcases he with ⟨_, h1, h2⟩ | ⟨h0, _⟩
          · exact ⟨h1, h2⟩
          · exact absurd h0 hμ
        change m < (2 * m - e.1.1.val) % (2 * m)
        rw [Nat.mod_eq_of_lt (by omega : 2 * m - e.1.1.val < 2 * m)]
        omega⟩
  invFun := fun ⟨e, he⟩ =>
    ⟨if e.2 = 0 then (siteReflect0 (thetaSite hm) (stepSite4 e.1 0), 0)
      else (siteReflect0 (thetaSite hm) e.1, e.2), by
      by_cases hμ : e.2 = 0
      · simp only [hμ, ↓reduceIte]
        right
        refine ⟨rfl, ?_⟩
        unfold isSiteNegLink0 at he
        have hx : m ≤ e.1.1.val := by
          rcases he with ⟨hne, _⟩ | ⟨_, hge⟩
          · exact absurd hμ hne
          · exact hge
        have hlt := e.1.1.isLt
        change (2 * m - (e.1.1.val + 1) % (2 * m)) % (2 * m) < m
        by_cases hlast : e.1.1.val + 1 = 2 * m
        · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (by omega : e.1.1.val + 1 < 2 * m),
            Nat.mod_eq_of_lt (by omega : 2 * m - (e.1.1.val + 1) < 2 * m)]
          omega
      · simp only [hμ, ↓reduceIte]
        left
        refine ⟨hμ, ?_⟩
        unfold isSiteNegLink0 at he
        have hx : m < e.1.1.val := by
          rcases he with ⟨_, hgt⟩ | ⟨h0, _⟩
          · exact hgt
          · exact absurd h0 hμ
        have hlt := e.1.1.isLt
        change 0 < (2 * m - e.1.1.val) % (2 * m) ∧ (2 * m - e.1.1.val) % (2 * m) < m
        rw [Nat.mod_eq_of_lt (by omega : 2 * m - e.1.1.val < 2 * m)]
        omega⟩
  left_inv := fun ⟨⟨x, μ⟩, _⟩ => by
    apply Subtype.ext
    by_cases hμ : μ = 0
    · subst hμ
      simp [stepSite4_siteReflect0_step0 (thetaSite_step hm),
        siteReflect0_involutive (thetaSite_involutive hm)]
    · simp [hμ, siteReflect0_involutive (thetaSite_involutive hm)]
  right_inv := fun ⟨⟨x, μ⟩, _⟩ => by
    apply Subtype.ext
    by_cases hμ : μ = 0
    · subst hμ
      simp [stepSite4_siteReflect0_step0 (thetaSite_step hm),
        siteReflect0_involutive (thetaSite_involutive hm)]
    · simp [hμ, siteReflect0_involutive (thetaSite_involutive hm)]

def siteReflect0Psi {m T : ℕ} (e : { e : Link4 (2 * m) T // isSitePosLink0 e }) : SU2 ≃ᵐ SU2 :=
  if e.1.2 = 0 then su2InvEquiv else MeasurableEquiv.refl SU2

lemma siteReflect0Psi_mp {m T : ℕ} (e : { e : Link4 (2 * m) T // isSitePosLink0 e }) :
    MeasurePreserving (siteReflect0Psi e) su2Haar su2Haar := by
  dsimp only [siteReflect0Psi]
  split_ifs
  · exact measurePreserving_su2Haar_inv
  · exact MeasurePreserving.id su2Haar

lemma thetaLinkSite0_bdry {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T]
    (U : Config4 (2 * m) T) (e : Link4 (2 * m) T)
    (hnp : ¬isSitePosLink0 e) (hnn : ¬isSiteNegLink0 e) :
    thetaLinkSite0 hm U e = U e := by
  rcases e with ⟨x, μ⟩
  unfold isSitePosLink0 at hnp
  unfold isSiteNegLink0 at hnn
  dsimp only at hnp hnn
  have hμ : μ ≠ 0 := by
    intro h0
    by_cases hlt : x.1.val < m
    · exact hnp (Or.inr ⟨h0, hlt⟩)
    · exact hnn (Or.inr ⟨h0, by omega⟩)
  have hx0m : x.1.val = 0 ∨ x.1.val = m := by
    by_contra hc
    push Not at hc
    by_cases hlt : x.1.val < m
    · exact hnp (Or.inl ⟨hμ, by omega, hlt⟩)
    · exact hnn (Or.inl ⟨hμ, by omega⟩)
  have hfix : thetaSite hm x.1 = x.1 := by
    apply Fin.ext
    rcases hx0m with h0 | hmeq
    · simp [thetaSite, h0]
    · simp only [thetaSite, hmeq, show 2 * m - m = m by omega,
        Nat.mod_eq_of_lt (by omega : m < 2 * m)]
  have hxs : siteReflect0 (thetaSite hm) x = x := by
    rcases x with ⟨x0, x1, x2, x3⟩
    simp [siteReflect0, hfix]
  simp [thetaLinkSite0, linkReflect0, hμ, hxs]

lemma thetaLinkSite0_pos {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T]
    (U : Config4 (2 * m) T) (e : { e : Link4 (2 * m) T // isSitePosLink0 e }) :
    thetaLinkSite0 hm U e.1 = siteReflect0Psi e (U (siteReflect0Sigma hm e).1) := by
  rcases e with ⟨⟨x, μ⟩, he⟩
  by_cases hμ : μ = 0
  · simp [thetaLinkSite0, linkReflect0, siteReflect0Psi, siteReflect0Sigma, hμ, su2InvEquiv]
  · simp [thetaLinkSite0, linkReflect0, siteReflect0Psi, siteReflect0Sigma, hμ]

lemma thetaLinkSite0_neg {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T]
    (U : Config4 (2 * m) T) (e : { e : Link4 (2 * m) T // isSitePosLink0 e }) :
    thetaLinkSite0 hm U (siteReflect0Sigma hm e).1 = (siteReflect0Psi e).symm (U e.1) := by
  rcases e with ⟨⟨x, μ⟩, he⟩
  by_cases hμ : μ = 0
  · subst hμ
    simp [thetaLinkSite0, linkReflect0, siteReflect0Psi, siteReflect0Sigma, su2InvEquiv,
      stepSite4_siteReflect0_step0 (thetaSite_step hm),
      siteReflect0_involutive (thetaSite_involutive hm)]
  · simp [thetaLinkSite0, linkReflect0, siteReflect0Psi, siteReflect0Sigma, hμ,
      siteReflect0_involutive (thetaSite_involutive hm)]

lemma plaquetteHol4_swap {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    plaquetteHol4 U x ν μ = (plaquetteHol4 U x μ ν)⁻¹ := by
  unfold plaquetteHol4
  group

lemma wilsonPlaneTwistedAction4_eq_sub {L T : ℕ} [NeZero L] [NeZero T]
    (τ : Fin L × Fin T → Bool) (β : ℝ) (U : Config4 L T) :
    wilsonPlaneTwistedAction4 τ β U =
      wilsonAction4 β U -
        2 * β * ∑ x : Site4 L T,
          if τ (x.1, x.2.2.2) then SU2.normTrace (plaquetteHol4 U x 0 3) else 0 := by
  unfold wilsonPlaneTwistedAction4 wilsonAction4
  have hmem03 : ((0, 3) : Fin 4 × Fin 4) ∈ plaqPairs4 := by decide
  have hinner : ∀ x : Site4 L T,
      (∑ p ∈ plaqPairs4,
        (if p = (0, 3) ∧ τ (x.1, x.2.2.2) = true then (-1 : ℝ) else 1) *
          SU2.normTrace (plaquetteHol4 U x p.1 p.2)) =
      (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U x p.1 p.2)) -
        2 * (if τ (x.1, x.2.2.2) = true then SU2.normTrace (plaquetteHol4 U x 0 3) else 0) := by
    intro x
    have hsplit : ∀ p : Fin 4 × Fin 4,
        (if p = (0, 3) ∧ τ (x.1, x.2.2.2) = true then (-1 : ℝ) else 1) *
          SU2.normTrace (plaquetteHol4 U x p.1 p.2) =
        SU2.normTrace (plaquetteHol4 U x p.1 p.2) -
          if p = (0, 3) ∧ τ (x.1, x.2.2.2) = true then
            2 * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
          else 0 := fun p => by
      by_cases h : p = (0, 3) ∧ τ (x.1, x.2.2.2) = true
      · simp [h]; ring
      · simp [h]
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single (0, 3)]
    · by_cases hτ : τ (x.1, x.2.2.2) = true <;> simp [hτ]
    · intro p _ hp; simp [hp]
    · intro hnot; exact absurd hmem03 hnot
  simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma sum_site4_filter_x0_x3 {L T : ℕ} (a : Fin L) (b : Fin T) (f : Site4 L T → ℝ) :
    (∑ x : Site4 L T, if (x.1, x.2.2.2) = (a, b) then f x else 0) =
      ∑ x1 : Fin L, ∑ x2 : Fin L, f (a, x1, x2, b) := by
  rw [Fintype.sum_prod_type]
  have h1 : ∀ x0 : Fin L,
      (∑ y : Fin L × Fin L × Fin T, if (x0, y.2.2) = (a, b) then f (x0, y) else 0) =
      if x0 = a then ∑ x1 : Fin L, ∑ x2 : Fin L, f (a, x1, x2, b) else 0 := by
    intro x0
    by_cases hx0 : x0 = a
    · subst hx0
      simp only [Prod.mk.injEq, true_and, ↓reduceIte]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x1 _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x2 _ => ?_
      simp [Finset.sum_ite_eq']
    · simp [hx0]
  simp_rw [h1]
  simp [Finset.sum_ite_eq']

theorem wilson4D_single_twist_abs_le (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    |wilsonSingleTwistPartition4 (2 * m) (2 * M) β| ≤ wilsonPartition4 (2 * m) (2 * M) β := by
  let S_tw : Config4 (2 * m) (2 * M) → ℝ := fun U =>
    wilsonAction4SitePos β U -
      2 * β * ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
        SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3)
  let F : Config4 (2 * m) (2 * M) → ℝ := fun U => Real.exp (S_tw U)
  let G : Config4 (2 * m) (2 * M) → ℝ := fun U => Real.exp (wilsonAction4SitePos β U)
  have hS_tw_cont : Continuous S_tw := by
    refine (continuous_wilsonAction4SitePos β).sub
      (continuous_const.mul (continuous_finsetSum _ fun x1 _ => continuous_finsetSum _ fun x2 _ => ?_))
    exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 (0, x1, x2, 0) 0 3)
  have hF_cont : Continuous F := Real.continuous_exp.comp hS_tw_cont
  have hG_cont : Continuous G := Real.continuous_exp.comp (continuous_wilsonAction4SitePos β)
  have hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → F U = F V := by
    intro U V hUV
    dsimp only [F, S_tw]
    congr 1
    rw [wilsonAction4SitePos_dep hM β U V hUV]
    congr 1; congr 1
    refine Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ => ?_
    congr 1
    have h0lt : (0 : Fin (2 * M)).val < M := by simp; omega
    have h1le : (finSuccMod (0 : Fin (2 * M))).val ≤ M := by
      change (0 + 1) % (2 * M) ≤ M
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
      omega
    have he1 : ¬isSiteNegLink (((0, x1, x2, 0) : Site4 (2 * m) (2 * M)), (0 : Fin 4)) := by
      unfold isSiteNegLink; dsimp only; omega
    have he2 : ¬isSiteNegLink (stepSite4 ((0, x1, x2, 0) : Site4 (2 * m) (2 * M)) 0, (3 : Fin 4)) := by
      unfold isSiteNegLink; dsimp only [stepSite4]; omega
    have he3 : ¬isSiteNegLink (stepSite4 ((0, x1, x2, 0) : Site4 (2 * m) (2 * M)) 3, (0 : Fin 4)) := by
      unfold isSiteNegLink; dsimp only [stepSite4]; omega
    have he4 : ¬isSiteNegLink (((0, x1, x2, 0) : Site4 (2 * m) (2 * M)), (3 : Fin 4)) := by
      unfold isSiteNegLink; dsimp only; omega
    simp only [plaquetteHol4, hUV _ he1, hUV _ he2, hUV _ he3, hUV _ he4]
  have hG_dep : ∀ U V, (∀ e, ¬isSiteNegLink e → U e = V e) → G U = G V := fun U V hUV => by
    dsimp only [G]; rw [wilsonAction4SitePos_dep hM β U V hUV]
  have hcs := integral_piHaar_reflection_cauchy_schwarz
    isSitePosLink isSiteNegLink isSitePosLink_disj
    (siteReflect3Sigma hM) siteReflect3Psi siteReflect3Psi_mp
    (thetaLinkSite hM) (thetaLinkSite_bdry hM) (thetaLinkSite_pos hM)
    hF_cont.measurable hG_cont.measurable
    (continuous_exists_abs_bound hF_cont) (continuous_exists_abs_bound hG_cont)
    hF_dep hG_dep
  have hGG : ∫ U, G U * G (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M) =
      wilsonPartition4 (2 * m) (2 * M) β := by
    unfold wilsonPartition4 wilsonWeight4
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [G]
    rw [← Real.exp_add, ← wilsonAction4_eq_sitePos_add_reflect hM β U]
  have hFG : ∫ U, F U * G (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M) =
      wilsonSingleTwistPartition4 (2 * m) (2 * M) β := by
    unfold wilsonSingleTwistPartition4 wilsonTwistedPartition4
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [F, G, S_tw]
    rw [← wilsonPlaneTwistedAction4_single00, wilsonPlaneTwistedAction4_eq_sub, ← Real.exp_add]
    congr 1
    have hsum := sum_site4_filter_x0_x3 (0 : Fin (2 * m)) (0 : Fin (2 * M))
      (fun x => SU2.normTrace (plaquetteHol4 U x 0 3))
    have hact := wilsonAction4_eq_sitePos_add_reflect hM β U
    simp only [decide_eq_true_eq]
    rw [hsum]
    linarith
  have hFF : ∫ U, F U * F (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M) =
      wilsonPartition4 (2 * m) (2 * M) β := by
    let tLast : Fin (2 * M) := ⟨2 * M - 1, by omega⟩
    have h0ne : (0 : Fin (2 * M)) ≠ tLast := by
      intro h
      have hv := congrArg Fin.val h
      dsimp only [tLast] at hv
      change 0 = 2 * M - 1 at hv
      omega
    have hne : ((0, (0 : Fin (2 * M))) : Fin (2 * m) × Fin (2 * M)) ≠ (0, tLast) :=
      fun h => h0ne (congrArg Prod.snd h)
    have hcancel := wilsonPlaneTwistedPartition4_two_cancel (L := 2 * m) (T := 2 * M)
      (by omega) (by omega) hne β
    rw [← hcancel]
    unfold wilsonPlaneTwistedPartition4
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [F, S_tw]
    rw [wilsonPlaneTwistedAction4_eq_sub, ← Real.exp_add]
    congr 1
    have hth1 : thetaSite hM (finSuccMod (0 : Fin (2 * M))) = tLast := by
      apply Fin.ext
      change (2 * M - (0 + 1) % (2 * M)) % (2 * M) = 2 * M - 1
      rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * M),
        Nat.mod_eq_of_lt (by omega : 2 * M - 1 < 2 * M)]
    have href : ∀ x1 x2 : Fin (2 * m),
        SU2.normTrace (plaquetteHol4 (thetaLinkSite hM U) (0, x1, x2, 0) 0 3) =
          SU2.normTrace (plaquetteHol4 U (0, x1, x2, tLast) 0 3) := fun x1 x2 => by
      rw [thetaLinkSite, normTrace_plaquetteHol4_linkTimeReflect_temporal (thetaSite_step hM) U _ (by decide)]
      have hs : siteTimeReflect (thetaSite hM) (stepSite4 ((0, x1, x2, 0) : Site4 (2 * m) (2 * M)) 3) =
          (0, x1, x2, tLast) := by
        simp [stepSite4, siteTimeReflect, hth1]
      rw [hs]
    simp_rw [href]
    have hsplit : (∑ x : Site4 (2 * m) (2 * M),
        if xor (decide ((x.1, x.2.2.2) = (0, (0 : Fin (2 * M)))))
               (decide ((x.1, x.2.2.2) = (0, tLast))) = true then
          SU2.normTrace (plaquetteHol4 U x 0 3) else 0) =
      (∑ x : Site4 (2 * m) (2 * M),
        if (x.1, x.2.2.2) = (0, (0 : Fin (2 * M))) then
          SU2.normTrace (plaquetteHol4 U x 0 3) else 0) +
      (∑ x : Site4 (2 * m) (2 * M),
        if (x.1, x.2.2.2) = (0, tLast) then
          SU2.normTrace (plaquetteHol4 U x 0 3) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : (x.1, x.2.2.2) = (0, (0 : Fin (2 * M)))
      · simp [h1, h0ne]
      · by_cases h2 : (x.1, x.2.2.2) = (0, tLast)
        · simp [h2, h0ne.symm]
        · simp [h1, h2]
    rw [hsplit, sum_site4_filter_x0_x3, sum_site4_filter_x0_x3]
    have hact := wilsonAction4_eq_sitePos_add_reflect hM β U
    linarith
  change (∫ U, F U * G (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M)) ^ 2 ≤
      (∫ U, F U * F (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M)) *
      (∫ U, G U * G (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M)) at hcs
  rw [hFG, hFF, hGG, ← sq] at hcs
  have hZpos := wilsonPartition4_pos (2 * m) (2 * M) β
  nlinarith [sq_abs (wilsonSingleTwistPartition4 (2 * m) (2 * M) β),
    abs_nonneg (wilsonSingleTwistPartition4 (2 * m) (2 * M) β)]

def swap01Dir : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 3
  invFun
    | 0 => 1
    | 1 => 0
    | 2 => 2
    | 3 => 3
  left_inv μ := by fin_cases μ <;> rfl
  right_inv μ := by fin_cases μ <;> rfl

def swap01Site {L T : ℕ} : Site4 L T ≃ Site4 L T where
  toFun x := (x.2.1, x.1, x.2.2.1, x.2.2.2)
  invFun x := (x.2.1, x.1, x.2.2.1, x.2.2.2)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

def swap01Link {L T : ℕ} : Link4 L T ≃ Link4 L T where
  toFun e := (swap01Site e.1, swap01Dir e.2)
  invFun e := (swap01Site.symm e.1, swap01Dir.symm e.2)
  left_inv := fun ⟨x, μ⟩ => Prod.ext (swap01Site.left_inv x) (swap01Dir.left_inv μ)
  right_inv := fun ⟨x, μ⟩ => Prod.ext (swap01Site.right_inv x) (swap01Dir.right_inv μ)

theorem wilson4D_single_twist_nonneg (m M : ℕ) (hm : 1 ≤ m) (_hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    0 ≤ wilsonSingleTwistPartition4 (2 * m) (2 * M) β := by
  let twist13 : Fin 4 × Fin 4 → Bool := fun p => decide (p = (1, 3))
  have hswap_eq : wilsonSingleTwistPartition4 (2 * m) (2 * M) β =
      wilsonTwistedPartition4 (2 * m) (2 * M) twist13 β := by
    unfold wilsonSingleTwistPartition4 wilsonTwistedPartition4
    have hmp : MeasurePreserving (piPermEquiv (swap01Link (L := 2 * m) (T := 2 * M)))
        (configHaar4 (2 * m) (2 * M)) (configHaar4 (2 * m) (2 * M)) :=
      measurePreserving_piHaar_perm (swap01Link (L := 2 * m) (T := 2 * M))
    rw [← hmp.integral_comp' (g := fun U => Real.exp (wilsonTwistedAction4 twist03 β U))]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only
    congr 1
    unfold wilsonTwistedAction4
    congr 1
    have hstep : ∀ (x : Site4 (2 * m) (2 * M)) (μ : Fin 4),
        swap01Site (stepSite4 x μ) = stepSite4 (swap01Site x) (swap01Dir μ) := by
      intro ⟨x0, x1, x2, x3⟩ μ
      fin_cases μ <;> rfl
    have hplaq : ∀ (x : Site4 (2 * m) (2 * M)) (μ ν : Fin 4),
        plaquetteHol4 (piPermEquiv swap01Link U) x μ ν =
          plaquetteHol4 U (swap01Site x) (swap01Dir μ) (swap01Dir ν) := fun x μ ν => by
      simp [plaquetteHol4, piPermEquiv, swap01Link, hstep]
    have hsum_site : ∀ x : Site4 (2 * m) (2 * M),
        (∑ p ∈ plaqPairs4, plaqTwistSign4 twist03 x p *
          SU2.normTrace (plaquetteHol4 (piPermEquiv swap01Link U) x p.1 p.2)) =
        ∑ p ∈ plaqPairs4, plaqTwistSign4 twist13 (swap01Site x) p *
          SU2.normTrace (plaquetteHol4 U (swap01Site x) p.1 p.2) := by
      intro x
      have hlist : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hlist]
      have hm1 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm2 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm3 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm4 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
      have hm5 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
      simp only [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
        Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton, hplaq]
      have h01 : SU2.normTrace (plaquetteHol4 U (swap01Site x) (swap01Dir 0) (swap01Dir 1)) =
          SU2.normTrace (plaquetteHol4 U (swap01Site x) 0 1) := by
        change SU2.normTrace (plaquetteHol4 U (swap01Site x) 1 0) = _
        rw [plaquetteHol4_swap, SU2.normTrace_inv]
      have h02 : swap01Dir 0 = 1 ∧ swap01Dir 1 = 0 ∧ swap01Dir 2 = 2 ∧ swap01Dir 3 = 3 :=
        ⟨rfl, rfl, rfl, rfl⟩
      have hsign03 : plaqTwistSign4 twist03 x (0, 3) = plaqTwistSign4 twist13 (swap01Site x) (1, 3) := by
        simp [plaqTwistSign4, twist03, twist13, siteCoord4, swap01Site]
      have hotherL : plaqTwistSign4 twist03 x (0, 1) = 1 ∧
          plaqTwistSign4 twist03 x (0, 2) = 1 ∧
          plaqTwistSign4 twist03 x (1, 2) = 1 ∧
          plaqTwistSign4 twist03 x (1, 3) = 1 ∧
          plaqTwistSign4 twist03 x (2, 3) = 1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [plaqTwistSign4, twist03]
      have hotherR : plaqTwistSign4 twist13 (swap01Site x) (0, 1) = 1 ∧
          plaqTwistSign4 twist13 (swap01Site x) (0, 2) = 1 ∧
          plaqTwistSign4 twist13 (swap01Site x) (0, 3) = 1 ∧
          plaqTwistSign4 twist13 (swap01Site x) (1, 2) = 1 ∧
          plaqTwistSign4 twist13 (swap01Site x) (2, 3) = 1 := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [plaqTwistSign4, twist13]
      rw [h01, hsign03, h02.1, h02.2.1, h02.2.2.1, h02.2.2.2,
        hotherL.1, hotherL.2.1, hotherL.2.2.1, hotherL.2.2.2.1, hotherL.2.2.2.2,
        hotherR.1, hotherR.2.1, hotherR.2.2.1, hotherR.2.2.2.1, hotherR.2.2.2.2]
      ring
    simp_rw [hsum_site]
    exact swap01Site.sum_comp (fun y => ∑ p ∈ plaqPairs4,
      plaqTwistSign4 twist13 y p * SU2.normTrace (plaquetteHol4 U y p.1 p.2))
  rw [hswap_eq]
  let S13_pos : Config4 (2 * m) (2 * M) → ℝ := fun U =>
    β * ∑ x : Site4 (2 * m) (2 * M), ∑ p ∈ plaqPairs4,
      plaqTwistSign4 twist13 x p *
        if p.1 ≠ 0 then
          if x.1.val = 0 ∨ x.1.val = m then
            (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
          else if x.1.val < m then
            SU2.normTrace (plaquetteHol4 U x p.1 p.2)
          else 0
        else
          if x.1.val < m then
            SU2.normTrace (plaquetteHol4 U x p.1 p.2)
          else 0
  have hS13_split : ∀ U, wilsonTwistedAction4 twist13 β U =
      S13_pos U + S13_pos (thetaLinkSite0 hm U) := by
    intro U
    have hsign_inv : ∀ (x : Site4 (2 * m) (2 * M)) (p : Fin 4 × Fin 4),
        plaqTwistSign4 twist13 (siteReflect0 (thetaSite hm) x) p = plaqTwistSign4 twist13 x p := by
      intro x p
      unfold plaqTwistSign4 twist13
      by_cases hp : p = (1, 3)
      · subst hp; simp [siteCoord4, siteReflect0]
      · simp [hp]
    have hsign_step0 : ∀ (x : Site4 (2 * m) (2 * M)) (p : Fin 4 × Fin 4),
        plaqTwistSign4 twist13 (stepSite4 x 0) p = plaqTwistSign4 twist13 x p := by
      intro x p
      unfold plaqTwistSign4 twist13
      by_cases hp : p = (1, 3)
      · subst hp; simp [siteCoord4, stepSite4]
      · simp [hp]
    unfold wilsonTwistedAction4
    dsimp only [S13_pos]
    rw [← mul_add]
    congr 1
    rw [Finset.sum_comm]
    conv_rhs => arg 1; rw [Finset.sum_comm]
    conv_rhs => arg 2; rw [Finset.sum_comm]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
    have hlt : μ < ν := (Finset.mem_filter.mp hp).2
    have hν : ν ≠ 0 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.zero_le μ))
    by_cases hμ : μ ≠ 0
    · dsimp only
      simp_rw [ite_eq_left hμ]
      let eS : Site4 (2 * m) (2 * M) ≃ Site4 (2 * m) (2 * M) :=
        { toFun := siteReflect0 (thetaSite hm)
          invFun := siteReflect0 (thetaSite hm)
          left_inv := siteReflect0_involutive (thetaSite_involutive hm)
          right_inv := siteReflect0_involutive (thetaSite_involutive hm) }
      have hre : (∑ x : Site4 (2 * m) (2 * M),
          plaqTwistSign4 twist13 x (μ, ν) *
            if x.1.val = 0 ∨ x.1.val = m then
              (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) x μ ν)
            else if x.1.val < m then
              SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) x μ ν)
            else 0) =
        ∑ y : Site4 (2 * m) (2 * M),
          plaqTwistSign4 twist13 y (μ, ν) *
            if y.1.val = 0 ∨ y.1.val = m then
              (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U y μ ν)
            else if m < y.1.val then
              SU2.normTrace (plaquetteHol4 U y μ ν)
            else 0 := by
        simp_rw [thetaLinkSite0, plaquetteHol4_linkReflect0_transverse (thetaSite hm) U _ hμ hν]
        rw [← eS.symm.sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hy : eS (eS.symm y) = y := eS.apply_symm_apply y
        have hyt := y.1.isLt
        have hval : (eS.symm y).1.val = (2 * m - y.1.val) % (2 * m) := rfl
        have hsgn : plaqTwistSign4 twist13 (eS.symm y) (μ, ν) = plaqTwistSign4 twist13 y (μ, ν) :=
          hsign_inv y (μ, ν)
        rw [show siteReflect0 (thetaSite hm) (eS.symm y) = y from hy, hsgn, hval]
        by_cases hy0 : y.1.val = 0
        · simp [hy0]
        · by_cases hym : y.1.val = m
          · have hmod : (2 * m - m) % (2 * m) = m := by
              rw [show 2 * m - m = m by omega, Nat.mod_eq_of_lt (by omega)]
            simp [hym, hmod]
          · rw [Nat.mod_eq_of_lt (by omega : 2 * m - y.1.val < 2 * m)]
            have hne0 : 2 * m - y.1.val ≠ 0 := by omega
            have hnem : 2 * m - y.1.val ≠ m := by omega
            have hiff : 2 * m - y.1.val < m ↔ m < y.1.val := by omega
            simp [hy0, hym, hne0, hnem, hiff]
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx0 : x.1.val = 0
      · simp [hx0]; ring
      · by_cases hxm : x.1.val = m
        · simp [hxm]; ring
        · by_cases hxlt : x.1.val < m
          · have hngt : ¬m < x.1.val := by omega
            simp [hx0, hxm, hxlt, hngt]
          · have hgt : m < x.1.val := by omega
            simp [hx0, hxm, hxlt, hgt]
    · push Not at hμ
      subst hμ
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      let eT : Site4 (2 * m) (2 * M) ≃ Site4 (2 * m) (2 * M) :=
        { toFun := fun x => siteReflect0 (thetaSite hm) (stepSite4 x 0)
          invFun := fun x => siteReflect0 (thetaSite hm) (stepSite4 x 0)
          left_inv := fun x => by
            dsimp only
            rw [stepSite4_siteReflect0_step0 (thetaSite_step hm),
              siteReflect0_involutive (thetaSite_involutive hm)]
          right_inv := fun x => by
            dsimp only
            rw [stepSite4_siteReflect0_step0 (thetaSite_step hm),
              siteReflect0_involutive (thetaSite_involutive hm)] }
      have hre : (∑ x : Site4 (2 * m) (2 * M),
          plaqTwistSign4 twist13 x (0, ν) *
            if x.1.val < m then
              SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) x 0 ν)
            else 0) =
        ∑ y : Site4 (2 * m) (2 * M),
          plaqTwistSign4 twist13 y (0, ν) *
            if m ≤ y.1.val then
              SU2.normTrace (plaquetteHol4 U y 0 ν)
            else 0 := by
        simp_rw [thetaLinkSite0,
          normTrace_plaquetteHol4_linkReflect0_dir0 (thetaSite_step hm) U _ hν]
        rw [← eT.symm.sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hy : eT (eT.symm y) = y := eT.apply_symm_apply y
        have hyt := y.1.isLt
        have hval : (eT.symm y).1.val = (2 * m - (y.1.val + 1) % (2 * m)) % (2 * m) := rfl
        have hsgn : plaqTwistSign4 twist13 (eT.symm y) (0, ν) = plaqTwistSign4 twist13 y (0, ν) := by
          change plaqTwistSign4 twist13 (siteReflect0 (thetaSite hm) (stepSite4 y 0)) (0, ν) = _
          rw [hsign_inv, hsign_step0]
        rw [show siteReflect0 (thetaSite hm) (stepSite4 (eT.symm y) 0) = y from hy, hsgn, hval]
        have hiff : (2 * m - (y.1.val + 1) % (2 * m)) % (2 * m) < m ↔ m ≤ y.1.val := by
          by_cases hlast : y.1.val + 1 = 2 * m
          · rw [hlast, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
          · rw [Nat.mod_eq_of_lt (by omega : y.1.val + 1 < 2 * m),
              Nat.mod_eq_of_lt (by omega : 2 * m - (y.1.val + 1) < 2 * m)]
            omega
        simp [hiff]
      rw [hre, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxlt : x.1.val < m
      · have hnge : ¬m ≤ x.1.val := by omega
        simp [hxlt, hnge]
      · have hge : m ≤ x.1.val := by omega
        simp [hxlt, hge]
  have hS13_cont : Continuous S13_pos := by
    refine continuous_const.mul (continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun p _ => ?_)
    refine continuous_const.mul ?_
    split_ifs
    · exact continuous_const.mul (SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2))
    · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
    · exact continuous_const
    · exact SU2.continuous_normTrace.comp (continuous_plaquetteHol4 x p.1 p.2)
    · exact continuous_const
  have hS13_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → S13_pos U = S13_pos V := by
    intro U V hUV
    dsimp only [S13_pos]
    congr 1
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun ⟨μ, ν⟩ hp => ?_
    congr 1
    have hlt : μ < ν := (Finset.mem_filter.mp hp).2
    have hν : ν ≠ 0 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.zero_le μ))
    have hst_tr : ∀ (y : Site4 (2 * m) (2 * M)) (α : Fin 4), α ≠ 0 →
        (stepSite4 y α).1 = y.1 := fun y α hα => by
      fin_cases α
      · exact absurd rfl hα
      · rfl
      · rfl
      · rfl
    by_cases hμ : μ ≠ 0
    · dsimp only
      rw [ite_eq_left hμ, ite_eq_left hμ]
      have hplaq_eq : x.1.val ≤ m → plaquetteHol4 U x μ ν = plaquetteHol4 V x μ ν := by
        intro hle
        have hnot : ∀ (y : Site4 (2 * m) (2 * M)) (α : Fin 4), α ≠ 0 → y.1.val ≤ m →
            ¬isSiteNegLink0 (y, α) := fun y α hα hy => by
          unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
          · omega
          · exact hα h0
        simp only [plaquetteHol4,
          hUV (x, μ) (hnot x μ hμ hle),
          hUV (stepSite4 x μ, ν) (hnot _ ν hν (by rw [hst_tr x μ hμ]; exact hle)),
          hUV (stepSite4 x ν, μ) (hnot _ μ hμ (by rw [hst_tr x ν hν]; exact hle)),
          hUV (x, ν) (hnot x ν hν hle)]
      by_cases h0m : x.1.val = 0 ∨ x.1.val = m
      · simp only [h0m, ↓reduceIte, hplaq_eq (by omega)]
      · by_cases hltm : x.1.val < m
        · simp only [h0m, hltm, ↓reduceIte, hplaq_eq (by omega)]
        · simp only [h0m, hltm, ↓reduceIte]
    · push Not at hμ
      subst hμ
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      by_cases hltm : x.1.val < m
      · simp only [hltm, ↓reduceIte]
        have hx0_le : (stepSite4 x 0).1.val ≤ m := by
          change (x.1.val + 1) % (2 * m) ≤ m
          rw [Nat.mod_eq_of_lt (by omega : x.1.val + 1 < 2 * m)]
          omega
        have h1 : ¬isSiteNegLink0 (x, (0 : Fin 4)) := by
          unfold isSiteNegLink0; dsimp only; rintro (⟨h0, _⟩ | ⟨_, hge⟩)
          · exact h0 rfl
          · omega
        have h2 : ¬isSiteNegLink0 (stepSite4 x 0, ν) := by
          unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
          · omega
          · exact hν h0
        have h3 : ¬isSiteNegLink0 (stepSite4 x ν, (0 : Fin 4)) := by
          unfold isSiteNegLink0; dsimp only; rw [hst_tr x ν hν]
          rintro (⟨h0, _⟩ | ⟨_, hge⟩)
          · exact h0 rfl
          · omega
        have h4 : ¬isSiteNegLink0 (x, ν) := by
          unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
          · omega
          · exact hν h0
        simp only [plaquetteHol4, hUV _ h1, hUV _ h2, hUV _ h3, hUV _ h4]
      · simp only [hltm, ↓reduceIte]
  let G : Config4 (2 * m) (2 * M) → ℝ := fun U => Real.exp (S13_pos U)
  have hG_cont : Continuous G := Real.continuous_exp.comp hS13_cont
  have hfun : (fun U => Real.exp (wilsonTwistedAction4 twist13 β U)) =
      fun U => G U * G (thetaLinkSite0 hm U) := by
    funext U
    dsimp only [G]
    rw [hS13_split U, Real.exp_add]
  unfold wilsonTwistedPartition4
  rw [hfun]
  exact integral_piHaar_reflection_nonneg isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
    (siteReflect0Sigma hm) siteReflect0Psi siteReflect0Psi_mp
    (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm) (thetaLinkSite0_neg hm)
    hG_cont.measurable (continuous_exists_abs_bound hG_cont)
    (fun U V hUV => by dsimp only [G]; rw [hS13_dep U V hUV])

def wilsonFluxPlus (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) : ℝ :=
  (wilsonPartition4 (2 * m) (2 * M) β + wilsonSingleTwistPartition4 (2 * m) (2 * M) β) / 2

def wilsonFluxMinus (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) : ℝ :=
  (wilsonPartition4 (2 * m) (2 * M) β - wilsonSingleTwistPartition4 (2 * m) (2 * M) β) / 2

def wilsonVortexRatio (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) : ℝ :=
  wilsonFluxMinus m M β / wilsonFluxPlus m M β

lemma wilsonFluxPlus_add_fluxMinus (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    wilsonFluxPlus m M β + wilsonFluxMinus m M β = wilsonPartition4 (2 * m) (2 * M) β := by
  unfold wilsonFluxPlus wilsonFluxMinus
  ring

lemma wilsonFluxPlus_pos (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    0 < wilsonFluxPlus m M β := by
  unfold wilsonFluxPlus
  have hZ := wilsonPartition4_pos (2 * m) (2 * M) β
  have htw := wilson4D_single_twist_nonneg m M hm hM β
  linarith

lemma wilsonFluxMinus_nonneg (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    0 ≤ wilsonFluxMinus m M β := by
  unfold wilsonFluxMinus
  have hle := (abs_le.mp (wilson4D_single_twist_abs_le m M hm hM β)).2
  linarith

lemma wilsonFluxMinus_le_fluxPlus (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    wilsonFluxMinus m M β ≤ wilsonFluxPlus m M β := by
  unfold wilsonFluxMinus wilsonFluxPlus
  have htw := wilson4D_single_twist_nonneg m M hm hM β
  linarith

lemma wilsonFluxPlus_le_partition (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    wilsonFluxPlus m M β ≤ wilsonPartition4 (2 * m) (2 * M) β := by
  have h := wilsonFluxPlus_add_fluxMinus m M β
  have hm_nn := wilsonFluxMinus_nonneg m M hm hM β
  linarith

lemma wilsonVortexRatio_nonneg (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    0 ≤ wilsonVortexRatio m M β :=
  div_nonneg (wilsonFluxMinus_nonneg m M hm hM β) (wilsonFluxPlus_pos m M hm hM β).le

lemma wilsonVortexRatio_le_one (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    wilsonVortexRatio m M β ≤ 1 :=
  (div_le_one (wilsonFluxPlus_pos m M hm hM β)).mpr (wilsonFluxMinus_le_fluxPlus m M hm hM β)

lemma wilsonVortexRatio_eq (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) :
    wilsonVortexRatio m M β =
      (wilsonPartition4 (2 * m) (2 * M) β - wilsonSingleTwistPartition4 (2 * m) (2 * M) β) /
      (wilsonPartition4 (2 * m) (2 * M) β + wilsonSingleTwistPartition4 (2 * m) (2 * M) β) := by
  unfold wilsonVortexRatio wilsonFluxMinus wilsonFluxPlus
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]

end SiteReflections

section Step1a

lemma finSuccMod_iterate_zero {n : ℕ} [NeZero n] (k : ℕ) :
    finSuccMod^[k] (0 : Fin n) = intModFin n (k : ℤ) := by
  induction k with
  | zero =>
    simpa using (intModFin_natCast_of_lt (n := n) (a := 0) (NeZero.pos n)).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← intModFin_add_one]
    push_cast; rfl

lemma intModFin_finSuccMod_add {n : ℕ} [NeZero n] (t : Fin n) (k : ℤ) :
    intModFin n (((finSuccMod t).val : ℤ) + k) = finSuccMod (intModFin n ((t.val : ℤ) + k)) := by
  have h1 : finSuccMod t = intModFin n ((t.val : ℤ) + 1) := by
    rw [intModFin_add_one, intModFin_natCast_of_lt t.isLt]
  rw [h1, intModFin_add_intModFin, ← intModFin_add_one]
  congr 1; ring

lemma finSuccMod_iterate_intModFin {n : ℕ} [NeZero n] (k : ℤ) (b : ℕ) :
    finSuccMod^[b] (intModFin n k) = intModFin n (k + (b : ℤ)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Function.iterate_succ_apply', ih, ← intModFin_add_one]
    congr 1; push_cast; ring

lemma horizLineHol4_timeShift4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x0 : Fin L) (t : Fin T) (R : ℕ) (k : ℤ) :
    horizLineHol4 (timeShift4 k U) x0 t R =
      horizLineHol4 U x0 (intModFin T ((t.val : ℤ) + k)) R := by
  unfold horizLineHol4
  induction R generalizing x0 with
  | zero => rfl
  | succ R ih =>
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    rw [ih (finSuccMod x0)]
    rfl

lemma vertLineHol4_timeShift4 {L T : ℕ} [NeZero L] [NeZero T]
    (U : Config4 L T) (x0 : Fin L) (t : Fin T) (n : ℕ) (k : ℤ) :
    vertLineHol4 (timeShift4 k U) x0 t n =
      vertLineHol4 U x0 (intModFin T ((t.val : ℤ) + k)) n := by
  unfold vertLineHol4
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    rw [ih (finSuccMod t), intModFin_finSuccMod_add]
    rfl

lemma horizLineHol4_thetaLinkSite {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (x0 : Fin L) (t : Fin (2 * M)) (R : ℕ) :
    horizLineHol4 (thetaLinkSite hM U) x0 t R =
      horizLineHol4 U x0 (thetaSite hM t) R := by
  unfold horizLineHol4
  induction R generalizing x0 with
  | zero => rfl
  | succ R ih =>
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    rw [ih (finSuccMod x0)]
    simp [thetaLinkSite, linkTimeReflect, siteTimeReflect]

lemma vertLineHol4_thetaLinkSite {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (x0 : Fin L) (b : ℕ) :
    vertLineHol4 (thetaLinkSite hM U) x0 0 b =
      (vertLineHol4 U x0 (intModFin (2 * M) (-(b : ℤ))) b)⁻¹ := by
  induction b with
  | zero =>
    simp [vertLineHol4, wilsonLoopHol4]
  | succ b ih =>
    rw [vertLineHol4_add, ih]
    have hstep1 : vertLineHol4 (thetaLinkSite hM U) x0 (finSuccMod^[b] 0) 1 =
        (U ((x0, 0, 0, intModFin (2 * M) (-((b + 1 : ℕ) : ℤ))), 3))⁻¹ := by
      simp only [vertLineHol4, List.replicate_one, wilsonLoopHol4, stepHol4, ↓reduceIte, mul_one,
        thetaLinkSite, linkTimeReflect, siteTimeReflect, stepSite4,
        show ¬((3 : Fin 4).val < 3) by decide]
      have hth : thetaSite hM (finSuccMod (finSuccMod^[b] (0 : Fin (2 * M)))) =
          intModFin (2 * M) (-((b + 1 : ℕ) : ℤ)) := by
        rw [← Function.iterate_succ_apply' finSuccMod b 0, finSuccMod_iterate_zero,
          ← intModFin_neg_eq_thetaSite hM]
      rw [hth]
    rw [hstep1, ← mul_inv_rev]
    congr 1
    have hadd := vertLineHol4_add U x0 (intModFin (2 * M) (-((b + 1 : ℕ) : ℤ))) 1 b
    rw [show 1 + b = b + 1 by omega] at hadd
    rw [hadd]
    have h1 : vertLineHol4 U x0 (intModFin (2 * M) (-((b + 1 : ℕ) : ℤ))) 1 =
        U ((x0, 0, 0, intModFin (2 * M) (-((b + 1 : ℕ) : ℤ))), 3) := by
      simp [vertLineHol4, wilsonLoopHol4, stepHol4]
    have hnext : finSuccMod^[1] (intModFin (2 * M) (-((b + 1 : ℕ) : ℤ))) =
        intModFin (2 * M) (-(b : ℤ)) := by
      rw [finSuccMod_iterate_intModFin]
      congr 1; push_cast; ring
    rw [h1, hnext]

def posHalfRectHol {L T : ℕ} [NeZero L] [NeZero T] (R a : ℕ) (U : Config4 L T) : SU2 :=
  vertLineHol4 U (finSuccMod^[R] 0) 0 a *
  (horizLineHol4 U 0 (finSuccMod^[a] 0) R)⁻¹ *
  (vertLineHol4 U 0 0 a)⁻¹

lemma continuous_posHalfRectHol {L T : ℕ} [NeZero L] [NeZero T] (R a : ℕ) :
    Continuous (posHalfRectHol (L := L) (T := T) R a) := by
  unfold posHalfRectHol horizLineHol4 vertLineHol4
  exact ((continuous_wilsonLoopHol4 _ _).mul (continuous_wilsonLoopHol4 _ _).inv).mul
    (continuous_wilsonLoopHol4 _ _).inv

lemma horizLineHol4_dep_nonNeg {L M : ℕ} [NeZero L] [NeZero (2 * M)]
    (x0 : Fin L) {t : Fin (2 * M)} (ht : t.val ≤ M) (R : ℕ)
    (U V : Config4 L (2 * M)) (hUV : ∀ e, ¬isSiteNegLink e → U e = V e) :
    horizLineHol4 U x0 t R = horizLineHol4 V x0 t R := by
  unfold horizLineHol4
  induction R generalizing x0 with
  | zero => rfl
  | succ R ih =>
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    have hne : ¬isSiteNegLink (((x0, 0, 0, t) : Site4 L (2 * M)), (0 : Fin 4)) := by
      unfold isSiteNegLink; dsimp only; omega
    rw [hUV _ hne, ih (finSuccMod x0)]

lemma vertLineHol4_dep_nonNeg {L M : ℕ} [NeZero L] [NeZero (2 * M)]
    (x0 : Fin L) {t : Fin (2 * M)} {a : ℕ} (ha : t.val + a ≤ M)
    (U V : Config4 L (2 * M)) (hUV : ∀ e, ¬isSiteNegLink e → U e = V e) :
    vertLineHol4 U x0 t a = vertLineHol4 V x0 t a := by
  unfold vertLineHol4
  induction a generalizing t with
  | zero => rfl
  | succ a ih =>
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    have hne : ¬isSiteNegLink (((x0, 0, 0, t) : Site4 L (2 * M)), (3 : Fin 4)) := by
      unfold isSiteNegLink; dsimp only; omega
    have hnext : (finSuccMod t).val + a ≤ M := by
      have ht := t.isLt
      change (t.val + 1) % (2 * M) + a ≤ M
      rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < 2 * M)]
      omega
    rw [hUV _ hne, ih hnext]

lemma posHalfRectHol_dep {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (R : ℕ) {a : ℕ} (ha : a ≤ M) (U V : Config4 L (2 * M))
    (hUV : ∀ e, ¬isSiteNegLink e → U e = V e) :
    posHalfRectHol R a U = posHalfRectHol R a V := by
  unfold posHalfRectHol
  have hta : (finSuccMod^[a] (0 : Fin (2 * M))).val ≤ M := by
    rw [finSuccMod_iterate_val]
    simp only [Fin.val_zero, zero_add]
    rw [Nat.mod_eq_of_lt (by omega : a < 2 * M)]
    exact ha
  have h0a : (0 : Fin (2 * M)).val + a ≤ M := by simp [ha]
  rw [vertLineHol4_dep_nonNeg _ h0a U V hUV,
    horizLineHol4_dep_nonNeg _ hta R U V hUV,
    vertLineHol4_dep_nonNeg _ h0a U V hUV]

lemma rectWilsonLoop4_timeShift_factor {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (R a b : ℕ) (U : Config4 L (2 * M)) :
    rectWilsonLoop4 R (a + b) (timeShift4 (-(b : ℤ)) U) =
      SU2.normTrace (posHalfRectHol R a U * (posHalfRectHol R b (thetaLinkSite hM U))⁻¹) := by
  unfold rectWilsonLoop4 wilsonLoop4
  rw [rectWilsonLoopHol4_eq_sides, horizLineHol4_timeShift4, horizLineHol4_timeShift4,
    vertLineHol4_timeShift4, vertLineHol4_timeShift4]
  have ht0 : intModFin (2 * M) (((0 : Fin (2 * M)).val : ℤ) + -(b : ℤ)) =
      intModFin (2 * M) (-(b : ℤ)) := by simp
  have htab : intModFin (2 * M) (((finSuccMod^[a + b] (0 : Fin (2 * M))).val : ℤ) + -(b : ℤ)) =
      finSuccMod^[a] (0 : Fin (2 * M)) := by
    rw [finSuccMod_iterate_zero (n := 2 * M), intModFin_add_intModFin,
      finSuccMod_iterate_zero (n := 2 * M)]
    congr 1; push_cast; ring
  have htb0 : finSuccMod^[b] (intModFin (2 * M) (-(b : ℤ))) = (0 : Fin (2 * M)) := by
    rw [finSuccMod_iterate_intModFin, neg_add_cancel]
    simpa using intModFin_natCast_of_lt (n := 2 * M) (a := 0) (by omega)
  rw [ht0, htab, show a + b = b + a by omega, vertLineHol4_add, vertLineHol4_add, htb0]
  have hneg : (posHalfRectHol R b (thetaLinkSite hM U))⁻¹ =
      (vertLineHol4 U 0 (intModFin (2 * M) (-(b : ℤ))) b)⁻¹ *
      horizLineHol4 U 0 (intModFin (2 * M) (-(b : ℤ))) R *
      vertLineHol4 U (finSuccMod^[R] 0) (intModFin (2 * M) (-(b : ℤ))) b := by
    unfold posHalfRectHol
    rw [vertLineHol4_thetaLinkSite hM, vertLineHol4_thetaLinkSite hM,
      horizLineHol4_thetaLinkSite hM, finSuccMod_iterate_zero (n := 2 * M) b,
      ← intModFin_neg_eq_thetaSite hM]
    group
  rw [hneg]
  unfold posHalfRectHol
  set Hneg := horizLineHol4 U 0 (intModFin (2 * M) (-(b : ℤ))) R
  set Ha := horizLineHol4 U 0 (finSuccMod^[a] 0) R
  set VRb := vertLineHol4 U (finSuccMod^[R] 0) (intModFin (2 * M) (-(b : ℤ))) b
  set VRa := vertLineHol4 U (finSuccMod^[R] 0) 0 a
  set V0b := vertLineHol4 U 0 (intModFin (2 * M) (-(b : ℤ))) b
  set V0a := vertLineHol4 U 0 0 a
  have h1 : Hneg * (VRb * VRa) * Ha⁻¹ * (V0b * V0a)⁻¹ =
      (Hneg * VRb * (VRa * Ha⁻¹ * V0a⁻¹)) * V0b⁻¹ := by group
  rw [h1, SU2.normTrace_mul_comm]
  have h2 : V0b⁻¹ * (Hneg * VRb * (VRa * Ha⁻¹ * V0a⁻¹)) =
      (V0b⁻¹ * Hneg * VRb) * (VRa * Ha⁻¹ * V0a⁻¹) := by group
  rw [h2, SU2.normTrace_mul_comm]

lemma wilsonExpect4_const_one (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) :
    wilsonExpect4 L T β (fun _ => 1) = 1 := by
  unfold wilsonExpect4 wilsonPartition4
  simp only [one_mul]
  exact inv_mul_cancel₀ (wilsonPartition4_pos L T β).ne'

theorem wilson4D_rect_loop_pow_le_wrapping (m M : ℕ) (_hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (R T' : ℕ) (hT' : T' ≤ 2 * M) :
    0 ≤ wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ∧
    |wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| ^ (2 * M) ≤
      (wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M))) ^ T' := by
  let Z := wilsonPartition4 (2 * m) (2 * M) β
  have hZpos : 0 < Z := wilsonPartition4_pos (2 * m) (2 * M) β
  let f : ℕ → ℝ := fun k => wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R k)
  let F : ℕ → Fin 4 → Config4 (2 * m) (2 * M) → ℝ := fun a i U =>
    (posHalfRectHol R a U).1 i * Real.exp (wilsonAction4SitePos β U)
  have hF_cont : ∀ a i, Continuous (F a i) := fun a i =>
    ((continuous_su2_coord i).comp (continuous_posHalfRectHol R a)).mul
      (Real.continuous_exp.comp (continuous_wilsonAction4SitePos β))
  have hF_dep : ∀ a, a ≤ M → ∀ i U V, (∀ e, ¬isSiteNegLink e → U e = V e) → F a i U = F a i V :=
    fun a ha i U V hUV => by
      dsimp only [F]
      rw [posHalfRectHol_dep hM R ha U V hUV, wilsonAction4SitePos_dep hM β U V hUV]
  have hZf : ∀ a b, a ≤ M → b ≤ M →
      Z * f (a + b) =
        ∑ i : Fin 4, ∫ U, F a i U * F b i (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M) := by
    intro a b _ _
    have hshift := wilsonExpect4_timeShift4 (2 * m) (2 * M) β (-(b : ℤ))
      (rectWilsonLoop4 R (a + b))
    have hf_eq : f (a + b) = wilsonExpect4 (2 * m) (2 * M) β
        (fun U => rectWilsonLoop4 R (a + b) (timeShift4 (-(b : ℤ)) U)) := hshift.symm
    rw [hf_eq]
    unfold wilsonExpect4
    rw [← mul_assoc, mul_inv_cancel₀ hZpos.ne', one_mul]
    have hintegrand : (fun U : Config4 (2 * m) (2 * M) =>
          rectWilsonLoop4 R (a + b) (timeShift4 (-(b : ℤ)) U) * wilsonWeight4 β U) =
        fun U => ∑ i : Fin 4, F a i U * F b i (thetaLinkSite hM U) := by
      funext U
      rw [rectWilsonLoop4_timeShift_factor hM R a b U, SU2.normTrace_mul_inv, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [F, wilsonWeight4]
      rw [wilsonAction4_eq_sitePos_add_reflect hM β U, Real.exp_add]
      ring
    rw [hintegrand]
    refine integral_finsetSum Finset.univ fun i _ => ?_
    have hcont_i : Continuous (fun U : Config4 (2 * m) (2 * M) =>
        F a i U * F b i (thetaLinkSite hM U)) := by
      have hth_cont : Continuous (thetaLinkSite (L := 2 * m) hM) := by
        refine continuous_pi fun ⟨x, μ⟩ => ?_
        unfold thetaLinkSite linkTimeReflect
        by_cases hμ : μ.val < 3
        · simp only [hμ, ↓reduceIte]; exact continuous_apply _
        · simp only [hμ, ↓reduceIte]; exact (continuous_apply _).inv
      exact (hF_cont a i).mul ((hF_cont b i).comp hth_cont)
    exact hcont_i.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_even_nn : ∀ a ≤ M, 0 ≤ f (2 * a) := by
    intro a ha
    have hZeven := hZf a a ha ha
    rw [show a + a = 2 * a by omega] at hZeven
    have hnn : 0 ≤ Z * f (2 * a) := by
      rw [hZeven]
      refine Finset.sum_nonneg fun i _ => ?_
      exact integral_piHaar_reflection_nonneg isSitePosLink isSiteNegLink isSitePosLink_disj
        (siteReflect3Sigma hM) siteReflect3Psi siteReflect3Psi_mp
        (thetaLinkSite hM) (thetaLinkSite_bdry hM) (thetaLinkSite_pos hM)
        (fun U ⟨⟨x, μ⟩, _⟩ => by
          by_cases hμ : μ.val < 3
          · simp [thetaLinkSite, linkTimeReflect, siteReflect3Psi, siteReflect3Sigma, hμ,
              siteTimeReflect_involutive (thetaSite_involutive hM)]
          · have hμ3 : μ = 3 := Fin.ext (by omega)
            subst hμ3
            simp [thetaLinkSite, linkTimeReflect, siteReflect3Psi, siteReflect3Sigma, su2InvEquiv,
              stepSite4_siteTimeReflect_step3 (thetaSite_step hM),
              siteTimeReflect_involutive (thetaSite_involutive hM)])
        (hF_cont a i).measurable (continuous_exists_abs_bound (hF_cont a i)) (hF_dep a ha i)
    exact nonneg_of_mul_nonneg_right hnn hZpos
  have h_cs : ∀ a b, a ≤ M → b ≤ M → f (a + b) ^ 2 ≤ f (2 * a) * f (2 * b) := by
    intro a b ha hb
    have hfin := integral_piHaar_reflection_finset_cs
      isSitePosLink isSiteNegLink isSitePosLink_disj
      (siteReflect3Sigma hM) siteReflect3Psi siteReflect3Psi_mp
      (thetaLinkSite hM) (thetaLinkSite_bdry hM) (thetaLinkSite_pos hM)
      (Finset.univ : Finset (Fin 4)) (F a) (F b)
      (fun i _ => (hF_cont a i).measurable) (fun i _ => (hF_cont b i).measurable)
      (fun i _ => continuous_exists_abs_bound (hF_cont a i))
      (fun i _ => continuous_exists_abs_bound (hF_cont b i))
      (fun i _ => hF_dep a ha i) (fun i _ => hF_dep b hb i)
    have h1 := hZf a b ha hb
    have h2 := hZf a a ha ha
    have h3 := hZf b b hb hb
    rw [show a + a = 2 * a by omega] at h2
    rw [show b + b = 2 * b by omega] at h3
    change (∑ i : Fin 4, ∫ U, F a i U * F b i (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M)) ^ 2 ≤
        (∑ i : Fin 4, ∫ U, F a i U * F a i (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M)) *
        (∑ i : Fin 4, ∫ U, F b i U * F b i (thetaLinkSite hM U) ∂configHaar4 (2 * m) (2 * M)) at hfin
    rw [← h1, ← h2, ← h3] at hfin
    have hZsq : 0 < Z ^ 2 := sq_pos_of_pos hZpos
    have hrew : (Z * f (a + b)) ^ 2 = Z ^ 2 * f (a + b) ^ 2 := by ring
    have hrew2 : (Z * f (2 * a)) * (Z * f (2 * b)) = Z ^ 2 * (f (2 * a) * f (2 * b)) := by ring
    rw [hrew, hrew2] at hfin
    exact le_of_mul_le_mul_left hfin hZsq
  have hf0 : f 0 = 1 := by
    dsimp only [f]
    have hfun : rectWilsonLoop4 (L := 2 * m) (T := 2 * M) R 0 = fun _ => 1 :=
      funext (rectWilsonLoop4_zero_right R)
    rw [hfun, wilsonExpect4_const_one]
  refine ⟨h_even_nn M le_rfl, ?_⟩
  have hbound := log_convex_even_odd_bound hM h_even_nn h_cs T' hT'
  simpa [hf0, f] using hbound

end Step1a

section Step1b

def su2Mat (g : SU2) : Matrix (Fin 2) (Fin 2) ℂ
  | 0, 0 => ⟨g.1 0, g.1 1⟩
  | 0, 1 => ⟨g.1 2, g.1 3⟩
  | 1, 0 => ⟨-g.1 2, g.1 3⟩
  | 1, 1 => ⟨g.1 0, -g.1 1⟩

lemma su2Mat_one : su2Mat 1 = 1 := by
  have h1 : ∀ i : Fin 4, (1 : SU2).1 i = SU2.qone i := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [su2Mat, h1, SU2.qone]

lemma su2Mat_mul (p q : SU2) : su2Mat (p * q) = su2Mat p * su2Mat q := by
  have hmul : ∀ i : Fin 4, (p * q).1 i = SU2.qmul p.1 q.1 i := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [su2Mat, hmul, Matrix.mul_apply, Fin.sum_univ_two, SU2.qmul] <;> ring

lemma su2Mat_inv (g : SU2) : su2Mat g⁻¹ = (su2Mat g)ᴴ := by
  have hinv : ∀ i : Fin 4, g⁻¹.1 i = SU2.qconj g.1 i := fun _ => rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;>
    simp [su2Mat, hinv, Matrix.conjTranspose_apply, SU2.qconj]

lemma su2Mat_trace (g : SU2) :
    Matrix.trace (su2Mat g) = ((2 * SU2.normTrace g : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, su2Mat, SU2.normTrace]; ring
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, su2Mat]

lemma su2Mat_frobenius_sq (g : SU2) :
    ∑ a : Fin 2, ∑ b : Fin 2, ‖su2Mat g a b‖ ^ 2 = 2 := by
  have hnorm : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp_rw [Fin.sum_univ_two, hnorm, su2Mat]
  have hg := g.2
  linarith

lemma continuous_su2Mat_entry (a b : Fin 2) : Continuous (fun g : SU2 => su2Mat g a b) := by
  have hmk : ∀ f g : SU2 → ℝ, Continuous f → Continuous g →
      Continuous (fun x : SU2 => (⟨f x, g x⟩ : ℂ)) := fun f g hf hg => by
    have heq : (fun x : SU2 => (⟨f x, g x⟩ : ℂ)) =
        fun x => (f x : ℂ) + (g x : ℂ) * Complex.I := by
      funext x; apply Complex.ext <;> simp
    rw [heq]
    exact (Complex.continuous_ofReal.comp hf).add
      ((Complex.continuous_ofReal.comp hg).mul continuous_const)
  fin_cases a <;> fin_cases b
  · exact hmk _ _ (continuous_su2_coord 0) (continuous_su2_coord 1)
  · exact hmk _ _ (continuous_su2_coord 2) (continuous_su2_coord 3)
  · exact hmk _ _ (continuous_su2_coord 2).neg (continuous_su2_coord 3)
  · exact hmk _ _ (continuous_su2_coord 0) (continuous_su2_coord 1).neg

lemma polyakovHol4_eq_half_mul_inv {L M : ℕ} [NeZero L] (hM : 1 ≤ M) [NeZero (2 * M)]
    (U : Config4 L (2 * M)) (x0 : Fin L) :
    polyakovHol4 U (x0, 0, 0) =
      vertLineHol4 U x0 0 M * (vertLineHol4 (thetaLinkSite hM U) x0 0 M)⁻¹ := by
  have hadd := vertLineHol4_add U x0 0 M M
  rw [show M + M = 2 * M by omega] at hadd
  rw [← vertLineHol4_full_eq_polyakovHol4, hadd, vertLineHol4_thetaLinkSite hM, inv_inv]
  have hMeq : finSuccMod^[M] (0 : Fin (2 * M)) = intModFin (2 * M) (-(M : ℤ)) := by
    rw [finSuccMod_iterate_zero]
    apply Fin.ext
    simp only [intModFin]
    have h1 : ((M : ℤ) % ((2 * M : ℕ) : ℤ)) = (M : ℤ) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have h2 : (-(M : ℤ)) % ((2 * M : ℕ) : ℤ) = (M : ℤ) := by
      have hrew : -(M : ℤ) = ((2 * M : ℕ) : ℤ) * (-1) + (M : ℤ) := by push_cast; ring
      rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [h1, h2]
  rw [hMeq]

lemma complex_finset_cs {ι : Type*} (s : Finset ι) (u v : ι → ℂ) :
    ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤ (∑ i ∈ s, ‖u i‖ ^ 2) * (∑ i ∈ s, ‖v i‖ ^ 2) := by
  have htri : ‖∑ i ∈ s, u i * v i‖ ≤ ∑ i ∈ s, ‖u i‖ * ‖v i‖ := by
    calc
      ‖∑ i ∈ s, u i * v i‖ ≤ ∑ i ∈ s, ‖u i * v i‖ := norm_sum_le s _
      _ = ∑ i ∈ s, ‖u i‖ * ‖v i‖ := Finset.sum_congr rfl fun i _ => norm_mul _ _
  have hsq : ‖∑ i ∈ s, u i * v i‖ ^ 2 ≤ (∑ i ∈ s, ‖u i‖ * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖u i‖) (fun i => ‖v i‖))

theorem wilson4D_wrapping_le_four_polyakov (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (R : ℕ) :
    0 ≤ wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ∧
    wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ≤
      4 * wilsonExpect4 (2 * m) (2 * M) β
        (fun U => polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) := by
  refine ⟨(wilson4D_rect_loop_pow_le_wrapping m M hm hM β R (2 * M) le_rfl).1, ?_⟩
  let Z := wilsonPartition4 (2 * m) (2 * M) β
  have hZpos : 0 < Z := wilsonPartition4_pos (2 * m) (2 * M) β
  let tri := reflectionTriEquiv isSitePosLink isSiteNegLink isSitePosLink_disj
    (siteReflect3Sigma (L := 2 * m) hM) siteReflect3Psi
  let B := { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink e ∧ ¬isSiteNegLink e }
  let P := { e : Link4 (2 * m) (2 * M) // isSitePosLink e }
  let V0 : Config4 (2 * m) (2 * M) → SU2 := fun U => vertLineHol4 U 0 0 M
  let VR : Config4 (2 * m) (2 * M) → SU2 := fun U => vertLineHol4 U (finSuccMod^[R] 0) 0 M
  let H : Config4 (2 * m) (2 * M) → SU2 := fun U => horizLineHol4 U 0 0 R
  let Φ : Fin 2 → Fin 2 → Fin 2 → Fin 2 → Config4 (2 * m) (2 * M) → ℂ :=
    fun a b k n U =>
      su2Mat (VR U) b k * star (su2Mat (V0 U) a n) *
        ((Real.exp (wilsonAction4SitePos β U) : ℝ) : ℂ)
  let ψ : (B → SU2) → Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℂ :=
    fun u0 a b k n =>
      ∫ p, Φ a b k n (tri.symm (u0, (p, fun _ => 1))) ∂piHaar P
  have hH_cont : Continuous H := continuous_wilsonLoopHol4 _ _
  have hV0_cont : Continuous V0 := continuous_wilsonLoopHol4 _ _
  have hVR_cont : Continuous VR := continuous_wilsonLoopHol4 _ _
  have hΦ_cont : ∀ a b k n, Continuous (Φ a b k n) := fun a b k n =>
    (((continuous_su2Mat_entry b k).comp hVR_cont).mul
      (continuous_star.comp ((continuous_su2Mat_entry a n).comp hV0_cont))).mul
      (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_wilsonAction4SitePos β)))
  have hΦ_dep : ∀ a b k n U V, (∀ e, ¬isSiteNegLink e → U e = V e) →
      Φ a b k n U = Φ a b k n V := fun a b k n U V hUV => by
    dsimp only [Φ, V0, VR]
    have h0M : (0 : Fin (2 * M)).val + M ≤ M := by simp
    rw [vertLineHol4_dep_nonNeg _ h0M U V hUV,
      vertLineHol4_dep_nonNeg _ h0M U V hUV,
      wilsonAction4SitePos_dep hM β U V hUV]
  have hH_bdry : ∀ U V, (∀ e, ¬isSitePosLink e → ¬isSiteNegLink e → U e = V e) → H U = H V := by
    intro U V hUV
    dsimp only [H]
    unfold horizLineHol4
    suffices ∀ (x0 : Fin (2 * m)) (r : ℕ),
        wilsonLoopHol4 U (x0, 0, 0, 0) (List.replicate r (0, true)) =
        wilsonLoopHol4 V (x0, 0, 0, 0) (List.replicate r (0, true)) from this 0 R
    intro x0 r
    induction r generalizing x0 with
    | zero => rfl
    | succ r ih =>
      simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
      have hnp : ¬isSitePosLink (((x0, 0, 0, 0) : Site4 (2 * m) (2 * M)), (0 : Fin 4)) := by
        unfold isSitePosLink; simp
      have hnn : ¬isSiteNegLink (((x0, 0, 0, 0) : Site4 (2 * m) (2 * M)), (0 : Fin 4)) := by
        unfold isSiteNegLink; simp
      rw [hUV _ hnp hnn, ih (finSuccMod x0)]
  have hth_cont : Continuous (thetaLinkSite (L := 2 * m) hM) := by
    refine continuous_pi fun ⟨x, μ⟩ => ?_
    unfold thetaLinkSite linkTimeReflect
    by_cases hμ : μ.val < 3
    · simp only [hμ, ↓reduceIte]; exact continuous_apply _
    · simp only [hμ, ↓reduceIte]; exact (continuous_apply _).inv

  have hId1 : 2 * ∫ U, rectWilsonLoop4 R (2 * M) U * wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) =
      ∫ u0, ∑ k : Fin 2, ∑ n : Fin 2,
        ‖∑ a : Fin 2, ∑ b : Fin 2,
          su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n‖ ^ 2 ∂piHaar B := by
    apply Complex.ofReal_injective
    have hR_cast : ((∫ u0, ∑ k : Fin 2, ∑ n : Fin 2,
        ‖∑ a : Fin 2, ∑ b : Fin 2,
          su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n‖ ^ 2
        ∂piHaar B : ℝ) : ℂ) =
        ∫ u0, ((∑ k : Fin 2, ∑ n : Fin 2,
          ‖∑ a : Fin 2, ∑ b : Fin 2,
            su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n‖ ^ 2 : ℝ) : ℂ)
          ∂piHaar B := (integral_ofReal).symm
    rw [hR_cast]
    have hL_cast : ((2 * ∫ U, rectWilsonLoop4 R (2 * M) U * wilsonWeight4 β U
        ∂configHaar4 (2 * m) (2 * M) : ℝ) : ℂ) =
        ∫ U, ((2 * (rectWilsonLoop4 R (2 * M) U * wilsonWeight4 β U) : ℝ) : ℂ)
          ∂configHaar4 (2 * m) (2 * M) := by
      rw [← integral_const_mul]
      exact (integral_ofReal).symm
    rw [hL_cast]
    have hpt1 : ∀ U : Config4 (2 * m) (2 * M),
        ((2 * (rectWilsonLoop4 R (2 * M) U * wilsonWeight4 β U) : ℝ) : ℂ) =
        ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
          (su2Mat (H U) p.1 p.2.1 * star (su2Mat (H U) p.2.2.1 p.2.2.2.1)) *
          Φ p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2 U *
          star (Φ p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 (thetaLinkSite hM U)) := by
      intro U
      rw [rectWilsonLoop4_full_wrap]
      have htr : ((2 * SU2.normTrace ((polyakovHol4 U (0, 0, 0))⁻¹ * H U *
          polyakovHol4 U (finSuccMod^[R] 0, 0, 0) * (H U)⁻¹) : ℝ) : ℂ) =
          Matrix.trace (su2Mat (H U) * su2Mat (VR U) * (su2Mat (VR (thetaLinkSite hM U)))ᴴ *
            (su2Mat (H U))ᴴ * su2Mat (V0 (thetaLinkSite hM U)) * (su2Mat (V0 U))ᴴ) := by
        rw [← su2Mat_trace, polyakovHol4_eq_half_mul_inv hM U 0,
          polyakovHol4_eq_half_mul_inv hM U (finSuccMod^[R] 0)]
        have hmul : (V0 U * (V0 (thetaLinkSite hM U))⁻¹)⁻¹ * H U *
            (VR U * (VR (thetaLinkSite hM U))⁻¹) * (H U)⁻¹ =
            (V0 (thetaLinkSite hM U) * (V0 U)⁻¹) *
            (H U * VR U * (VR (thetaLinkSite hM U))⁻¹ * (H U)⁻¹) := by group
        rw [hmul, su2Mat_mul, Matrix.trace_mul_comm]
        simp only [su2Mat_mul, su2Mat_inv, Matrix.mul_assoc]
      have hwt : ((wilsonWeight4 β U : ℝ) : ℂ) =
          ((Real.exp (wilsonAction4SitePos β U) : ℝ) : ℂ) *
          star ((Real.exp (wilsonAction4SitePos β (thetaLinkSite hM U)) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add,
          ← wilsonAction4_eq_sitePos_add_reflect hM β U]
        rfl
      have hLHS : ((2 * (SU2.normTrace ((polyakovHol4 U (0, 0, 0))⁻¹ * H U *
            polyakovHol4 U (finSuccMod^[R] 0, 0, 0) * (H U)⁻¹) * wilsonWeight4 β U) : ℝ) : ℂ) =
          Matrix.trace (su2Mat (H U) * su2Mat (VR U) * (su2Mat (VR (thetaLinkSite hM U)))ᴴ *
            (su2Mat (H U))ᴴ * su2Mat (V0 (thetaLinkSite hM U)) * (su2Mat (V0 U))ᴴ) *
            ((wilsonWeight4 β U : ℝ) : ℂ) := by
        rw [← mul_assoc, Complex.ofReal_mul, htr]
      rw [hLHS, hwt]
      simp only [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Φ, star_mul', star_star]
      ring
    simp_rw [hpt1]
    rw [integral_finsetSum Finset.univ fun p _ => by
      have hc : Continuous (fun U : Config4 (2 * m) (2 * M) =>
          (su2Mat (H U) p.1 p.2.1 * star (su2Mat (H U) p.2.2.1 p.2.2.2.1)) *
          Φ p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2 U *
          star (Φ p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 (thetaLinkSite hM U))) :=
        ((((continuous_su2Mat_entry p.1 p.2.1).comp hH_cont).mul
          (continuous_star.comp ((continuous_su2Mat_entry p.2.2.1 p.2.2.2.1).comp hH_cont))).mul
          (hΦ_cont _ _ _ _)).mul
          (continuous_star.comp ((hΦ_cont _ _ _ _).comp hth_cont))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm_dis : ∀ p : Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2 × Fin 2,
        ∫ U, (su2Mat (H U) p.1 p.2.1 * star (su2Mat (H U) p.2.2.1 p.2.2.2.1)) *
            Φ p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2 U *
            star (Φ p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 (thetaLinkSite hM U))
          ∂configHaar4 (2 * m) (2 * M) =
        ∫ u0, (su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) p.1 p.2.1 *
              star (su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) p.2.2.1 p.2.2.2.1)) *
            ψ u0 p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2 *
            star (ψ u0 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) ∂piHaar B := by
      intro p
      have hHb_cont : Continuous (fun U : Config4 (2 * m) (2 * M) =>
          su2Mat (H U) p.1 p.2.1 * star (su2Mat (H U) p.2.2.1 p.2.2.2.1)) :=
        ((continuous_su2Mat_entry p.1 p.2.1).comp hH_cont).mul
          (continuous_star.comp ((continuous_su2Mat_entry p.2.2.1 p.2.2.2.1).comp hH_cont))
      have hHb_dep : ∀ U V, (∀ e, ¬isSitePosLink e → ¬isSiteNegLink e → U e = V e) →
          su2Mat (H U) p.1 p.2.1 * star (su2Mat (H U) p.2.2.1 p.2.2.2.1) =
          su2Mat (H V) p.1 p.2.1 * star (su2Mat (H V) p.2.2.1 p.2.2.2.1) := fun U V hUV => by
        rw [hH_bdry U V hUV]
      exact integral_piHaar_reflection_pair_complex_bdry
        isSitePosLink isSiteNegLink isSitePosLink_disj
        (siteReflect3Sigma hM) siteReflect3Psi siteReflect3Psi_mp
        (thetaLinkSite hM) (thetaLinkSite_bdry hM) (thetaLinkSite_pos hM)
        hHb_cont.measurable (hΦ_cont _ _ _ _).measurable (hΦ_cont _ _ _ _).measurable
        (continuous_exists_norm_bound hHb_cont)
        (continuous_exists_norm_bound (hΦ_cont _ _ _ _))
        (continuous_exists_norm_bound (hΦ_cont _ _ _ _))
        hHb_dep (hΦ_dep _ _ _ _) (hΦ_dep _ _ _ _)
    simp_rw [hterm_dis]
    have hψ_sm : ∀ a b k n, StronglyMeasurable (fun u0 : B → SU2 => ψ u0 a b k n) := fun a b k n => by
      have hm : Measurable (fun bp : (B → SU2) × (P → SU2) =>
          Φ a b k n (tri.symm (bp.1, (bp.2, fun _ => 1)))) :=
        (hΦ_cont a b k n).measurable.comp
          (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      exact hm.stronglyMeasurable.integral_prod_right'
    have hψ_bd : ∀ a b k n, ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, ‖ψ u0 a b k n‖ ≤ C := fun a b k n => by
      obtain ⟨C, hC⟩ := continuous_exists_norm_bound (hΦ_cont a b k n)
      have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC (fun _ => 1))
      refine ⟨C, hCnn, fun u0 => ?_⟩
      have hn : ‖ψ u0 a b k n‖ ≤ ∫ _p : P → SU2, C ∂piHaar P :=
        norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ fun p => hC _)
      simpa using hn
    rw [← integral_finsetSum Finset.univ fun p _ => by
      have hHb_sm : StronglyMeasurable (fun u0 : B → SU2 =>
          su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) p.1 p.2.1 *
          star (su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) p.2.2.1 p.2.2.2.1)) := by
        have hmH : Measurable (fun u0 : B → SU2 => H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) :=
          hH_cont.measurable.comp (tri.symm.measurable.comp
            (measurable_id.prodMk (measurable_const.prodMk measurable_const)))
        exact (((continuous_su2Mat_entry _ _).measurable.comp hmH).mul
          (continuous_star.measurable.comp ((continuous_su2Mat_entry _ _).measurable.comp hmH))).stronglyMeasurable
      obtain ⟨C1, hC1nn, hC1⟩ := hψ_bd p.1 p.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      obtain ⟨C2, _, hC2⟩ := hψ_bd p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
      obtain ⟨CH, hCH⟩ := continuous_exists_norm_bound
        (((continuous_su2Mat_entry p.1 p.2.1).comp hH_cont).mul
          (continuous_star.comp ((continuous_su2Mat_entry p.2.2.1 p.2.2.2.1).comp hH_cont)))
      have hCHnn : 0 ≤ CH := (norm_nonneg _).trans (hCH (fun _ => 1))
      refine Integrable.of_bound
        ((hHb_sm.mul (hψ_sm _ _ _ _)).mul (continuous_star.comp_stronglyMeasurable (hψ_sm _ _ _ _))).aestronglyMeasurable
        (CH * C1 * C2) (ae_of_all _ fun u0 => ?_)
      rw [norm_mul, norm_mul, norm_star]
      exact mul_le_mul (mul_le_mul (hCH _) (hC1 u0) (norm_nonneg _) hCHnn) (hC2 u0)
        (norm_nonneg _) (mul_nonneg hCHnn hC1nn)]
    refine integral_congr_ae (ae_of_all _ fun u0 => ?_)
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_sum, hnorm_sq, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, star_add, star_mul']
    ring

  have hId2 : 4 * ∫ U, (polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) *
        wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) =
      ∫ u0, ∑ k : Fin 2, ∑ n : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, ‖ψ u0 a b k n‖ ^ 2 ∂piHaar B := by
    apply Complex.ofReal_injective
    have hR_cast : ((∫ u0, ∑ k : Fin 2, ∑ n : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
        ‖ψ u0 a b k n‖ ^ 2 ∂piHaar B : ℝ) : ℂ) =
        ∫ u0, ((∑ k : Fin 2, ∑ n : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2,
          ‖ψ u0 a b k n‖ ^ 2 : ℝ) : ℂ) ∂piHaar B := (integral_ofReal).symm
    rw [hR_cast]
    have hL_cast : ((4 * ∫ U, (polyakovLoop4 U (0, 0, 0) *
        polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) * wilsonWeight4 β U
        ∂configHaar4 (2 * m) (2 * M) : ℝ) : ℂ) =
        ∫ U, ((4 * ((polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) *
            wilsonWeight4 β U) : ℝ) : ℂ) ∂configHaar4 (2 * m) (2 * M) := by
      rw [← integral_const_mul]
      exact (integral_ofReal).symm
    rw [hL_cast]
    have hpt2 : ∀ U : Config4 (2 * m) (2 * M),
        ((4 * ((polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) *
            wilsonWeight4 β U) : ℝ) : ℂ) =
        ∑ p : Fin 2 × Fin 2 × Fin 2 × Fin 2,
          Φ p.2.2.1 p.2.2.2 p.1 p.2.1 U * star (Φ p.2.2.1 p.2.2.2 p.1 p.2.1 (thetaLinkSite hM U)) := by
      intro U
      have hP0 : ((2 * polyakovLoop4 U (0, 0, 0) : ℝ) : ℂ) =
          Matrix.trace (su2Mat (V0 (thetaLinkSite hM U)) * (su2Mat (V0 U))ᴴ) := by
        unfold polyakovLoop4
        rw [← SU2.normTrace_inv, ← su2Mat_trace, polyakovHol4_eq_half_mul_inv hM U 0]
        have hinv : (V0 U * (V0 (thetaLinkSite hM U))⁻¹)⁻¹ = V0 (thetaLinkSite hM U) * (V0 U)⁻¹ := by
          group
        rw [hinv, su2Mat_mul, su2Mat_inv]
      have hPR : ((2 * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0) : ℝ) : ℂ) =
          Matrix.trace (su2Mat (VR U) * (su2Mat (VR (thetaLinkSite hM U)))ᴴ) := by
        unfold polyakovLoop4
        rw [← su2Mat_trace, polyakovHol4_eq_half_mul_inv hM U (finSuccMod^[R] 0),
          su2Mat_mul, su2Mat_inv]
      have hwt : ((wilsonWeight4 β U : ℝ) : ℂ) =
          ((Real.exp (wilsonAction4SitePos β U) : ℝ) : ℂ) *
          star ((Real.exp (wilsonAction4SitePos β (thetaLinkSite hM U)) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add,
          ← wilsonAction4_eq_sitePos_add_reflect hM β U]
        rfl
      have hLHS : ((4 * ((polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) *
            wilsonWeight4 β U) : ℝ) : ℂ) =
          ((2 * polyakovLoop4 U (0, 0, 0) : ℝ) : ℂ) *
          ((2 * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0) : ℝ) : ℂ) *
          ((wilsonWeight4 β U : ℝ) : ℂ) := by
        push_cast; ring
      rw [hLHS, hP0, hPR, hwt]
      simp only [Fintype.sum_prod_type]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, Φ, star_mul', star_star]
      ring
    simp_rw [hpt2]
    rw [integral_finsetSum Finset.univ fun p _ => by
      have hc : Continuous (fun U : Config4 (2 * m) (2 * M) =>
          Φ p.2.2.1 p.2.2.2 p.1 p.2.1 U * star (Φ p.2.2.1 p.2.2.2 p.1 p.2.1 (thetaLinkSite hM U))) :=
        (hΦ_cont _ _ _ _).mul (continuous_star.comp ((hΦ_cont _ _ _ _).comp hth_cont))
      exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
    have hterm_dis : ∀ p : Fin 2 × Fin 2 × Fin 2 × Fin 2,
        ∫ U, Φ p.2.2.1 p.2.2.2 p.1 p.2.1 U *
            star (Φ p.2.2.1 p.2.2.2 p.1 p.2.1 (thetaLinkSite hM U))
          ∂configHaar4 (2 * m) (2 * M) =
        ∫ u0, ψ u0 p.2.2.1 p.2.2.2 p.1 p.2.1 * star (ψ u0 p.2.2.1 p.2.2.2 p.1 p.2.1) ∂piHaar B :=
      fun p => integral_piHaar_reflection_pair_complex
        isSitePosLink isSiteNegLink isSitePosLink_disj
        (siteReflect3Sigma hM) siteReflect3Psi siteReflect3Psi_mp
        (thetaLinkSite hM) (thetaLinkSite_bdry hM) (thetaLinkSite_pos hM)
        (hΦ_cont _ _ _ _).measurable (hΦ_cont _ _ _ _).measurable
        (continuous_exists_norm_bound (hΦ_cont _ _ _ _))
        (continuous_exists_norm_bound (hΦ_cont _ _ _ _))
        (hΦ_dep _ _ _ _) (hΦ_dep _ _ _ _)
    simp_rw [hterm_dis]
    have hψ_sm : ∀ a b k n, StronglyMeasurable (fun u0 : B → SU2 => ψ u0 a b k n) := fun a b k n => by
      have hm : Measurable (fun bp : (B → SU2) × (P → SU2) =>
          Φ a b k n (tri.symm (bp.1, (bp.2, fun _ => 1)))) :=
        (hΦ_cont a b k n).measurable.comp
          (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
      exact hm.stronglyMeasurable.integral_prod_right'
    have hψ_bd : ∀ a b k n, ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, ‖ψ u0 a b k n‖ ≤ C := fun a b k n => by
      obtain ⟨C, hC⟩ := continuous_exists_norm_bound (hΦ_cont a b k n)
      have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC (fun _ => 1))
      refine ⟨C, hCnn, fun u0 => ?_⟩
      have hn : ‖ψ u0 a b k n‖ ≤ ∫ _p : P → SU2, C ∂piHaar P :=
        norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ fun p => hC _)
      simpa using hn
    rw [← integral_finsetSum Finset.univ fun p _ => by
      obtain ⟨C, hCnn, hC⟩ := hψ_bd p.2.2.1 p.2.2.2 p.1 p.2.1
      refine Integrable.of_bound
        ((hψ_sm _ _ _ _).mul (continuous_star.comp_stronglyMeasurable (hψ_sm _ _ _ _))).aestronglyMeasurable
        (C * C) (ae_of_all _ fun u0 => ?_)
      rw [norm_mul, norm_star]
      exact mul_le_mul (hC u0) (hC u0) (norm_nonneg _) hCnn]
    refine integral_congr_ae (ae_of_all _ fun u0 => ?_)
    have hnorm_sq : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := fun z => by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_sum, hnorm_sq, Fintype.sum_prod_type]

  have hψ_sm : ∀ a b k n, StronglyMeasurable (fun u0 : B → SU2 => ψ u0 a b k n) := fun a b k n => by
    have hm : Measurable (fun bp : (B → SU2) × (P → SU2) =>
        Φ a b k n (tri.symm (bp.1, (bp.2, fun _ => 1)))) :=
      (hΦ_cont a b k n).measurable.comp
        (tri.symm.measurable.comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))
    exact hm.stronglyMeasurable.integral_prod_right'
  have hψ_bd : ∀ a b k n, ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, ‖ψ u0 a b k n‖ ≤ C := fun a b k n => by
    obtain ⟨C, hC⟩ := continuous_exists_norm_bound (hΦ_cont a b k n)
    have hCnn : 0 ≤ C := (norm_nonneg _).trans (hC (fun _ => 1))
    refine ⟨C, hCnn, fun u0 => ?_⟩
    have hn : ‖ψ u0 a b k n‖ ≤ ∫ _p : P → SU2, C ∂piHaar P :=
      norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ fun p => hC _)
    simpa using hn
  have hpt_le : ∀ u0 : B → SU2,
      (∑ k : Fin 2, ∑ n : Fin 2,
        ‖∑ a : Fin 2, ∑ b : Fin 2,
          su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n‖ ^ 2) ≤
      2 * (∑ k : Fin 2, ∑ n : Fin 2, ∑ a : Fin 2, ∑ b : Fin 2, ‖ψ u0 a b k n‖ ^ 2) := by
    intro u0
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    have hcs := complex_finset_cs (Finset.univ : Finset (Fin 2 × Fin 2))
      (fun ab => su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) ab.1 ab.2)
      (fun ab => ψ u0 ab.1 ab.2 k n)
    simp only [Fintype.sum_prod_type] at hcs
    rwa [su2Mat_frobenius_sq] at hcs
  have hintL : Integrable (fun u0 : B → SU2 => ∑ k : Fin 2, ∑ n : Fin 2,
      ‖∑ a : Fin 2, ∑ b : Fin 2,
        su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n‖ ^ 2) (piHaar B) := by
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun n _ => ?_
    have hH_sm : ∀ a b, StronglyMeasurable (fun u0 : B → SU2 =>
        su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b) := fun a b =>
      ((continuous_su2Mat_entry a b).measurable.comp (hH_cont.measurable.comp
        (tri.symm.measurable.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))))).stronglyMeasurable
    have hsum_sm : StronglyMeasurable (fun u0 : B → SU2 =>
        ∑ a : Fin 2, ∑ b : Fin 2,
          su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n) :=
      Finset.stronglyMeasurable_fun_sum _ fun a _ =>
        Finset.stronglyMeasurable_fun_sum _ fun b _ => (hH_sm a b).mul (hψ_sm a b k n)
    have hnorm_sm : StronglyMeasurable (fun u0 : B → SU2 =>
        ‖∑ a : Fin 2, ∑ b : Fin 2,
          su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) a b * ψ u0 a b k n‖ ^ 2) :=
      (continuous_pow 2).comp_stronglyMeasurable hsum_sm.norm
    obtain ⟨C, hCnn, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ a b u0, ‖ψ u0 a b k n‖ ≤ C := by
      obtain ⟨C00, _, h00⟩ := hψ_bd 0 0 k n
      obtain ⟨C01, _, h01⟩ := hψ_bd 0 1 k n
      obtain ⟨C10, _, h10⟩ := hψ_bd 1 0 k n
      obtain ⟨C11, _, h11⟩ := hψ_bd 1 1 k n
      refine ⟨max (max C00 C01) (max C10 C11) + 1, by
        have := (norm_nonneg (ψ (fun _ => 1) 0 0 k n)).trans (h00 _)
        linarith [le_max_left C00 C01, le_max_left (max C00 C01) (max C10 C11)], fun a b u0 => ?_⟩
      fin_cases a <;> fin_cases b
      · exact (h00 u0).trans (by linarith [le_max_left C00 C01, le_max_left (max C00 C01) (max C10 C11)])
      · exact (h01 u0).trans (by linarith [le_max_right C00 C01, le_max_left (max C00 C01) (max C10 C11)])
      · exact (h10 u0).trans (by linarith [le_max_left C10 C11, le_max_right (max C00 C01) (max C10 C11)])
      · exact (h11 u0).trans (by linarith [le_max_right C10 C11, le_max_right (max C00 C01) (max C10 C11)])
    refine Integrable.of_bound hnorm_sm.aestronglyMeasurable (8 * C ^ 2) (ae_of_all _ fun u0 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hcs := complex_finset_cs (Finset.univ : Finset (Fin 2 × Fin 2))
      (fun ab => su2Mat (H (tri.symm (u0, (fun _ => 1, fun _ => 1)))) ab.1 ab.2)
      (fun ab => ψ u0 ab.1 ab.2 k n)
    simp only [Fintype.sum_prod_type] at hcs
    rw [su2Mat_frobenius_sq] at hcs
    have hsumC : ∑ a : Fin 2, ∑ b : Fin 2, ‖ψ u0 a b k n‖ ^ 2 ≤ 4 * C ^ 2 := by
      have hle : ∀ a b : Fin 2, ‖ψ u0 a b k n‖ ^ 2 ≤ C ^ 2 := fun a b =>
        pow_le_pow_left₀ (norm_nonneg _) (hC a b u0) 2
      simp only [Fin.sum_univ_two]
      linarith [hle 0 0, hle 0 1, hle 1 0, hle 1 1]
    linarith
  have hintR : Integrable (fun u0 : B → SU2 => 2 * ∑ k : Fin 2, ∑ n : Fin 2,
      ∑ a : Fin 2, ∑ b : Fin 2, ‖ψ u0 a b k n‖ ^ 2) (piHaar B) := by
    refine Integrable.const_mul ?_ 2
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun n _ =>
      integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    obtain ⟨C, hCnn, hC⟩ := hψ_bd a b k n
    refine Integrable.of_bound ((continuous_pow 2).comp_stronglyMeasurable (hψ_sm a b k n).norm).aestronglyMeasurable
      (C ^ 2) (ae_of_all _ fun u0 => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC u0) 2
  have hmono := integral_mono hintL hintR hpt_le
  rw [integral_const_mul, ← hId1, ← hId2] at hmono
  unfold wilsonExpect4
  have hinv_nn : 0 ≤ Z⁻¹ := inv_nonneg.mpr hZpos.le
  have hmul := mul_le_mul_of_nonneg_left hmono hinv_nn
  change Z⁻¹ * (2 * ∫ U, rectWilsonLoop4 R (2 * M) U * wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M)) ≤
      Z⁻¹ * (2 * (4 * ∫ U, (polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) *
        wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M))) at hmul
  linarith

end Step1b

section Step2

theorem wilson4D_polyakov_nonneg (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (R : ℕ) :
    0 ≤ wilsonExpect4 (2 * m) (2 * M) β
      (fun U => polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) := by
  have ⟨h1, h2⟩ := wilson4D_wrapping_le_four_polyakov m M hm hM β R
  linarith

def space0Shift4 {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) (U : Config4 L T) : Config4 L T :=
  fun e => U ((intModFin L ((e.1.1.val : ℤ) + k), e.1.2.1, e.1.2.2.1, e.1.2.2.2), e.2)

def space0ShiftSite {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) : Site4 L T ≃ Site4 L T where
  toFun x := (intModFin L ((x.1.val : ℤ) + k), x.2.1, x.2.2.1, x.2.2.2)
  invFun x := (intModFin L ((x.1.val : ℤ) + (-k)), x.2.1, x.2.2.1, x.2.2.2)
  left_inv := fun ⟨x0, x1, x2, t⟩ => by
    dsimp only
    rw [intModFin_add_intModFin]
    have h : (x0.val : ℤ) + k + -k = (x0.val : ℤ) := by ring
    rw [h, intModFin_natCast_of_lt x0.isLt]
  right_inv := fun ⟨x0, x1, x2, t⟩ => by
    dsimp only
    rw [intModFin_add_intModFin]
    have h : (x0.val : ℤ) + -k + k = (x0.val : ℤ) := by ring
    rw [h, intModFin_natCast_of_lt x0.isLt]

def space0ShiftLink {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) : Link4 L T ≃ Link4 L T where
  toFun e := (space0ShiftSite k e.1, e.2)
  invFun e := ((space0ShiftSite k).symm e.1, e.2)
  left_inv := fun ⟨x, _⟩ => Prod.ext ((space0ShiftSite k).left_inv x) rfl
  right_inv := fun ⟨x, _⟩ => Prod.ext ((space0ShiftSite k).right_inv x) rfl

lemma measurePreserving_space0Shift4 {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) :
    MeasurePreserving (space0Shift4 (L := L) (T := T) k) (configHaar4 L T) (configHaar4 L T) :=
  measurePreserving_piHaar_perm (space0ShiftLink k)

lemma integral_space0Shift4 {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) (g : Config4 L T → ℝ) :
    ∫ U, g (space0Shift4 k U) ∂configHaar4 L T = ∫ U, g U ∂configHaar4 L T :=
  (measurePreserving_piHaar_perm (space0ShiftLink (L := L) (T := T) k)).integral_comp' g

lemma space0ShiftSite_step {L T : ℕ} [NeZero L] [NeZero T] (k : ℤ) (x : Site4 L T) (μ : Fin 4) :
    space0ShiftSite k (stepSite4 x μ) = stepSite4 (space0ShiftSite k x) μ := by
  rcases x with ⟨x0, x1, x2, t⟩
  fin_cases μ
  · simp only [space0ShiftSite, Equiv.coe_fn_mk, stepSite4, intModFin_finSuccMod_add]
  · rfl
  · rfl
  · rfl

lemma plaquetteHol4_space0Shift4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℤ) (U : Config4 L T) (x : Site4 L T) (μ ν : Fin 4) :
    plaquetteHol4 (space0Shift4 k U) x μ ν = plaquetteHol4 U (space0ShiftSite k x) μ ν := by
  have heq : ∀ y α, space0Shift4 k U (y, α) = U (space0ShiftSite k y, α) := fun _ _ => rfl
  simp only [plaquetteHol4, heq, space0ShiftSite_step]

lemma wilsonAction4_space0Shift4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℤ) (β : ℝ) (U : Config4 L T) :
    wilsonAction4 β (space0Shift4 k U) = wilsonAction4 β U := by
  unfold wilsonAction4
  congr 1
  simp_rw [plaquetteHol4_space0Shift4]
  exact (space0ShiftSite k).sum_comp
    (fun y => ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U y p.1 p.2))

lemma wilsonPlaneTwistedAction4_single_space0Shift4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℤ) (a : Fin L) (b : Fin T) (β : ℝ) (U : Config4 L T) :
    wilsonPlaneTwistedAction4 (fun q => decide (q = (a, b))) β (space0Shift4 k U) =
      wilsonPlaneTwistedAction4
        (fun q => decide (q = (intModFin L ((a.val : ℤ) + k), b))) β U := by
  rw [wilsonPlaneTwistedAction4_eq_sub, wilsonPlaneTwistedAction4_eq_sub,
    wilsonAction4_space0Shift4]
  congr 1; congr 1
  simp_rw [plaquetteHol4_space0Shift4]
  rw [← (space0ShiftSite k).sum_comp (g := fun y =>
    if decide ((y.1, y.2.2.2) = (intModFin L ((a.val : ℤ) + k), b)) = true then
      SU2.normTrace (plaquetteHol4 U y 0 3) else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hiff : (x.1, x.2.2.2) = (a, b) ↔
      ((space0ShiftSite k x).1, (space0ShiftSite k x).2.2.2) =
        (intModFin L ((a.val : ℤ) + k), b) := by
    simp only [space0ShiftSite, Equiv.coe_fn_mk, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨hx, ht⟩
      refine ⟨?_, ht⟩
      have h1 := congrArg (fun z : Fin L => intModFin L ((z.val : ℤ) + (-k))) hx
      rw [intModFin_add_intModFin, intModFin_add_intModFin] at h1
      have h2 : (x.1.val : ℤ) + k + -k = (x.1.val : ℤ) := by ring
      have h3 : (a.val : ℤ) + k + -k = (a.val : ℤ) := by ring
      rw [h2, h3, intModFin_natCast_of_lt x.1.isLt, intModFin_natCast_of_lt a.isLt] at h1
      exact h1
  simp only [decide_eq_true_eq, hiff]

lemma polyakovLoop4_space0Shift4 {L T : ℕ} [NeZero L] [NeZero T]
    (k : ℤ) (U : Config4 L T) (x0 : Fin L) :
    polyakovLoop4 (space0Shift4 k U) (x0, 0, 0) =
      polyakovLoop4 U (intModFin L ((x0.val : ℤ) + k), 0, 0) := by
  unfold polyakovLoop4
  rw [← vertLineHol4_full_eq_polyakovHol4, ← vertLineHol4_full_eq_polyakovHol4]
  congr 1
  unfold vertLineHol4
  suffices ∀ (n : ℕ) (t : Fin T),
      wilsonLoopHol4 (space0Shift4 k U) (x0, 0, 0, t) (List.replicate n (3, true)) =
      wilsonLoopHol4 U (intModFin L ((x0.val : ℤ) + k), 0, 0, t) (List.replicate n (3, true)) from
    this T 0
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro t
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    rw [ih (finSuccMod t)]
    rfl

lemma polyakovLoop4_thetaLinkSite0 {m T : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero T]
    (U : Config4 (2 * m) T) (x0 : Fin (2 * m)) :
    polyakovLoop4 (thetaLinkSite0 hm U) (x0, 0, 0) =
      polyakovLoop4 U (thetaSite hm x0, 0, 0) := by
  unfold polyakovLoop4
  rw [← vertLineHol4_full_eq_polyakovHol4, ← vertLineHol4_full_eq_polyakovHol4]
  congr 1
  unfold vertLineHol4
  suffices ∀ (n : ℕ) (t : Fin T),
      wilsonLoopHol4 (thetaLinkSite0 hm U) (x0, 0, 0, t) (List.replicate n (3, true)) =
      wilsonLoopHol4 U (thetaSite hm x0, 0, 0, t) (List.replicate n (3, true)) from
    this T 0
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro t
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    rw [ih (finSuccMod t)]
    simp [thetaLinkSite0, linkReflect0, siteReflect0]

lemma continuous_polyakovLoop4 {L T : ℕ} [NeZero L] [NeZero T] (x0 : Fin L) :
    Continuous (fun U : Config4 L T => polyakovLoop4 U (x0, 0, 0)) := by
  have heq : (fun U : Config4 L T => polyakovLoop4 U (x0, 0, 0)) =
      fun U => SU2.normTrace (vertLineHol4 U x0 0 T) := by
    funext U; unfold polyakovLoop4; rw [vertLineHol4_full_eq_polyakovHol4]
  rw [heq]
  exact SU2.continuous_normTrace.comp (continuous_wilsonLoopHol4 _ _)

lemma polyakovLoop4_dep_nonNeg0 {m T : ℕ} [NeZero (2 * m)] [NeZero T]
    {x0 : Fin (2 * m)} (hx : x0.val ≤ m) (U V : Config4 (2 * m) T)
    (hUV : ∀ e, ¬isSiteNegLink0 e → U e = V e) :
    polyakovLoop4 U (x0, 0, 0) = polyakovLoop4 V (x0, 0, 0) := by
  unfold polyakovLoop4
  rw [← vertLineHol4_full_eq_polyakovHol4, ← vertLineHol4_full_eq_polyakovHol4]
  congr 1
  unfold vertLineHol4
  suffices ∀ (n : ℕ) (t : Fin T),
      wilsonLoopHol4 U (x0, 0, 0, t) (List.replicate n (3, true)) =
      wilsonLoopHol4 V (x0, 0, 0, t) (List.replicate n (3, true)) from
    this T 0
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro t
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    have hnn : ¬isSiteNegLink0 (((x0, 0, 0, t) : Site4 (2 * m) T), (3 : Fin 4)) := by
      unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
      · omega
      · exact absurd h0 (by decide)
    rw [hUV _ hnn, ih (finSuccMod t)]

lemma polyakovLoop4_dep_bdry0 {m T : ℕ} [NeZero (2 * m)] [NeZero T]
    {x0 : Fin (2 * m)} (hx : x0.val = 0 ∨ x0.val = m) (U V : Config4 (2 * m) T)
    (hUV : ∀ e, ¬isSitePosLink0 e → ¬isSiteNegLink0 e → U e = V e) :
    polyakovLoop4 U (x0, 0, 0) = polyakovLoop4 V (x0, 0, 0) := by
  unfold polyakovLoop4
  rw [← vertLineHol4_full_eq_polyakovHol4, ← vertLineHol4_full_eq_polyakovHol4]
  congr 1
  unfold vertLineHol4
  suffices ∀ (n : ℕ) (t : Fin T),
      wilsonLoopHol4 U (x0, 0, 0, t) (List.replicate n (3, true)) =
      wilsonLoopHol4 V (x0, 0, 0, t) (List.replicate n (3, true)) from
    this T 0
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro t
    simp only [List.replicate_succ, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte, stepSite4]
    have hnp : ¬isSitePosLink0 (((x0, 0, 0, t) : Site4 (2 * m) T), (3 : Fin 4)) := by
      unfold isSitePosLink0; dsimp only; rintro (⟨_, h1, h2⟩ | ⟨h0, _⟩)
      · omega
      · exact absurd h0 (by decide)
    have hnn : ¬isSiteNegLink0 (((x0, 0, 0, t) : Site4 (2 * m) T), (3 : Fin 4)) := by
      unfold isSiteNegLink0; dsimp only; rintro (⟨_, hgt⟩ | ⟨h0, _⟩)
      · omega
      · exact absurd h0 (by decide)
    rw [hUV _ hnp hnn, ih (finSuccMod t)]

def flip3Slice {L T : ℕ} [NeZero T] (c : Fin L) : Link4 L T → Bool :=
  fun e => decide (e.2 = 3 ∧ e.1.1 = c ∧ e.1.2.2.2 = 0)

lemma polyakovLoop4_flip3Slice {L T : ℕ} [NeZero L] [NeZero T]
    (c x0 : Fin L) (U : Config4 L T) :
    polyakovLoop4 (centerFlipConfig4 (flip3Slice c) U) (x0, 0, 0) =
      (if x0 = c then -1 else 1) * polyakovLoop4 U (x0, 0, 0) := by
  unfold polyakovLoop4
  rw [← vertLineHol4_full_eq_polyakovHol4, ← vertLineHol4_full_eq_polyakovHol4]
  unfold vertLineHol4
  rw [wilsonLoopHol4_centerFlip, SU2.normTrace_centerElem_mul]
  have hpar_pos : ∀ (k : ℕ) (t : Fin T), 0 < t.val → t.val + k ≤ T →
      pathFlipParity4 (flip3Slice c) (x0, 0, 0, t) (List.replicate k (3, true)) = false := by
    intro k
    induction k with
    | zero => intro _ _ _; rfl
    | succ k ih =>
      intro t ht hle
      simp only [List.replicate_succ, pathFlipParity4, stepDir4, ↓reduceIte, stepSite4]
      have ht0 : t ≠ 0 := fun h => by rw [h] at ht; simp at ht
      have hcur : flip3Slice c ((x0, 0, 0, t), (3 : Fin 4)) = false := by
        simp [flip3Slice, ht0]
      rw [hcur, Bool.false_xor]
      by_cases hk0 : k = 0
      · subst hk0; rfl
      · refine ih (finSuccMod t) ?_ ?_
        · change 0 < (t.val + 1) % T
          rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < T)]
          omega
        · change (t.val + 1) % T + k ≤ T
          rw [Nat.mod_eq_of_lt (by omega : t.val + 1 < T)]
          omega
  have hpar : pathFlipParity4 (flip3Slice c) (x0, 0, 0, (0 : Fin T)) (List.replicate T (3, true)) =
      decide (x0 = c) := by
    obtain ⟨t', ht'⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne T)
    have hrep : List.replicate T ((3 : Fin 4), true) = (3, true) :: List.replicate t' (3, true) := by
      rw [ht', List.replicate_succ]
    rw [hrep, pathFlipParity4]
    simp only [stepDir4, ↓reduceIte, stepSite4]
    have h0 : flip3Slice c ((x0, 0, 0, (0 : Fin T)), (3 : Fin 4)) = decide (x0 = c) := by
      simp [flip3Slice]
    rw [h0]
    by_cases ht'0 : t' = 0
    · subst ht'0; simp [pathFlipParity4]
    · have h1pos : 0 < (finSuccMod (0 : Fin T)).val := by
        change 0 < (0 + 1) % T
        rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < T)]
        omega
      have h1le : (finSuccMod (0 : Fin T)).val + t' ≤ T := by
        change (0 + 1) % T + t' ≤ T
        rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < T)]
        omega
      rw [hpar_pos t' (finSuccMod 0) h1pos h1le, Bool.xor_false]
  rw [hpar]
  by_cases hxc : x0 = c <;> simp [hxc]

lemma wilsonPlaneTwistedAction4_flip3Slice {L T : ℕ} [NeZero L] [NeZero T]
    (τ : Fin L × Fin T → Bool) (c : Fin L) (β : ℝ) (U : Config4 L T) :
    wilsonPlaneTwistedAction4 τ β (centerFlipConfig4 (flip3Slice c) U) =
      wilsonPlaneTwistedAction4
        (fun q => xor (τ q) (xor (decide (q = (c, 0))) (decide (q = (finPredMod c, 0))))) β U := by
  unfold wilsonPlaneTwistedAction4
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun p hp => ?_
  rw [plaquetteHol4_centerFlip, SU2.normTrace_centerElem_mul]
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rcases p with ⟨μ, ν⟩
  have hμ3 : μ ≠ 3 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.le_last ν))
  have hσ_not3 : ∀ (y : Site4 L T) (α : Fin 4), α ≠ 3 → flip3Slice c (y, α) = false :=
    fun y α hα => by simp [flip3Slice, hα]
  rw [hσ_not3 _ μ hμ3, hσ_not3 _ μ hμ3]
  by_cases hν3 : ν = 3
  · subst hν3
    simp only [Bool.false_xor, Bool.xor_false]
    by_cases hμ0 : μ = 0
    · subst hμ0
      have h1 : flip3Slice c (x, 3) = decide ((x.1, x.2.2.2) = (c, 0)) := by
        simp [flip3Slice, Prod.ext_iff]
      have h2 : flip3Slice c (stepSite4 x 0, 3) = decide ((x.1, x.2.2.2) = (finPredMod c, 0)) := by
        simp only [flip3Slice, stepSite4, true_and, Prod.ext_iff, decide_eq_decide]
        constructor
        · rintro ⟨ha, hb⟩; exact ⟨by rw [← ha, finPredMod_finSuccMod], hb⟩
        · rintro ⟨ha, hb⟩; exact ⟨by rw [ha, finSuccMod_finPredMod], hb⟩
      rw [h1, h2]
      simp only [true_and]
      have hbool : ∀ (b0 b1 b2 : Bool) (r : ℝ),
          (if b0 = true then (-1 : ℝ) else 1) * ((if (b2 ^^ b1) = true then (-1 : ℝ) else 1) * r) =
          (if (b0 ^^ (b1 ^^ b2)) = true then (-1 : ℝ) else 1) * r := by
        intro b0 b1 b2 r
        cases b0 <;> cases b1 <;> cases b2 <;> simp
      exact hbool _ _ _ _
    · have hst : (stepSite4 x μ).1 = x.1 ∧ (stepSite4 x μ).2.2.2 = x.2.2.2 := by
        fin_cases μ <;> first | exact absurd rfl hμ0 | exact absurd rfl hμ3 | exact ⟨rfl, rfl⟩
      have heq : flip3Slice c (stepSite4 x μ, 3) = flip3Slice c (x, 3) := by
        simp [flip3Slice, hst.1, hst.2]
      rw [heq, Bool.xor_self]
      have hne03 : ((μ, 3) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hμ0 (congrArg Prod.fst h)
      simp [hne03]
  · rw [hσ_not3 _ ν hν3, hσ_not3 _ ν hν3]
    have hne03 : ((μ, ν) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hν3 (congrArg Prod.snd h)
    simp [hne03]

lemma wilsonAction4SitePos0_flip3Slice0 {m M : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    (β : ℝ) (U : Config4 (2 * m) (2 * M)) :
    wilsonAction4SitePos0 β (centerFlipConfig4 (flip3Slice 0) U) =
      wilsonAction4SitePos0 β U -
        2 * β * ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
          SU2.normTrace (plaquetteHol4 U (0, x1, x2, 0) 0 3) := by
  have hplaq_flip : ∀ (x : Site4 (2 * m) (2 * M)) (μ ν : Fin 4), μ < ν →
      (μ ≠ 0 → SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x μ ν) =
        SU2.normTrace (plaquetteHol4 U x μ ν)) ∧
      (μ = 0 → x.1.val < m →
        SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x μ ν) =
          (if ν = 3 ∧ x.1 = 0 ∧ x.2.2.2 = 0 then -1 else 1) *
            SU2.normTrace (plaquetteHol4 U x μ ν)) := by
    intro x μ ν hlt
    have hμ3 : μ ≠ 3 := by intro h; subst h; exact absurd hlt (not_lt_of_ge (Fin.le_last ν))
    have hnot3 : ∀ (y : Site4 (2 * m) (2 * M)) (α : Fin 4), α ≠ 3 → flip3Slice 0 (y, α) = false :=
      fun y α hα => by simp [flip3Slice, hα]
    constructor
    · intro hμ0
      rw [plaquetteHol4_centerFlip, SU2.normTrace_centerElem_mul, hnot3 _ μ hμ3, hnot3 _ μ hμ3]
      by_cases hν3 : ν = 3
      · subst hν3
        have hst : (stepSite4 x μ).1 = x.1 ∧ (stepSite4 x μ).2.2.2 = x.2.2.2 := by
          fin_cases μ <;> first | exact absurd rfl hμ0 | exact absurd rfl hμ3 | exact ⟨rfl, rfl⟩
        have heq : flip3Slice 0 (stepSite4 x μ, 3) = flip3Slice 0 (x, 3) := by
          simp [flip3Slice, hst.1, hst.2]
        rw [heq]; simp
      · rw [hnot3 _ ν hν3, hnot3 _ ν hν3]; simp
    · intro hμ0 hxm
      subst hμ0
      rw [plaquetteHol4_centerFlip, SU2.normTrace_centerElem_mul, hnot3 _ 0 hμ3, hnot3 _ 0 hμ3]
      by_cases hν3 : ν = 3
      · subst hν3
        have hsucc_ne0 : (stepSite4 x 0).1 ≠ 0 := by
          intro h
          have hv := congrArg Fin.val h
          change (x.1.val + 1) % (2 * m) = 0 at hv
          rw [Nat.mod_eq_of_lt (by omega : x.1.val + 1 < 2 * m)] at hv
          omega
        have h2 : flip3Slice 0 (stepSite4 x 0, 3) = false := by simp [flip3Slice, hsucc_ne0]
        rw [h2]
        simp only [Bool.false_xor, Bool.xor_false, flip3Slice, true_and]
        by_cases hcond : x.1 = 0 ∧ x.2.2.2 = 0 <;> simp [hcond]
      · rw [hnot3 _ ν hν3, hnot3 _ ν hν3]
        simp [hν3]
  have hsum_eq : wilsonAction4SitePos0 β (centerFlipConfig4 (flip3Slice 0) U) =
      wilsonAction4SitePos0 β U -
        2 * β * ∑ x : Site4 (2 * m) (2 * M),
          if (x.1, x.2.2.2) = (0, (0 : Fin (2 * M))) then
            SU2.normTrace (plaquetteHol4 U x 0 3) else 0 := by
    unfold wilsonAction4SitePos0
    have hmem03 : ((0, 3) : Fin 4 × Fin 4) ∈ plaqPairs4 := by decide
    have hinner : ∀ x : Site4 (2 * m) (2 * M),
        (∑ p ∈ plaqPairs4,
          if p.1 ≠ 0 then
            if x.1.val = 0 ∨ x.1.val = m then
              (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x p.1 p.2)
            else if x.1.val < m then
              SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x p.1 p.2)
            else 0
          else
            if x.1.val < m then
              SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x p.1 p.2)
            else 0) =
        (∑ p ∈ plaqPairs4,
          if p.1 ≠ 0 then
            if x.1.val = 0 ∨ x.1.val = m then
              (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
            else if x.1.val < m then
              SU2.normTrace (plaquetteHol4 U x p.1 p.2)
            else 0
          else
            if x.1.val < m then
              SU2.normTrace (plaquetteHol4 U x p.1 p.2)
            else 0) -
        2 * (if (x.1, x.2.2.2) = (0, (0 : Fin (2 * M))) then
              SU2.normTrace (plaquetteHol4 U x 0 3) else 0) := by
      intro x
      have hterm : ∀ p ∈ plaqPairs4,
          (if p.1 ≠ 0 then
            if x.1.val = 0 ∨ x.1.val = m then
              (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x p.1 p.2)
            else if x.1.val < m then
              SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x p.1 p.2)
            else 0
          else
            if x.1.val < m then
              SU2.normTrace (plaquetteHol4 (centerFlipConfig4 (flip3Slice 0) U) x p.1 p.2)
            else 0) =
          (if p.1 ≠ 0 then
            if x.1.val = 0 ∨ x.1.val = m then
              (1 / 2 : ℝ) * SU2.normTrace (plaquetteHol4 U x p.1 p.2)
            else if x.1.val < m then
              SU2.normTrace (plaquetteHol4 U x p.1 p.2)
            else 0
          else
            if x.1.val < m then
              SU2.normTrace (plaquetteHol4 U x p.1 p.2)
            else 0) -
          if p = (0, 3) ∧ (x.1, x.2.2.2) = (0, (0 : Fin (2 * M))) then
            2 * SU2.normTrace (plaquetteHol4 U x 0 3) else 0 := by
        intro ⟨μ, ν⟩ hp
        have hlt : μ < ν := (Finset.mem_filter.mp hp).2
        have ⟨hA, hB⟩ := hplaq_flip x μ ν hlt
        by_cases hμ0 : μ ≠ 0
        · have hne : ((μ, ν) : Fin 4 × Fin 4) ≠ (0, 3) := fun h => hμ0 (congrArg Prod.fst h)
          dsimp only
          rw [ite_eq_left hμ0, ite_eq_left hμ0, hA hμ0]
          simp [hne]
        · push Not at hμ0
          subst hμ0
          simp only [ne_eq, not_true_eq_false, ↓reduceIte]
          by_cases hxm : x.1.val < m
          · simp only [hxm, ↓reduceIte, hB rfl hxm]
            by_cases hcond : ν = 3 ∧ x.1 = 0 ∧ x.2.2.2 = 0
            · rcases hcond with ⟨rfl, hx1, hx3⟩
              simp [hx1, hx3]; ring
            · simp [hcond]
          · have hxne0 : x.1 ≠ 0 := by intro h; rw [h] at hxm; simp at hxm; omega
            simp [hxm, hxne0]
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single (0, 3)]
      · by_cases hx : (x.1, x.2.2.2) = (0, (0 : Fin (2 * M))) <;> simp [hx]
      · intro p _ hp; simp [hp]
      · intro hnot; exact absurd hmem03 hnot
    simp_rw [hinner, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [hsum_eq, sum_site4_filter_x0_x3]

lemma wilsonAction4SitePos0_add_flip3Slice0_reflect {m M : ℕ} (hm : 1 ≤ m)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (U : Config4 (2 * m) (2 * M)) :
    wilsonAction4SitePos0 β U +
      wilsonAction4SitePos0 β (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U)) =
      wilsonPlaneTwistedAction4 (fun q => decide (q = (⟨2 * m - 1, by omega⟩, (0 : Fin (2 * M))))) β U := by
  let xLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  rw [wilsonAction4SitePos0_flip3Slice0 hm, wilsonPlaneTwistedAction4_eq_sub]
  have hth1 : thetaSite hm (finSuccMod (0 : Fin (2 * m))) = xLast := by
    apply Fin.ext
    change (2 * m - (0 + 1) % (2 * m)) % (2 * m) = 2 * m - 1
    rw [zero_add, Nat.mod_eq_of_lt (by omega : 1 < 2 * m),
      Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
  have href : ∀ x1 x2 : Fin (2 * m),
      SU2.normTrace (plaquetteHol4 (thetaLinkSite0 hm U) (0, x1, x2, 0) 0 3) =
        SU2.normTrace (plaquetteHol4 U (xLast, x1, x2, 0) 0 3) := fun x1 x2 => by
    rw [thetaLinkSite0, normTrace_plaquetteHol4_linkReflect0_dir0 (thetaSite_step hm) U _ (by decide)]
    have hs : siteReflect0 (thetaSite hm) (stepSite4 ((0, x1, x2, 0) : Site4 (2 * m) (2 * M)) 0) =
        (xLast, x1, x2, 0) := by
      simp [stepSite4, siteReflect0, hth1]
    rw [hs]
  simp_rw [href]
  have hsum : (∑ x : Site4 (2 * m) (2 * M),
      if decide ((x.1, x.2.2.2) = (xLast, (0 : Fin (2 * M)))) = true then
        SU2.normTrace (plaquetteHol4 U x 0 3) else 0) =
      ∑ x1 : Fin (2 * m), ∑ x2 : Fin (2 * m),
        SU2.normTrace (plaquetteHol4 U (xLast, x1, x2, 0) 0 3) := by
    simp only [decide_eq_true_eq]
    exact sum_site4_filter_x0_x3 xLast 0 (fun x => SU2.normTrace (plaquetteHol4 U x 0 3))
  rw [hsum]
  have hact := wilsonAction4_eq_sitePos0_add_reflect hm β U
  linarith

def twistPolyInt (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (x0 y0 c : Fin (2 * m)) : ℝ :=
  ∫ U, polyakovLoop4 U (x0, 0, 0) * polyakovLoop4 U (y0, 0, 0) *
    Real.exp (wilsonPlaneTwistedAction4 (fun q => decide (q = (c, 0))) β U)
    ∂configHaar4 (2 * m) (2 * M)

lemma twistPolyInt_shift (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (x0 y0 c : Fin (2 * m)) (k : ℤ) :
    twistPolyInt m M β x0 y0 c =
      twistPolyInt m M β
        (intModFin (2 * m) ((x0.val : ℤ) + k))
        (intModFin (2 * m) ((y0.val : ℤ) + k))
        (intModFin (2 * m) ((c.val : ℤ) + k)) := by
  unfold twistPolyInt
  rw [← integral_space0Shift4 (L := 2 * m) (T := 2 * M) k
    (fun U => polyakovLoop4 U (x0, 0, 0) * polyakovLoop4 U (y0, 0, 0) *
      Real.exp (wilsonPlaneTwistedAction4 (fun q => decide (q = (c, 0))) β U))]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [polyakovLoop4_space0Shift4, polyakovLoop4_space0Shift4,
    wilsonPlaneTwistedAction4_single_space0Shift4]

lemma twistPolyInt_step (m M : ℕ) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (x0 y0 c : Fin (2 * m)) :
    twistPolyInt m M β x0 y0 c =
      (if x0 = c then -1 else 1) * (if y0 = c then -1 else 1) *
        twistPolyInt m M β x0 y0 (finPredMod c) := by
  unfold twistPolyInt
  rw [← (centerFlipConfig4Equiv_measurePreserving (flip3Slice (L := 2 * m) (T := 2 * M) c)).integral_comp'
    (g := fun U => polyakovLoop4 U (x0, 0, 0) * polyakovLoop4 U (y0, 0, 0) *
      Real.exp (wilsonPlaneTwistedAction4 (fun q => decide (q = (c, 0))) β U))]
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [centerFlipConfig4Equiv_apply, polyakovLoop4_flip3Slice, polyakovLoop4_flip3Slice,
    wilsonPlaneTwistedAction4_flip3Slice]
  have hτ : (fun q : Fin (2 * m) × Fin (2 * M) =>
      xor (decide (q = (c, 0))) (xor (decide (q = (c, 0))) (decide (q = (finPredMod c, 0))))) =
      fun q => decide (q = (finPredMod c, 0)) := by
    funext q
    cases decide (q = (c, 0)) <;> cases decide (q = (finPredMod c, 0)) <;> rfl
  rw [hτ]
  ring

lemma twistPolyInt_move_lt (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (y0 : Fin (2 * m)) (n : ℕ) (hn : n < y0.val) :
    twistPolyInt m M β 0 y0 ⟨n, lt_trans hn y0.isLt⟩ =
      -twistPolyInt m M β 0 y0 ⟨2 * m - 1, by omega⟩ := by
  induction n with
  | zero =>
    have h := twistPolyInt_step m M β 0 y0 0
    have hyne : y0 ≠ 0 := fun h0 => by rw [h0] at hn; simp at hn
    have hpred : finPredMod (0 : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := by
      apply Fin.ext
      simp only [finPredMod, Fin.val_zero, zero_add]
      rw [Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    rw [hpred] at h
    have h0eq : (⟨0, lt_trans hn y0.isLt⟩ : Fin (2 * m)) = 0 := rfl
    rw [h0eq, h]
    simp [hyne]
  | succ n ih =>
    have h := twistPolyInt_step m M β 0 y0 ⟨n + 1, lt_trans hn y0.isLt⟩
    have h0ne : (0 : Fin (2 * m)) ≠ ⟨n + 1, lt_trans hn y0.isLt⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    have hyne : y0 ≠ ⟨n + 1, lt_trans hn y0.isLt⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
    have hpred : finPredMod (⟨n + 1, lt_trans hn y0.isLt⟩ : Fin (2 * m)) =
        ⟨n, by have := y0.isLt; omega⟩ := by
      apply Fin.ext
      simp only [finPredMod]
      rw [show n + 1 + 2 * m - 1 = n + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by have := y0.isLt; omega)]
    rw [hpred] at h
    simp only [h0ne, hyne, ↓reduceIte, mul_one, one_mul] at h
    rw [h, ih (by omega)]

lemma twistPolyInt_move_zero (m M : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ)
    (n : ℕ) (hn : n < 2 * m) :
    twistPolyInt m M β 0 0 ⟨n, hn⟩ =
      twistPolyInt m M β 0 0 ⟨2 * m - 1, by omega⟩ := by
  induction n with
  | zero =>
    have h := twistPolyInt_step m M β 0 0 0
    have hpred : finPredMod (0 : Fin (2 * m)) = ⟨2 * m - 1, by omega⟩ := by
      apply Fin.ext
      simp only [finPredMod, Fin.val_zero, zero_add]
      rw [Nat.mod_eq_of_lt (by omega : 2 * m - 1 < 2 * m)]
    rw [hpred] at h
    have h0eq : (⟨0, hn⟩ : Fin (2 * m)) = 0 := rfl
    rw [h0eq, h]
    simp
  | succ n ih =>
    have h := twistPolyInt_step m M β 0 0 ⟨n + 1, hn⟩
    have h0ne : (0 : Fin (2 * m)) ≠ ⟨n + 1, hn⟩ := by
      intro heq; have := congrArg Fin.val heq; simp at this
    have hpred : finPredMod (⟨n + 1, hn⟩ : Fin (2 * m)) = ⟨n, by omega⟩ := by
      apply Fin.ext
      simp only [finPredMod]
      rw [show n + 1 + 2 * m - 1 = n + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hpred] at h
    simp only [h0ne, ↓reduceIte, one_mul] at h
    rw [h, ih (by omega)]

def sigma0Bdry {m M : ℕ} [NeZero (2 * m)] [NeZero (2 * M)] :
    ({ e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e } → SU2) ≃ᵐ
    ({ e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e } → SU2) :=
  piMulEquiv (fun e => centerElem (flip3Slice 0 e.1)) (fun _ => 1)

lemma sigma0Bdry_mp {m M : ℕ} [NeZero (2 * m)] [NeZero (2 * M)] :
    MeasurePreserving (sigma0Bdry (m := m) (M := M))
      (piHaar { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e })
      (piHaar { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e }) :=
  measurePreserving_piHaar_mul _ _

lemma sigma0Bdry_involutive {m M : ℕ} [NeZero (2 * m)] [NeZero (2 * M)]
    (b : { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e } → SU2) :
    sigma0Bdry (sigma0Bdry b) = b := by
  funext e
  simp only [sigma0Bdry, piMulEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, mul_one, ← mul_assoc,
    centerElem_mul_self, one_mul]

lemma integral_piHaar_reflection0_sigma0 {m M : ℕ} (hm : 1 ≤ m) [NeZero (2 * m)] [NeZero (2 * M)]
    {F G : Config4 (2 * m) (2 * M) → ℝ}
    (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hF_bd : ∃ C : ℝ, ∀ U, |F U| ≤ C) (hG_bd : ∃ C : ℝ, ∀ U, |G U| ≤ C)
    (hF_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F U = F V)
    (hG_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → G U = G V) :
    ∫ U, F U * G (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U))
        ∂configHaar4 (2 * m) (2 * M) =
      ∫ b, (∫ p, F ((reflectionTriEquiv isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
                (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi).symm (b, (p, fun _ => 1)))
              ∂piHaar { e : Link4 (2 * m) (2 * M) // isSitePosLink0 e }) *
           (∫ p, G ((reflectionTriEquiv isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
                (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi).symm (sigma0Bdry b, (p, fun _ => 1)))
              ∂piHaar { e : Link4 (2 * m) (2 * M) // isSitePosLink0 e })
        ∂piHaar { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e } := by
  let G' : Config4 (2 * m) (2 * M) → ℝ := fun U => G (centerFlipConfig4 (flip3Slice 0) U)
  have hG'_meas : Measurable G' := by
    have heq : G' = G ∘ centerFlipConfig4Equiv (flip3Slice 0) :=
      funext fun U => by simp only [G', Function.comp_apply, centerFlipConfig4Equiv_apply]
    rw [heq]
    exact hG_meas.comp (centerFlipConfig4Equiv (flip3Slice 0)).measurable
  have hG'_bd : ∃ C : ℝ, ∀ U, |G' U| ≤ C := by
    obtain ⟨C, hC⟩ := hG_bd
    exact ⟨C, fun U => hC _⟩
  have hG'_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → G' U = G' V := by
    intro U V hUV
    refine hG_dep _ _ fun e hneg => ?_
    simp only [centerFlipConfig4, hUV e hneg]
  have hpair := integral_piHaar_reflection_pair
    isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
    (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi siteReflect0Psi_mp
    (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm)
    hF_meas hG'_meas hF_bd hG'_bd hF_dep hG'_dep
  change ∫ U, F U * G' (thetaLinkSite0 hm U) ∂piHaar (Link4 (2 * m) (2 * M)) = _
  rw [hpair]
  have hG'_pt : ∀ (b : { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e } → SU2)
      (p : { e : Link4 (2 * m) (2 * M) // isSitePosLink0 e } → SU2),
      G' ((reflectionTriEquiv isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
            (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi).symm (b, (p, fun _ => 1))) =
        G ((reflectionTriEquiv isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
            (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi).symm (sigma0Bdry b, (p, fun _ => 1))) := by
    intro b p
    refine hG_dep _ _ fun e hneg => ?_
    by_cases hpos : isSitePosLink0 e
    · have hfl : flip3Slice 0 e = false := by
        unfold isSitePosLink0 at hpos
        rcases hpos with ⟨_, h1, _⟩ | ⟨h0, _⟩
        · have hx0 : e.1.1 ≠ 0 := fun h => by rw [h] at h1; simp at h1
          simp [flip3Slice, hx0]
        · have hne3 : e.2 ≠ 3 := by rw [h0]; decide
          simp [flip3Slice, hne3]
      simp [centerFlipConfig4, hfl, centerElem, reflectionTriEquiv, hpos]
    · simp [centerFlipConfig4, reflectionTriEquiv, sigma0Bdry, piMulEquiv, hpos, hneg]
  simp_rw [hG'_pt]

theorem wilson4D_polyakov_le_flux_sharp (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (R : ℕ) (hR : R ≤ m) :
    wilsonExpect4 (2 * m) (2 * M) β
        (fun U => polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) ≤
      (wilsonFluxPlus m M β ^ (1 - (R : ℝ) / (2 * m : ℝ)) *
          wilsonFluxMinus m M β ^ ((R : ℝ) / (2 * m : ℝ)) +
        wilsonFluxMinus m M β ^ (1 - (R : ℝ) / (2 * m : ℝ)) *
          wilsonFluxPlus m M β ^ ((R : ℝ) / (2 * m : ℝ))) /
      wilsonPartition4 (2 * m) (2 * M) β := by
  let Z := wilsonPartition4 (2 * m) (2 * M) β
  have hZpos : 0 < Z := wilsonPartition4_pos (2 * m) (2 * M) β
  let tri := reflectionTriEquiv isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
    (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi
  let B := { e : Link4 (2 * m) (2 * M) // ¬isSitePosLink0 e ∧ ¬isSiteNegLink0 e }
  let P := { e : Link4 (2 * m) (2 * M) // isSitePosLink0 e }
  let xLast : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  let E0 : Config4 (2 * m) (2 * M) → ℝ := fun U => Real.exp (wilsonAction4SitePos0 β U)
  have hE0_cont : Continuous E0 := Real.continuous_exp.comp (continuous_wilsonAction4SitePos0 β)
  have hE0_dep : ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → E0 U = E0 V := fun U V hUV => by
    dsimp only [E0]; rw [wilsonAction4SitePos0_dep β U V hUV]
  let h : (B → SU2) → ℝ := fun u0 => ∫ p, E0 (tri.symm (u0, (p, fun _ => 1))) ∂piHaar P
  let hPlus : (B → SU2) → ℝ := fun u0 => (h u0 + h (sigma0Bdry u0)) / 2
  let hMinus : (B → SU2) → ℝ := fun u0 => (h u0 - h (sigma0Bdry u0)) / 2
  let F : (a : ℕ) → Config4 (2 * m) (2 * M) → ℝ := fun a U =>
    polyakovLoop4 U (finSuccMod^[a] 0, 0, 0) * E0 U
  have hF_cont : ∀ a, Continuous (F a) := fun a => (continuous_polyakovLoop4 _).mul hE0_cont
  have hF_dep : ∀ a, a ≤ m → ∀ U V, (∀ e, ¬isSiteNegLink0 e → U e = V e) → F a U = F a V :=
    fun a ha U V hUV => by
      dsimp only [F]
      have hxa : (finSuccMod^[a] (0 : Fin (2 * m))).val ≤ m := by
        rw [finSuccMod_iterate_val]; simp only [Fin.val_zero, zero_add]
        rw [Nat.mod_eq_of_lt (by omega : a < 2 * m)]; exact ha
      rw [polyakovLoop4_dep_nonNeg0 hxa U V hUV, hE0_dep U V hUV]
  let f : ℕ → (B → SU2) → ℝ := fun a u0 =>
    ∫ p, F a (tri.symm (u0, (p, fun _ => 1))) ∂piHaar P
  let fMinus : ℕ → (B → SU2) → ℝ := fun a u0 => (f a u0 - f a (sigma0Bdry u0)) / 2

  have hh_sm : StronglyMeasurable h :=
    (hE0_cont.measurable.comp (tri.symm.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).stronglyMeasurable.integral_prod_right'
  have hh_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |h u0| ≤ C := by
    obtain ⟨C, hC⟩ := continuous_exists_abs_bound hE0_cont
    have hCnn : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 1))
    refine ⟨C, hCnn, fun u0 => ?_⟩
    have hn : ‖h u0‖ ≤ ∫ _p : P → SU2, C ∂piHaar P :=
      norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ fun p => by
        simpa [Real.norm_eq_abs] using hC _)
    simpa [Real.norm_eq_abs] using hn
  have hf_sm : ∀ a, StronglyMeasurable (f a) := fun a =>
    ((hF_cont a).measurable.comp (tri.symm.measurable.comp
      (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)))).stronglyMeasurable.integral_prod_right'
  have hf_bd : ∀ a, ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |f a u0| ≤ C := fun a => by
    obtain ⟨C, hC⟩ := continuous_exists_abs_bound (hF_cont a)
    have hCnn : 0 ≤ C := (abs_nonneg _).trans (hC (fun _ => 1))
    refine ⟨C, hCnn, fun u0 => ?_⟩
    have hn : ‖f a u0‖ ≤ ∫ _p : P → SU2, C ∂piHaar P :=
      norm_integral_le_of_norm_le (integrable_const C) (ae_of_all _ fun p => by
        simpa [Real.norm_eq_abs] using hC _)
    simpa [Real.norm_eq_abs] using hn
  have hint_prod : ∀ {u v : (B → SU2) → ℝ},
      StronglyMeasurable u → StronglyMeasurable v →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C) → (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |v x| ≤ C) →
      Integrable (fun x => u x * v x) (piHaar B) := by
    intro u v hu hv ⟨Cu, hCunn, hCu⟩ ⟨Cv, _, hCv⟩
    refine Integrable.of_bound (hu.mul hv).aestronglyMeasurable (Cu * Cv) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hCu x) (hCv x) (abs_nonneg _) hCunn
  have hsm_comp : ∀ {u : (B → SU2) → ℝ}, StronglyMeasurable u →
      StronglyMeasurable (fun x => u (sigma0Bdry x)) := fun hu =>
    hu.comp_measurable sigma0Bdry.measurable
  have hbd_comp : ∀ {u : (B → SU2) → ℝ}, (∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u x| ≤ C) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |u (sigma0Bdry x)| ≤ C := fun ⟨C, hCnn, hC⟩ =>
    ⟨C, hCnn, fun x => hC (sigma0Bdry x)⟩
  have hint_lin4 : ∀ (u1 u2 u3 u4 : (B → SU2) → ℝ),
      Integrable u1 (piHaar B) → Integrable u2 (piHaar B) →
      Integrable u3 (piHaar B) → Integrable u4 (piHaar B) →
      ∫ a, (u1 a + u2 a + u3 a + u4 a) ∂piHaar B =
        (∫ a, u1 a ∂piHaar B) + (∫ a, u2 a ∂piHaar B) +
        (∫ a, u3 a ∂piHaar B) + (∫ a, u4 a ∂piHaar B) := by
    intro u1 u2 u3 u4 h1 h2 h3 h4
    have h12 : Integrable (fun a => u1 a + u2 a) (piHaar B) := h1.add h2
    have h123 : Integrable (fun a => u1 a + u2 a + u3 a) (piHaar B) := h12.add h3
    rw [integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]
  have hsm_half_sub : ∀ {u v : (B → SU2) → ℝ}, StronglyMeasurable u → StronglyMeasurable v →
      StronglyMeasurable (fun x => (u x - v x) / 2) := by
    intro u v hu hv
    have heq : (fun x => (u x - v x) / 2) = fun x => (u x - v x) * (1 / 2 : ℝ) := by
      funext x; ring
    rw [heq]
    exact (hu.sub hv).mul stronglyMeasurable_const
  have hsm_half_add : ∀ {u v : (B → SU2) → ℝ}, StronglyMeasurable u → StronglyMeasurable v →
      StronglyMeasurable (fun x => (u x + v x) / 2) := by
    intro u v hu hv
    have heq : (fun x => (u x + v x) / 2) = fun x => (u x + v x) * (1 / 2 : ℝ) := by
      funext x; ring
    rw [heq]
    exact (hu.add hv).mul stronglyMeasurable_const

  have hZ_eq : ∫ u0, h u0 * h u0 ∂piHaar B = Z := by
    have hpair := integral_piHaar_reflection_pair
      isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
      (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi siteReflect0Psi_mp
      (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm)
      hE0_cont.measurable hE0_cont.measurable
      (continuous_exists_abs_bound hE0_cont) (continuous_exists_abs_bound hE0_cont)
      hE0_dep hE0_dep
    rw [← hpair]
    unfold Z wilsonPartition4 wilsonWeight4
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [E0]
    rw [← Real.exp_add, ← wilsonAction4_eq_sitePos0_add_reflect hm β U]
  have hZtw_eq : ∫ u0, h u0 * h (sigma0Bdry u0) ∂piHaar B =
      wilsonSingleTwistPartition4 (2 * m) (2 * M) β := by
    have hpair := integral_piHaar_reflection0_sigma0 hm
      hE0_cont.measurable hE0_cont.measurable
      (continuous_exists_abs_bound hE0_cont) (continuous_exists_abs_bound hE0_cont)
      hE0_dep hE0_dep
    rw [← hpair]
    have hpar : planeTwistParity (fun q : Fin (2 * m) × Fin (2 * M) => decide (q = (xLast, 0))) =
        true := by
      unfold planeTwistParity
      have hs : (Finset.univ.filter fun q : Fin (2 * m) × Fin (2 * M) =>
          decide (q = (xLast, 0)) = true) = {(xLast, 0)} := by ext q; simp
      rw [hs]; simp
    have htw := wilsonPlaneTwistedPartition4_eq_of_parity (L := 2 * m) (T := 2 * M)
      (by omega) (by omega) (fun q => decide (q = (xLast, 0))) β
    simp only [hpar, ↓reduceIte] at htw
    rw [← htw]
    unfold wilsonPlaneTwistedPartition4
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [E0]
    rw [← Real.exp_add, wilsonAction4SitePos0_add_flip3Slice0_reflect hm β U]
  have hFluxPlus_eq : ∫ u0, hPlus u0 ^ 2 ∂piHaar B = wilsonFluxPlus m M β := by
    have hmp := sigma0Bdry_mp (m := m) (M := M)
    have h1 : ∫ u0, h (sigma0Bdry u0) * h u0 ∂piHaar B =
        ∫ u0, h u0 * h (sigma0Bdry u0) ∂piHaar B := by
      refine integral_congr_ae (ae_of_all _ fun u0 => mul_comm _ _)
    have h2 : ∫ u0, h (sigma0Bdry u0) * h (sigma0Bdry u0) ∂piHaar B =
        ∫ u0, h u0 * h u0 ∂piHaar B := hmp.integral_comp' (fun u0 => h u0 * h u0)
    have hexp : (fun u0 => hPlus u0 ^ 2) =
        fun u0 => (1 / 4 : ℝ) * (((h u0 * h u0 + h u0 * h (sigma0Bdry u0)) +
          h (sigma0Bdry u0) * h u0) + h (sigma0Bdry u0) * h (sigma0Bdry u0)) := by
      funext u0; dsimp only [hPlus]; ring
    have hi1 := hint_prod hh_sm hh_sm hh_bd hh_bd
    have hi2 := hint_prod hh_sm (hsm_comp hh_sm) hh_bd (hbd_comp hh_bd)
    have hi3 := hint_prod (hsm_comp hh_sm) hh_sm (hbd_comp hh_bd) hh_bd
    have hi4 := hint_prod (hsm_comp hh_sm) (hsm_comp hh_sm) (hbd_comp hh_bd) (hbd_comp hh_bd)
    rw [hexp, integral_const_mul, hint_lin4 _ _ _ _ hi1 hi2 hi3 hi4, h1, h2, hZ_eq, hZtw_eq]
    unfold wilsonFluxPlus Z; ring
  have hFluxMinus_eq : ∫ u0, hMinus u0 ^ 2 ∂piHaar B = wilsonFluxMinus m M β := by
    have hmp := sigma0Bdry_mp (m := m) (M := M)
    have h1 : ∫ u0, h (sigma0Bdry u0) * h u0 ∂piHaar B =
        ∫ u0, h u0 * h (sigma0Bdry u0) ∂piHaar B := by
      refine integral_congr_ae (ae_of_all _ fun u0 => mul_comm _ _)
    have h2 : ∫ u0, h (sigma0Bdry u0) * h (sigma0Bdry u0) ∂piHaar B =
        ∫ u0, h u0 * h u0 ∂piHaar B := hmp.integral_comp' (fun u0 => h u0 * h u0)
    have hexp : (fun u0 => hMinus u0 ^ 2) =
        fun u0 => (1 / 4 : ℝ) * (((h u0 * h u0 + -(h u0 * h (sigma0Bdry u0))) +
          -(h (sigma0Bdry u0) * h u0)) + h (sigma0Bdry u0) * h (sigma0Bdry u0)) := by
      funext u0; dsimp only [hMinus]; ring
    have hi1 := hint_prod hh_sm hh_sm hh_bd hh_bd
    have hi2 : Integrable (fun x => -(h x * h (sigma0Bdry x))) (piHaar B) :=
      (hint_prod hh_sm (hsm_comp hh_sm) hh_bd (hbd_comp hh_bd)).neg
    have hi3 : Integrable (fun x => -(h (sigma0Bdry x) * h x)) (piHaar B) :=
      (hint_prod (hsm_comp hh_sm) hh_sm (hbd_comp hh_bd) hh_bd).neg
    have hi4 := hint_prod (hsm_comp hh_sm) (hsm_comp hh_sm) (hbd_comp hh_bd) (hbd_comp hh_bd)
    rw [hexp, integral_const_mul, hint_lin4 _ _ _ _ hi1 hi2 hi3 hi4, integral_neg, integral_neg,
      h1, h2, hZ_eq, hZtw_eq]
    unfold wilsonFluxMinus Z; ring

  have hff_untw : ∀ a b, a ≤ m → b ≤ m →
      ∫ u0, f a u0 * f b u0 ∂piHaar B =
        ∫ U, polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[a + b] 0, 0, 0) *
          wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) := by
    intro a b ha hb
    have hpair := integral_piHaar_reflection_pair
      isSitePosLink0 isSiteNegLink0 isSitePosLink0_disj
      (siteReflect0Sigma (T := 2 * M) hm) siteReflect0Psi siteReflect0Psi_mp
      (thetaLinkSite0 hm) (thetaLinkSite0_bdry hm) (thetaLinkSite0_pos hm)
      (hF_cont a).measurable (hF_cont b).measurable
      (continuous_exists_abs_bound (hF_cont a)) (continuous_exists_abs_bound (hF_cont b))
      (hF_dep a ha) (hF_dep b hb)
    rw [← hpair]
    change ∫ U, F a U * F b (thetaLinkSite0 hm U) ∂configHaar4 (2 * m) (2 * M) = _
    rw [← integral_space0Shift4 (L := 2 * m) (T := 2 * M) (b : ℤ)
      (fun U => F a U * F b (thetaLinkSite0 hm U))]
    refine integral_congr_ae (ae_of_all _ fun U => ?_)
    dsimp only [F, E0, wilsonWeight4]
    rw [polyakovLoop4_thetaLinkSite0 hm,
      polyakovLoop4_space0Shift4, polyakovLoop4_space0Shift4]
    have hth : thetaSite hm (finSuccMod^[b] (0 : Fin (2 * m))) = intModFin (2 * m) (-(b : ℤ)) := by
      rw [finSuccMod_iterate_zero, ← intModFin_neg_eq_thetaSite hm]
    have hb0 : intModFin (2 * m) (((thetaSite hm (finSuccMod^[b] (0 : Fin (2 * m)))).val : ℤ) + (b : ℤ)) =
        (0 : Fin (2 * m)) := by
      rw [hth, intModFin_add_intModFin, neg_add_cancel]
      simpa using intModFin_natCast_of_lt (n := 2 * m) (a := 0) (by omega)
    have hab : intModFin (2 * m) (((finSuccMod^[a] (0 : Fin (2 * m))).val : ℤ) + (b : ℤ)) =
        finSuccMod^[a + b] (0 : Fin (2 * m)) := by
      rw [finSuccMod_iterate_zero, intModFin_add_intModFin, finSuccMod_iterate_zero]
      congr 1
    have hwt : Real.exp (wilsonAction4SitePos0 β (space0Shift4 (b : ℤ) U)) *
        Real.exp (wilsonAction4SitePos0 β (thetaLinkSite0 hm (space0Shift4 (b : ℤ) U))) =
        Real.exp (wilsonAction4 β U) := by
      rw [← Real.exp_add, ← wilsonAction4_eq_sitePos0_add_reflect hm β, wilsonAction4_space0Shift4]
    rw [hb0, hab]
    have hrew : polyakovLoop4 U (finSuccMod^[a + b] 0, 0, 0) *
        Real.exp (wilsonAction4SitePos0 β (space0Shift4 (b : ℤ) U)) *
        (polyakovLoop4 U (0, 0, 0) *
          Real.exp (wilsonAction4SitePos0 β (thetaLinkSite0 hm (space0Shift4 (b : ℤ) U)))) =
        polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[a + b] 0, 0, 0) *
        (Real.exp (wilsonAction4SitePos0 β (space0Shift4 (b : ℤ) U)) *
          Real.exp (wilsonAction4SitePos0 β (thetaLinkSite0 hm (space0Shift4 (b : ℤ) U)))) := by
      ring
    rw [hrew, hwt]
  have hff_tw : ∀ a b, a ≤ m → b ≤ m →
      ∫ u0, f a u0 * f b (sigma0Bdry u0) ∂piHaar B =
        if a + b < 2 * m then -twistPolyInt m M β 0 (finSuccMod^[a + b] 0) xLast
        else twistPolyInt m M β 0 0 xLast := by
    intro a b ha hb
    have hpair := integral_piHaar_reflection0_sigma0 hm
      (hF_cont a).measurable (hF_cont b).measurable
      (continuous_exists_abs_bound (hF_cont a)) (continuous_exists_abs_bound (hF_cont b))
      (hF_dep a ha) (hF_dep b hb)
    rw [← hpair]
    have hstep1 : ∫ U, F a U * F b (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U))
        ∂configHaar4 (2 * m) (2 * M) =
      (if b = 0 then -1 else 1) *
        twistPolyInt m M β (finSuccMod^[a] 0) (thetaSite hm (finSuccMod^[b] 0)) xLast := by
      unfold twistPolyInt
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun U => ?_)
      dsimp only [F, E0]
      rw [polyakovLoop4_flip3Slice, polyakovLoop4_thetaLinkSite0 hm]
      have hbeq : (finSuccMod^[b] (0 : Fin (2 * m)) = 0) ↔ b = 0 := by
        constructor
        · intro h0
          have hv := congrArg Fin.val h0
          rw [finSuccMod_iterate_val] at hv
          simp only [Fin.val_zero, zero_add] at hv
          rw [Nat.mod_eq_of_lt (by omega : b < 2 * m)] at hv
          exact hv
        · rintro rfl; simp
      have hsign : (if finSuccMod^[b] (0 : Fin (2 * m)) = 0 then (-1 : ℝ) else 1) =
          if b = 0 then -1 else 1 := by
        by_cases hb0 : b = 0 <;> simp [hbeq, hb0]
      have hwt : Real.exp (wilsonAction4SitePos0 β U) *
          Real.exp (wilsonAction4SitePos0 β (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U))) =
          Real.exp (wilsonPlaneTwistedAction4 (fun q => decide (q = (xLast, 0))) β U) := by
        rw [← Real.exp_add, wilsonAction4SitePos0_add_flip3Slice0_reflect hm β U]
      rw [hsign]
      have hrew : polyakovLoop4 U (finSuccMod^[a] 0, 0, 0) * Real.exp (wilsonAction4SitePos0 β U) *
          ((if b = 0 then (-1 : ℝ) else 1) *
            polyakovLoop4 U (thetaSite hm (finSuccMod^[b] 0), 0, 0) *
            Real.exp (wilsonAction4SitePos0 β (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U)))) =
          (if b = 0 then (-1 : ℝ) else 1) *
            (polyakovLoop4 U (finSuccMod^[a] 0, 0, 0) *
              polyakovLoop4 U (thetaSite hm (finSuccMod^[b] 0), 0, 0) *
              (Real.exp (wilsonAction4SitePos0 β U) *
                Real.exp (wilsonAction4SitePos0 β (centerFlipConfig4 (flip3Slice 0) (thetaLinkSite0 hm U))))) := by
        ring
      rw [hrew, hwt]
    rw [hstep1]
    have hshift := twistPolyInt_shift m M β (finSuccMod^[a] 0) (thetaSite hm (finSuccMod^[b] 0)) xLast (b : ℤ)
    have hth : thetaSite hm (finSuccMod^[b] (0 : Fin (2 * m))) = intModFin (2 * m) (-(b : ℤ)) := by
      rw [finSuccMod_iterate_zero, ← intModFin_neg_eq_thetaSite hm]
    have hb0 : intModFin (2 * m) (((thetaSite hm (finSuccMod^[b] (0 : Fin (2 * m)))).val : ℤ) + (b : ℤ)) =
        (0 : Fin (2 * m)) := by
      rw [hth, intModFin_add_intModFin, neg_add_cancel]
      simpa using intModFin_natCast_of_lt (n := 2 * m) (a := 0) (by omega)
    have hab : intModFin (2 * m) (((finSuccMod^[a] (0 : Fin (2 * m))).val : ℤ) + (b : ℤ)) =
        finSuccMod^[a + b] (0 : Fin (2 * m)) := by
      rw [finSuccMod_iterate_zero, intModFin_add_intModFin, finSuccMod_iterate_zero]
      congr 1
    have hsymm : ∀ u v c, twistPolyInt m M β u v c = twistPolyInt m M β v u c := fun u v c => by
      unfold twistPolyInt
      refine integral_congr_ae (ae_of_all _ fun U => by ring)
    rw [hshift, hb0, hab, hsymm]
    by_cases hb0' : b = 0
    · subst hb0'
      have hlt : a < 2 * m := by omega
      simp [hlt, intModFin_natCast_of_lt xLast.isLt]
    · have hbpos : 1 ≤ b := by omega
      have hshift_c : intModFin (2 * m) ((xLast.val : ℤ) + (b : ℤ)) = ⟨b - 1, by omega⟩ := by
        apply Fin.ext
        simp only [intModFin, xLast]
        have hrew : ((2 * m - 1 : ℕ) : ℤ) + (b : ℤ) =
            ((2 * m : ℕ) : ℤ) * 1 + ((b - 1 : ℕ) : ℤ) := by omega
        rw [hrew, Int.mul_add_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
        omega
      rw [hshift_c]
      simp only [hb0', ↓reduceIte, one_mul]
      by_cases hlt : a + b < 2 * m
      · simp only [hlt, ↓reduceIte]
        have hval : (finSuccMod^[a + b] (0 : Fin (2 * m))).val = a + b := by
          rw [finSuccMod_iterate_val]; simp only [Fin.val_zero, zero_add]
          exact Nat.mod_eq_of_lt hlt
        have hlt_y : b - 1 < (finSuccMod^[a + b] (0 : Fin (2 * m))).val := by omega
        exact twistPolyInt_move_lt m M hm β (finSuccMod^[a + b] 0) (b - 1) hlt_y
      · have heq2m : a + b = 2 * m := by omega
        have hwrap : finSuccMod^[a + b] (0 : Fin (2 * m)) = 0 := by
          apply Fin.ext; rw [finSuccMod_iterate_val, heq2m]; simp
        simp only [hlt, ↓reduceIte, hwrap]
        exact twistPolyInt_move_zero m M hm β (b - 1) (by omega)

  let Jm : ℕ → ℝ := fun k =>
    if k < 2 * m then
      (∫ U, polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[k] 0, 0, 0) *
          wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) +
        twistPolyInt m M β 0 (finSuccMod^[k] 0) xLast) / 2
    else
      (∫ U, polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (0, 0, 0) *
          wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) -
        twistPolyInt m M β 0 0 xLast) / 2
  have hJm_eq : ∀ a b, a ≤ m → b ≤ m →
      Jm (a + b) = ∫ u0, fMinus a u0 * fMinus b u0 ∂piHaar B := by
    intro a b ha hb
    have hmp := sigma0Bdry_mp (m := m) (M := M)
    have h1 : ∫ u0, f a (sigma0Bdry u0) * f b (sigma0Bdry u0) ∂piHaar B =
        ∫ u0, f a u0 * f b u0 ∂piHaar B := hmp.integral_comp' (fun u0 => f a u0 * f b u0)
    have h2 : ∫ u0, f a (sigma0Bdry u0) * f b u0 ∂piHaar B =
        ∫ u0, f a u0 * f b (sigma0Bdry u0) ∂piHaar B := by
      have hc := hmp.integral_comp' (fun u0 => f a u0 * f b (sigma0Bdry u0))
      rw [← hc]
      refine integral_congr_ae (ae_of_all _ fun u0 => by dsimp only; rw [sigma0Bdry_involutive])
    have hexp : (fun u0 => fMinus a u0 * fMinus b u0) =
        fun u0 => (1 / 4 : ℝ) * (((f a u0 * f b u0 + -(f a u0 * f b (sigma0Bdry u0))) +
          -(f a (sigma0Bdry u0) * f b u0)) + f a (sigma0Bdry u0) * f b (sigma0Bdry u0)) := by
      funext u0; dsimp only [fMinus]; ring
    have hi1 := hint_prod (hf_sm a) (hf_sm b) (hf_bd a) (hf_bd b)
    have hi2 : Integrable (fun x => -(f a x * f b (sigma0Bdry x))) (piHaar B) :=
      (hint_prod (hf_sm a) (hsm_comp (hf_sm b)) (hf_bd a) (hbd_comp (hf_bd b))).neg
    have hi3 : Integrable (fun x => -(f a (sigma0Bdry x) * f b x)) (piHaar B) :=
      (hint_prod (hsm_comp (hf_sm a)) (hf_sm b) (hbd_comp (hf_bd a)) (hf_bd b)).neg
    have hi4 := hint_prod (hsm_comp (hf_sm a)) (hsm_comp (hf_sm b)) (hbd_comp (hf_bd a)) (hbd_comp (hf_bd b))
    rw [hexp, integral_const_mul, hint_lin4 _ _ _ _ hi1 hi2 hi3 hi4, integral_neg, integral_neg,
      h1, h2, hff_untw a b ha hb, hff_tw a b ha hb]
    dsimp only [Jm]
    by_cases hlt : a + b < 2 * m
    · simp only [hlt, ↓reduceIte]; ring
    · have heq2m : a + b = 2 * m := by omega
      have hwrap : finSuccMod^[a + b] (0 : Fin (2 * m)) = 0 := by
        apply Fin.ext; rw [finSuccMod_iterate_val, heq2m]; simp
      simp only [hlt, ↓reduceIte, hwrap]; ring

  have hJm_nn : ∀ a ≤ m, 0 ≤ Jm (2 * a) := fun a ha => by
    rw [show 2 * a = a + a by omega, hJm_eq a a ha ha]
    exact integral_nonneg fun u0 => mul_self_nonneg _
  have hJm_cs : ∀ a b, a ≤ m → b ≤ m → Jm (a + b) ^ 2 ≤ Jm (2 * a) * Jm (2 * b) := by
    intro a b ha hb
    rw [hJm_eq a b ha hb, show 2 * a = a + a by omega, show 2 * b = b + b by omega,
      hJm_eq a a ha ha, hJm_eq b b hb hb]
    have hsm_a : StronglyMeasurable (fMinus a) :=
      hsm_half_sub (hf_sm a) (hsm_comp (hf_sm a))
    have hsm_b : StronglyMeasurable (fMinus b) :=
      hsm_half_sub (hf_sm b) (hsm_comp (hf_sm b))
    have hbd_a : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |fMinus a u0| ≤ C := by
      obtain ⟨C, hCnn, hC⟩ := hf_bd a
      refine ⟨C, hCnn, fun u0 => ?_⟩
      dsimp only [fMinus]
      have := abs_sub (f a u0) (f a (sigma0Bdry u0))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hC u0, hC (sigma0Bdry u0)]
    have hbd_b : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |fMinus b u0| ≤ C := by
      obtain ⟨C, hCnn, hC⟩ := hf_bd b
      refine ⟨C, hCnn, fun u0 => ?_⟩
      dsimp only [fMinus]
      have := abs_sub (f b u0) (f b (sigma0Bdry u0))
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [hC u0, hC (sigma0Bdry u0)]
    have hiaa := hint_prod hsm_a hsm_a hbd_a hbd_a
    have hiab := hint_prod hsm_a hsm_b hbd_a hbd_b
    have hibb := hint_prod hsm_b hsm_b hbd_b hbd_b
    refine sq_le_mul_of_quadratic_nonneg (integral_nonneg fun u0 => mul_self_nonneg _) fun t => ?_
    have h12 : Integrable (fun u0 => t ^ 2 * (fMinus a u0 * fMinus a u0) +
        2 * t * (fMinus a u0 * fMinus b u0)) (piHaar B) :=
      (hiaa.const_mul (t ^ 2)).add (hiab.const_mul (2 * t))
    have hexp : (fun u0 => (t * fMinus a u0 + fMinus b u0) ^ 2) =
        fun u0 => (t ^ 2 * (fMinus a u0 * fMinus a u0) +
          2 * t * (fMinus a u0 * fMinus b u0)) + (fMinus b u0 * fMinus b u0) := by
      funext u0; ring
    have hsq_nn : 0 ≤ ∫ u0, (t * fMinus a u0 + fMinus b u0) ^ 2 ∂piHaar B :=
      integral_nonneg fun u0 => sq_nonneg _
    rw [hexp, integral_add h12 hibb, integral_add (hiaa.const_mul _) (hiab.const_mul _),
      integral_const_mul, integral_const_mul] at hsq_nn
    linarith

  have hJm0_le : Jm 0 ≤ wilsonFluxPlus m M β := by
    rw [show (0 : ℕ) = 0 + 0 by omega, hJm_eq 0 0 (by omega) (by omega), ← hFluxPlus_eq]
    have hf0_eq : ∀ u0, f 0 u0 =
        polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0) * h u0 := by
      intro u0
      dsimp only [f, F, h]
      simp only [Function.iterate_zero_apply]
      have hconst : ∀ p : P → SU2,
          polyakovLoop4 (tri.symm (u0, (p, fun _ => 1))) (0, 0, 0) =
          polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0) := fun p => by
        refine polyakovLoop4_dep_bdry0 (Or.inl rfl) _ _ fun e hnp hnn => ?_
        simp [tri, reflectionTriEquiv, hnp, hnn]
      simp_rw [hconst, integral_const_mul]
    have hP0_flip : ∀ u0,
        polyakovLoop4 (tri.symm (sigma0Bdry u0, (fun _ => 1, fun _ => 1))) (0, 0, 0) =
          -polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0) := by
      intro u0
      have h1 : polyakovLoop4 (tri.symm (sigma0Bdry u0, (fun _ => 1, fun _ => 1))) (0, 0, 0) =
          polyakovLoop4 (centerFlipConfig4 (flip3Slice 0)
            (tri.symm (u0, (fun _ => 1, fun _ => 1)))) (0, 0, 0) := by
        refine polyakovLoop4_dep_bdry0 (Or.inl rfl) _ _ fun e hnp hnn => ?_
        simp [tri, reflectionTriEquiv, centerFlipConfig4, sigma0Bdry, piMulEquiv, hnp, hnn]
      rw [h1, polyakovLoop4_flip3Slice]
      simp
    have hpt : ∀ u0, fMinus 0 u0 * fMinus 0 u0 ≤ hPlus u0 ^ 2 := by
      intro u0
      have hfm : fMinus 0 u0 =
          polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0) * hPlus u0 := by
        dsimp only [fMinus, hPlus]
        rw [hf0_eq u0, hf0_eq (sigma0Bdry u0), hP0_flip u0]
        ring
      rw [hfm]
      have hP_le : |polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0)| ≤ 1 :=
        SU2.abs_normTrace_le_one _
      have hP_sq : (polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0)) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0)),
          abs_nonneg (polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (0, 0, 0))]
      nlinarith [sq_nonneg (hPlus u0)]
    have hsm_fm : StronglyMeasurable (fMinus 0) := hsm_half_sub (hf_sm 0) (hsm_comp (hf_sm 0))
    have hbd_fm : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |fMinus 0 u0| ≤ C := by
      obtain ⟨C, hCnn, hC⟩ := hf_bd 0
      refine ⟨C, hCnn, fun u0 => ?_⟩
      dsimp only [fMinus]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (f 0 u0) (f 0 (sigma0Bdry u0)), hC u0, hC (sigma0Bdry u0)]
    have hsm_hp : StronglyMeasurable hPlus := hsm_half_add hh_sm (hsm_comp hh_sm)
    have hbd_hp : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |hPlus u0| ≤ C := by
      obtain ⟨C, hCnn, hC⟩ := hh_bd
      refine ⟨C, hCnn, fun u0 => ?_⟩
      dsimp only [hPlus]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_add_le (h u0) (h (sigma0Bdry u0)), hC u0, hC (sigma0Bdry u0)]
    have hint_hp : Integrable (fun u0 => hPlus u0 ^ 2) (piHaar B) := by
      simpa only [sq] using hint_prod hsm_hp hsm_hp hbd_hp hbd_hp
    exact integral_mono (hint_prod hsm_fm hsm_fm hbd_fm hbd_fm) hint_hp hpt
  have hJm2m_le : Jm (2 * m) ≤ wilsonFluxMinus m M β := by
    rw [show 2 * m = m + m by omega, hJm_eq m m le_rfl le_rfl, ← hFluxMinus_eq]
    have hxm_val : (finSuccMod^[m] (0 : Fin (2 * m))).val = m := by
      rw [finSuccMod_iterate_val]; simp only [Fin.val_zero, zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    have hxm_ne0 : finSuccMod^[m] (0 : Fin (2 * m)) ≠ 0 := by
      intro h0; rw [h0] at hxm_val; simp at hxm_val; omega
    have hfm_eq : ∀ u0, f m u0 =
        polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0) * h u0 := by
      intro u0
      dsimp only [f, F, h]
      have hconst : ∀ p : P → SU2,
          polyakovLoop4 (tri.symm (u0, (p, fun _ => 1))) (finSuccMod^[m] 0, 0, 0) =
          polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0) := fun p => by
        refine polyakovLoop4_dep_bdry0 (Or.inr hxm_val) _ _ fun e hnp hnn => ?_
        simp [tri, reflectionTriEquiv, hnp, hnn]
      simp_rw [hconst, integral_const_mul]
    have hPm_fix : ∀ u0,
        polyakovLoop4 (tri.symm (sigma0Bdry u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0) =
          polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0) := by
      intro u0
      have h1 : polyakovLoop4 (tri.symm (sigma0Bdry u0, (fun _ => 1, fun _ => 1)))
          (finSuccMod^[m] 0, 0, 0) =
          polyakovLoop4 (centerFlipConfig4 (flip3Slice 0)
            (tri.symm (u0, (fun _ => 1, fun _ => 1)))) (finSuccMod^[m] 0, 0, 0) := by
        refine polyakovLoop4_dep_bdry0 (Or.inr hxm_val) _ _ fun e hnp hnn => ?_
        simp [tri, reflectionTriEquiv, centerFlipConfig4, sigma0Bdry, piMulEquiv, hnp, hnn]
      rw [h1, polyakovLoop4_flip3Slice]
      simp [hxm_ne0]
    have hpt : ∀ u0, fMinus m u0 * fMinus m u0 ≤ hMinus u0 ^ 2 := by
      intro u0
      have hfm : fMinus m u0 =
          polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0) * hMinus u0 := by
        dsimp only [fMinus, hMinus]
        rw [hfm_eq u0, hfm_eq (sigma0Bdry u0), hPm_fix u0]
        ring
      rw [hfm]
      have hP_le : |polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0)| ≤ 1 :=
        SU2.abs_normTrace_le_one _
      have hP_sq : (polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0)) ^ 2 ≤ 1 := by
        nlinarith [sq_abs (polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0)),
          abs_nonneg (polyakovLoop4 (tri.symm (u0, (fun _ => 1, fun _ => 1))) (finSuccMod^[m] 0, 0, 0))]
      nlinarith [sq_nonneg (hMinus u0)]
    have hsm_fm : StronglyMeasurable (fMinus m) := hsm_half_sub (hf_sm m) (hsm_comp (hf_sm m))
    have hbd_fm : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |fMinus m u0| ≤ C := by
      obtain ⟨C, hCnn, hC⟩ := hf_bd m
      refine ⟨C, hCnn, fun u0 => ?_⟩
      dsimp only [fMinus]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (f m u0) (f m (sigma0Bdry u0)), hC u0, hC (sigma0Bdry u0)]
    have hsm_hm : StronglyMeasurable hMinus := hsm_half_sub hh_sm (hsm_comp hh_sm)
    have hbd_hm : ∃ C : ℝ, 0 ≤ C ∧ ∀ u0, |hMinus u0| ≤ C := by
      obtain ⟨C, hCnn, hC⟩ := hh_bd
      refine ⟨C, hCnn, fun u0 => ?_⟩
      dsimp only [hMinus]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [abs_sub (h u0) (h (sigma0Bdry u0)), hC u0, hC (sigma0Bdry u0)]
    have hint_hm : Integrable (fun u0 => hMinus u0 ^ 2) (piHaar B) := by
      simpa only [sq] using hint_prod hsm_hm hsm_hm hbd_hm hbd_hm
    exact integral_mono (hint_prod hsm_fm hsm_fm hbd_fm hbd_fm) hint_hm hpt

  have hRecon : ∫ U, (polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) *
        wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) = Jm R + Jm (2 * m - R) := by
    by_cases hR0 : R = 0
    · subst hR0
      dsimp only [Jm]
      have h0lt : 0 < 2 * m := by omega
      simp [h0lt]
      ring
    · have hRpos : 1 ≤ R := by omega
      have hRlt : R < 2 * m := by omega
      have h2mRlt : 2 * m - R < 2 * m := by omega
      dsimp only [Jm]
      simp only [hRlt, h2mRlt, ↓reduceIte]
      have huntw : ∫ U, polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[2 * m - R] 0, 0, 0) *
            wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) =
          ∫ U, polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0) *
            wilsonWeight4 β U ∂configHaar4 (2 * m) (2 * M) := by
        rw [← integral_space0Shift4 (L := 2 * m) (T := 2 * M) (R : ℤ)
          (fun U => polyakovLoop4 U (0, 0, 0) *
            polyakovLoop4 U (finSuccMod^[2 * m - R] 0, 0, 0) * wilsonWeight4 β U)]
        refine integral_congr_ae (ae_of_all _ fun U => ?_)
        dsimp only [wilsonWeight4]
        rw [polyakovLoop4_space0Shift4, polyakovLoop4_space0Shift4, wilsonAction4_space0Shift4]
        have h1 : intModFin (2 * m) (((0 : Fin (2 * m)).val : ℤ) + (R : ℤ)) =
            finSuccMod^[R] (0 : Fin (2 * m)) := by
          rw [finSuccMod_iterate_zero]; simp
        have h2 : intModFin (2 * m) (((finSuccMod^[2 * m - R] (0 : Fin (2 * m))).val : ℤ) + (R : ℤ)) =
            (0 : Fin (2 * m)) := by
          rw [finSuccMod_iterate_zero, intModFin_add_intModFin]
          apply Fin.ext
          simp only [intModFin]
          have hsum : ((2 * m - R : ℕ) : ℤ) + (R : ℤ) = ((2 * m : ℕ) : ℤ) := by omega
          rw [hsum, Int.emod_self]; rfl
        rw [h1, h2]; ring
      have htw_neg : twistPolyInt m M β 0 (finSuccMod^[2 * m - R] 0) xLast =
          -twistPolyInt m M β 0 (finSuccMod^[R] 0) xLast := by
        have hsh := twistPolyInt_shift m M β 0 (finSuccMod^[2 * m - R] 0) xLast (R : ℤ)
        have h1 : intModFin (2 * m) (((0 : Fin (2 * m)).val : ℤ) + (R : ℤ)) =
            finSuccMod^[R] (0 : Fin (2 * m)) := by
          rw [finSuccMod_iterate_zero]; simp
        have h2 : intModFin (2 * m) (((finSuccMod^[2 * m - R] (0 : Fin (2 * m))).val : ℤ) + (R : ℤ)) =
            (0 : Fin (2 * m)) := by
          rw [finSuccMod_iterate_zero, intModFin_add_intModFin]
          apply Fin.ext
          simp only [intModFin]
          have hsum : ((2 * m - R : ℕ) : ℤ) + (R : ℤ) = ((2 * m : ℕ) : ℤ) := by omega
          rw [hsum, Int.emod_self]; rfl
        have h3 : intModFin (2 * m) ((xLast.val : ℤ) + (R : ℤ)) = ⟨R - 1, by omega⟩ := by
          apply Fin.ext
          simp only [intModFin, xLast]
          have hrew : ((2 * m - 1 : ℕ) : ℤ) + (R : ℤ) =
              ((2 * m : ℕ) : ℤ) * 1 + ((R - 1 : ℕ) : ℤ) := by omega
          rw [hrew, Int.mul_add_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
          omega
        have hsymm : twistPolyInt m M β (finSuccMod^[R] 0) 0 ⟨R - 1, by omega⟩ =
            twistPolyInt m M β 0 (finSuccMod^[R] 0) ⟨R - 1, by omega⟩ := by
          unfold twistPolyInt
          refine integral_congr_ae (ae_of_all _ fun U => by ring)
        rw [hsh, h1, h2, h3, hsymm]
        have hval : (finSuccMod^[R] (0 : Fin (2 * m))).val = R := by
          rw [finSuccMod_iterate_val]; simp only [Fin.val_zero, zero_add]
          exact Nat.mod_eq_of_lt hRlt
        exact twistPolyInt_move_lt m M hm β (finSuccMod^[R] 0) (R - 1) (by omega)
      rw [huntw, htw_neg]
      ring

  have h1 := log_convex_even_odd_rpow hm hJm_nn hJm_cs R (by omega)
  have h2 := log_convex_even_odd_rpow hm hJm_nn hJm_cs (2 * m - R) (by omega)
  have hJm0_nn : 0 ≤ Jm 0 := by simpa using hJm_nn 0 (by omega)
  have hJm2m_nn : 0 ≤ Jm (2 * m) := hJm_nn m le_rfl
  have hα_nn : (0 : ℝ) ≤ (R : ℝ) / (2 * m : ℝ) := by positivity
  have h1mα_nn : (0 : ℝ) ≤ 1 - (R : ℝ) / (2 * m : ℝ) := by
    have hle : (R : ℝ) ≤ (2 * m : ℝ) := by exact_mod_cast (by omega : R ≤ 2 * m)
    have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
    rw [sub_nonneg, div_le_one h2m_pos]
    exact hle
  have h2mR_exp : ((2 * m - R : ℕ) : ℝ) / (2 * m : ℝ) = 1 - (R : ℝ) / (2 * m : ℝ) := by
    have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
    rw [Nat.cast_sub (by omega : R ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [h2m_pos.ne']
  rw [h2mR_exp, sub_sub_cancel] at h2
  have hZp_nn : 0 ≤ wilsonFluxPlus m M β := (wilsonFluxPlus_pos m M hm hM β).le
  have hZm_nn : 0 ≤ wilsonFluxMinus m M β := wilsonFluxMinus_nonneg m M hm hM β
  have hb1 : Jm R ≤ wilsonFluxPlus m M β ^ (1 - (R : ℝ) / (2 * m : ℝ)) *
      wilsonFluxMinus m M β ^ ((R : ℝ) / (2 * m : ℝ)) := by
    refine (le_abs_self _).trans (h1.trans ?_)
    exact mul_le_mul (Real.rpow_le_rpow hJm0_nn hJm0_le h1mα_nn)
      (Real.rpow_le_rpow hJm2m_nn hJm2m_le hα_nn)
      (Real.rpow_nonneg hJm2m_nn _) (Real.rpow_nonneg hZp_nn _)
  have hb2 : Jm (2 * m - R) ≤ wilsonFluxMinus m M β ^ (1 - (R : ℝ) / (2 * m : ℝ)) *
      wilsonFluxPlus m M β ^ ((R : ℝ) / (2 * m : ℝ)) := by
    refine (le_abs_self _).trans (h2.trans ?_)
    rw [mul_comm (wilsonFluxMinus m M β ^ _)]
    exact mul_le_mul (Real.rpow_le_rpow hJm0_nn hJm0_le hα_nn)
      (Real.rpow_le_rpow hJm2m_nn hJm2m_le h1mα_nn)
      (Real.rpow_nonneg hJm2m_nn _) (Real.rpow_nonneg hZp_nn _)
  unfold wilsonExpect4
  rw [hRecon, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (add_le_add hb1 hb2) hZpos.le

theorem wilson4D_polyakov_le_flux_ratio (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (R : ℕ) (hR : R ≤ m) :
    0 ≤ wilsonExpect4 (2 * m) (2 * M) β
        (fun U => polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) ∧
    wilsonExpect4 (2 * m) (2 * M) β
        (fun U => polyakovLoop4 U (0, 0, 0) * polyakovLoop4 U (finSuccMod^[R] 0, 0, 0)) ≤
      2 * (wilsonVortexRatio m M β) ^ ((R : ℝ) / (2 * m : ℝ)) := by
  refine ⟨wilson4D_polyakov_nonneg m M hm hM β R, ?_⟩
  have hsharp := wilson4D_polyakov_le_flux_sharp m M hm hM β R hR
  let Zp := wilsonFluxPlus m M β
  let Zm := wilsonFluxMinus m M β
  let Z := wilsonPartition4 (2 * m) (2 * M) β
  let r := wilsonVortexRatio m M β
  let α : ℝ := (R : ℝ) / (2 * m : ℝ)
  have hZp_pos : 0 < Zp := wilsonFluxPlus_pos m M hm hM β
  have hZm_nn : 0 ≤ Zm := wilsonFluxMinus_nonneg m M hm hM β
  have hZ_pos : 0 < Z := wilsonPartition4_pos (2 * m) (2 * M) β
  have hZp_le_Z : Zp ≤ Z := wilsonFluxPlus_le_partition m M hm hM β
  have hr_nn : 0 ≤ r := wilsonVortexRatio_nonneg m M hm hM β
  have hr_le : r ≤ 1 := wilsonVortexRatio_le_one m M hm hM β
  have hα_le : α ≤ 1 - α := by
    dsimp only [α]
    have h2m_pos : (0 : ℝ) < (2 * m : ℝ) := by positivity
    have hRle : (R : ℝ) ≤ (m : ℝ) := by exact_mod_cast hR
    have hhalf : (R : ℝ) / (2 * m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ h2m_pos]; linarith
    linarith
  have hterm1 : Zp ^ (1 - α) * Zm ^ α = Zp * r ^ α := by
    have hZm_eq : Zm = Zp * r := by
      dsimp only [r, wilsonVortexRatio, Zp, Zm]
      exact (mul_div_cancel₀ _ hZp_pos.ne').symm
    rw [hZm_eq, Real.mul_rpow hZp_pos.le hr_nn, ← mul_assoc, ← Real.rpow_add hZp_pos,
      sub_add_cancel, Real.rpow_one]
  have hterm2 : Zm ^ (1 - α) * Zp ^ α = Zp * r ^ (1 - α) := by
    have hZm_eq : Zm = Zp * r := by
      dsimp only [r, wilsonVortexRatio, Zp, Zm]
      exact (mul_div_cancel₀ _ hZp_pos.ne').symm
    rw [hZm_eq, Real.mul_rpow hZp_pos.le hr_nn]
    calc
      Zp ^ (1 - α) * r ^ (1 - α) * Zp ^ α = (Zp ^ (1 - α) * Zp ^ α) * r ^ (1 - α) := by ring
      _ = Zp ^ (1 - α + α) * r ^ (1 - α) := by rw [← Real.rpow_add hZp_pos]
      _ = Zp * r ^ (1 - α) := by rw [sub_add_cancel, Real.rpow_one]
  have hr_mono : r ^ (1 - α) ≤ r ^ α := by
    by_cases hr0 : r = 0
    · rw [hr0]
      have h1mα_pos : 0 < 1 - α := by
        have hα_nn : 0 ≤ α := by dsimp only [α]; positivity
        linarith
      rw [Real.zero_rpow h1mα_pos.ne']
      exact Real.rpow_nonneg le_rfl _
    · exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne hr_nn (Ne.symm hr0)) hr_le hα_le
  have hnum : Zp ^ (1 - α) * Zm ^ α + Zm ^ (1 - α) * Zp ^ α ≤ Z * (2 * r ^ α) := by
    rw [hterm1, hterm2]
    have h1 : Zp * r ^ α + Zp * r ^ (1 - α) ≤ Zp * (2 * r ^ α) := by nlinarith
    have h2 : Zp * (2 * r ^ α) ≤ Z * (2 * r ^ α) :=
      mul_le_mul_of_nonneg_right hZp_le_Z (by positivity)
    exact h1.trans h2
  refine hsharp.trans ?_
  change (Zp ^ (1 - α) * Zm ^ α + Zm ^ (1 - α) * Zp ^ α) / Z ≤ 2 * r ^ α
  rw [div_le_iff₀ hZ_pos]
  linarith

end Step2

section MasterConfinement

theorem wilson4D_rect_loop_le_flux_ratio (m M : ℕ) (hm : 1 ≤ m) (hM : 1 ≤ M)
    [NeZero (2 * m)] [NeZero (2 * M)] (β : ℝ) (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ 2 * M) :
    |wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ ((T' : ℝ) / (2 * M : ℝ)) *
        (wilsonVortexRatio m M β) ^ (((R * T' : ℕ) : ℝ) / ((4 * m * M : ℕ) : ℝ)) := by
  have ⟨hW_nn, hpow⟩ := wilson4D_rect_loop_pow_le_wrapping m M hm hM β R T' hT'
  have ⟨_, hstep1b⟩ := wilson4D_wrapping_le_four_polyakov m M hm hM β R
  have ⟨_, hstep2⟩ := wilson4D_polyakov_le_flux_ratio m M hm hM β R hR
  have h2M_pos : (0 : ℝ) < (2 * M : ℝ) := by positivity
  have hinv_nn : (0 : ℝ) ≤ (2 * M : ℝ)⁻¹ := inv_nonneg.mpr h2M_pos.le
  have hr_nn : 0 ≤ wilsonVortexRatio m M β := wilsonVortexRatio_nonneg m M hm hM β
  have hW_le : wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ≤
      8 * (wilsonVortexRatio m M β) ^ ((R : ℝ) / (2 * m : ℝ)) := by linarith
  have h1 := Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hpow hinv_nn
  have hL : (|wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| ^ (2 * M)) ^ ((2 * M : ℝ)⁻¹) =
      |wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R T')| := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), Nat.cast_mul, Nat.cast_ofNat,
      mul_inv_cancel₀ h2M_pos.ne', Real.rpow_one]
  have hR1 : (wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ^ T') ^ ((2 * M : ℝ)⁻¹) =
      wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ^ ((T' : ℝ) / (2 * M : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hW_nn, div_eq_mul_inv]
  rw [hL, hR1] at h1
  have h2 : wilsonExpect4 (2 * m) (2 * M) β (rectWilsonLoop4 R (2 * M)) ^ ((T' : ℝ) / (2 * M : ℝ)) ≤
      (8 * (wilsonVortexRatio m M β) ^ ((R : ℝ) / (2 * m : ℝ))) ^ ((T' : ℝ) / (2 * M : ℝ)) :=
    Real.rpow_le_rpow hW_nn hW_le (by positivity)
  have h3 : (8 * (wilsonVortexRatio m M β) ^ ((R : ℝ) / (2 * m : ℝ))) ^ ((T' : ℝ) / (2 * M : ℝ)) =
      (8 : ℝ) ^ ((T' : ℝ) / (2 * M : ℝ)) *
        (wilsonVortexRatio m M β) ^ (((R * T' : ℕ) : ℝ) / ((4 * m * M : ℕ) : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hr_nn _), ← Real.rpow_mul hr_nn]
    congr 1; congr 1
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hm_ne, hM_ne]
    ring
  exact h1.trans (h2.trans h3.le)

def swap03Dir : Fin 4 ≃ Fin 4 where
  toFun
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 0
  invFun
    | 0 => 3
    | 1 => 1
    | 2 => 2
    | 3 => 0
  left_inv μ := by fin_cases μ <;> rfl
  right_inv μ := by fin_cases μ <;> rfl

def swap03Site {L : ℕ} : Site4 L L ≃ Site4 L L where
  toFun x := (x.2.2.2, x.2.1, x.2.2.1, x.1)
  invFun x := (x.2.2.2, x.2.1, x.2.2.1, x.1)
  left_inv := fun ⟨_, _, _, _⟩ => rfl
  right_inv := fun ⟨_, _, _, _⟩ => rfl

def swap03Link {L : ℕ} : Link4 L L ≃ Link4 L L where
  toFun e := (swap03Site e.1, swap03Dir e.2)
  invFun e := (swap03Site.symm e.1, swap03Dir.symm e.2)
  left_inv := fun ⟨x, μ⟩ => Prod.ext (swap03Site.left_inv x) (swap03Dir.left_inv μ)
  right_inv := fun ⟨x, μ⟩ => Prod.ext (swap03Site.right_inv x) (swap03Dir.right_inv μ)

lemma wilsonExpect4_rect_swap (L : ℕ) [NeZero L] (β : ℝ) (R T' : ℕ) :
    wilsonExpect4 L L β (rectWilsonLoop4 R T') = wilsonExpect4 L L β (rectWilsonLoop4 T' R) := by
  have hstep : ∀ (x : Site4 L L) (μ : Fin 4),
      swap03Site (stepSite4 x μ) = stepSite4 (swap03Site x) (swap03Dir μ) := by
    intro ⟨x0, x1, x2, x3⟩ μ; fin_cases μ <;> rfl
  have hback : ∀ (x : Site4 L L) (μ : Fin 4),
      swap03Site (backSite4 x μ) = backSite4 (swap03Site x) (swap03Dir μ) := by
    intro ⟨x0, x1, x2, x3⟩ μ; fin_cases μ <;> rfl
  have hact : ∀ U : Config4 L L, wilsonAction4 β (piPermEquiv swap03Link U) = wilsonAction4 β U := by
    intro U
    unfold wilsonAction4
    congr 1
    have hplaq : ∀ (x : Site4 L L) (μ ν : Fin 4),
        plaquetteHol4 (piPermEquiv swap03Link U) x μ ν =
          plaquetteHol4 U (swap03Site x) (swap03Dir μ) (swap03Dir ν) := fun x μ ν => by
      simp [plaquetteHol4, piPermEquiv, swap03Link, hstep]
    have hsum_site : ∀ x : Site4 L L,
        (∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 (piPermEquiv swap03Link U) x p.1 p.2)) =
        ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U (swap03Site x) p.1 p.2) := by
      intro x
      have hlist : plaqPairs4 = {(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} := by decide
      rw [hlist]
      have hm1 : ((0, 1) : Fin 4 × Fin 4) ∉ ({(0, 2), (0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm2 : ((0, 2) : Fin 4 × Fin 4) ∉ ({(0, 3), (1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm3 : ((0, 3) : Fin 4 × Fin 4) ∉ ({(1, 2), (1, 3), (2, 3)} : Finset _) := by decide
      have hm4 : ((1, 2) : Fin 4 × Fin 4) ∉ ({(1, 3), (2, 3)} : Finset _) := by decide
      have hm5 : ((1, 3) : Fin 4 × Fin 4) ∉ ({(2, 3)} : Finset _) := by decide
      simp only [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_insert hm3,
        Finset.sum_insert hm4, Finset.sum_insert hm5, Finset.sum_singleton, hplaq]
      have hs01 : SU2.normTrace (plaquetteHol4 U (swap03Site x) (swap03Dir 0) (swap03Dir 1)) =
          SU2.normTrace (plaquetteHol4 U (swap03Site x) 1 3) := by
        change SU2.normTrace (plaquetteHol4 U (swap03Site x) 3 1) = _
        rw [plaquetteHol4_swap, SU2.normTrace_inv]
      have hs02 : SU2.normTrace (plaquetteHol4 U (swap03Site x) (swap03Dir 0) (swap03Dir 2)) =
          SU2.normTrace (plaquetteHol4 U (swap03Site x) 2 3) := by
        change SU2.normTrace (plaquetteHol4 U (swap03Site x) 3 2) = _
        rw [plaquetteHol4_swap, SU2.normTrace_inv]
      have hs03 : SU2.normTrace (plaquetteHol4 U (swap03Site x) (swap03Dir 0) (swap03Dir 3)) =
          SU2.normTrace (plaquetteHol4 U (swap03Site x) 0 3) := by
        change SU2.normTrace (plaquetteHol4 U (swap03Site x) 3 0) = _
        rw [plaquetteHol4_swap, SU2.normTrace_inv]
      have hs12 : SU2.normTrace (plaquetteHol4 U (swap03Site x) (swap03Dir 1) (swap03Dir 2)) =
          SU2.normTrace (plaquetteHol4 U (swap03Site x) 1 2) := rfl
      have hs13 : SU2.normTrace (plaquetteHol4 U (swap03Site x) (swap03Dir 1) (swap03Dir 3)) =
          SU2.normTrace (plaquetteHol4 U (swap03Site x) 0 1) := by
        change SU2.normTrace (plaquetteHol4 U (swap03Site x) 1 0) = _
        rw [plaquetteHol4_swap, SU2.normTrace_inv]
      have hs23 : SU2.normTrace (plaquetteHol4 U (swap03Site x) (swap03Dir 2) (swap03Dir 3)) =
          SU2.normTrace (plaquetteHol4 U (swap03Site x) 0 2) := by
        change SU2.normTrace (plaquetteHol4 U (swap03Site x) 2 0) = _
        rw [plaquetteHol4_swap, SU2.normTrace_inv]
      rw [hs01, hs02, hs03, hs12, hs13, hs23]
      ring
    simp_rw [hsum_site]
    exact swap03Site.sum_comp
      (fun y => ∑ p ∈ plaqPairs4, SU2.normTrace (plaquetteHol4 U y p.1 p.2))
  have hloop_hol : ∀ (U : Config4 L L) (x : Site4 L L) (ds : List (Fin 4 × Bool)),
      wilsonLoopHol4 (piPermEquiv swap03Link U) x ds =
        wilsonLoopHol4 U (swap03Site x) (ds.map fun d => (swap03Dir d.1, d.2)) := by
    intro U x ds
    induction ds generalizing x with
    | nil => rfl
    | cons d ds ih =>
      rcases d with ⟨μ, b⟩
      cases b
      · simp only [List.map_cons, wilsonLoopHol4, stepHol4, stepDir4, Bool.false_eq_true, ↓reduceIte]
        rw [ih (backSite4 x μ)]
        change (U (swap03Site (backSite4 x μ), swap03Dir μ))⁻¹ * _ = _
        rw [hback]
      · simp only [List.map_cons, wilsonLoopHol4, stepHol4, stepDir4, ↓reduceIte]
        rw [ih (stepSite4 x μ), hstep]
        rfl
  have hrect_swap : ∀ U : Config4 L L,
      rectWilsonLoop4 R T' (piPermEquiv swap03Link U) = rectWilsonLoop4 T' R U := by
    intro U
    rw [← rectWilsonLoop4_reverse_eq T' R U]
    unfold rectWilsonLoop4 wilsonLoop4
    rw [hloop_hol]
    have horig : swap03Site (origin4 L L) = origin4 L L := rfl
    have hsteps : (rectLoopSteps R T').map (fun d => (swap03Dir d.1, d.2)) =
        revSteps (rectLoopSteps T' R) := by
      unfold rectLoopSteps revSteps
      simp [List.map_append, List.map_replicate, List.reverse_append, List.reverse_replicate,
        swap03Dir, List.append_assoc]
    rw [horig, hsteps]
  unfold wilsonExpect4
  congr 1
  have hmp : MeasurePreserving (piPermEquiv (swap03Link (L := L))) (configHaar4 L L) (configHaar4 L L) :=
    measurePreserving_piHaar_perm swap03Link
  rw [← hmp.integral_comp' (g := fun U => rectWilsonLoop4 R T' U * wilsonWeight4 β U)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only [wilsonWeight4]
  rw [hrect_swap, hact]

theorem wilson4D_rect_loop_le_flux_ratio_symm (m : ℕ) (hm : 1 ≤ m) [NeZero (2 * m)]
    (β : ℝ) (R T' : ℕ) (hR : R ≤ m) (hT' : T' ≤ m) :
    |wilsonExpect4 (2 * m) (2 * m) β (rectWilsonLoop4 R T')| ≤
      (8 : ℝ) ^ (((min R T' : ℕ) : ℝ) / (2 * m : ℝ)) *
        (wilsonVortexRatio m m β) ^ (((R * T' : ℕ) : ℝ) / ((4 * m * m : ℕ) : ℝ)) := by
  by_cases hle : T' ≤ R
  · have hmin : min R T' = T' := min_eq_right hle
    rw [hmin]
    exact wilson4D_rect_loop_le_flux_ratio m m hm hm β R T' hR (by omega)
  · have hmin : min R T' = R := min_eq_left (by omega)
    rw [hmin, wilsonExpect4_rect_swap (2 * m) β R T']
    simpa only [mul_comm T' R] using
      wilson4D_rect_loop_le_flux_ratio m m hm hm β T' R hT' (by omega)

theorem wilson4D_area_law_of_vortex_decay {β σ C₀ : ℝ} (_hσ : 0 < σ) (hC₀ : 0 < C₀)
    {m M : ℕ → ℕ} [∀ k, NeZero (m k)] [∀ k, NeZero (M k)]
    (hm : Tendsto m atTop atTop) (hM : Tendsto M atTop atTop)
    {ω : (ConfigZ4 → ℝ) → ℝ}
    (hlim : ∀ {F : ConfigZ4 → ℝ}, IsLocalObs4 F →
      Tendsto (fun k =>
        wilsonExpect4 (2 * m k) (2 * M k) β
          (fun U => F (pullbackConfig (projPeriodic (2 * m k) (2 * M k)) U)))
      atTop (𝓝 (ω F)))
    (hvortex : ∀ᶠ k in atTop,
      wilsonVortexRatio (m k) (M k) β ≤ C₀ * Real.exp (-σ * ((4 * m k * M k : ℕ) : ℝ)))
    (R T' : ℕ) (_hR : 1 ≤ R) (_hT' : 1 ≤ T') :
    |ω (rectWilsonLoopZ4 R T')| ≤ Real.exp (-σ * (R : ℝ) * (T' : ℝ)) := by
  have hlim_rect : Tendsto (fun k =>
      |wilsonExpect4 (2 * m k) (2 * M k) β (rectWilsonLoop4 R T')|)
      atTop (𝓝 |ω (rectWilsonLoopZ4 R T')|) := by
    have h0 := hlim (rectWilsonLoopZ4_isLocalObs4 R T')
    have hfun : (fun k => wilsonExpect4 (2 * m k) (2 * M k) β
        (fun U => rectWilsonLoopZ4 R T' (pullbackConfig (projPeriodic (2 * m k) (2 * M k)) U))) =
        fun k => wilsonExpect4 (2 * m k) (2 * M k) β (rectWilsonLoop4 R T') := by
      funext k
      congr 1; funext U
      exact rectWilsonLoopZ4_pullback (2 * m k) (2 * M k) R T' U
    rw [hfun] at h0
    exact (continuous_abs.tendsto _).comp h0
  let rhs : ℕ → ℝ := fun k =>
    (8 : ℝ) ^ ((T' : ℝ) / (2 * M k : ℝ)) *
    C₀ ^ (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)) *
    Real.exp (-σ * (R : ℝ) * (T' : ℝ))
  have hev_le : ∀ᶠ k in atTop,
      |wilsonExpect4 (2 * m k) (2 * M k) β (rectWilsonLoop4 R T')| ≤ rhs k := by
    have hmR : ∀ᶠ k in atTop, R ≤ m k := hm.eventually (eventually_ge_atTop R)
    have hMT : ∀ᶠ k in atTop, T' ≤ M k := hM.eventually (eventually_ge_atTop T')
    filter_upwards [hvortex, hmR, hMT] with k hvk hmk hMk
    have hm1 : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m k))
    have hM1 : 1 ≤ M k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (M k))
    have hfin := wilson4D_rect_loop_le_flux_ratio (m k) (M k) hm1 hM1 β R T' hmk (by omega)
    have hr_nn : 0 ≤ wilsonVortexRatio (m k) (M k) β :=
      wilsonVortexRatio_nonneg (m k) (M k) hm1 hM1 β
    have hexp_nn : (0 : ℝ) ≤ ((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ) := by positivity
    have hstep : (wilsonVortexRatio (m k) (M k) β) ^ (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)) ≤
        (C₀ * Real.exp (-σ * ((4 * m k * M k : ℕ) : ℝ))) ^
          (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)) :=
      Real.rpow_le_rpow hr_nn hvk hexp_nn
    have harea_pos : (0 : ℝ) < ((4 * m k * M k : ℕ) : ℝ) := by positivity
    have hsimp : (C₀ * Real.exp (-σ * ((4 * m k * M k : ℕ) : ℝ))) ^
          (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)) =
        C₀ ^ (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)) *
          Real.exp (-σ * (R : ℝ) * (T' : ℝ)) := by
      rw [Real.mul_rpow hC₀.le (Real.exp_pos _).le, ← Real.exp_mul]
      congr 1; congr 1
      have hne : ((4 * m k * M k : ℕ) : ℝ) ≠ 0 := harea_pos.ne'
      calc
        -σ * ((4 * m k * M k : ℕ) : ℝ) * (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ))
            = -σ * (((R * T' : ℕ) : ℝ) * (((4 * m k * M k : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ))) := by ring
        _ = -σ * ((R * T' : ℕ) : ℝ) := by rw [div_self hne, mul_one]
        _ = -σ * (R : ℝ) * (T' : ℝ) := by rw [Nat.cast_mul]; ring
    have hmul := mul_le_mul_of_nonneg_left (hstep.trans hsimp.le)
      (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 8) ((T' : ℝ) / (2 * M k : ℝ)))
    dsimp only [rhs]
    linarith [hfin, hmul]
  have hlim_rhs : Tendsto rhs atTop (𝓝 (Real.exp (-σ * (R : ℝ) * (T' : ℝ)))) := by
    have hM_real : Tendsto (fun k => (2 * M k : ℝ)) atTop atTop := by
      have h1 : Tendsto (fun k => ((M k : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp hM
      have h2 := h1.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
      simpa using h2
    have hA_real : Tendsto (fun k => ((4 * m k * M k : ℕ) : ℝ)) atTop atTop := by
      have hnat : Tendsto (fun k => 4 * m k * M k) atTop atTop :=
        tendsto_atTop_mono (fun k => by
          have hm1 : 1 ≤ m k := Nat.one_le_iff_ne_zero.mpr (NeZero.ne (m k))
          nlinarith : ∀ k, M k ≤ 4 * m k * M k) hM
      exact tendsto_natCast_atTop_atTop.comp hnat
    have he1 : Tendsto (fun k => (T' : ℝ) / (2 * M k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hM_real
    have he2 : Tendsto (fun k => ((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hA_real
    have h8 : Tendsto (fun k => (8 : ℝ) ^ ((T' : ℝ) / (2 * M k : ℝ))) atTop (𝓝 1) := by
      have harg : Tendsto (fun k => Real.log 8 * ((T' : ℝ) / (2 * M k : ℝ))) atTop (𝓝 0) := by
        simpa using he1.const_mul (Real.log 8)
      have hexp : Tendsto (fun k => Real.exp (Real.log 8 * ((T' : ℝ) / (2 * M k : ℝ))))
          atTop (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp harg
      rw [Real.exp_zero] at hexp
      exact hexp.congr fun k => (Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 8) _).symm
    have hC : Tendsto (fun k => C₀ ^ (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ))) atTop (𝓝 1) := by
      have harg : Tendsto (fun k => Real.log C₀ * (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ)))
          atTop (𝓝 0) := by
        simpa using he2.const_mul (Real.log C₀)
      have hexp : Tendsto (fun k => Real.exp (Real.log C₀ * (((R * T' : ℕ) : ℝ) / ((4 * m k * M k : ℕ) : ℝ))))
          atTop (𝓝 (Real.exp 0)) := (Real.continuous_exp.tendsto 0).comp harg
      rw [Real.exp_zero] at hexp
      exact hexp.congr fun k => (Real.rpow_def_of_pos hC₀ _).symm
    have hprod := (h8.mul hC).mul (tendsto_const_nhds (x := Real.exp (-σ * (R : ℝ) * (T' : ℝ))))
    simpa [rhs] using hprod
  exact le_of_tendsto_of_tendsto hlim_rect hlim_rhs hev_le

end MasterConfinement

end YMMassGap.Strings
end
