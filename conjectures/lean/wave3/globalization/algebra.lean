module
public import wave3.globalization.statement
@[expose] public section
noncomputable section
namespace Wave3.Global
open scoped ContDiff Manifold
variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {p : ℕ}

def forms (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M] :
    Submodule ℝ (TM I M → ℝ) where
  carrier := {u | ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧ d I f = u}
  zero_mem' := ⟨0, contMDiff_const, by funext; simp [d]⟩
  add_mem' := by
    rintro _ _ ⟨f,hf,rfl⟩ ⟨g,hg,rfl⟩
    refine ⟨f+g,hf.add hg,?_⟩
    funext w
    simp [d,mvfderiv_add (hf.mdifferentiable (by simp) w.1) (hg.mdifferentiable (by simp) w.1)]
  smul_mem' := by
    rintro c _ ⟨f,hf,rfl⟩
    refine ⟨c • f,(show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => c) from contMDiff_const).smul hf,?_⟩
    funext w
    simp [d,mvfderiv_const_smul]

lemma weighted (hp : 2 ≤ p) {a z : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    (fun w : TM I M => a w.1 * d I z w ^ p) ∈ powers (forms I M) p := by
  obtain ⟨n,rfl⟩ : ∃ n, p = 2+n := ⟨p-2, by omega⟩
  have mem {f : M → ℝ} (h : ContMDiff I 𝓘(ℝ) ∞ f) : d I f ∈ forms I M := ⟨f,h,rfl⟩
  have h₁ := combine (linear (mem (show ContMDiff I 𝓘(ℝ) ∞ (a*z) from ha.smul hz))) (linear (mem hz))
  have h₂ := combine (linear (mem ha)) (linear (mem (show ContMDiff I 𝓘(ℝ) ∞ (z*z) from hz.smul hz)))
  have h := combine (Submodule.sub_mem _ h₁
    (Submodule.smul_mem _ ((2:ℝ)⁻¹) h₂)) (atom (mem hz) n)
  convert h using 1
  funext w
  have da := ha.mdifferentiable (by simp) w.1
  have dz := hz.mdifferentiable (by simp) w.1
  simp [d,mvfderiv_mul da dz,mvfderiv_mul dz dz,pow_add]
  ring

lemma module_mul (hp : 2 ≤ p) {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    {g : TM I M → ℝ} (hg : g ∈ powers (forms I M) p) :
    (fun w : TM I M => a w.1 * g w) ∈ powers (forms I M) p := by
  induction hg using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨⟨_,f,hf,rfl⟩,rfl⟩ := hu
    exact weighted hp ha hf
  | zero => simpa only [Pi.zero_apply,mul_zero,Pi.zero_def] using (powers (forms I M) p).zero_mem
  | add u v _ _ hu hv =>
    simpa [← mul_add,Pi.add_def] using (powers (forms I M) p).add_mem hu hv
  | smul c u _ hu =>
    convert (powers (forms I M) p).smul_mem c hu using 1
    funext; simp; ring

lemma monomial (z : Fin p → M → ℝ) (hz : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (z i)) :
    (fun w => ∏ i, d I (z i) w) ∈ powers (forms I M) p := by
  induction p with
  | zero =>
    have h := atom (forms I M).zero_mem 0
    simpa [Pi.one_def] using h
  | succ p ih =>
    have h := combine (ih (fun i => z i.succ) (fun i => hz _))
      (linear (show d I (z 0) ∈ forms I M from ⟨_,hz _,rfl⟩))
    convert h using 1
    funext; simp [Fin.prod_univ_succ,mul_comm]
end Wave3.Global
