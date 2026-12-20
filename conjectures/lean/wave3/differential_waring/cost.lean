module
public import wave3.differential_waring.statement
public import wave3.differential_waring.strip
public import wave3.differential_waring.plane
@[expose] public section
noncomputable section
namespace Wave3.Waring
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Wave3.Global Wave3.Formal Gromov.Targets Matrix
open scoped Manifold ContDiff
open Set Filter Topology
open HigherOrderPDE.Waring.Cone HigherOrderPDE.Waring.Exact.Lower
variable {n p m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
local notation "I" => 𝓘(ℝ,R n)

lemma transfer {z a : M → ℝ} (hz : ContMDiff I 𝓘(ℝ) ∞ z) (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (k : ℝ) (H : Plane → R m)
    (hh : ∀ x, ContDiffAt ℝ ∞ H (z x,a x))
    (he : ∀ x v, powerSum p (fderiv ℝ H (z x,a x) v) = a x * v.1 ^ p) :
    Decomposes p m (fun w : TM I M => k^p * a w.1 * d I z w ^ p) := by
  let f := fun x => (z x,a x)
  have hf : ContMDiff I 𝓘(ℝ,Plane) ∞ f := hz.prodMk_space ha
  let L := fun i : Fin m => k • (ContinuousLinearMap.proj i : R m →L[ℝ] ℝ)
  have hs (i) (x) : ContDiffAt ℝ ∞ (L i ∘ H) (f x) :=
    (L i).contDiff.contDiffAt.comp _ (hh x)
  refine ⟨fun i => (L i ∘ H) ∘ f,fun i x => (hs i x).contMDiffAt.comp x (hf x),?_⟩
  rintro ⟨x,v⟩
  let u := mvfderiv I f x v
  have hu : d I z ⟨x,v⟩ = u.1 := by
    have e := chain hf (g := ContinuousLinearMap.fst ℝ ℝ ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ).contDiff.contDiffAt v
    rw [(ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.fderiv] at e
    exact e
  have h (i) : d I ((L i ∘ H) ∘ f) ⟨x,v⟩ = k * fderiv ℝ H (z x,a x) u i := by
    rw [chain hf (hs i x),((L i).hasFDerivAt.comp (f x)
      ((hh x).differentiableAt (by simp)).hasFDerivAt).fderiv]
    rfl
  simp_rw [h,mul_pow]
  rw [← Finset.mul_sum,hu, mul_assoc]
  exact congrArg (k^p * ·) (he x u)

theorem general_cost (hp : 2 ≤ p) (ho : Odd p) {z a : M → ℝ}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
    Decomposes p (2*p) (fun w : TM I M => a w.1 * d I z w ^ p) := by
  obtain ⟨H,hh,he⟩ := global_plane hp ho
  simpa only [one_pow,one_mul] using transfer (p := p) hz ha 1 H
    (fun _ => hh.contDiffAt) (fun x => he (z x,a x))

theorem compact_cost [CompactSpace M] (hp : 2 ≤ p) (ho : Odd p) {z a : M → ℝ}
    (hz : ContMDiff I 𝓘(ℝ) ∞ z) (ha : ContMDiff I 𝓘(ℝ) ∞ a) :
    Decomposes p (p+2) (fun w : TM I M => a w.1 * d I z w ^ p) := by
  obtain ⟨H,hH⟩ := strip_full hp ho
  obtain ⟨B,hB⟩ := (isCompact_range ha.continuous.abs).bddAbove
  let C := |B| + 1
  have hc : 0 < C := by unfold C; positivity
  let b := fun x => C⁻¹ * a x
  have hb : ContMDiff I 𝓘(ℝ) ∞ b :=
    (show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => C⁻¹) from contMDiff_const).smul ha
  have e (x) : |b x| < 1 := by
    rw [show b x = a x / C by simp [b,div_eq_mul_inv,mul_comm],abs_div,abs_of_pos hc,
      div_lt_iff₀ hc,one_mul]
    exact lt_of_le_of_lt (hB (mem_range_self x)) (by unfold C; linarith [le_abs_self B])
  have ht := transfer (p := p) hz hb (Formal.root p C) H
    (fun x => (hH (z x,b x) (e x)).1) (fun x => (hH (z x,b x) (e x)).2)
  simpa only [Formal.root_pow ho,b,← mul_assoc,mul_inv_cancel₀ hc.ne',one_mul] using ht
end Wave3.Waring
