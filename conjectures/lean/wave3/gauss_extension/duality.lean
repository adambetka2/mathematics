module
public import wave3.gauss_extension.hardy
public import Mathlib.Analysis.Normed.Module.HahnBanach
@[expose] public section
noncomputable section
namespace Wave3.Gauss
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Factor the source through the tested radial derivative, then extend. -/
lemma represent [CompleteSpace E] {V : Type} [AddCommGroup V] [Module ℝ V]
    (D S : V →ₗ[ℝ] E) (hd : ∀ φ, ‖S φ‖ ≤ ‖D φ‖) (h : E) :
    ∃ d : E, ‖d‖ ≤ ‖h‖ ∧ ∀ φ, ⟪d,D φ⟫ = -⟪h,S φ⟫ := by
  obtain ⟨j,hj⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have he (z : LinearMap.range D) : D (j z) = z :=
    congrArg Subtype.val (LinearMap.congr_fun hj z)
  have he' (φ : V) : S (j (D.rangeRestrict φ)) = S φ := by
    have hh := hd (j (D.rangeRestrict φ) - φ)
    rw [map_sub,map_sub,he,show (D.rangeRestrict φ).val = D φ from rfl,sub_self,norm_zero] at hh
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hh (norm_nonneg _)))
  let L : LinearMap.range D →ₗ[ℝ] ℝ := {
    toFun := fun z => -⟪h,S (j z)⟫
    map_add' := by intros; simp [inner_add_right,add_comm]
    map_smul' := by intros; simp [real_inner_smul_right] }
  have hb (z) : ‖L z‖ ≤ ‖h‖ * ‖z‖ := by
    change ‖-⟪h,S (j z)⟫‖ ≤ _
    rw [norm_neg,Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (hd _).trans_eq (congrArg norm (he z))
  obtain ⟨l,hl,hn⟩ := exists_extension_norm_eq _ (L.mkContinuous _ hb)
  refine ⟨(InnerProductSpace.toDual ℝ E).symm l,?_,fun φ => ?_⟩
  · rw [LinearIsometryEquiv.norm_map,hn]
    exact L.mkContinuous_norm_le (norm_nonneg _) hb
  rw [InnerProductSpace.toDual_symm_apply]
  exact (hl (D.rangeRestrict φ)).trans (congrArg (fun z => -⟪h,z⟫) (he' φ))

def tests (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    Submodule ℝ (X → E) where
  carrier := {φ | Test φ}
  zero_mem' := ⟨contDiff_const,HasCompactSupport.zero⟩
  add_mem' := fun {_f _g} hf hg => ⟨hf.1.add hg.1,hf.2.add hg.2⟩
  smul_mem' := fun r _f hf => ⟨hf.1.const_smul r,
    HasCompactSupport.smul_left (f := fun _ => r) hf.2⟩

lemma test_ok (φ : tests E) : Test φ.val := φ.property

variable {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {R : ℝ} {A : Field E}

def Dmap (ha : ∀ φ : X → E, Test φ → MemLp (radial R A φ) 2 μ) :
    tests E →ₗ[ℝ] Lp E 2 μ where
  toFun := fun φ => (ha _ (test_ok φ)).toLp _
  map_add' := by
    intro f g
    have h : radial R A (f+g : tests E).val = radial R A f.val + radial R A g.val := by
      funext x
      simp only [radial,Submodule.coe_add,fderiv_add ((test_ok f).1.differentiable (by simp) x)
        ((test_ok g).1.differentiable (by simp) x),show ∀ u v : X →L[ℝ] E, (u+v) x = u x + v x from fun _ _ => rfl,Pi.add_apply,
        map_add,smul_add]
      abel
    exact Lp.ext (by
      filter_upwards [(ha _ (test_ok (f+g))).coeFn_toLp, (ha _ (test_ok f)).coeFn_toLp,
        (ha _ (test_ok g)).coeFn_toLp, Lp.coeFn_add ((ha _ (test_ok f)).toLp _)
          ((ha _ (test_ok g)).toLp _)] with x he hf hg he'
      rw [he,he',Pi.add_apply,hf,hg,h]; rfl)
  map_smul' := by
    intro r f
    have h : radial R A (r • f : tests E).val = r • radial R A f.val := by
      funext x
      simp only [radial,Submodule.coe_smul_of_tower,fderiv_const_smul
        ((test_ok f).1.differentiable (by simp) x),show ∀ u : X →L[ℝ] E, (r • u) x = r • u x from fun _ => rfl,Pi.smul_apply,
        map_smul,← smul_add]
      exact smul_comm _ _ _
    apply Lp.ext
    filter_upwards [(ha _ (test_ok (r • f))).coeFn_toLp, (ha _ (test_ok f)).coeFn_toLp,
      Lp.coeFn_smul r ((ha _ (test_ok f)).toLp _)] with x he hf he'
    rw [RingHom.id_apply,he,he',Pi.smul_apply,hf,h]; rfl

def Smap (μ : Measure X) [IsFiniteMeasureOnCompacts μ] (hR : 0 < R) :
    tests E →ₗ[ℝ] Lp E 2 μ where
  toFun := fun φ => ((test_ok φ).scaled_mem hR μ).toLp _
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [((test_ok (f+g)).scaled_mem hR μ).coeFn_toLp,
      ((test_ok f).scaled_mem hR μ).coeFn_toLp, ((test_ok g).scaled_mem hR μ).coeFn_toLp,
      Lp.coeFn_add (((test_ok f).scaled_mem hR μ).toLp _)
        (((test_ok g).scaled_mem hR μ).toLp _)] with x he hf hg he'
    rw [he,he',Pi.add_apply,hf,hg]
    exact smul_add _ _ _
  map_smul' := by
    intro r f
    apply Lp.ext
    filter_upwards [((test_ok (r • f)).scaled_mem hR μ).coeFn_toLp,
      ((test_ok f).scaled_mem hR μ).coeFn_toLp,
      Lp.coeFn_smul r (((test_ok f).scaled_mem hR μ).toLp _)] with x he hf he'
    simp only [RingHom.id_apply,he,he',Pi.smul_apply,hf]
    exact smul_comm _ _ _
end Wave3.Gauss
