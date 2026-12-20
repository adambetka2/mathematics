module
public import wave3.local_embedding.tables
public import wave3.local_embedding.positive
@[expose] public section
noncomputable section
namespace Wave3.Long
open Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000


lemma real_factor : cast seed = (cast basis)ᵀ * cast metric * cast basis := by
  rw [factor,cast_mul,cast_mul,cast_tr]

lemma rank_six : (cast seed).rank = 6 := by
  have hm : (cast metric).rank = 6 := by
    rw [Matrix.rank_of_isUnit _ pd.isUnit,Fintype.card_fin]
  have e : (cast incl)ᵀ * cast seed * cast incl = cast metric := by
    rw [real_factor,←Matrix.mul_assoc,←Matrix.mul_assoc,←Matrix.transpose_mul,
      restrict,transpose_one,one_mul,Matrix.mul_assoc,restrict,mul_one]
  apply le_antisymm
  · rw [real_factor]
    apply le_trans _ hm.le
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [←hm,←e]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

lemma q_inj : Function.Injective ((cast quadrics)ᵀ).mulVec := by
  have e : (cast diagIncl)ᵀ * (cast quadrics)ᵀ = 1 := by
    rw [←Matrix.transpose_mul,independent,transpose_one]
  intro x y he
  have h := congrArg (fun u => (cast diagIncl)ᵀ *ᵥ u) he
  simpa only [Matrix.mulVec_mulVec,e,Matrix.one_mulVec] using h

lemma nullspace (u : Fin 10 → ℝ) :
    cast seed *ᵥ u = 0 ↔ ∃ z, (cast quadrics)ᵀ *ᵥ z = u := by
  have sub : LinearMap.range ((cast quadrics)ᵀ).mulVecLin ≤
      LinearMap.ker (cast seed).mulVecLin := by
    rintro _ ⟨z,rfl⟩
    simp only [LinearMap.mem_ker,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,annihilate,Matrix.zero_mulVec]
  have bd := (cast seed).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,rank_six,Module.finrank_pi,Fintype.card_fin] at bd
  have inj : Function.Injective ((cast quadrics)ᵀ).mulVecLin := q_inj
  have eq := Submodule.eq_of_le_of_finrank_le sub (by
    rw [LinearMap.finrank_range_of_inj inj,Module.finrank_pi,Fintype.card_fin]
    omega)
  change u ∈ LinearMap.ker (cast seed).mulVecLin ↔ u ∈ LinearMap.range ((cast quadrics)ᵀ).mulVecLin
  rw [eq]

lemma onto : Function.Surjective (cast gauss).mulVec := by
  intro u
  refine ⟨(1221:ℝ)⁻¹ • (cast right *ᵥ u),?_⟩
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,gauss_right,Matrix.smul_mulVec,
    Matrix.one_mulVec,inv_smul_smul₀ (by norm_num : (1221 : ℝ) ≠ 0)]

lemma line (t : Fin 21 → ℝ) :
    cast gauss *ᵥ t = 0 ↔ ∃ c : ℝ, t = c • weights := by
  have hw : weights ≠ 0 := by
    intro he
    have e : weights 0 = (37 : ℝ) := by norm_num [weights,slot,metric]
    rw [he,Pi.zero_apply] at e
    norm_num at e
  have sub : Submodule.span ℝ ({weights} : Set (Fin 21 → ℝ)) ≤
      LinearMap.ker (cast gauss).mulVecLin :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr gauss_zero)
  have bd := (cast gauss).mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin,Matrix.mulVec_surjective_iff_rank_eq_card.mp onto,
    Module.finrank_pi,Fintype.card_fin,Fintype.card_fin] at bd
  have eq := Submodule.eq_of_le_of_finrank_le sub (by rw [finrank_span_singleton hw]; omega)
  change t ∈ LinearMap.ker (cast gauss).mulVecLin ↔ _
  rw [←eq,Submodule.mem_span_singleton]
  exact exists_congr fun _ => eq_comm

theorem gram : GramCertificate := by
  refine ⟨factor,flat,?_,rank_six,nullspace,q_inj,onto,line⟩
  rw [real_factor]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    pd.posSemidef.conjTranspose_mul_mul_same (cast basis)
end Wave3.Long
