module
public import wave3.local_embedding.check
@[expose] public section
noncomputable section
namespace Wave3.Long
open Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

lemma pd : (cast metric).PosDef := by
  refine posDef_iff_dotProduct_mulVec.mpr ⟨?_,?_⟩
  · have h : metricᵀ = metric := by
      ext i j
      exact valid (by decide +kernel : test metricᵀ metric = true) i j
    rw [Matrix.IsHermitian,conjTranspose_eq_transpose_of_trivial,←cast_tr,h]
  intro x hx
  have he : star x ⬝ᵥ (cast metric *ᵥ x) = (∑ i, (x i)^2) + (
      (1/36) * ((36)*x 0 + (-11)*x 1 + (48)*x 2 + (-11)*x 3 + (24)*x 4)^2 +
      (1/42300) * ((1175)*x 1 + (1392)*x 2 + (-517)*x 3 + (264)*x 4 + (1728)*x 5)^2 +
      (1/476581175) * ((405601)*x 2 + (37224)*x 3 + (-19608)*x 4 + (-38616)*x 5)^2 +
      (2/1925826401681) * ((4748081)*x 3 + (12186588)*x 4 + (9762036)*x 5)^2 +
      (18529/343490423783) * ((72343)*x 4 + (-28680)*x 5)^2 +
      (17213441/72343) * ((1)*x 5)^2) := by
    simp [dotProduct,mulVec,Fin.sum_univ_succ,cast,metric]
    ring
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  have hp : 0 < ∑ j, (x j)^2 :=
    (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (f:=fun i => (x i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ _))
  rw [he]
  exact add_pos_of_pos_of_nonneg hp (by positivity)
end Wave3.Long
