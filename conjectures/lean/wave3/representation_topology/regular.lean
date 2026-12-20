module
public import wave3.representation_topology.statement

@[expose] public section
noncomputable section
namespace Wave3.Representations
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact
open Gromov.Targets
variable {n p : ℕ} {I J : Type} [Fintype I] [Fintype J]

theorem scale_row (p : ℕ) (c : ℝ) (v : R n) (s : SymSlotP n p) :
    veronese p (c • v) s = c ^ p * veronese p v s := by
  simp [veronese, Finset.prod_mul_distrib]

theorem scale (p : ℕ) (c : ℝ) (A : I → R n) :
    tensor p (c • A) = c ^ p • tensor p A := by
  funext s
  simp [tensor, scale_row, Finset.mul_sum]

theorem blocks (p : ℕ) (A : I → R n) (B : J → R n) :
    tensor p (Sum.elim A B) = tensor p A + tensor p B := by
  funext s
  simp [tensor,Fintype.sum_sum_type]

theorem Regular.left {A : I → R n} (h : Regular p A) (B : J → R n) :
    Regular p (Sum.elim A B) := by
  intro b
  obtain ⟨V,hV⟩ := h b
  refine ⟨Sum.elim V (0 : J → R n),fun s => ?_⟩
  have he (t : ℝ) : Sum.elim A B + t • Sum.elim V (0 : J → R n) =
      Sum.elim (A+t • V) B := by funext i; cases i <;> simp
  simp_rw [he,blocks,Pi.add_apply]
  exact (hV s).add_const _

theorem Regular.right {B : J → R n} (h : Regular p B) (A : I → R n) :
    Regular p (Sum.elim A B) := by
  intro b
  obtain ⟨V,hV⟩ := h b
  refine ⟨Sum.elim (0 : I → R n) V,fun s => ?_⟩
  have he (t : ℝ) : Sum.elim A B + t • Sum.elim (0 : I → R n) V =
      Sum.elim A (B+t • V) := by funext i; cases i <;> simp
  simp_rw [he,blocks,Pi.add_apply]
  exact (hV s).const_add _

theorem Regular.scaleBy {A : I → R n} (h : Regular p A) {c : ℝ} (hc : c ≠ 0) :
    Regular p (c • A) := by
  intro b
  obtain ⟨V,hV⟩ := h ((c^p)⁻¹ • b)
  refine ⟨c • V,fun s => ?_⟩
  have he (t : ℝ) : c • A + t • c • V = c • (A+t • V) := by
    rw [smul_add,smul_comm c t]
  simp_rw [he,scale,Pi.smul_apply,smul_eq_mul]
  simpa only [Pi.smul_apply,smul_eq_mul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero p hc),
    one_mul] using (hV s).const_mul (c^p)

theorem frame_regular (F : Frame n p) (hp : 0 < p) : Regular p F.vector := by
  intro b
  let c (i : Index n p) := F.read b i / (p:ℝ)
  refine ⟨fun i => c i • F.vector i, fun s => ?_⟩
  have h (i : Index n p) : HasDerivAt
      (fun t : ℝ => veronese p (F.vector i + t • c i • F.vector i) s)
      (F.read b i * veronese p (F.vector i) s) 0 := by
    have e (t : ℝ) : F.vector i + t • c i • F.vector i = (1 + t * c i) • F.vector i := by
      rw [add_smul, one_smul, mul_smul]
    simp_rw [e, scale_row]
    have hn : (p:ℝ) ≠ 0 := by positivity
    simpa [c,hn, mul_div_cancel₀, mul_div_assoc] using
      ((((hasDerivAt_id' (0:ℝ)).mul_const (c i)).const_add 1).pow p).mul_const
        (veronese p (F.vector i) s)
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  rw [F.expand b s] at he
  exact he

theorem represent (F : Frame n p) (hp : Odd p) (σ : Slots n p) :
    ∃ B : Index n p → R n, tensor p B = σ := by
  have hn : p ≠ 0 := by obtain ⟨k,hk⟩ := hp; omega
  have hr (a : ℝ) : ∃ c : ℝ, c^p = a := by
    by_cases ha : 0 ≤ a
    · exact ⟨a ^ ((p:ℝ)⁻¹),Real.rpow_inv_natCast_pow ha hn⟩
    exact ⟨-((-a) ^ ((p:ℝ)⁻¹)),by
      rw [hp.neg_pow,Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge ha)) hn,neg_neg]⟩
  choose r h using hr
  refine ⟨fun i => r (F.read σ i) • F.vector i,?_⟩
  funext s
  simp only [tensor, scale_row, h, F.expand]

end Wave3.Representations
