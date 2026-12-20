module
public import wave3.mixed_hessian.search_bridge

@[expose] public section
noncomputable section
namespace Wave3.MixedHessian
open Wave3.HigherFreeness Bi Matrix

def W : Matrix Block Block ℝ := Matrix.of fun i j => (witness i j : ℝ)
def product (t s : ℝ) := leading t s * W

lemma product_top (t s : ℝ) (i : Fin 4) (j : Block) :
    product t s (.inl i) j = if Sum.inl i = j then 20 else 0 := by
  have he := top_witness i j
  rw [dot_eq] at he
  unfold product
  rw [Matrix.mul_apply]
  simpa [leading,upper,W,initial] using congrArg (fun z : ℤ => (z : ℝ)) he

lemma product_bottom (t s : ℝ) (i j : Fin 5) :
    product t s (.inr i) (.inr j) = trigSum t s (projected i j) := by
  unfold product
  rw [Matrix.mul_apply]
  change ∑ k, lower i t s (col k).1 (col k).2 * (witness k (.inr j) : ℝ) = _
  simp_rw [coord_lower,trigSum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  simp only [projected,dot_eq,Int.cast_sum,Int.cast_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem leading_det (t s : ℝ) : (leading t s).det ≠ 0 := by
  have ha : (product t s).toBlocks₁₁ = diagonal (fun _ => (20:ℝ)) := by
    ext i j
    change product t s (.inl i) (.inl j) = _
    simp [product_top,diagonal_apply]
  have hz : (product t s).toBlocks₁₂ = 0 := by
    ext i j
    change product t s (.inl i) (.inr j) = 0
    simp [product_top]
  have hb : (product t s).toBlocks₂₂.det ≠ 0 := by
    have hu := Complex.norm_exp_ofReal_mul_I t
    have hv := Complex.norm_exp_ofReal_mul_I s
    have hr := residual_det (phase t) (phase s) hu hv
    have he : mat (phase t) (phase s) residual =
        (phase t * phase s * 2) • Complex.ofRealHom.mapMatrix (product t s).toBlocks₂₂ := by
      ext i j : 1
      change ev₂ (phase t) (phase s) (residual i j) =
        (phase t * phase s * 2) * (product t s (.inr i) (.inr j) : ℂ)
      rw [← lower_witness,ev_embed,product_bottom]
    intro h
    rw [he,det_smul,← RingHom.map_det,h,map_zero,mul_zero] at hr
    exact hr rfl
  have hm : (product t s).det ≠ 0 := by
    rw [← fromBlocks_toBlocks (product t s),ha,hz,det_fromBlocks_zero₁₂,det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => by norm_num) hb
  rw [product,det_mul] at hm
  exact left_ne_zero_of_mul hm
end Wave3.MixedHessian
