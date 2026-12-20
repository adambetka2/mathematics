module
public import wave3.higher_freeness.low_data

@[expose] public section
namespace Wave3.HigherFreeness.Low
open Certifier Matrix

def shifted (z : ℤ) : P := [(0,0),(0,0),(0,0),(z,0),(0,0),(0,0),(0,0)]
def transformed {n : ℕ} (D : Data n) (W : Fin n → Fin n → ℤ) (i j : Fin n) : P :=
  total n (fun l => (raw D i l).map (prod (W l j,0)))

lemma ev_shifted (u : ℂ) (z : ℤ) : ev u (shifted z) = u^3 * z := by
  simp [ev,shifted,val]
  ring

lemma via_blocks {s r : ℕ} (D : Data (s+r)) (W : Fin (s+r) → Fin (s+r) → ℤ)
    (B : Table r) (d : ℤ) (hd : d ≠ 0)
    (top : ∀ i : Fin s, ∀ j : Fin (s+r), transformed D W (Fin.castAdd r i) j =
      shifted (if i.val = j.val then d else 0))
    (bottom : ∀ i j : Fin r, transformed D W (Fin.natAdd s i) (Fin.natAdd s j) = B i j)
    {u : ℂ} (hb : (matrix u B).det ≠ 0) (hu : ‖u‖ = 1) : (matrix u (raw D)).det ≠ 0 := by
  let L := Matrix.of fun i j => (W i j : ℂ)
  have he (i j : Fin (s+r)) :
      (matrix u (raw D) * L) i j = ev u (transformed D W i j) := by
    rw [Matrix.mul_apply,transformed,ev_total]
    apply Finset.sum_congr rfl
    intro l _
    simp [L,matrix,ev_scale,val,mul_comm]
  let e : (Fin s ⊕ Fin r) ≃ Fin (s+r) := finSumFinEquiv
  let M := (matrix u (raw D) * L).submatrix e e
  have ha : M.toBlocks₁₁ = diagonal (fun _ => u^3 * (d:ℂ)) := by
    ext i j
    change (matrix u (raw D) * L) (Fin.castAdd r i) (Fin.castAdd r j) = _
    rw [he,top,ev_shifted,diagonal_apply]
    by_cases h : i = j
    · simp [h]
    · simp [h,show i.val ≠ j.val from fun he => h (Fin.ext he)]
  have hz : M.toBlocks₁₂ = 0 := by
    ext i j
    change (matrix u (raw D) * L) (Fin.castAdd r i) (Fin.natAdd s j) = 0
    rw [he,top,ev_shifted]
    simp [show i.val ≠ s+j.val by omega]
  have hc : M.toBlocks₂₂ = matrix u B := by
    ext i j
    change (matrix u (raw D) * L) (Fin.natAdd s i) (Fin.natAdd s j) = _
    rw [he,bottom]
    rfl
  have hu' : u ≠ 0 := fun h => by simp [h] at hu
  have hm : M.det ≠ 0 := by
    rw [← fromBlocks_toBlocks M,ha,hz,hc,det_fromBlocks_zero₁₂,det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ =>
      mul_ne_zero (pow_ne_zero _ hu') (by exact_mod_cast hd)) hb
  unfold M at hm
  rw [det_submatrix_equiv_self,det_mul] at hm
  exact left_ne_zero_of_mul hm
end Wave3.HigherFreeness.Low
