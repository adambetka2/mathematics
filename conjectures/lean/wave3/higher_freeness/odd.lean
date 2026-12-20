module
public import wave3.higher_freeness.axes
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Matrix Filter Topology
variable {m : ℕ}

theorem odd_free (m : ℕ) (hm : 4 ≤ m) : ExistsFree (2*m+1) := by
  obtain ⟨L,hx,hy⟩ := odd_layout m hm
  obtain ⟨w,ha,hb⟩ := both L
  obtain ⟨f,hf,ef⟩ := curves_at 3 (2*m-3) le_rfl
  obtain ⟨g,hg,eg⟩ := curves_at (m-1) 5 (by omega)
  let A (_ : Phase × Phase) := of fun i j => signedEval w i (kept L j)
  let B (_ : Phase × Phase) := of fun i j => signedEval w i (reserved L j)
  let C (z : Phase × Phase) := of fun i j => axial f g z i (kept L j)
  let D (z : Phase × Phase) := of fun i j => axial f g z i (reserved L j)
  let lo := fun j => degree (kept L j)
  let hi := fun j => degree (reserved L j)
  have ex (j : Fin 3) : (reserved L (.inl j)).val = (2*m-3+2*j.val,0) := hx j
  have ey (j : Fin (m-1)) : (reserved L (.inr j)).val = (0,5+2*j.val) := hy j
  have diag (z : Phase × Phase) : D z =
      fromBlocks (shifted (2*m-3) f z.1.val) 0 0 (shifted 5 g z.2.val) := by
    ext (i|i) (j|j) : 1 <;> simp [D,axial,ex,ey,shifted,show 2*m-3 ≠ 0 by omega]
  have nz (z) : (D z).det ≠ 0 := by
    rw [diag,det_fromBlocks_zero₂₁]
    exact mul_ne_zero (ef _) (eg _)
  have block (z) (i j) : D z i j ≠ 0 → threshold m i = threshold m j := by
    rw [diag]
    cases i <;> cases j <;> simp [threshold]
  have gap (j) : threshold m j ≤ hi j := by
    cases j <;> simp [hi,degree,ex,ey,threshold]
  have large := Scaling.eventual A B C D lo hi (threshold m) continuous_const continuous_const
    (continuous_matrix fun i j => axial_cont hf hg i (kept L j))
    (continuous_matrix fun i j => axial_cont hf hg i (reserved L j))
    (fun _ => hb) nz (lower_order L hx hy hm f g) block gap
  obtain ⟨N,hN,hn⟩ := (large.and (eventually_gt_atTop 0)).exists
  apply assemble L w (odd_card m hm) ha (dilated f g N) (dilated_smooth hf hg hn)
  intro x y
  obtain ⟨z,hz⟩ := read_dilated (k := 2*m+1) hf hg N x y
  have eq : residual L w (dilated f g N) x y = Scaling.fast A B C D lo hi N z := by
    ext (i|i) (j|j) : 1
    · rfl
    · rfl
    · exact hz i (kept L j)
    · exact hz i (reserved L j)
  rw [eq]
  exact hN z
end Wave3.HigherFreeness
