module
public import wave3.homotopy_classes.loop
public import wave3.homotopy_classes.calculus
@[expose] public section
noncomputable section
namespace Wave3.Classes
open Wave3.FreeTori Wave3.FreeTori.Mixed Matrix Real
open Wave3.MixedHessian (angle angle_unit)
open scoped ContDiff
namespace Cross
variable {n : ℕ}

lemma phase {I : Type} [Fintype I] [DecidableEq I] (w : I → ℤ) :
    Phase (angle w) := by
  refine ⟨(angle w).continuous,fun i x => ⟨w i,?_⟩⟩
  rw [map_add,map_smul,angle_unit,smul_eq_mul,mul_comm (2*π)]

/-- Apply the inverse rotations in a subset of the carrier planes. -/
def partialP (s : Finset (Fin n)) (x : Space (Domain n)) : Mat (Block n) :=
  Matrix.of fun i => if Sum.elim id id i ∈ s then P x i else (1 : Mat (Block n)) i

lemma insertP {s : Finset (Fin n)} {i : Fin n} (hi : i ∉ s) (x : Space (Domain n)) :
    partialP (insert i s) x =
      rot (.inr i) (.inl i) (angle (w i) x) * partialP s x := by
  ext (r|r) j <;> rw [rot,givens_apply] <;> by_cases he : r = i
  · subst r
    simp [partialP,P,hi,Pi.single_apply,Matrix.one_apply,eq_comm,add_comm]
  · simp [partialP,he]; split_ifs <;> grind
  · subst r
    simp [partialP,P,hi,Pi.single_apply,Matrix.one_apply,eq_comm,sub_eq_add_neg,add_comm]; split <;> simp
  · simp [partialP,he]; split_ifs <;> grind

lemma deformP (hn : 2 ≤ n) :
    Deforms (fun x : Space (Domain n) => P ((2:ℝ) • x)) (fun _ => 1) := by
  have hc : 3 ≤ Fintype.card (Block n) := by simp [Block]; omega
  suffices ∀ s : Finset (Fin n),
      Deforms (fun x => partialP s ((2:ℝ) • x)) (fun _ => 1) by
    have hu : ∀ x : Space (Domain n), partialP Finset.univ x = P x := by
      intro x; ext; simp [partialP]
    simpa only [hu] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have he : ∀ x : Space (Domain n), partialP ∅ x = 1 := by intro x; ext; simp [partialP]
    simp only [he]
    apply Formal.refl
    exact ⟨fun _ _ => ⟨contDiff_const,fun _ _ => rfl⟩,fun _ => by simp⟩
  | @insert i s hi ih =>
    have h := phase (w i)
    have hd := rot_even hc (show (Sum.inr i : Block n) ≠ .inl i by simp) h.cont h.shift
    simpa only [insertP hi,map_smul,smul_eq_mul,one_mul] using hd.mul ih

def loop (U V : Fin n → ℝ → ℝ) (N t : ℝ) : Mat (Block n) :=
  M U V N⁻¹ t * diagonal (Sum.elim (fun _ => N) (fun _ => 1))

variable {U V : Fin n → ℝ → ℝ} {N : ℝ}

lemma circuit (hu : ∀ i, Loop (U i)) (hv : ∀ i, Loop (V i)) (hN : N ≠ 0)
    (hd : ∀ t, (M U V N⁻¹ t).det ≠ 0) : Circuit (loop U V N) := by
  refine ⟨?_,?_,?_⟩
  · have hu0 (i) := (hu i).smooth
    have hu1 (i) := (hu i).d.smooth
    have hu2 (i) := (hu i).d.d.smooth
    have hv0 (i) := (hv i).smooth
    have hv1 (i) := (hv i).d.smooth
    have hv2 (i) := (hv i).d.d.smooth
    rintro (i|i) (j|j) <;> simp only [loop,mul_diagonal,M,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply] <;> by_cases he : i=j <;> simp [he] <;> fun_prop
  · intro t
    unfold loop
    congr 1
    ext (i|i) (j|j) <;> simp [M,(hu i).period t,(hu i).d.period t,(hu i).d.d.period t,
      (hv i).period t,(hv i).d.period t,(hv i).d.d.period t]
  · intro t
    rw [loop,det_mul,det_diagonal]
    exact mul_ne_zero (hd t) (Finset.prod_ne_zero_iff.mpr (by rintro (i|i) _ <;> simp [hN]))

lemma factor (hu : ∀ i, Loop (U i)) (hv : ∀ i, Loop (V i)) (hN : N ≠ 0)
    (x : Space (Domain n)) :
    P x * A U V N x = loop U V N (angle v x) := by
  rw [loop,rotated U V N hu hv hN]
  ext i (j|j) <;> simp [mul_diagonal]; field_simp

lemma unordered {I J : Type} [DecidableEq I] [Fintype J] [dec : DecidableEq J]
    {a : Space I → ℝ} {L : ℝ → Mat J} (hcard : 3 ≤ Fintype.card J)
    (h : Circuit L) (ha : Phase a) (hz : a 0 = 0) :
    Deforms (fun x => L (2*a x)) (fun _ => L 0) := by
  let e := Fintype.equivFin J
  let o : LinearOrder J := LinearOrder.lift' e e.injective
  rw [Subsingleton.elim dec o.toDecidableEq] at h ⊢
  exact circuit_even hcard h ha hz

end Cross

theorem mixed_deform {n : ℕ} (hn : 2 ≤ n) (hs : Seed n) :
    ∃ (U V : Fin n → ℝ → ℝ) (N : ℝ) (C : Mat (Block n)),
      (∀ i, Periodic (W U V N i)) ∧ (∀ x, (A U V N x).det ≠ 0) ∧
      Deforms (fun x => A U V N ((2:ℝ) • x)) (fun _ => C) := by
  obtain ⟨U,V,hu,hv,hd⟩ := hs
  obtain ⟨N,hN,hn'⟩ := large U V hu hv hd
  have hp (i) : Periodic (W U V N i) := by
    cases i with
    | inl i => exact modR_ok N (hu i) (hv i) _ _
    | inr i => exact modI_ok N (hu i) (hv i) _ _
  have ha (x) : (A U V N x).det ≠ 0 := by
    intro he
    apply hn' (angle v x)
    rw [rotated U V N hu hv hN x,det_mul_row,det_mul,he,mul_zero,mul_zero]
  have hf : Formal (fun x => A U V N ((2:ℝ) • x)) := by
    refine ⟨fun i j => ?_,fun _ => ha _⟩
    let a : Fin 2 := Sum.elim (fun _ => 0) (fun _ => 1) j
    let b := Sum.elim id id j
    have hh := fast_ok (((hp i).first (.inr b)).first (.inl a)) 2
    unfold fast at hh
    norm_num only [Nat.cast_ofNat] at hh
    exact hh
  have he := ((Cross.deformP hn).mul hf.refl).symm
  have hl := Cross.unordered (by simp [Block]; omega) (Cross.circuit hu hv hN hn')
    (Cross.phase (v (n := n))) (map_zero _)
  refine ⟨U,V,N,Cross.loop U V N 0,hp,ha,?_⟩
  simp only [one_mul,Cross.factor hu hv hN,map_smul,smul_eq_mul] at he
  exact he.trans hl
end Wave3.Classes
