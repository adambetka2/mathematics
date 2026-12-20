module
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness.Scaling
open Matrix Filter Topology
variable {X I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [TopologicalSpace X] [CompactSpace X]

/-- At zero the matrix is invertible on every phase. Compactness makes
the choice of a small inverse frequency uniform over all phases. -/
theorem tube (F : ℝ × X → Matrix I I ℝ) (hc : Continuous F)
    (h : ∀ x, (F (0,x)).det ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ x, (F ((N : ℝ)⁻¹,x)).det ≠ 0 := by
  let S := {z : ℝ × X | (F z).det = 0}
  have closed : IsClosed (Prod.fst '' S) :=
    isClosedMap_fst_of_compactSpace S (isClosed_eq hc.matrix_det continuous_const)
  have hz : (0:ℝ) ∈ (Prod.fst '' S)ᶜ := by
    rintro ⟨⟨t,x⟩,hx,he⟩
    change t = 0 at he
    subst t
    exact h x hx
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat (closed.isOpen_compl.mem_nhds hz)]
    with N hn
  exact fun x hx => hn ⟨(_,x),hx,rfl⟩

variable (A : X → Matrix I I ℝ) (B : X → Matrix I J ℝ)
  (C : X → Matrix J I ℝ) (D : X → Matrix J J ℝ)
  (lo : I → ℕ) (hi gap : J → ℕ)

def fast (N : ℝ) (x : X) :=
  fromBlocks (A x) (B x) (of fun j i => N ^ lo i * C x j i)
    (of fun j k => N ^ hi k * D x j k)

def scaled (z : ℝ × X) :=
  fromBlocks (A z.2)
    (of fun i k => z.1 ^ (hi k - gap k) * B z.2 i k)
    (of fun j i => z.1 ^ (gap j - lo i) * C z.2 j i) (D z.2)

omit [TopologicalSpace X] [CompactSpace X] in
lemma transfer (hc : ∀ x j i, C x j i ≠ 0 → lo i < gap j)
    (hd : ∀ x j k, D x j k ≠ 0 → gap j = gap k)
    (hg : ∀ j, gap j ≤ hi j) (N : ℝ) (hn : N ≠ 0) (x : X) :
    (scaled A B C D lo hi gap (N⁻¹,x)).det ≠ 0 →
    (fast A B C D lo hi N x).det ≠ 0 := by
  let r : I ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun j => N⁻¹ ^ gap j)
  let c : I ⊕ J → ℝ := Sum.elim (fun _ => 1) (fun j => N⁻¹ ^ (hi j - gap j))
  let M := fast A B C D lo hi N x
  have eq : scaled A B C D lo hi gap (N⁻¹,x) =
      of (fun i j => r i * (of fun i j => c j * M i j) i j) := by
    ext (i|j) (l|k) <;> simp [scaled, r,c,M,fast,-inv_pow]
    · by_cases h : C x j l = 0
      · simp [h]
      have hpow : N⁻¹ ^ gap j * N ^ lo l = N⁻¹ ^ (gap j - lo l) := by
        conv_lhs => rw [← Nat.sub_add_cancel (hc x j l h).le,pow_add,mul_assoc]
        simp [hn]
      rw [← mul_assoc,hpow]
    · by_cases h : D x j k = 0
      · simp [h]
      rw [hd x j k h,← mul_assoc,← pow_add,Nat.add_sub_of_le (hg k),← mul_assoc]
      simp [hn]
  intro hs he
  change M.det = 0 at he
  rw [eq,det_mul_column,det_mul_row,he,mul_zero,mul_zero] at hs
  exact hs rfl

/-- Different row groups may use different order thresholds. Below each
threshold, the active entries of C lose a positive power. The residual
matrix D preserves the threshold groups, so rescaling retains D exactly. -/
theorem eventual (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) (hD : Continuous D)
    (ha : ∀ x, (A x).det ≠ 0) (hd : ∀ x, (D x).det ≠ 0)
    (hc : ∀ x j i, C x j i ≠ 0 → lo i < gap j)
    (hg : ∀ x j k, D x j k ≠ 0 → gap j = gap k) (hle : ∀ j, gap j ≤ hi j) :
    ∀ᶠ N : ℕ in atTop, ∀ x, (fast A B C D lo hi N x).det ≠ 0 := by
  have cont : Continuous (scaled A B C D lo hi gap) := by
    apply continuous_matrix
    rintro (i|j) (l|k) <;> simp only [scaled,fromBlocks_apply₁₁,fromBlocks_apply₁₂,
      fromBlocks_apply₂₁,fromBlocks_apply₂₂,of_apply]
    · exact (hA.matrix_elem _ _).comp continuous_snd
    · exact (continuous_fst.pow _).mul ((hB.matrix_elem _ _).comp continuous_snd)
    · exact (continuous_fst.pow _).mul ((hC.matrix_elem _ _).comp continuous_snd)
    · exact (hD.matrix_elem _ _).comp continuous_snd
  have nz (x : X) : (scaled A B C D lo hi gap (0,x)).det ≠ 0 := by
    have e : (of fun j i => (0:ℝ) ^ (gap j - lo i) * C x j i) = 0 := by
      ext j i
      by_cases h : C x j i = 0
      · simp [h]
      · simp [zero_pow (Nat.sub_pos_of_lt (hc x j i h)).ne']
    unfold scaled
    dsimp only
    rw [e,det_fromBlocks_zero₂₁]
    exact mul_ne_zero (ha x) (hd x)
  filter_upwards [tube _ cont nz,eventually_gt_atTop 0] with N hN hn
  exact fun x => transfer A B C D lo hi gap hc hg hle _ (by positivity) x (hN x)
end Wave3.HigherFreeness.Scaling
