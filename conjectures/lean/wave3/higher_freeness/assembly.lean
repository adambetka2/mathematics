module
public import wave3.higher_freeness.layout
public import wave3.higher_freeness.interpolation
public import wave3.higher_freeness.bridge
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Matrix
variable {k b s : ℕ} {J : Type} [Fintype J] [DecidableEq J]

def signedEval (w : Fin s → ℕ × ℕ) (i : Fin s) (a : Orders k) :=
  (-1:ℝ)^(degree a / 2) * (((w i).1:ℝ)^a.val.1 * ((w i).2:ℝ)^a.val.2)

lemma signed_ne {α : Fin s → Orders k} {w : Fin s → ℕ × ℕ}
    (h : (evaluation (fun j => (α j).val) w).det ≠ 0) :
    (of fun i j => signedEval w i (α j)).det ≠ 0 := by
  let c (j : Fin s) := (-1:ℝ)^(degree (α j) / 2)
  change (of fun i j => c j * evaluation (fun j => (α j).val) w i j).det ≠ 0
  rw [det_mul_row]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (by norm_num)) h

omit [Fintype J] [DecidableEq J] in
lemma both (L : Layout k b s J) :
    ∃ w : Fin s → ℕ × ℕ,
      (of fun i j => signedEval w i (L.ix (.inl j))).det ≠ 0 ∧
      (of fun i j => signedEval w i (L.ix (.inr (.inl j)))).det ≠ 0 := by
  obtain ⟨w,ha,hb⟩ := simultaneous (fun j => (L.ix (.inl j)).val)
    (fun j => (L.ix (.inr (.inl j))).val)
    (by intro i j h; exact Sum.inl.inj (L.ix.injective (Subtype.ext h)))
    (by intro i j h; exact Sum.inl.inj (Sum.inr.inj (L.ix.injective (Subtype.ext h))))
  exact ⟨w,signed_ne ha,signed_ne hb⟩

def rowAt (f : ℝ × ℝ → ℝ) (a : Orders k) (x y : ℝ) := jet f a.val.1 a.val.2 x y

def residual (L : Layout k b s J) (w : Fin s → ℕ × ℕ)
    (G : J → ℝ × ℝ → ℝ) (x y : ℝ) : Matrix (Fin s ⊕ J) (Fin s ⊕ J) ℝ :=
  of fun i j => Sum.elim (fun l => signedEval w l (L.ix (.inr j)))
    (fun l => rowAt (G l) (L.ix (.inr j)) x y) i

def pairRows (w : Fin s → ℕ × ℕ) (G : J → ℝ × ℝ → ℝ) : Row s J → ℝ × ℝ → ℝ :=
  Sum.elim (fun i => cosRow (w i).1 (w i).2) (Sum.elim (fun i => sinRow (w i).1 (w i).2) G)

def project (J : Type) [DecidableEq J] (w : Fin s → ℕ × ℕ) (x y : ℝ)
    (b : ℕ) (i : Fin s) : Row s J → ℝ :=
  let c := cosRow (w i).1 (w i).2 (x,y)
  let d := sinRow (w i).1 (w i).2 (x,y)
  Pi.single (.inl i) (if b = 0 then c else -d) +
    Pi.single (.inr (.inl i)) (if b = 0 then d else c)

lemma project_apply (L : Layout k b s J) (w : Fin s → ℕ × ℕ)
    (G : J → ℝ × ℝ → ℝ) (x y : ℝ) (t : ℕ) (ht : t ≤ 1) (i : Fin s) (j : Row s J) :
    project J w x y t i ⬝ᵥ (fun l => rowAt (pairRows w G l) (L.ix j) x y) =
      if degree (L.ix j) % 2 = t then signedEval w i (L.ix j) else 0 := by
  interval_cases t <;>
    simp only [project,add_dotProduct,single_dotProduct,pairRows,Sum.elim_inl,Sum.elim_inr,
      rowAt, ite_true, ite_false, Nat.one_ne_zero, rotate_even,rotate_odd,Nat.even_iff,
      Nat.odd_iff,degree,signedEval] <;> rfl

theorem assemble (L : Layout k b s J) (w : Fin s → ℕ × ℕ)
    (hc : Fintype.card (Row s J) = dimension k)
    (hm : (of fun i j => signedEval w i (L.ix (.inl j))).det ≠ 0)
    (G : J → ℝ × ℝ → ℝ) (hg : ∀ i, SmoothRow (G i))
    (hr : ∀ x y, (residual L w G x y).det ≠ 0) : ExistsFree k := by
  apply existsFree_of_matrix hc L.ix (pairRows w G)
  · rintro (i|i|i)
    · exact cosRow_ok _ _
    · exact sinRow_ok _ _
    · exact hg i
  intro x y
  let M := of fun i j : Row s J => rowAt (pairRows w G i) (L.ix j) x y
  let P : Matrix (Row s J) (Row s J) ℝ := of (Sum.elim (project J w x y (1-b))
    (Sum.elim (project J w x y b) (fun j => Pi.single (.inr (.inr j)) 1)))
  let A := of fun i j => signedEval w i (L.ix (.inl j))
  let C := of fun i j => (P*M) (.inr i) (.inl j)
  have diff : b ≠ 1-b := by have := L.bound; omega
  have eq : P*M = fromBlocks A 0 C (residual L w G x y) := by
    ext i j : 1
    rcases i with i|i
    · change project J w x y (1-b) i ⬝ᵥ (fun l => rowAt (pairRows w G l) (L.ix j) x y) = _
      rw [project_apply L w G x y _ (by omega)]
      cases j <;> simp [L.minor,L.major,diff,A]
    · cases j with
      | inl j => rfl
      | inr j =>
        rw [fromBlocks_apply₂₂]
        cases i with
        | inl i =>
          change project J w x y b i ⬝ᵥ (fun l => rowAt (pairRows w G l) (L.ix (.inr j)) x y) = _
          rw [project_apply L w G x y _ L.bound,L.major,ite_eq_left rfl]
          rfl
        | inr i =>
          change Pi.single (Sum.inr (Sum.inr i) : Row s J) (1:ℝ) ⬝ᵥ
            (fun l => rowAt (pairRows w G l) (L.ix (.inr j)) x y) = _
          rw [single_dotProduct,one_mul]
          rfl
  change M.det ≠ 0
  intro h
  have hn := congrArg Matrix.det eq
  rw [det_mul,h,mul_zero,det_fromBlocks_zero₁₂] at hn
  exact mul_ne_zero hm (hr x y) hn.symm
end Wave3.HigherFreeness
