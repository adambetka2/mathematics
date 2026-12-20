module
public import wave3.higher_freeness.scaling
public import wave3.higher_freeness.primitives
public import Mathlib.Algebra.Field.Periodic
@[expose] public section
noncomputable section
namespace Wave3.HigherFreeness
open Matrix Filter Topology
open scoped ContDiff
variable {r s : ℕ}

abbrev Phase := Set.Icc (0:ℝ) (2*Real.pi)
def evenMatrix (g : Fin r → ℝ → ℝ) (x : ℝ) :=
  Matrix.of fun i j : Fin r => iteratedDeriv (2*j.val) (g i) x

def PeriodicJet (g : Fin r → ℝ → ℝ) :=
  ∀ i n, Continuous (iteratedDeriv n (g i)) ∧ Function.Periodic (iteratedDeriv n (g i)) (2*Real.pi)

lemma representative {g : Fin r → ℝ → ℝ} (hg : PeriodicJet g) (x : ℝ) :
    ∃ t : Phase, ∀ i n, iteratedDeriv n (g i) x = iteratedDeriv n (g i) t.val := by
  have per : Function.Periodic (fun y => fun i n => iteratedDeriv n (g i) y) (2*Real.pi) := by
    intro y
    funext i n
    exact (hg i n).2 y
  obtain ⟨y,hy,eq⟩ := per.exists_mem_Ico₀ Real.two_pi_pos x
  exact ⟨⟨y,hy.1,hy.2.le⟩,fun i n => congrFun (congrFun eq i) n⟩

theorem attach {f : Fin r → ℝ → ℝ} {g : Fin s → ℝ → ℝ}
    (hf : PeriodicJet f) (hg : PeriodicJet g) (hs : ∀ i, ContDiff ℝ ∞ (g i))
    (ha : ∀ x, (evenMatrix f x).det ≠ 0)
    (hd : ∀ y, (evenMatrix (fun i => iteratedDeriv (2*r) (g i)) y).det ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ x : ℝ,
      (evenMatrix (Fin.append f (fun i t => g i ((N:ℝ)*t))) x).det ≠ 0 := by
  let A (z : Phase × Phase) := evenMatrix f z.1.val
  let B (z : Phase × Phase) := of fun (i : Fin r) (j : Fin s) =>
    iteratedDeriv (2*(r+j.val)) (f i) z.1.val
  let C (z : Phase × Phase) := of fun (i : Fin s) (j : Fin r) =>
    iteratedDeriv (2*j.val) (g i) z.2.val
  let D (z : Phase × Phase) := of fun (i j : Fin s) =>
    iteratedDeriv (2*(r+j.val)) (g i) z.2.val
  have hD (z : Phase × Phase) : (D z).det ≠ 0 := by
    have e : D z = evenMatrix (fun i => iteratedDeriv (2*r) (g i)) z.2.val := by
      ext i j : 1
      simp only [D,evenMatrix,of_apply,Nat.mul_add]
      rw [Nat.add_comm,iteratedDeriv_eq_iterate,Function.iterate_add_apply,
        ← iteratedDeriv_eq_iterate,← iteratedDeriv_eq_iterate]
    rw [e]; apply hd
  let lo := fun j : Fin r => 2*j.val
  let hi := fun j : Fin s => 2*(r+j.val)
  let gap := fun _ : Fin s => 2*r
  have h := Scaling.eventual A B C D lo hi gap
    (continuous_matrix fun i j => (hf i _).1.comp (continuous_subtypeVal.comp continuous_fst))
    (continuous_matrix fun i j => (hf i _).1.comp (continuous_subtypeVal.comp continuous_fst))
    (continuous_matrix fun i j => (hg i _).1.comp (continuous_subtypeVal.comp continuous_snd))
    (continuous_matrix fun i j => (hg i _).1.comp (continuous_subtypeVal.comp continuous_snd))
    (fun z => ha _) hD (fun z j i _ => by dsimp [lo,gap]; omega) (fun _ _ _ _ => rfl)
    (fun i => by dsimp [gap,hi]; omega)
  filter_upwards [h] with N hN
  intro x
  obtain ⟨a,ea⟩ := representative hf x
  obtain ⟨b,eb⟩ := representative hg ((N:ℝ)*x)
  let M := evenMatrix (Fin.append f (fun i t => g i ((N:ℝ)*t))) x
  have eq : M.submatrix finSumFinEquiv finSumFinEquiv =
      Scaling.fast A B C D lo hi N (a,b) := by
    ext (i|i) (j|j) : 1 <;> simp only [M,evenMatrix,submatrix_apply,of_apply,
      finSumFinEquiv_apply_left,finSumFinEquiv_apply_right,Fin.append_left,Fin.append_right,
      Fin.val_castAdd,Fin.val_natAdd,Scaling.fast,A,B,C,D,lo,hi,
      fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂]
    · exact ea _ _
    · exact ea _ _
    · have hscale (n : ℕ) := iteratedDeriv_comp_const_mul (n := n) ((hs i).of_le (by simp)) (N:ℝ)
      simp only [hscale,eb]
    · have hscale (n : ℕ) := iteratedDeriv_comp_const_mul (n := n) ((hs i).of_le (by simp)) (N:ℝ)
      simp only [hscale,eb]
  have e := congrArg Matrix.det eq
  rw [Matrix.det_submatrix_equiv_self] at e
  exact e.symm ▸ hN (a,b)
end Wave3.HigherFreeness
