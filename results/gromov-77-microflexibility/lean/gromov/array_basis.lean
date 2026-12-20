module

public import gromov.joint

@[expose] public section

/-! Read a tower in finitely many ordered coordinate slots. No symmetry assumption on the array. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.Compare

variable {n q k : ℕ}

abbrev Addr (n k : ℕ) := (Σ j : Fin (k+1), Fin j.val → Fin n) × Fin n × Fin n

def samples (n k : ℕ) : Tower n k (Mat n) →ₗ[ℝ] (Addr n k → ℝ) :=
  LinearMap.pi fun a =>
    ((cell a.2.1 a.2.2).comp (probe k (List.ofFn a.1.2))).toLinearMap

lemma list_axes (l : List (Fin n)) : axes l = fun b => basisVector (l.get b) := by
  induction l with
  | nil => funext b; exact Fin.elim0 b
  | cons i l ih =>
    rw [axes,ih]
    funext b
    refine Fin.cases ?_ (fun j => ?_) b
    · simp
    · simp

lemma probe_axes (z : Tower n k (Mat n)) {m : ℕ} (u : Fin m → Fin n)
    (l : List (Fin n)) (e : l.length = m) (h : ∀ i, l.get i = u (Fin.cast e i))
    (hm : m < k+1) :
    probe k l z = z ⟨m,hm⟩ (fun b => basisVector (u b)) := by
  subst m
  rw [probe,dite_eq_left (Nat.le_of_lt_succ hm),list_axes]
  have he : l.get = u := funext h
  rw [he]
  rfl

lemma sample_eq (z : Tower n k (Mat n)) (j : Fin (k+1))
    (u : Fin j.val → Fin n) (i l : Fin n) :
    samples n k z (⟨j,u⟩,i,l) = z j (fun b => basisVector (u b)) i l := by
  change cell i l (probe k (List.ofFn u) z) = _
  rw [probe_axes z u _ (List.length_ofFn) (List.get_ofFn u) j.isLt]
  rfl

theorem samples_ker (n k : ℕ) : (samples n k).ker = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro z hz
  funext j
  have he (u : Fin j.val → Fin n) : z j (fun b => basisVector (u b)) = 0 := by
    funext i l
    rw [← sample_eq,hz]
    rfl
  apply ContinuousMultilinearMap.ext
  intro v
  have h : v = fun b => ∑ i, v b i • basisVector i := funext fun _ => (basis_sum _).symm
  calc
    _ = z j (fun b => ∑ i, v b i • basisVector i) := congrArg (z j) h
    _ = 0 := by
      rw [(z j).map_sum (fun b i => v b i • basisVector i)]
      refine Finset.sum_eq_zero fun u _ => ?_
      rw [(z j).map_smul_univ (fun b => v b (u b)) (fun b => basisVector (u b)),he,smul_zero]
    _ = _ := rfl

theorem reconstruct (n k : ℕ) :
    ∃ B : Addr n k → Tower n k (Mat n), ∀ z, ∑ a, samples n k z a • B a = z := by
  classical
  obtain ⟨L,hL⟩ := (samples n k).exists_leftInverse_of_injective (samples_ker n k)
  refine ⟨fun a => L (Pi.single a 1),fun z => ?_⟩
  have he : ∑ a, samples n k z a • (Pi.single a 1 : Addr n k → ℝ) = samples n k z := by
    funext u
    simp [Finset.sum_apply,Pi.single_apply]
  simp_rw [← map_smul,← map_sum,he]
  exact DFunLike.congr_fun hL z

end Gromov.Compare
end
