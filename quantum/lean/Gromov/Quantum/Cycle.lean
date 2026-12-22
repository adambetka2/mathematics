module

public import Gromov.Quantum.Dynamics
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Gromov.Quantum.Cycle

open Matrix LinearMap Module Prolongation
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

abbrev Level (k : ℕ) := Fin (k + 2)

variable (k : ℕ)

def shift : unitary (Mat (Level k)) :=
  ⟨(1 : Mat (Level k)).submatrix (finRotate _) (Equiv.refl _), by
    rw [Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_one]
    constructor <;> rw [submatrix_mul_equiv, Matrix.one_mul, submatrix_one_equiv]⟩

theorem shift_apply (m : Mat (Level k)) (i j : Level k) :
    ((shift k).val * m * star (shift k).val) i j = m (i + 1) (j + 1) := by
  unfold shift
  dsimp only
  rw [star_eq_conjTranspose, conjTranspose_submatrix, conjTranspose_one, one_submatrix_mul,
    mul_submatrix_one]
  simp [finRotate_apply]

abbrev Entries := {p : Level k × Level k // p.1 ≠ p.2 ∨ p.1 = 0}

def observe : Variation (Level k) →ₗ[ℝ] (Entries k → ℂ) :=
  LinearMap.pi fun p => (entryLinearMap ℝ ℂ p.val.1 p.val.2).comp (matrix (Level k))

theorem invisible {x : Variation (Level k)} :
    observe k x = 0 ↔
      (∀ i j, i ≠ j → matrix _ x i j = 0) ∧ matrix _ x 0 0 = 0 := by
  constructor
  · intro h
    exact ⟨fun i j hij => congrFun h ⟨(i, j), Or.inl hij⟩,
      congrFun h ⟨(0, 0), Or.inr rfl⟩⟩
  rintro ⟨ho, hz⟩
  funext ⟨⟨i, j⟩, h⟩
  change i ≠ j ∨ i = 0 at h
  change matrix _ x i j = 0
  by_cases e : i = j
  · rw [← e, h.resolve_left (not_not.mpr e), hz]
  · exact ho _ _ e

theorem diag_zero (x : Variation (Level k)) (i : Level k)
    (h : (matrix _ x i i).re = 0) : matrix _ x i i = 0 := by
  refine Complex.ext h (Complex.conj_eq_iff_im.mp ?_)
  change star (matrix _ x i i) = _
  rw [← Matrix.star_apply, (hermitian x).star_eq]

section Bounds
variable {V Y : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup Y] [Module ℝ Y]
    (A : V →ₗ[ℝ] Y)

theorem bound {J : Type} [Fintype J] (F : V →ₗ[ℝ] (J → ℝ))
    (h : ∀ x, A x = 0 → F x = 0 → x = 0) : finrank ℝ A.ker ≤ Fintype.card J := by
  have hi : Function.Injective (F.comp A.ker.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun x hx => Subtype.ext (h x.val x.property hx)
  simpa using finrank_le_finrank_of_injective hi

theorem lower {F : Type} [Field F] {W Z : Type} [AddCommGroup W] [Module F W]
    [AddCommGroup Z] [Module F Z] (B : W →ₗ[F] Z) [FiniteDimensional F W]
    (T : Unit → W →ₗ[F] W)
    (h : ∀ n < k, (Prolongation.readout B T n).ker ≠ (allReadout B T).ker) :
    k ≤ finrank F B.ker :=
  le_of_not_gt fun hh => h _ hh (finite_stopping B T)

end Bounds

def populations {J : Type} (f : J → Level k) : Variation (Level k) →ₗ[ℝ] (J → ℝ) :=
  LinearMap.pi fun j => Complex.reLm.comp
    ((entryLinearMap ℝ ℂ (f j) (f j)).comp (matrix _))

theorem upper : finrank ℝ (observe k).ker ≤ k := by
  let f : Fin k → Level k := fun i => ⟨i.val + 1, by omega⟩
  suffices finrank ℝ (observe k).ker ≤ Fintype.card (Fin k) by simpa using this
  apply bound (V := Variation (Level k)) (Y := Entries k → ℂ) (observe k) (populations k f)
  intro x hm hx
  have hh := (invisible k).mp hm
  have hdiag (i : Level k) (h : i ≠ Fin.last (k + 1)) : matrix _ x i i = 0 := by
    by_cases e : i = 0
    · rw [e, hh.2]
    have h₀ : i.val ≠ 0 := fun he => e (Fin.ext he)
    have h₁ : i.val ≠ k + 1 := fun he => h (Fin.ext he)
    let j : Fin k := ⟨i.val - 1, by omega⟩
    have hf : f j = i := Fin.ext (by simp only [f, j]; omega)
    rw [← hf]
    exact diag_zero k x (f j) (congrFun hx j)
  apply matrix_injective
  rw [map_zero]
  ext i j
  change matrix _ x i j = 0
  by_cases e : i = j
  · subst j
    by_cases h : i = Fin.last (k + 1)
    · subst i
      have tr := traceless x
      change (∑ i, matrix _ x i i) = 0 at tr
      rw [Finset.sum_eq_single (Fin.last (k + 1))
        (fun i _ he => hdiag i he) (by simp)] at tr
      exact tr
    · exact hdiag i h
  · exact hh.1 i j e

open scoped Fin.NatCast

def control (_ : Unit) : Variation (Level k) →ₗ[ℝ] Variation (Level k) :=
  conjugate (shift k)

theorem entries (x : Variation (Level k)) (w : List Unit) (i j : Level k) :
    matrix _ (evolve (control k) w x) i j =
      matrix _ x (i + w.length) (j + w.length) := by
  induction w generalizing x with
  | nil => simp [evolve]
  | cons a w ih =>
    rw [evolve, LinearMap.comp_apply, ih, control, matrix_conjugate, shift_apply]
    simp [add_assoc]

theorem after_word (x : Variation (Level k)) (w : List Unit)
    (ho : ∀ i j, i ≠ j → matrix _ x i j = 0) :
    observe k (evolve (control k) w x) = 0 ↔ matrix _ x w.length w.length = 0 := by
  rw [invisible]
  simp only [entries, zero_add]
  exact and_iff_right (fun i j he => ho _ _ (by simpa using he))

theorem complete :
    (allReadout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k)).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [mem_allReadout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k)] at hx
  have ho := ((invisible k).mp (by simpa [evolve] using hx [] : observe k x = 0)).1
  change x = 0
  apply matrix_injective
  rw [map_zero]
  ext i j
  change matrix _ x i j = 0
  by_cases e : i = j
  · subst j
    have := (after_word k x _ ho).mp (hx (List.replicate i.val ()))
    simpa using this
  · exact ho _ _ e

theorem depth_sharp {n : ℕ} (hn : n < k) :
    (Prolongation.readout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k) n).ker ≠
      (allReadout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k)).ker := by
  rw [complete]
  let a : Level k := ⟨k, by omega⟩
  let b : Level k := ⟨k + 1, by omega⟩
  have ab : b ≠ a := by simp [a, b]
  let m : Mat (Level k) := single a a 1 - single b b 1
  have hs : m ∈ Herm (Level k) := by
    change mᴴ = m
    simp [m]
  let x : Variation (Level k) := ⟨⟨m, hs⟩, by
    change (trace m).re = 0
    simp [m, trace_sub]⟩
  have off (i j : Level k) (he : i ≠ j) : matrix _ x i j = 0 := by
    change m i j = 0
    have e (p : Level k) : ¬(p = i ∧ p = j) := fun h => he (h.1.symm.trans h.2)
    simp [m, e]
  have hx : x ∈ (Prolongation.readout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k) n).ker := by
    rw [mem_readout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k)]
    intro w hw
    rw [after_word k x w off]
    have hv : (w.length : Level k).val = w.length :=
      (Fin.val_natCast _ _).trans (Nat.mod_eq_of_lt (by omega))
    have ea : a ≠ (w.length : Level k) :=
      fun h => (hw.trans_lt hn).ne ((hv.symm.trans (congrArg Fin.val h.symm)))
    have eb : b ≠ (w.length : Level k) := by
      intro h
      have hh : k + 1 = w.length := (congrArg Fin.val h).trans hv
      omega
    change m w.length w.length = 0
    simp [m, ea, eb]
  intro h
  rw [h] at hx
  have hz : x = 0 := hx
  have hm : m = 0 := (congrArg (matrix (Level k)) hz).trans (map_zero _)
  have := congrArg (fun z : Mat (Level k) => z a a) hm
  simp [m, ab] at this

theorem nullity : finrank ℝ (observe k).ker = k := by
  apply le_antisymm (upper k)
  have he := lower k (F := ℝ) (W := Variation (Level k)) (Z := Entries k → ℂ)
    (observe k) (control k) (fun n h => depth_sharp k h)
  exact he

theorem count_sharp {n : ℕ} (D : Finset {w : List Unit // w.length ≤ n})
    (h : (sampled (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k) D).ker =
      (allReadout (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
        (observe k) (control k)).ker) : k ≤ D.card := by
  let f : ↥D → Level k := fun w => w.val.val.length
  rw [← nullity k, ← Fintype.card_coe]
  apply bound (V := Variation (Level k)) (Y := Entries k → ℂ) (observe k) (populations k f)
  intro x hm hx
  have hh := (invisible k).mp hm
  rw [complete] at h
  have he : x ∈ (sampled (K := ℝ) (V := Variation (Level k)) (Y := Entries k → ℂ) (ι := Unit)
      (observe k) (control k) D).ker := by
    rw [mem_ker]
    refine Prod.ext hm (funext fun w => ?_)
    exact (after_word k x w.val.val hh.1).mpr (diag_zero k x (f w) (congrFun hx w))
  rw [h] at he
  exact he

end Gromov.Quantum.Cycle
