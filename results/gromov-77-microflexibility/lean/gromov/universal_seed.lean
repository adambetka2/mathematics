module

public import gromov.prolong

@[expose] public section

/-! Lift the real determinant identity to a nonzero polynomial in the actual
multiplier ideal. Polynomial identities are certified by evaluation at every
real jet. Equality in the free differential module is tested coefficientwise. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial Matrix

namespace Gromov.Universal

variable {n q k m : ℕ}

def contract (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) : Row n q :=
  ∑ t : Fin q × Box n k, (C (π (Pi.single t 1) i) : RingX n q) • observed t.1 (coord t.2)

lemma contract_mem (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) :
    contract π i ∈ equations (F n q) :=
  (equations _).sum_mem fun _ _ => (equations _).smul_mem _ (observed_mem _ _)

lemma contract_eval (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m)
    (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ) :
    atJet Z (test q u (contract π i)) =
      π (adjointPencil n k q Z (restrictDensity k u)) i := by
  let w := adjointPencil n k q Z (restrictDensity k u)
  have ex : (∑ t, w t • (Pi.single t 1 : Outputs n k q)) = w := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
  have h := congrFun (congrArg π ex) i
  rw [← h]
  have ec (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
  simp only [contract, map_sum, map_smul, smul_eq_mul, map_mul, ec, observed_test,
    Finset.sum_apply, Pi.smul_apply, w]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

def symbolicMinor (f : Fin m → Density n k)
    (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin m) (RingX n q) :=
  Matrix.of fun i j => test q (fun t => extend (f j) t.1 t.2) (contract π i)

lemma restrict_extend (e : Density n k) :
    restrictDensity k (fun t => extend e t.1 t.2) = e := by
  funext ⟨p,a⟩
  have ha : ∀ i, coord a i < k+1 := fun i => (a i).isLt
  simp only [restrictDensity, extend, dite_eq_left ha]
  rfl

lemma symbolic_eval (f : Fin m → Density n k)
    (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) (Z : Jet n (Fin q) ℝ) :
    (atJet Z).mapMatrix (symbolicMinor f π) =
      Pencil.minor (adjointPencil n k q) f π Z := by
  ext i j
  change atJet Z (test q (fun t => extend (f j) t.1 t.2) (contract π i)) = _
  rw [contract_eval, restrict_extend]
  rfl

def solveRow (f : Fin m → Density n k) (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ))
    (i : Fin m) : Row n q :=
  ∑ j, (symbolicMinor f π).adjugate i j • contract π j

lemma solve_eval (f : Fin m → Density n k) (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ))
    (i : Fin m) (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ) :
    atJet Z (test q u (solveRow f π i)) =
      ((Pencil.minor (adjointPencil n k q) f π Z).adjugate *ᵥ
        π (adjointPencil n k q Z (restrictDensity k u))) i := by
  rw [← symbolic_eval, ← RingHom.map_adjugate]
  simp only [solveRow, map_sum, map_smul, smul_eq_mul, map_mul, contract_eval,
    Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]

def liftRow (f : Fin m → Density n k) (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ))
    (p : SymSlot n) : Row n q :=
  (symbolicMinor f π).det •
    ∑ i, (C (valueMap n k (f i) p) : RingX n q) • solveRow f π i

lemma lift_mem (f : Fin m → Density n k) (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ))
    (p : SymSlot n) : liftRow f π p ∈ equations (F n q) := by
  let S := equations (F n q)
  exact S.smul_mem _ (S.sum_mem fun i _ => S.smul_mem _
    (S.sum_mem fun j _ => S.smul_mem _ (contract_mem π j)))

lemma lift_eval (f : Fin m → Density n k) (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ))
    (p : SymSlot n) (Z : Jet n (Fin q) ℝ) (u : Slot n → ℝ) :
    let A := adjointPencil n k q
    let M := Pencil.minor A f π Z
    atJet Z (test q u (liftRow f π p)) =
      (M.det • valueMap n k (∑ i, (M.adjugate *ᵥ π (A Z (restrictDensity k u))) i • f i)) p := by
  dsimp only
  have ec (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
  simp only [liftRow, map_smul, map_sum, smul_eq_mul, map_mul, RingHom.map_det,
    symbolic_eval, ec, solve_eval, Pi.smul_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma restrict_value (u : Slot n → ℝ) (p : SymSlot n) :
    valueMap n k (restrictDensity k u) p = u (p,0) := by
  have h : ∀ i, (0 : MI n) i < k+1 := fun _ => Nat.succ_pos _
  change extend (restrictDensity k u) p 0 = _
  unfold extend
  rw [dite_eq_left h]
  rfl

def ideal (n q : ℕ) : Ideal (RingX n q) :=
  multipliers (equations (F n q)) (valueRow q)

/-- A nonzero multiplier for the full universal differential module.
The identities hold in the polynomial ring and the witnesses are finite. -/
theorem seed (hq : slots n < q) :
    ∃ (m : ℕ) (f : Fin m → Density n (side n))
      (π : Outputs n (side n) q →ₗ[ℝ] (Fin m → ℝ)),
      (symbolicMinor f π).det ^ 2 ∈ ideal n q ∧ (symbolicMinor f π).det ^ 2 ≠ 0 := by
  obtain ⟨m, f, π, Z₀, hu, he⟩ := adjoint_seed hq
  refine ⟨m, f, π, ?_, ?_⟩
  · intro p
    have eq : (symbolicMinor f π).det ^ 2 • valueRow q p = liftRow f π p := by
      apply row_ext
      intro Z u
      have es := congrFun (he Z (restrictDensity (side n) u)) p
      rw [lift_eval]
      rw [map_smul, smul_eq_mul, map_mul, map_pow, RingHom.map_det, symbolic_eval,
        valueRow, test_single, one_mul]
      have ec (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
      rw [ec, ← restrict_value (k := side n) u p]
      exact es
    rw [eq]
    exact lift_mem f π p
  · intro hz
    have h := congrArg (atJet Z₀) hz
    rw [map_pow, RingHom.map_det, symbolic_eval, hu, det_one, one_pow, map_zero] at h
    exact one_ne_zero h

end Gromov.Universal
end
