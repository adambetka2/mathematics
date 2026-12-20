module

public import gromov.reverse

@[expose] public section

/-! Explicit determinant certificate at finite order for the actual symmetric
divergence system. All identities below are over the real numbers. -/

set_option autoImplicit false
noncomputable section

open Module Matrix
namespace Gromov.Jets

variable {n k q : ℕ}

def adjointPencil (n k q : ℕ) :
    Jet n (Fin q) ℝ →ₗ[ℝ] Density n k →ₗ[ℝ] Outputs n k q := by
  refine LinearMap.mk₂ ℝ
    (fun X e (r,a) => reverse e (X r) a) ?_ ?_ ?_ ?_
  · intro x y e
    funext ⟨r,a⟩
    simp
  · intro c x e
    funext ⟨r,a⟩
    simp
  · intro x e f
    funext ⟨r,a⟩
    change reverse (e+f) (x r) a = reverse e (x r) a + reverse f (x r) a
    simp only [reverse, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.flip_apply,
      map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  · intro c x e
    funext ⟨r,a⟩
    change reverse (c • e) (x r) a = c • reverse e (x r) a
    simp only [reverse, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.flip_apply,
      map_smul, LinearMap.smul_apply, Finset.smul_sum]

theorem adjoint_eval (X : Jet n (Fin q) ℝ) (e : Density n k) (r : Fin q) (a : Box n k) :
    adjointPencil n k q X e (r,a) = ∑ p : SymSlot n, component (X r) e p (coord a) :=
  reverse_eval e _ _

theorem adjoint_onto (e : Density n k) (he : valueMap n k e ≠ 0) :
    Function.Surjective (fun X => adjointPencil n k q X e) := by
  intro w
  have hw (r : Fin q) := reverse_onto e he (fun a => w (r,a))
  choose X hx using hw
  refine ⟨X, ?_⟩
  funext ⟨r,a⟩
  exact congrFun (hx r) a

/-- A rectangular truncation avoids a dimension calculation for symmetric powers.
This is the side length of the output box, not the order of the final inverse. -/
def side (n : ℕ) := (slots n+1)*n+1

theorem adjoint_gap (hq : slots n < q) :
    finrank ℝ (Density n (side n)) < finrank ℝ (Outputs n (side n) q) := by
  simp only [Density, Outputs, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    symSlot_card, Box, Fintype.card_fun, Fintype.card_fin]
  have gap := Gromov.box_gap (slots n) 1 n (side n) (by unfold side; omega)
  exact lt_of_lt_of_le gap (Nat.mul_le_mul_right _ hq)

lemma times_agree (f z w : Scalar n ℝ) (a : MI n) (h : ∀ b, b ≤ a → z b = w b) :
    times f z a = times f w a := by
  have he := times_local f (z-w) a (fun b hb => sub_eq_zero.mpr (h b hb))
  have hs := times_add f (z-w) w a
  rw [sub_add_cancel, he, zero_add] at hs
  exact hs

/-- Only indices with entries at most k+1 are read. The undifferentiated
value of X is ignored because every term contains a shifted column. -/
theorem adjoint_finite {X Y : Jet n (Fin q) ℝ}
    (h : ∀ r b, b ≠ 0 → (∀ i, b i ≤ k+1) → X r b = Y r b) :
    adjointPencil n k q X = adjointPencil n k q Y := by
  apply LinearMap.ext
  intro e
  funext ⟨r,a⟩
  rw [adjoint_eval, adjoint_eval]
  apply Finset.sum_congr rfl
  intro p _
  have aux (i j : Fin n) : times (extend e p) (delta j (X r)) (coord a + unitMI i) =
      times (extend e p) (delta j (Y r)) (coord a + unitMI i) := by
    refine times_agree _ _ _ _ (fun b hb => h r (b + unitMI j) ?_ ?_)
    · intro eq
      have hh := congrFun eq j
      simp [unitMI] at hh
    · intro l
      have ha : coord a l < k := (a l).isLt
      have le := hb l
      simp only [Pi.add_apply, unitMI] at le ⊢
      split_ifs at * <;> omega
  unfold component
  rw [aux, aux]

/-- Seed certificate for every n and every q > n(n+1)/2.
The denominator takes the value 1 somewhere. The cleared formula is valid
everywhere, including the zeros of that denominator. -/
theorem adjoint_seed (hq : slots n < q) :
    ∃ (m : ℕ) (f : Fin m → Density n (side n))
      (π : Outputs n (side n) q →ₗ[ℝ] (Fin m → ℝ)) (X₀ : Jet n (Fin q) ℝ),
      Pencil.minor (adjointPencil n (side n) q) f π X₀ = 1 ∧
      ∀ (X : Jet n (Fin q) ℝ) (e : Density n (side n)),
      let A := adjointPencil n (side n) q
      let M := Pencil.minor A f π X
      M.det ^ 2 • valueMap n (side n) e =
        M.det • valueMap n (side n) (∑ i, (M.adjugate *ᵥ π (A X e)) i • f i) :=
  Pencil.seed _ _ (adjoint_gap hq) (fun e he => adjoint_onto e he)

/-- An actual recovery function at a nonsingular jet, expressed without
choosing any further families of minors. -/
theorem open_minor_recovery (hq : slots n < q) :
    ∃ (m : ℕ) (f : Fin m → Density n (side n))
      (π : Outputs n (side n) q →ₗ[ℝ] (Fin m → ℝ)) (X₀ : Jet n (Fin q) ℝ),
      (Pencil.minor (adjointPencil n (side n) q) f π X₀).det = 1 ∧
      ∀ (X : Jet n (Fin q) ℝ) (e : Density n (side n)),
      let A := adjointPencil n (side n) q
      let M := Pencil.minor A f π X
      M.det ≠ 0 → valueMap n (side n) e =
        M.det⁻¹ • valueMap n (side n) (∑ i, (M.adjugate *ᵥ π (A X e)) i • f i) := by
  obtain ⟨m, f, π, X₀, hu, he⟩ := adjoint_seed hq
  refine ⟨m, f, π, X₀, by rw [hu, det_one], ?_⟩
  intro X e A M hn
  have hv := he X e
  dsimp only at hv
  rw [pow_two, mul_smul] at hv
  have eq := (smul_right_injective _ hn) hv
  rw [← eq, inv_smul_smul₀ hn]

end Gromov.Jets
end
