module

public import higher_order_pde.waring.exact_result.injective

@[expose] public section

/-! A subspace on which the Fermat form vanishes has dimension at most
half the number of ambient coordinates. Restrict its Hessian at a point
which avoids every nontrivial coordinate hyperplane. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact.Lower
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets

variable {n p q : ℕ}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem active (A : X →L[ℝ] R q) (S : Finset (Fin q)) :
    ∃ z, ∀ i ∈ S, A z i = 0 → ∀ v, A v i = 0 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨z,hz⟩ := ih
    by_cases h : ∀ v, A v i = 0
    · exact ⟨z,fun j hj => by
        rcases mem_insert.mp hj with rfl | hj
        · exact fun _ => h
        · exact hz _ hj⟩
    obtain ⟨v,hv⟩ := not_forall.mp h
    obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset
      ((insert i S).image fun j => -(A z j) / A v j)
    refine ⟨z + t • v, ?_⟩
    intro j hj he
    rw [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at he
    by_cases h0 : A v j = 0
    · rcases mem_insert.mp hj with rfl | hj
      · exact absurd h0 hv
      · exact hz _ hj (by simpa [h0] using he)
    · exact False.elim (ht (mem_image.mpr ⟨j,hj,((eq_div_iff h0).mpr (by linarith)).symm⟩))

theorem null_gradient (A : X →L[ℝ] R q) (h : ∀ z, powerSum p (A z) = 0) (z v : X) :
    ∑ i, p * A z i ^ (p-1) * A v i = 0 := by
  have he := (((power_smooth p q).differentiable (by simp) _).hasFDerivAt.comp
    z A.hasFDerivAt).fderiv
  have hz : powerSum p ∘ A = fun _ => (0 : ℝ) := funext h
  rw [hz,fderiv_const_apply] at he
  rw [← power_deriv]
  exact congrArg (fun T : X →L[ℝ] ℝ => T v) he.symm

def hweight (p : ℕ) (u : R q) (i : Fin q) : ℝ :=
  p * (↑(p-1) : ℝ) * u i ^ (p-2)

theorem null_hessian (A : X →L[ℝ] R q) (h : ∀ z, powerSum p (A z) = 0) (z v : X) :
    ∑ i, hweight p (A z) i * (A v i)^2 = 0 := by
  have hh (i : Fin q) : HasDerivAt
      (fun t : ℝ => p * (A z i + t * A v i)^(p-1) * A v i)
      (hweight p (A z) i * (A v i)^2) 0 := by
    have hu := ((((hasDerivAt_id' (0 : ℝ)).mul_const (A v i)).const_add (A z i)).pow
      (p-1)).const_mul (p : ℝ) |>.mul_const (A v i)
    convert hu using 1
    simp [hweight, Nat.sub_sub]
    ring
  have he := HasDerivAt.fun_sum (u := univ) (fun i _ => hh i)
  have hz : (fun t : ℝ => ∑ i, p * (A z i + t * A v i)^(p-1) * A v i) =
      fun _ => (0 : ℝ) := by
    funext t
    simpa using null_gradient A h (z + t • v) v
  rw [hz] at he
  exact he.unique (hasDerivAt_const _ _)

theorem sign_bound (A : X →L[ℝ] R q) (hi : Function.Injective A)
    (c : R q) (h : ∀ v, ∑ i, c i * (A v i)^2 = 0)
    (hc : ∀ i, c i = 0 → ∀ v, A v i = 0) :
    Module.finrank ℝ X ≤ Fintype.card {i // 0 < c i} := by
  let B : X →ₗ[ℝ] ({i // 0 < c i} → ℝ) :=
    { toFun := fun v i => A v i
      map_add' := by intro x y; ext; simp
      map_smul' := by intro t x; ext; simp }
  have hb : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro v hv
    have hn (i : Fin q) (_ : i ∈ univ) : c i * (A v i)^2 ≤ 0 := by
      by_cases hp : 0 < c i
      · have he : A v i = 0 := congrFun hv ⟨i,hp⟩
        simp [he]
      · exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hp) (sq_nonneg _)
    have hz := (sum_eq_zero_iff_of_nonpos hn).mp (h v)
    apply hi
    rw [map_zero]
    funext i
    rcases mul_eq_zero.mp (hz i (mem_univ _)) with h0 | h0
    · exact hc i h0 v
    · exact eq_zero_of_pow_eq_zero h0
  simpa only [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hb

theorem isotropic_bound (hp : 2 ≤ p) (A : X →L[ℝ] R q) (hi : Function.Injective A)
    (h : ∀ z, powerSum p (A z) = 0) :
    2 * Module.finrank ℝ X ≤ q := by
  obtain ⟨z,hz⟩ := active A univ
  let c := hweight p (A z)
  have hc : ∀ i, c i = 0 → ∀ v, A v i = 0 := by
    intro i he
    apply hz i (mem_univ _)
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    have hp1 : 0 < (↑(p-1) : ℝ) := by exact_mod_cast (show 0 < p-1 by omega)
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he).resolve_left (mul_pos hp0 hp1).ne')
  have ha := sign_bound A hi c (null_hessian A h z) hc
  have hb := sign_bound A hi (-c) (by intro v; simpa using null_hessian A h z v)
    (by simpa using hc)
  have hh := Fintype.card_subtype_mono (fun i => 0 < (-c) i) (fun i => ¬0 < c i)
    (fun i h1 h2 => by simp at h1; exact (lt_asymm h1 h2))
  rw [Fintype.card_subtype_compl,Fintype.card_fin] at hh
  omega

theorem Induces.lower_bound {H : Bundle n p → R q} (h : Induces H) (hp : 2 ≤ p)
    (hH : ContDiff ℝ ∞ H) : 2 * (n + symDim n p) ≤ q := by
  have hz (v : Bundle n p) : powerSum p (fderiv ℝ H 0 v) = 0 := by
    rw [h]
    simp [taut,eval]
  have hb := isotropic_bound hp _ (h.immersion hp hH 0) hz
  simpa only [Bundle,R,Slots,Module.finrank_prod,Module.finrank_pi,Fintype.card_fin,
    symSlotP_card] using hb

/-- A necessary dimension bound for every universal smooth order-zero formula. -/
theorem section_lower_bound {H : Input n p → R q} (hn : 0 < n) (hp : 2 ≤ p)
    (hH : ContDiff ℝ ∞ H) (he : SectionAt p H) : 2 * (n + symDim n p) ≤ q :=
  (induces_of_section hn hH he).lower_bound hp (restrict_reg hH)

end HigherOrderPDE.Waring.Exact.Lower
