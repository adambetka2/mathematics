module

public import higher_order_pde.waring.exact_result.tautological

@[expose] public section

/-! Any smooth realization of the tautological tensor is automatically
immersive on the entire tensor bundle, including the zero section. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact.Lower
open Finset Filter Topology
open scoped ContDiff
open Gromov.Targets

variable {n p q : ℕ}

def test (p : ℕ) (v : R n) : Bundle n p →L[ℝ] ℝ :=
  ∑ I : Fin p → Fin n, (∏ k, v (I k)) •
    ((ContinuousLinearMap.proj (symOfTuple I) : Slots n p →L[ℝ] ℝ).comp
      (ContinuousLinearMap.snd ℝ (R n) (Slots n p)))

theorem test_apply (v : R n) (z : Bundle n p) : test p v z = taut z.2 v := by
  simp [test,taut,eval,full,mul_comm]

theorem power_smooth (p q : ℕ) : ContDiff ℝ ∞ (powerSum (q := q) p) := by
  unfold powerSum
  fun_prop

theorem power_deriv (p : ℕ) (u v : R q) :
    fderiv ℝ (powerSum p) u v = ∑ i, p * u i ^ (p-1) * v i := by
  have hh (i : Fin q) := ((ContinuousLinearMap.proj i : R q →L[ℝ] ℝ).hasFDerivAt
    (x := u)).pow p
  have he := (HasFDerivAt.fun_sum (u := univ) (fun i _ => hh i)).fderiv
  unfold powerSum
  change (fderiv ℝ (fun x => ∑ i : Fin q, (ContinuousLinearMap.proj i : R q →L[ℝ] ℝ) x ^ p) u) v = _
  rw [he]
  simp [smul_eq_mul]

theorem power_zero (hp : 2 ≤ p) (v : R q) : fderiv ℝ (powerSum p) 0 v = 0 := by
  rw [power_deriv]
  simp [zero_pow (by omega : p - 1 ≠ 0)]

variable {H : Bundle n p → R q}

/-- Differentiate the pullback equality in the base point of the total space. -/
theorem Induces.moving (h : Induces H) (hH : ContDiff ℝ ∞ H) (z v w : Bundle n p) :
    fderiv ℝ (powerSum p) (fderiv ℝ H z v) (fderiv ℝ (fderiv ℝ H) z w v) =
      taut w.2 v.1 := by
  have hD := ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have hv := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z)
  have he := (((power_smooth p q).differentiable (by simp) _).hasFDerivAt.comp z hv).fderiv
  have hh : powerSum p ∘ (fun y => fderiv ℝ H y v) = test p v.1 := by
    funext y
    exact (h y v).trans (test_apply _ _).symm
  rw [hh,ContinuousLinearMap.fderiv] at he
  have ht := congrArg (fun A : Bundle n p →L[ℝ] ℝ => A w) he
  simpa [test_apply] using ht.symm

/-- The diagonal polynomial is independent of every vertical velocity. -/
theorem Induces.vertical (h : Induces H) (z v w : Bundle n p) (hw : w.1 = 0) :
    fderiv ℝ (powerSum p) (fderiv ℝ H z v) (fderiv ℝ H z w) = 0 := by
  have hv : HasDerivAt (fun s : ℝ => v + s • w) w 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add v)
  have he := ((power_smooth p q).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0
    ((fderiv ℝ H z).hasFDerivAt.comp_hasDerivAt 0 hv)
  have hh : (powerSum p ∘ (fderiv ℝ H z) ∘ fun s : ℝ => v + s • w) =
      fun _ => taut z.2 v.1 := by
    funext s
    exact (h z _).trans (by simp [hw])
  rw [hh] at he
  simpa using he.unique (hasDerivAt_const 0 (taut z.2 v.1))

/-- If the vertical derivative vanishes, differentiating the vertical
identity leaves only the Hessian term. -/
theorem Induces.vertical_kernel (h : Induces H) (hH : ContDiff ℝ ∞ H)
    (z v w : Bundle n p) (hw : w.1 = 0) (hk : fderiv ℝ H z w = 0) :
    taut w.2 v.1 = 0 := by
  let A := fderiv ℝ H
  let B := fderiv ℝ (powerSum (q := q) p)
  have hD := ((hH.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z).hasFDerivAt
  have hB := (((power_smooth p q).fderiv_right (m := ∞) (by simp)).differentiable
    (by simp) (A z v)).hasFDerivAt
  have hv := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) v z)
  have hm := hD.clm_apply (hasFDerivAt_const (𝕜 := ℝ) w z)
  have he := ((hB.comp z hv).clm_apply hm).fderiv
  have hh : (fun y => (B ∘ fun y => A y v) y (A y w)) = fun _ => (0 : ℝ) := by
    funext y
    exact h.vertical y v w hw
  change fderiv ℝ (fun y => (B ∘ fun y => A y v) y (A y w)) z = _ at he
  rw [hh,fderiv_const_apply] at he
  have ht := congrArg (fun T : Bundle n p →L[ℝ] ℝ => T v) he
  have hz : B (A z v) (fderiv ℝ A z v w) = 0 := by
    simpa [B,A,hk] using ht.symm
  have hs := (hH.contDiffAt (x := z)).isSymmSndFDerivAt (by simp) v w
  rw [← h.moving hH z v w, ← hs]
  exact hz

/-- No differential kernel is allowed, even in the fiber variables. -/
theorem Induces.immersion (h : Induces H) (hp : 2 ≤ p) (hH : ContDiff ℝ ∞ H)
    (z : Bundle n p) : Function.Injective (fderiv ℝ H z) := by
  change Function.Injective (fderiv ℝ H z).toLinearMap
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change fderiv ℝ H z v = 0 at hv
  have h1 : v.1 = 0 := by
    funext i
    have hh := h.moving hH z v (0, veronese p (basisVector i))
    rw [hv,power_zero hp] at hh
    change 0 = taut (veronese p (basisVector i)) v.1 at hh
    rw [taut_pure,covector_apply] at hh
    simp [basisVector,Pi.single_apply] at hh
    exact eq_zero_of_pow_eq_zero hh.symm
  have h2 := taut_separates v.2 (fun u => h.vertical_kernel hH z (u,0) v h1 hv)
  exact Prod.ext h1 h2

end HigherOrderPDE.Waring.Exact.Lower
