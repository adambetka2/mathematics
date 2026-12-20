module

public import higher_order_pde.waring.exact_result.universal

@[expose] public section

/-! Regularity, relative realization, and the same order-zero right inverse
of the differential at every map produced by the section. -/

set_option autoImplicit false
noncomputable section

namespace HigherOrderPDE.Waring.Exact
open Finset
open scoped ContDiff
open Gromov.Targets

variable {n p : ℕ}

variable {q : ℕ}

def realize (H : Input n p → R q) (c : R n → TenP n p) (x : R n) : R q :=
  H (x,c x)

def adjust (H : Input n p → R q) (h : R n → TenP n p) (x : R n) : R q :=
  H (x,h x) - H (x,0)

theorem realize_reg {H : Input n p → R q} {c : R n → TenP n p}
    (hH : ContDiff ℝ ∞ H) {k : ℕ∞} (hc : ContDiff ℝ k c) :
    ContDiff ℝ k (realize H c) :=
  (hH.of_le (by exact_mod_cast (show k ≤ (⊤ : ℕ∞) from le_top))).comp
    (contDiff_id.prodMk hc)

theorem adjust_reg {H : Input n p → R q} {c : R n → TenP n p}
    (hH : ContDiff ℝ ∞ H) {k : ℕ∞} (hc : ContDiff ℝ k c) :
    ContDiff ℝ k (adjust H c) :=
  (realize_reg hH hc).sub (realize_reg hH (contDiff_const (c := (0 : TenP n p))))

theorem realize_diff {H : Input n p → R q} {c : R n → TenP n p} {x : R n}
    (hH : ContDiff ℝ ∞ H) (hc : DifferentiableAt ℝ c x) :
    DifferentiableAt ℝ (realize H c) x :=
  (hH.differentiable (by simp) _).comp x (along_deriv hc)

theorem adjust_diff {H : Input n p → R q} {c : R n → TenP n p} {x : R n}
    (hH : ContDiff ℝ ∞ H) (hc : DifferentiableAt ℝ c x) :
    DifferentiableAt ℝ (adjust H c) x :=
  (realize_diff hH hc).sub (realize_diff hH (differentiableAt_const (0 : TenP n p)))

theorem projection_derivative {H : Input n p → R q} {B : R q →L[ℝ] R n}
    (hH : ContDiff ℝ ∞ H) (hB : ∀ z, B (H z) = z.1)
    {c : R n → TenP n p} {x : R n} (hc : DifferentiableAt ℝ c x) (v : R n) :
    B (fderiv ℝ (realize H c) x v) = v := by
  have he := (B.hasFDerivAt.comp x (realize_diff hH hc).hasFDerivAt).fderiv
  have hb : (B ∘ realize H c) = id := funext (fun z => hB (z,c z))
  rw [hb,fderiv_id] at he
  exact congrArg (fun (l : R n →L[ℝ] R n) => l v) he.symm

theorem affine_line {H : Input n p → R q} (ha : AffineInput H)
    (c h : R n → TenP n p) (s : ℝ) :
    realize H (c+s • h) = realize H c + s • adjust H h :=
  funext fun x => ha x (c x) (h x) s

theorem vanishing {H : Input n p → R q} {h : R n → TenP n p} {x : R n}
    (hz : h x = 0) : adjust H h x = 0 := by simp [adjust,hz]

theorem derivative_PhiP {f u : R n → R q} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hu : DifferentiableAt ℝ u x) (I : Fin p → Fin n) :
    HasDerivAt (fun s : ℝ => PhiP p (f+s • u) x I) (linPhiP p f u x I) 0 := by
  have he (s : ℝ) (i : Fin n) (a : Fin q) :
      d1 i (f+s • u) x a = d1 i f x a + s * d1 i u x a := by
    unfold d1
    rw [fderiv_add hf (hu.const_smul s), fderiv_const_smul hu]
    rfl
  unfold PhiP linPhiP
  apply HasDerivAt.fun_sum
  intro a _
  let g (i : Fin p) (s : ℝ) := d1 (I i) (f + s • u) x a
  have hd (i : Fin p) : HasDerivAt (g i) (d1 (I i) u x a) 0 := by
    have hh := (((hasDerivAt_id' (0 : ℝ)).mul_const (d1 (I i) u x a)).const_add (d1 (I i) f x a))
    simpa [g,he] using hh
  have h := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => hd i)
  have he' (i : Fin p) : g i 0 = d1 (I i) f x a := by simp [g]
  simp_rw [he',smul_eq_mul] at h
  convert h using 1
  apply sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem add_symmetric {a b : TenP n p} (ha : IsSymTen a) (hb : IsSymTen b)
    (s : ℝ) : IsSymTen (a + s • b) := by
  intro σ I
  simp only [Pi.add_apply,Pi.smul_apply,ha σ I,hb σ I]

/-- Every size of perturbation follows the same affine line of maps.
The derivative along that line solves the stated linearization exactly. -/
theorem simultaneous {H : Input n p → R q} (hH : ContDiff ℝ ∞ H) (ha : AffineInput H)
    (he : SectionAt p H) {c h : R n → TenP n p} {x : R n}
    (hc : DifferentiableAt ℝ c x) (hs : IsSymTen (c x))
    (hh : DifferentiableAt ℝ h x) (ht : IsSymTen (h x)) :
    (∀ s : ℝ, PhiP p (realize H c + s • adjust H h) x = c x + s • h x) ∧
    linPhiP p (realize H c) (adjust H h) x = h x := by
  have hl (s : ℝ) : PhiP p (realize H c + s • adjust H h) x = c x + s • h x := by
    rw [← affine_line ha]
    exact he _ _ (hc.add (hh.const_smul s)) (add_symmetric hs ht s)
  refine ⟨hl,?_⟩
  funext I
  have hu := derivative_PhiP (realize_diff hH hc) (adjust_diff hH hh) I
  have heq : (fun s : ℝ => PhiP p (realize H c + s • adjust H h) x I) =
      fun s => c x I + s * h x I := funext fun s => congrFun (hl s) I
  rw [heq] at hu
  have hv := (((hasDerivAt_id' (0:ℝ)).mul_const (h x I)).const_add (c x I))
  rw [one_mul] at hv
  exact hu.unique hv

/-- Smooth global relative realization with a common injection and the
full tensor identity on all ordered tuples. -/
theorem relative_odd (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (H : Input n p → R (width n p)) (B : R (width n p) →L[ℝ] R n),
      ContDiff ℝ ∞ H ∧ AffineInput H ∧ (∀ z, B (H z) = z.1) ∧
      ∀ c : R n → TenP n p, ContDiff ℝ ∞ c → (∀ x, IsSymTen (c x)) →
        ContDiff ℝ ∞ (realize H c) ∧ Function.Injective (realize H c) ∧
        (∀ x, Function.Injective (fderiv ℝ (realize H c) x)) ∧ PhiP p (realize H c) = c ∧
        ∀ h : R n → TenP n p, ContDiff ℝ ∞ h → (∀ x, IsSymTen (h x)) →
          ContDiff ℝ ∞ (adjust H h) ∧ (∀ x, h x = 0 → adjust H h x = 0) ∧
          linPhiP p (realize H c) (adjust H h) = h ∧
          ∀ s : ℝ, PhiP p (realize H c + s • adjust H h) = c + s • h := by
  obtain ⟨H,B,hH,ha,hB,he⟩ := universal_odd hn hp ho
  refine ⟨H,B,hH,ha,hB,?_⟩
  intro c hc hcs
  have hd := hc.differentiable (by simp)
  have hb (x : R n) : B (realize H c x) = x := hB (x,c x)
  refine ⟨realize_reg hH hc,Function.LeftInverse.injective (g := B) hb,
    fun x => Function.LeftInverse.injective (g := B) (projection_derivative hH hB (hd x)),
    funext fun x => he _ _ (hd x) (hcs x),?_⟩
  intro h hh hhs
  have ht := hh.differentiable (by simp)
  have hr (x : R n) := simultaneous hH ha he (hd x) (hcs x) (ht x) (hhs x)
  exact ⟨adjust_reg hH hh,fun _ hz => vanishing hz,funext fun x => (hr x).2,
    fun s => funext fun x => (hr x).1 s⟩

end HigherOrderPDE.Waring.Exact
