import higher_order_pde.waring.exact_result

/-! Check the full operator on ordered tuples, its sign and the order
of quantifiers independently of the packaging. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Exact Gromov.Targets

variable {n p : ℕ}

example (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (H : (R n × ((Fin p → Fin n) → ℝ)) → R (width n p))
      (B : R (width n p) →L[ℝ] R n),
      ContDiff ℝ ∞ H ∧
      (∀ (x : R n) (a b : TenP n p) (s : ℝ),
        H (x,a+s • b) = H (x,a) + s • (H (x,b) - H (x,0))) ∧
      (∀ x a, B (H (x,a)) = x) ∧
      ∀ c : R n → (Fin p → Fin n) → ℝ, ∀ x, DifferentiableAt ℝ c x →
        (∀ (σ : Equiv.Perm (Fin p)) I, c x (I ∘ σ) = c x I) →
        ∀ I : Fin p → Fin n,
          (∑ a : Fin (width n p), ∏ k : Fin p,
            fderiv ℝ (fun y => H (y,c y)) x (Pi.single (I k) 1) a) = c x I := by
  obtain ⟨H,B,hH,ha,hB,he⟩ := universal_odd hn hp ho
  exact ⟨H,B,hH,ha,fun x a => hB (x,a),
    fun c x hd hc I => congrFun (he c x hd hc) I⟩

example (n p : ℕ) :
    width n p = ((n+p-1).choose p + (n+(p-1)-1).choose (p-1)) * p := rfl

example : width 4 3 = 90 ∧ width 3 3 = 48 ∧ width 2 5 = 55 := by decide

example (c : R 4 → TenP 4 3) (hc : ContDiff ℝ ∞ c) (hs : ∀ x, IsSymTen (c x)) :
    ∃ F : R 4 → R 90, ContDiff ℝ ∞ F ∧ Function.Injective F ∧
      (∀ x, Function.Injective (fderiv ℝ F x)) ∧ PhiP 3 F = c ∧
      ∀ h : R 4 → TenP 4 3, ContDiff ℝ ∞ h → (∀ x, IsSymTen (h x)) →
        ∃ V : R 4 → R 90, ContDiff ℝ ∞ V ∧ (∀ x, h x = 0 → V x = 0) ∧
          linPhiP 3 F V = h ∧ ∀ s : ℝ, PhiP 3 (F+s • V) = c+s • h := by
  have he := relative_odd (by decide : 0 < 4) (by decide : 2 ≤ 3) (by decide)
  rw [show width 4 3 = 90 by decide] at he
  obtain ⟨H,_,_,_,_,hh⟩ := he
  obtain ⟨hF,hi,hd,hc',hrel⟩ := hh c hc hs
  exact ⟨realize H c,hF,hi,hd,hc',fun h hs' ht => ⟨adjust H h,hrel h hs' ht⟩⟩

-- The even-degree statement explicitly allows negative signs.
example (hn : 0 < n) :
    ∃ (σ : R (width n 4)) (H : Input n 4 → R (width n 4)),
      (∀ j, σ j = 1 ∨ σ j = -1) ∧ ContDiff ℝ ∞ H ∧
      ∀ c : R n → TenP n 4, ∀ x, DifferentiableAt ℝ c x → IsSymTen (c x) →
        ∀ I : Fin 4 → Fin n, (∑ a, σ a * ∏ m, d1 (I m) (fun y => H (y,c y)) x a) = c x I := by
  obtain ⟨σ,H,_,hσ,_,hH,_,_,he⟩ := universal_signed hn (by decide : 2 ≤ 4)
  exact ⟨σ,H,hσ,hH,fun c x hd hc I => congrFun (he c x hd hc) I⟩

-- The lower bound assumes neither a projection nor affine dependence.
example {q : ℕ} (hn : 0 < n) (hp : 2 ≤ p) (H : (R n × TenP n p) → R q)
    (hH : ContDiff ℝ ∞ H)
    (he : ∀ c : R n → TenP n p, ∀ x, DifferentiableAt ℝ c x →
      (∀ (σ : Equiv.Perm (Fin p)) I, c x (I ∘ σ) = c x I) →
      ∀ I : Fin p → Fin n,
        (∑ a : Fin q, ∏ k : Fin p,
          fderiv ℝ (fun y => H (y,c y)) x (Pi.single (I k) 1) a) = c x I) :
    2 * (n + (n+p-1).choose p) ≤ q :=
  Lower.section_lower_bound hn hp hH (fun c x hd hc => funext (he c x hd hc))

example {q : ℕ} {H : Input 4 3 → R q} (hH : ContDiff ℝ ∞ H)
    (he : SectionAt 3 H) : 48 ≤ q := by
  have hh := Lower.section_lower_bound (by decide : 0 < 4) (by decide) hH he
  rw [show 2 * (4 + symDim 4 3) = 48 by decide] at hh
  exact hh

-- An exact minimum among smooth rules on the line affine in the tensor input.
example (hp : 2 ≤ p) (ho : Odd p) :
    IsLeast {q : ℕ | ∃ H : (R 1 × TenP 1 p) → R q, ContDiff ℝ ∞ H ∧
      (∀ (x : R 1) (a b : TenP 1 p) (s : ℝ),
        H (x,a+s • b) = H (x,a) + s • (H (x,b) - H (x,0))) ∧
      ∀ c : R 1 → TenP 1 p, ∀ x, DifferentiableAt ℝ c x →
        ∀ I : Fin p → Fin 1, (∑ a : Fin q, ∏ k : Fin p,
          fderiv ℝ (fun y => H (y,c y)) x (Pi.single (I k) 1) a) = c x I} (2*p) := by
  have hr := Lower.affine_line_minimum hp ho
  constructor
  · obtain ⟨H,hH,ha,he⟩ := hr.1
    have hs (a : TenP 1 p) : IsSymTen a := fun σ I =>
      congrArg a (Subsingleton.elim (I ∘ σ) I)
    exact ⟨H,hH,ha,fun c x hd I => congrFun (he c x hd (hs _)) I⟩
  · rintro q ⟨H,hH,ha,he⟩
    exact hr.2 ⟨H,hH,ha,fun c x hd _ => funext (he c x hd)⟩
