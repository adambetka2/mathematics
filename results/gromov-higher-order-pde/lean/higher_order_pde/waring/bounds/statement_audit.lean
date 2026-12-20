import higher_order_pde.waring.bounds

/-! No assumptions on affine dependence, injectivity, or a readout.
The rule is fixed before the input field is quantified. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Bounds Gromov.Targets

def Pointwise (n p q : ℕ) :=
  ∃ H : (R n × ((Fin p → Fin n) → ℝ)) → R q,
    ContDiff ℝ ∞ H ∧
    ∀ c : R n → (Fin p → Fin n) → ℝ, ∀ x, DifferentiableAt ℝ c x →
      (∀ (σ : Equiv.Perm (Fin p)) I, c x (I ∘ σ) = c x I) →
      ∀ I : Fin p → Fin n,
        (∑ a : Fin q, ∏ k : Fin p,
          fderiv ℝ (fun y => H (y,c y)) x (Pi.single (I k) 1) a) = c x I

theorem pointwise_iff (n p q : ℕ) : Pointwise n p q ↔ Possible n p q := by
  constructor
  · rintro ⟨H,hh,he⟩
    exact ⟨H,hh,fun c x hd hc => funext (he c x hd hc)⟩
  · rintro ⟨H,hh,he⟩
    exact ⟨H,hh,fun c x hd hc I => congrFun (he c x hd hc) I⟩

example {n p q : ℕ} (hn : 0 < n) (hp : 2 ≤ p) (h : Pointwise n p q) :
    p * (n+p-1).choose p + n ≤ q := by
  obtain ⟨_,hh,he⟩ := (pointwise_iff n p q).mp h
  exact section_bound hn hp hh he

example {n p : ℕ} (hn : 2 ≤ n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ q, IsLeast {q | Pointwise n p q} q ∧
      p * (n+p-1).choose p + n ≤ q ∧
      (n+p-1).sqrt * q ≤ ((n+p-1).sqrt+2)*(p*(n+p-1).choose p) := by
  simp_rw [pointwise_iff]
  exact sqrt_width hn hp ho

example : ∃ q, IsLeast {q | Pointwise 4 3 q} q ∧ 64 ≤ q ∧ q ≤ 84 := by
  simp_rw [pointwise_iff]
  obtain ⟨q,hq,hl,hu,_⟩ := least_width (by decide : 0 < 4) (by decide : 2 ≤ 3) (by decide)
  rw [show 3 * symDim 4 3 + 4 = 64 by decide] at hl
  rw [show ceilingWidth 4 3 = 84 by decide] at hu
  exact ⟨q,hq,hl,hu⟩

open HigherOrderPDE.Waring.Exact HigherOrderPDE.Waring.Exact.Lower Filter Topology

example {n p q : ℕ} (hp : 2 ≤ p) (z : Bundle n p) (H : Bundle n p → R q)
    (hH : ContDiff ℝ ∞ H)
    (hh : ∀ᶠ y in 𝓝 z, ∀ v : Bundle n p, (∑ i, (fderiv ℝ H y v i)^p) =
      ∑ I : Fin p → Fin n, y.2 (symOfTuple I) * ∏ j, v.1 (I j)) :
    p * (n+p-1).choose p + n ≤ q := Here.lower hh hp hH
