import higher_order_pde.waring.cone

/-! Audit the quantifiers on the width bounds directly with functions on ℝ. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff
open HigherOrderPDE HigherOrderPDE.Waring HigherOrderPDE.Waring.Cone Gromov.Targets

variable {n p : ℕ}

example (hp : 2 ≤ p) (ho : Odd p) :
    IsLeast {q : ℕ | ∃ H : (ℝ × ℝ) → (Fin q → ℝ),
      (∀ z : ℝ × ℝ, |z.2| < 1 → ContDiffAt ℝ ∞ H z) ∧
      ∀ c : ℝ → ℝ, ContDiff ℝ ∞ c → (∀ t, |c t| < 1) →
        ∀ x, (∑ i : Fin q, (deriv (fun y => H (y,c y)) x i)^p) = c x} (p+2) :=
  fields_minimum hp ho

example : IsLeast {q : ℕ | ∃ H : Plane → R q, Fields 3 H} 5 :=
  fields_minimum (by decide : 2 ≤ 3) (by decide)

example : IsLeast {q : ℕ | ∃ H : Plane → R q, Fields 5 H} 7 :=
  fields_minimum (by decide : 2 ≤ 5) (by decide)

example {q : ℕ} (hn : 0 < n) (hp : 0 < p) (H : (R n × TenP n p) → R q)
    (hH : ContDiff ℝ ∞ H)
    (he : ∀ c : R n → TenP n p, ∀ x, DifferentiableAt ℝ c x →
       (∀ (σ : Equiv.Perm (Fin p)) I, c x (I ∘ σ) = c x I) →
       ∀ I : Fin p → Fin n,
         (∑ a : Fin q, ∏ k : Fin p,
           fderiv ℝ (fun y => H (y,c y)) x (Pi.single (I k) 1) a) = c x I) :
    p + 2 ≤ q :=
  section_lower hn hp hH (fun c x hd hc => funext (he c x hd hc))

example (n p : ℕ) : Cone.size n p = ((n+p-1).choose p + 1) * (p+1) := rfl
example : Cone.size 4 3 = 84 ∧ Cone.size 3 3 = 44 ∧ Cone.size 2 5 = 42 := by decide

open HigherOrderPDE.Waring.Exact

-- A common smooth formula and common readout on the image, in every dimension.
example (hn : 0 < n) (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (H : (R n × ((Fin p → Fin n) → ℝ)) → R (Cone.size n p))
      (G : R (Cone.size n p) → R n) (A : R (Cone.size n p) → TenP n p),
      ContDiff ℝ ∞ H ∧
      (∀ z, G (H z) = z.1 ∧ (IsSymTen z.2 → A (H z) = z.2) ∧
        ContDiffAt ℝ ∞ G (H z) ∧ ContDiffAt ℝ ∞ A (H z)) ∧
      ∀ c : R n → (Fin p → Fin n) → ℝ, ∀ x, DifferentiableAt ℝ c x →
        (∀ (σ : Equiv.Perm (Fin p)) I, c x (I ∘ σ) = c x I) →
        ∀ I : Fin p → Fin n,
          (∑ a : Fin (Cone.size n p), ∏ k : Fin p,
            fderiv ℝ (fun y => H (y,c y)) x (Pi.single (I k) 1) a) = c x I := by
  obtain ⟨H,G,A,hH,he,hG⟩ := decode_odd hn hp ho
  exact ⟨H,G,A,hH,hG,fun c x hd hc I => congrFun (he c x hd hc) I⟩

example (c : R 4 → TenP 4 3) (hc : ContDiff ℝ ∞ c) (hs : ∀ x, IsSymTen (c x)) :
    ∃ (F : R 4 → R 84) (L : R 4 → TenP 4 3 →L[ℝ] R 84),
      ContDiff ℝ ∞ F ∧ Topology.IsEmbedding F ∧
      (∀ x, Function.Injective (fderiv ℝ F x)) ∧ PhiP 3 F = c ∧
      ∀ h : R 4 → TenP 4 3, ContDiff ℝ ∞ h → (∀ x, IsSymTen (h x)) →
        ContDiff ℝ ∞ (fun x => L x (h x)) ∧
          linPhiP 3 F (fun x => L x (h x)) = h := by
  have he := embeddings (by decide : 0 < 4) (by decide : 2 ≤ 3) (by decide)
  rw [show Cone.size 4 3 = 84 by decide] at he
  obtain ⟨H,_,_,hH,hE,hf⟩ := he
  obtain ⟨hF,hi,hd,hc',_⟩ := hf c hc hs
  refine ⟨realize H c,fun x => (fderiv ℝ H (x,c x)).comp (ContinuousLinearMap.inr ℝ _ _),
    hF,hi,hd,hc',fun h hh ht => ?_⟩
  exact ⟨delta_reg hH hc hh,pointwise_linearization hH hE hc hs hh ht⟩
