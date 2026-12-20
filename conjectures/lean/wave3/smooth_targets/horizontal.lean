module

public import Mathlib.RingTheory.Derivation.Lie
public import wave3.smooth_targets.frobenius_def
public import wave3.smooth_targets.proof
public import wave3.smooth_targets.trace

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace Wave3.SmoothTargets

open Gromov Gromov.Jets Gromov.Curved.Conormal Gromov.CurvedNonlinear
open Ambient Quadratic Eleven MvPolynomial

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K} {A : Adapter p ν}

lemma exists_vertical (hm : mobile (RingHom.ker p)) (l : Fin q)
    (u : Fin n → Pol n q) (m : ℕ) : ∃ δ, Vertical p l u m δ := by
  apply extend (p := p) (vertical l u m)
  intro f hf
  let P := RingHom.ker p
  change motion l u m f ∈ P
  rw [decompose]
  apply P.sum_mem
  rintro (⟨r,a⟩|⟨g,a⟩) _
  · change motion l u m (coord r a) * Ambient.diff (r,a) f ∈ P
    rw [move_coord]
    split
    · rename_i ht
      have ha : a ≠ 0 := by
        rintro rfl
        simp [deg] at ht
      exact P.mul_mem_left _ (hm r a ha f hf)
    · rw [zero_mul]; exact P.zero_mem
  · rw [show motion l u m (X (.inr (g,a))) = 0 from move_gamma _ _ _ _ _,zero_mul]
    exact P.zero_mem

/-- Finite dependence of the characteristic implies a uniform upper order. -/
theorem exists_top [IsAlgClosed K] (B : Board A ξ d) (hn : 11 ≤ n) (hq : 0 < q)
    (h : ResidualPoint5 B) : ∃ m, Top p ξ m := by
  classical
  obtain ⟨s,hs⟩ := finite_support B hn hq h
  let b := s.biUnion fun f => f.vars
  let m := b.sup Ambient.height
  refine ⟨m,fun l u _ δ hδ => hs δ fun f hf => ?_⟩
  rw [hδ f]
  change p (motion l u m f) = 0
  rw [decompose]
  suffices ∀ t ∈ f.vars, motion l u m (X t) * pderiv t f = 0 by
    rw [Finset.sum_eq_zero this, map_zero]
  rintro (⟨r,a⟩|⟨g,a⟩) ht
  · have hh : deg a ≤ m := Finset.le_sup (f := Ambient.height)
      (show Sum.inl (r,a) ∈ b from Finset.mem_biUnion.mpr ⟨f,hf,ht⟩)
    rw [show motion l u m (X (.inl (r,a))) = 0 by
      change motion l u m (coord r a) = 0
      rw [move_coord,ite_eq_right (by omega)],zero_mul]
  · rw [show motion l u m (X (.inr (g,a))) = 0 from move_gamma _ _ _ _ _,zero_mul]

/-- At the next silent order, differentiating a horizontal derivative gives the
pure principal symbol. The field extensions need not commute on all of K. -/
lemma commute_at_line (hr : Rigid p ξ) {D : Fin n → Derivation ℚ K K}
    (hd : ∀ i f, D i (p f) = p (horizontal q i f))
    {l : Fin q} {u : Fin n → Pol n q} (hu : Integral u) {m : ℕ}
    {δ ε : Derivation ℚ K K} (hδ : Vertical p l u m δ) (hε : Vertical p l u (m+1) ε)
    (hz : ∀ i, ε (ξ i) = 0) (i j : Fin n) : ε (D i (ξ j)) = p (u i) * δ (ξ j) := by
  let V := ⁅ε, D i⁆ - p (u i) • δ
  have hV (f) : V (p f) = 0 := by
    change ε (D i (p f)) - D i (ε (p f)) - p (u i) * δ (p f) = 0
    rw [hd,hε,hε,hd,hδ,shifts l hu m i,map_add,map_mul]
    ring
  have he := hr V hV j
  change ε (D i (ξ j)) - D i (ε (ξ j)) - p (u i) * δ (ξ j) = 0 at he
  rw [hz,map_zero,sub_zero] at he
  exact sub_eq_zero.mp he

theorem symbol_step (hm : mobile (RingHom.ker p)) (hr : Rigid p ξ)
    {D : Fin n → Derivation ℚ K K} {t : Fin n}
    (hd : ∀ i f, D i (p f) = p (horizontal q i f))
    (hc : ∀ i j, Trace.curl t D ξ i j = 0)
    (l : Fin q) (u : Fin n → Pol n q) (hu : Integral u) (m : ℕ)
    (ht : TopAt p ξ l u (m+1)) :
    ∀ δ, Vertical p l u m δ → FrobeniusSymbol ξ (p ∘ u) (δ ∘ ξ) := by
  intro δ hδ
  obtain ⟨ε,hε⟩ := exists_vertical hm l u (m+1)
  have hz := ht ε hε
  have hc' (i j) := congrArg ε (hc i j)
  have ha := commute_at_line hr hd hu hδ hε hz
  simp only [Trace.curl, map_sub, map_add, map_zero, Derivation.leibniz, smul_eq_mul,
    hz, ha, mul_zero] at hc'
  intro i j k
  simp only [Function.comp_apply]
  linear_combination ξ i * hc' j k + ξ j * hc' k i + ξ k * hc' i j

end Wave3.SmoothTargets
end
