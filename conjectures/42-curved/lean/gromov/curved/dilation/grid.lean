module

public import gromov.curved.dilation.preserve

@[expose] public section

/-! After freezing the target, dilated and translated evaluations cover a product of infinite subsets of the map coordinates, including the values. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Dilation

open Gromov.Jets Ambient Ambient.Graded MvPolynomial
variable {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {P : Ideal (Pol n q)}
    {c : ℝ} (z : Fin q → ℝ)

abbrev coeffs (p : Pol n q →+* K) : ℝ →+* K := p.comp C

def warped (p : Pol n q →+* K) (u : K) : Address n q → Fiber n q K
  | .inl t => X t
  | .inr (g,b) => C (u^(deg b+1) * p (Ambient.gamma n g b))

def deform (p : Pol n q →+* K) (u : K) : Pol n q →+* Fiber n q K :=
  eval₂Hom (C.comp (coeffs p)) (warped p u)

def offset (p : Pol n q →+* K) (c : ℝ) (l : Fin q) (y : ℝ) :=
  coeffs p c⁻¹ * p (Ambient.coord l 0) + coeffs p y

omit [CharZero K] in
lemma compare (hc : c ≠ 0) (p : Pol n q →+* K) (w : Universal.Index n q → K)
    (hw : ∀ l, offset p c l (z l) = w (l,0)) :
    (eval w).comp (deform p (coeffs p c)) =
    (eval (fun t => coeffs p c * w t)).comp ((freeze p).comp (act z c)) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [deform,coeffs,act,freeze]
  rintro (⟨l,a⟩|⟨g,b⟩)
  · change eval w (deform p (coeffs p c) (X (.inl (l,a)))) =
      eval _ (freeze p (act z c (Ambient.coord l a)))
    rw [on_coord]
    by_cases h : a = 0
    · subst a
      simp only [deform,warped,freeze,Ambient.coord,eval₂Hom_X',eval_X,ite_true,map_add,
        map_mul,eval₂Hom_C,letters,RingHom.comp_apply,eval_C]
      exact (hw l).symm
    have hu : coeffs p c⁻¹ * coeffs p c = 1 := by rw [← map_mul,inv_mul_cancel₀ hc,map_one]
    rw [ite_eq_right h,add_zero]
    simp only [deform,warped,freeze,Ambient.coord,eval₂Hom_X',eval_X,map_mul,eval₂Hom_C,
      letters,ite_eq_right h,RingHom.comp_apply,eval_C]
    change w _ = coeffs p c⁻¹ * (coeffs p c * w _)
    rw [← mul_assoc,hu,one_mul]
  change eval w (deform p (coeffs p c) (X (.inr (g,b)))) =
    eval _ (freeze p (act z c (Ambient.gamma n g b)))
  rw [on_gamma]
  simp [deform,coeffs,warped,freeze,letters,Ambient.gamma]

omit [CharZero K] in
lemma apply_grid (p : Pol n q →+* K) (hc : c ≠ 0) {f : Pol n q}
    (h : ∀ z, freeze p (act z c f) = 0) : deform p (coeffs p c) f = 0 := by
  let s (t : Universal.Index n q) := Set.range (offset p c t.1)
  have hinf (t) : (s t).Infinite := by
    apply Set.infinite_range_of_injective
    intro a b h
    unfold offset at h
    exact (coeffs p).injective (add_left_cancel h)
  refine MvPolynomial.funext_set s hinf (fun w hw => ?_)
  have he (l : Fin q) : ∃ y, offset p c l y = w (l,0) := hw (l,0) (Set.mem_univ _)
  choose z hz using he
  have hh := DFunLike.congr_fun (compare z hc p w hz) f
  change eval w (deform p (coeffs p c) f) =
    eval (fun t => coeffs p c * w t) (freeze p (act z c f)) at hh
  rw [h z,map_zero] at hh
  rw [hh,map_zero]

theorem grid (hn : 0 < n) (hs : Stable (horizontal q) (RingHom.ker p))
    (hb : Bounded (RingHom.ker p)) (hi : I n q ≤ RingHom.ker p)
    {f : Pol n q} (hf : f ∈ I n q) (hc : c ≠ 0) : deform p (coeffs p c) f = 0 := by
  apply apply_grid p hc
  intro z
  have hv : Persists (⟨0,hn⟩ : Fin n) (RingHom.ker p) (act z c f) :=
    core_persists (into_core le_rfl hs (hi (preserves z hc hf))) _
  exact Persists.freeze_eq p hv hb

end Gromov.Curved.Conormal.Dilation
end
