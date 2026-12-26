module

public import MinimumWidth.Powers.Plane
public import MinimumWidth.Powers.Obstructions

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

open scoped ContDiff

variable {p q : ℕ}

lemma Analytic.smooth (h : Analytic p q) : Smooth p q := by
  obtain ⟨H,hH,he⟩ := h
  exact ⟨H,(contDiff_omega_iff_analyticOnNhd.mpr hH).of_le (by simp),he⟩

lemma Analytic.succ (h : Analytic p q) (hp : 0 < p) : Analytic p (q+1) := by
  obtain ⟨H,hH,he⟩ := h
  let L : (Fin q → ℝ) →L[ℝ] (Fin (q+1) → ℝ) :=
    ContinuousLinearMap.pi (Fin.cons (α := fun _ => (Fin q → ℝ) →L[ℝ] ℝ) 0
      (fun i => ContinuousLinearMap.proj i))
  refine ⟨L ∘ H, (L.contDiff.comp (contDiff_omega_iff_analyticOnNhd.mpr hH)).analyticOnNhd, ?_⟩
  intro x y u v
  have hd := L.hasFDerivAt.comp (x,y) (hH _ (Set.mem_univ _)).differentiableAt.hasFDerivAt
  rw [hd.fderiv, Fin.sum_univ_succ]
  simpa [L, zero_pow hp.ne'] using he x y u v

lemma sufficient (hp : 3 ≤ p) (ho : Odd p) (hq : p+2 ≤ q) : Analytic p q := by
  induction q, hq using Nat.le_induction with
  | base => exact analytic_minimal hp ho
  | succ _ _ ih => exact ih.succ (by omega)

theorem question44 : Question44 := by
  intro p q
  exact ⟨⟨necessary,fun h => (sufficient h.1 h.2.1 h.2.2).smooth⟩,
    ⟨fun h => necessary h.smooth,fun h => sufficient h.1 h.2.1 h.2.2⟩⟩

theorem minimum_smooth (hp : 3 ≤ p) (ho : Odd p) : IsLeast {q | Smooth p q} (p+2) :=
  ⟨(analytic_minimal hp ho).smooth,fun _ h => (necessary h).2.2⟩

theorem minimum_analytic (hp : 3 ≤ p) (ho : Odd p) : IsLeast {q | Analytic p q} (p+2) :=
  ⟨analytic_minimal hp ho,fun _ h => (necessary (Analytic.smooth h)).2.2⟩

end Wave3.Width.Powers
end
