module

public import Gromov.Physics.Antipodal.Parity
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Dimension.Finite

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S T : Submodule ℝ V} {ρ : ℝ} {m n : ℕ}

def shell (S : Submodule ℝ V) (ρ : ℝ) := {x : V | x ∈ S ∧ ‖x‖ = ρ}

theorem symmetric (S : Submodule ℝ V) (ρ : ℝ) : SymmetricSet (shell S ρ) :=
  fun x hx => ⟨S.neg_mem hx.1,(norm_neg x).trans hx.2⟩

theorem compact (S : Submodule ℝ V) [FiniteDimensional ℝ S] (ρ : ℝ) : IsCompact (shell S ρ) := by
  let _ : ProperSpace S := FiniteDimensional.proper ℝ _
  have he : shell S ρ = (fun x : S => x.val) '' Metric.sphere (0:S) ρ := by
    ext x
    constructor
    · exact fun ⟨hx,hn⟩ => ⟨⟨x,hx⟩,by rw [Metric.mem_sphere,dist_zero_right]; exact hn,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right] at hz
      exact ⟨z.2,hz⟩
  rw [he]
  exact (isCompact_sphere _ _).image continuous_subtypeVal

def radial (ρ : ℝ) (x : V) := (ρ/‖x‖) • x

theorem radial_mem (hρ : 0 < ρ) {x : V} (hx : x ∈ S) (hn : x ≠ 0) : radial ρ x ∈ shell S ρ := by
  have hp := norm_pos_iff.mpr hn
  exact ⟨S.smul_mem _ hx,by
    rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),div_mul_cancel₀ _ hp.ne']⟩

theorem shell_nonempty (hρ : 0 < ρ) {x : V} (hx : x ∈ S) (hn : x ≠ 0) :
    (shell S ρ).Nonempty := ⟨_,radial_mem hρ hx hn⟩

theorem lift_sphere [FiniteDimensional ℝ S] (hρ : 0 < ρ)
    (hw : Witness n (shell S ρ)) (h : S ≤ T) {e : V} (he : e ∈ T) (hn : e ∉ S) :
    Witness (n+1) (shell T ρ) := by
  let f (z : ℝ × V) := (1-z.1) • z.2 + z.1 • e
  have hf : Continuous f := by unfold f; fun_prop
  have hz (t : ℝ) (x : V) (hx : x ∈ shell S ρ) : f (t,x) ≠ 0 := by
    by_cases ht : t = 0
    · subst t
      have hh := norm_pos_iff.mp (hρ.trans_eq hx.2.symm)
      simpa [f]
    · intro he'
      have hg : t • e ∈ S := by
        rw [show t • e = -((1-t) • x) from eq_neg_of_add_eq_zero_right he']
        exact S.neg_mem (S.smul_mem _ hx.1)
      exact hn (by simpa only [inv_smul_smul₀ ht] using S.smul_mem t⁻¹ hg)
  let H : ℝ × V → V := fun z => radial ρ (f z)
  refine hw.suspend (symmetric S ρ) (compact S ρ) (fun _ hx => ⟨h hx.1,hx.2⟩)
    H (radial ρ e) ?_ ?_ ?_ ?_
  · intro z hz'
    exact ((continuousAt_const.div hf.norm.continuousAt
      (norm_ne_zero_iff.mpr (hz z.1 z.2 hz'.2))).smul hf.continuousAt).continuousWithinAt
  · intro t _ x hx
    exact radial_mem hρ (T.add_mem (T.smul_mem _ (h hx.1)) (T.smul_mem _ he)) (hz t x hx)
  · intro x hx
    simp [H,radial,f,hx.2,hρ.ne']
  · intro x _
    simp [H,f]

theorem flag (hρ : 0 < ρ) {v : Fin (n+1) → V} (hv : LinearIndependent ℝ v) :
    Witness n (shell (Submodule.span ℝ (Set.range v)) ρ) := by
  induction n with
  | zero =>
    exact point (radial_mem hρ (Submodule.subset_span (Set.mem_range_self (f := v) 0))
      (hv.ne_zero 0))
  | succ n ih =>
    let w : Fin (n+1) → V := v ∘ Fin.succ
    let S := Submodule.span ℝ (Set.range w)
    let _ : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range w)
    have hw : LinearIndependent ℝ w := hv.comp _ (Fin.succ_injective _)
    refine lift_sphere hρ (S := S) (ih hw) (Submodule.span_mono ?_)
      (Submodule.subset_span (Set.mem_range_self 0)) ?_
    · rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,rfl⟩
    · refine fun hx => hv.notMem_span 0 (Submodule.span_mono ?_ hx)
      rintro _ ⟨i,rfl⟩
      exact ⟨i.succ,by simp,rfl⟩

end Gromov.Physics.Antipodal
