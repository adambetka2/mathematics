module

public import gromov.curved.slice.background

@[expose] public section

/-! Combine finitely supported variations and descend to derivations of the field at the formal prime. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {R L : Type} [CommRing R] [Algebra ℚ R] [Field L] [CharZero L]
    {ι κ : Type} [Fintype ι] [Fintype κ] {π : R →+* L}

def motions (π : R →+* L) : Submodule L (R → L) :=
  Submodule.span L (Set.range (fun d : Derivation ℚ R R => fun f => π (d f)))

def sample (π : R →+* L) (d : ι → Derivation ℚ R R) (c : ι → L) (f : R) :=
  ∑ i, c i * π (d i f)

omit [CharZero L] in
lemma sampled (π : R →+* L) (d : ι → Derivation ℚ R R) (c : ι → L) :
    sample π d c ∈ motions π := by
  have he : sample π d c = ∑ i, c i • (fun f => π (d i f)) := by ext; simp [sample]
  rw [he]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self (d i))))

omit [CharZero L] in
lemma present {v : R → L} (h : v ∈ motions π) :
    ∃ (s : Finset (Derivation ℚ R R)) (c : s → L), v = sample π Subtype.val c := by
  obtain ⟨a,ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp h
  refine ⟨a.support,fun d => a d.val,?_⟩
  ext f
  have hh := congrFun ha f
  simp only [Finsupp.sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [← Finset.sum_attach] at hh
  exact hh.symm

omit [CharZero L] in
lemma sample_add (d : ι → Derivation ℚ R R) (c : ι → L) (f g : R) :
    sample π d c (f+g) = sample π d c f + sample π d c g := by
  simp only [sample,map_add,mul_add,Finset.sum_add_distrib]

omit [CharZero L] in
lemma sample_mul (d : ι → Derivation ℚ R R) (c : ι → L) (f g : R) :
    sample π d c (f*g) = π f * sample π d c g + π g * sample π d c f := by
  simp only [sample,Derivation.leibniz,smul_eq_mul,map_add,map_mul,mul_add,
    Finset.sum_add_distrib,Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

def Bound (π : R →+* L) (n : ℕ) :=
  ∃ g : Fin n → R, ∀ v ∈ motions π, (∀ i, v (g i) = 0) →
    ∃ δ : Derivation ℚ L L, ∀ f, δ (π f) = v f

lemma bound {n : ℕ} (h : Restricts π ∅ n) : Bound π n := by
  obtain ⟨g,hg⟩ := h
  refine ⟨g,fun v hv hh => ?_⟩
  obtain ⟨s,c,rfl⟩ := present hv
  let β : R →ₐ[ℚ] L := { π with
    commutes' := fun r => DFunLike.congr_fun
      (RingHom.ext_rat (π.comp (algebraMap ℚ R)) (algebraMap ℚ L)) r }
  exact Extension.extend β _ (sample_add _ _) (sample_mul _ _)
    (fun r => by simp [sample]) (hg _ c (by simp) hh)

variable {E : Type} [AddCommGroup E] [Module L E] {n : ℕ}

lemma apply_bound (h : Bound π n) (v : ι → R → L) (hv : ∀ i, v i ∈ motions π)
    (w : ι → Module.Dual L E) :
    ∃ obs : E →ₗ[L] (Fin n → L), ∀ e, obs e = 0 →
      ∃ δ : Derivation ℚ L L, ∀ f, δ (π f) = ∑ i, w i e * v i f := by
  obtain ⟨g,hg⟩ := h
  let obs : E →ₗ[L] (Fin n → L) := {
    toFun := fun e j => ∑ i, w i e * v i (g j)
    map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_assoc,Finset.mul_sum] }
  refine ⟨obs,fun e he => hg _ ?_ (fun j => congrFun he j)⟩
  have ho : (fun f => ∑ i, w i e * v i f) = ∑ i, w i e • v i := by
    ext x; simp [Finset.sum_apply]
  rw [ho]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i))

end Gromov.Curved.Conormal.Slice
end
