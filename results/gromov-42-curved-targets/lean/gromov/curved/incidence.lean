module

public import gromov.curved.free_gram

@[expose] public section

/-! Eliminate the projective coefficients of a putative dependence by a Hausdorff dimension estimate. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Module
variable {ι P : Type} [Fintype ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {O : Set (R n)} {Z : P × R n → ι → R q}

def Directions (O : Set (R n)) (Z : P × R n → ι → R q) :=
  ∀ p x, x ∈ O → ∀ c : Coords ι, c ≠ 0 → ∀ w : R q, ∃ v : P, ∀ t : ℝ,
      columns ι q (Z (p+t • v,x)) c = columns ι q (Z (p,x)) c + t • w

def incidence (Z : P × R n → ι → R q) (i : ι) (z : P × R n × Coords ι) :=
  (columns ι q (Z (z.1,z.2.1)) z.2.2,z.2.2 i - 1)

omit [FiniteDimensional ℝ P] in
lemma regular_incidence (hZ : ∀ p x, x ∈ O → ContDiffAt ℝ ∞ Z (p,x))
    (hm : Directions O Z) (p : P) (x : R n) (hx : x ∈ O) (c : Coords ι)
    (i : ι) (hi : c i = 1) (hz : columns ι q (Z (p,x)) c = 0) :
    (p,x,c) ∈ Avoid.regular (incidence Z i) := by
  let z := (p,x,c)
  let f := incidence Z i
  have hh : ContDiffAt ℝ ∞ f z := by
    have hu : ContDiffAt ℝ ∞ (fun w : P × R n × Coords ι => Z (w.1,w.2.1)) z :=
      (hZ p x hx).comp (f := fun w => (w.1,w.2.1)) z (by fun_prop)
    exact (((columns ι q).contDiff.contDiffAt.comp z hu).clm_apply
      (by fun_prop : ContDiffAt ℝ ∞ (fun w : P × R n × Coords ι => w.2.2) z)).prodMk
        (by fun_prop : ContDiffAt ℝ ∞ (fun w : P × R n × Coords ι => w.2.2 i - 1) z)
  have hd := (hh.differentiableAt (by simp)).hasFDerivAt
  have hf : f z = 0 := Prod.ext hz (sub_eq_zero.mpr hi)
  refine ⟨hf,_,hh.hasStrictFDerivAt hd (by simp),LinearMap.range_eq_top.mpr ?_⟩
  rintro ⟨w,d⟩
  have hc : c ≠ 0 := by intro e; rw [e] at hi; exact zero_ne_one hi
  obtain ⟨v,hv⟩ := hm p x hx c hc w
  have test (u : P × R n × Coords ι) (b : R q × ℝ)
      (he : ∀ t : ℝ, f (z+t • u) = (0 : R q × ℝ) + t • b) :
      fderiv ℝ f z u = b := by
    have ht := hd.comp_hasDerivAt_of_eq 0 (line z u) (by simp)
    simp only [Function.comp_def,he] at ht
    exact ht.unique (line 0 _)
  have a : fderiv ℝ f z (v,0,0) = (w,0) := by
    apply test
    intro t
    simp [f,z,incidence,hv,hz,hi]
  have b : fderiv ℝ f z (0,0,d • c) = (0,d) := by
    apply test
    intro t
    simp [f,z,incidence,hz,hi]
  exact ⟨(v,0,0)+(0,0,d • c),by
    change fderiv ℝ f z _ = _
    rw [map_add,a,b]; simp⟩

theorem independent_dense (hq : n + Fintype.card ι ≤ q) (hp : 0 < finrank ℝ P)
    (hZ : ∀ p x, x ∈ O → ContDiffAt ℝ ∞ Z (p,x)) (hm : Directions O Z) :
    Dense {p | ∀ x ∈ O, independent (Z (p,x))} := by
  let S := ⋃ i, Avoid.regular (incidence Z i)
  have hs : Dense (Prod.fst '' S)ᶜ := by
    apply dense_compl_of_dimH_lt_finrank
    have hd : dimH (Prod.fst '' S) ≤ dimH S :=
      (differentiable_fst (𝕜 := ℝ)).differentiableOn.dimH_image_le
    refine hd.trans_lt ?_
    unfold S
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (b := ↑(finrank ℝ P - 1)) (iSup_le (fun i => ?_))
      (Nat.cast_lt.mpr (by omega))
    refine (Avoid.regular_dim (incidence Z i)).trans ?_
    simp only [finrank_prod,Coords,R,finrank_pi,Fintype.card_fin,finrank_self]
    exact Nat.cast_le.mpr (by omega)
  apply hs.mono
  intro p h x hx
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra hn
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  let u := (c i)⁻¹ • c
  have hi' : u i = 1 := inv_mul_cancel₀ hi
  have hu : columns ι q (Z (p,x)) u = 0 := by rw [show u = _ from rfl, map_smul,hc,smul_zero]
  exact h ⟨(p,x,u),mem_iUnion.mpr ⟨i,regular_incidence hZ hm p x hx u i hi' hu⟩,rfl⟩

end Gromov.Curved.FreeMap
end
