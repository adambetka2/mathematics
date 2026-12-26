module

public import MixedDecomposition.MaximalRank

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Matrix

variable {l : Fin n} {U : Fin a → Direction n} {m : ℕ}

def Positive (a b : ℕ) (X : Jet n (Fin (a+b)) ℝ) :=
  ∀ i : Fin a, 0 < X (Fin.castAdd b i) 0

def minorMap (U : Fin a → Direction n) (b : ℕ) (f : Fin m → Density n k)
    (π : Rows n a (a+b) k →ₗ[ℝ] (Fin m → ℝ)) :
    Settings n (a+b) →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun := Pencil.minor (pencil U b k) f π
  map_add' X Y := by ext; simp [Pencil.minor]
  map_smul' c X := by ext; simp [Pencil.minor]

theorem positive_minor (U : Fin a → Direction n) (b k : ℕ) :
    ∃ (m : ℕ) (f : Fin m → Density n k) (π : Rows n a (a+b) k →ₗ[ℝ] (Fin m → ℝ))
      (X : Jet n (Fin (a+b)) ℝ),
      Pencil.MaxColumns (pencil U b k) m ∧ Positive a b X ∧
        (Pencil.minor (pencil U b k) f π (1,X)).det ≠ 0 := by
  obtain ⟨m,Y,f,hi,hm⟩ := Pencil.maximal (pencil U b k)
  obtain ⟨π,hπ⟩ := Pencil.minor_unit hi
  let M := minorMap U b f π
  have hu : (M Y).det ≠ 0 := by
    change (Pencil.minor _ _ _ _).det ≠ 0
    rw [hπ,det_one]
    exact one_ne_zero
  have hd := Pencil.dense_det M hu
  let A := {Z : Settings n (a+b) | 0 < Z.1 ∧ Positive a b Z.2}
  have ho : IsOpen A := by
    have he : A = {Z : Settings n (a+b) | 0 < Z.1} ∩
        ⋂ i : Fin a, {Z : Settings n (a+b) | 0 < Z.2 (Fin.castAdd b i) 0} := by
      ext; simp [A,Positive]
    rw [he]
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (by fun_prop))
  have ha : A.Nonempty := ⟨(1,fun _ _ => 1),one_pos,fun _ => one_pos⟩
  obtain ⟨Z,⟨hc,hz⟩,hne⟩ := hd.inter_open_nonempty A ho ha
  refine ⟨m,f,π,Z.1⁻¹ • Z.2,hm,fun i => ?_,?_⟩
  · exact mul_pos (inv_pos.mpr hc) (hz i)
  · change (M (1,Z.1⁻¹ • Z.2)).det ≠ 0
    have he : (1,Z.1⁻¹ • Z.2) = Z.1⁻¹ • Z := Prod.ext (inv_mul_cancel₀ hc.ne').symm rfl
    rw [he,map_smul,Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hc.ne')) hne

theorem recover_det (h : Position l U) (ha : a ≤ slots n) (hd : slots n < 2*a+b)
    {f : Fin m → Density n (side n)}
    (π : Rows n a (a+b) (side n) →ₗ[ℝ] (Fin m → ℝ))
    (hm : Pencil.MaxColumns (pencil U b (side n)) m)
    {Z : Jet n (Fin (a+b)) ℝ} (hz : Nonzero a b Z) (e : Density n (side n)) :
    let A := pencil U b (side n)
    let M := Pencil.minor A f π (1,Z)
    M.det ^ 2 • valueMap n (side n) e =
      M.det • valueMap n (side n) (∑ i, (M.adjugate *ᵥ π (A (1,Z) e)) i • f i) := by
  intro A M
  by_cases hn : M.det = 0
  · rw [hn]; simp
  have hi : LinearIndependent ℝ (A (1,Z) ∘ f) := Pencil.independent_of_det hn
  obtain ⟨c,hc⟩ := Pencil.image_span hi hm e
  have he : A (1,Z) (e-∑ i, c i • f i) = 0 := by
    rw [map_sub,map_sum,sub_eq_zero]
    simpa only [map_smul,Function.comp_apply] using hc.symm
  have hv := kernel_at_rank h ha hd hz hi hm he
  rw [map_sub,sub_eq_zero] at hv
  have heq : M.adjugate *ᵥ π (A (1,Z) e) = M.det • c := by
    rw [← hc,← Pencil.minor_mul,show Pencil.minor A f π (1,Z) = M from rfl,
      mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec]
  rw [heq]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, map_smul, ← hv, pow_two]

end Wave3.Mixed.Adjoint
end
