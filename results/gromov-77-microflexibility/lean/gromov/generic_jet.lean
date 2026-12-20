module

public import gromov.seed
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

/-! The finite-order seed is valid on a dense open set of individual jets.
No avoidance of the complement along a map is inferred here. -/

set_option autoImplicit false
noncomputable section

open Filter Topology Matrix

namespace Gromov.Pencil

/-- A nonzero determinant of a linear family is nonzero densely.
Restrict to the line from any base point to a fixed nonsingular point. -/
theorem dense_det {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {m : ℕ}
    (M : V →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ) {u : V} (hu : (M u).det ≠ 0) :
    Dense {x | (M x).det ≠ 0} := by
  intro x
  let g : ℝ → V := fun t => x + t • (u-x)
  let B : Matrix (Fin m) (Fin m) (Polynomial ℝ) :=
    Matrix.of fun i j => Polynomial.C (M x i j) +
      Polynomial.X * Polynomial.C (M (u-x) i j)
  have he (t : ℝ) : B.det.eval t = (M (g t)).det := by
    change Polynomial.evalRingHom t B.det = _
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [B, g, RingHom.mapMatrix_apply]
  have hb : B.det ≠ 0 := by
    intro h
    apply hu
    have e := he 1
    simpa [g, h, add_comm x] using e.symm
  have hn : ∀ᶠ t in cofinite, B.det.eval t ≠ 0 :=
    Polynomial.finite_setOfPred_isRoot hb |>.subset fun t ht => not_ne_iff.mp ht
  have hlim : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    simpa [g] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  apply mem_closure_of_tendsto hlim
  filter_upwards [hn.filter_mono (nhdsNE_le_cofinite 0)] with t ht
  exact (he t) ▸ ht

end Gromov.Pencil

namespace Gromov.Jets

variable {n k q m : ℕ}

lemma continuous_times (f : Scalar n ℝ) (a : MI n) :
    Continuous (fun z : Scalar n ℝ => times f z a) := by
  induction a using mi_induction generalizing f with
  | base =>
    simp only [times_zero]
    exact continuous_const.mul (continuous_apply _)
  | step a i ih =>
    simp only [times_next]
    have hd : Continuous (delta (K := ℝ) i) := continuous_pi fun _ => continuous_apply _
    exact (ih (delta i f)).add ((ih f).comp hd)

lemma continuous_output (e : Density n k) :
    Continuous (fun X => adjointPencil n k q X e) := by
  apply continuous_pi
  rintro ⟨r,a⟩
  simp only [adjoint_eval]
  apply continuous_finsetSum
  intro p _
  have aux (i j : Fin n) : Continuous (fun X : Jet n (Fin q) ℝ =>
      times (extend e p) (delta i (X r)) (coord a + unitMI j)) := by
    have hd : Continuous (delta (K := ℝ) i) := continuous_pi fun _ => continuous_apply _
    exact (continuous_times (extend e p) _).comp (hd.comp (continuous_apply _))
  exact ((aux p.out.2 p.out.1).add (aux p.out.1 p.out.2)).div_const _

def minorFamily (f : Fin m → Density n k) (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) :
    Jet n (Fin q) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin m) ℝ where
  toFun := Pencil.minor (adjointPencil n k q) f π
  map_add' := by
    intro X Y
    ext i j
    simp [Pencil.minor]
  map_smul' := by
    intro c X
    ext i j
    simp [Pencil.minor]

theorem continuous_minor (f : Fin m → Density n k)
    (π : Outputs n k q →ₗ[ℝ] (Fin m → ℝ)) :
    Continuous (fun X => (minorFamily f π X).det) := by
  apply Continuous.matrix_det
  apply continuous_matrix
  intro i j
  exact (continuous_apply i).comp
    (π.continuous_of_finiteDimensional.comp (continuous_output (f j)))

/-- Genericity at a single jet with a common formula, for every target
dimension above the sharp lower bound. This is weaker than genericity of maps. -/
theorem generic_jet (hq : slots n < q) :
    ∃ (m : ℕ) (f : Fin m → Density n (side n))
      (π : Outputs n (side n) q →ₗ[ℝ] (Fin m → ℝ)),
      let Ω := {X | (minorFamily f π X).det ≠ 0}
      IsOpen Ω ∧ Dense Ω ∧
      ∀ X ∈ Ω, ∀ e : Density n (side n),
        let A := adjointPencil n (side n) q
        let M := minorFamily f π X
        valueMap n (side n) e =
          M.det⁻¹ • valueMap n (side n) (∑ i, (M.adjugate *ᵥ π (A X e)) i • f i) := by
  obtain ⟨m, f, π, X₀, hu, he⟩ := open_minor_recovery hq
  refine ⟨m, f, π, ?_⟩
  refine ⟨isOpen_ne_fun (continuous_minor f π) continuous_const, ?_, ?_⟩
  · exact Pencil.dense_det (minorFamily f π) (u := X₀) (hu ▸ one_ne_zero)
  · exact fun X hx e => he X e hx

end Gromov.Jets
end
