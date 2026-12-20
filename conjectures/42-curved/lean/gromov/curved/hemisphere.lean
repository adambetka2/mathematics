module

public import gromov.curved.round

@[expose] public section

/-! Verification of the ambient derivative and the inverse for the round chart. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved

variable {n q : ℕ}

namespace Round

lemma dotD {f g : ℝ → R q} {u v : R q} (hf : HasDerivAt f u 0) (hg : HasDerivAt g v 0) :
    HasDerivAt (fun t => dot (f t) (g t)) (dot u (g 0) + dot (f 0) v) 0 := by
  simp only [dot,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun a _ => (apply_component hf a).mul (apply_component hg a)

lemma dot_line (y w u : R q) :
    HasDerivAt (fun t : ℝ => dot (y + t • w) u) (dot w u) 0 := by
  have hh := dotD (line y w) (hasDerivAt_const (0:ℝ) u)
  have he (v : R q) : dot v 0 = 0 := by simp [dot]
  rw [he,add_zero] at hh
  exact hh

lemma scale_deriv (y u : R q) : fderiv ℝ ρ y u = -2 * ρ y ^ 2 * dot y u := by
  have hv := (ρ_smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line y u) (by simp)
  have hd := (dotD (line y u) (line y u)).const_add 1
  have h := hd.inv (by simpa only [zero_smul,add_zero] using (show 1 + dot y y ≠ 0 from (pos y).ne'))
  refine (hv.unique h).trans ?_
  simp only [zero_smul,add_zero,dot_symm u y]
  unfold ρ D
  rw [div_eq_mul_inv,← inv_pow]
  ring

lemma form_deriv (y w u v : R q) :
    contract (fderiv ℝ form y w) u v =
      (-2 * ρ y ^ 2 * dot y w) * dot u v -
      (2 * ρ y * (-2 * ρ y ^ 2 * dot y w) * dot y u * dot y v +
       ρ y ^ 2 * dot w u * dot y v + ρ y ^ 2 * dot y u * dot w v) := by
  have hf := (form_smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line y w) (by simp)
  have he := contract_deriv hf (hasDerivAt_const (0:ℝ) u) (hasDerivAt_const (0:ℝ) v)
  have h₁ (m : Mat q) : contract m 0 v = 0 := by simp [contract]
  have h₂ (m : Mat q) : contract m u 0 = 0 := by simp [contract]
  simp only [h₁,h₂,add_zero,Function.comp_apply,eval] at he
  have hr := (ρ_smooth.differentiable (by simp) y).hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line y w) (by simp)
  have hs := (hr.mul_const (dot u v)).sub (((hr.pow 2).mul (dot_line y w u)).mul
    (dot_line y w v))
  refine (he.unique hs).trans ?_
  simp only [Pi.mul_apply,Pi.pow_apply,Function.comp_apply,zero_smul,add_zero,scale_deriv]
  ring

lemma pure (y u v w : R q) :
    koszul form y u v (T y w) = fderiv ℝ ρ y u * dot v w + fderiv ℝ ρ y v * dot u w := by
  rw [koszul,form_deriv,form_deriv,form_deriv,scale_deriv,scale_deriv]
  rw [dot_symm (T y w) u,dot_symm (T y w) v,radial]
  simp only [act_dot,dot_symm u y,dot_symm v y,dot_symm u v]
  unfold ρ
  have h := pos y
  field_simp
  ring

def gauge (q : ℕ) : Gauge (form (q := q)) :=
  ⟨ρ,T,ρ_smooth,fun y => inv_ne_zero (pos y).ne',T_smooth,dual,pure⟩

theorem hemisphere (hn : 0 < n) (hq : slots n < q)
    (M : Type) [Nonempty M] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ,R n) ∞ M] :
    ∃ U : Set (M → R q), Generic n q U ∧ Inverts n (tensor q) U :=
  projective hn hq (metric q) (gauge q)

end Round

end Gromov.Curved
end
