module

public import ym_mass_gap.quantum_rigidity.general_vacuum
public import ym_mass_gap.vacuum.screened

/-!
# Wilson virial identity from first derivatives

The input for a plaquette incident to a link is its matrix coefficient
`M ↦ Re Tr(U M)`, with the link placed last in the cyclic word. Reversing
the word if necessary preserves the real trace. The link rotation acts by
inserting one generator. The fundamental Casimir then gives the full link
Laplacian without a per-generator eigenvalue assumption.

We keep the ordered second derivatives in `Core.raw`. In particular no
choice of a curvature coefficient for the symmetric Hessian enters the
estimate. All expectations are those of the given regulated vacuum core.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open YMMassGap.Vacuum.Magnetic YMMassGap.QuantumRigidity

namespace YMMassGap.Infrared

variable {L A : Type} [Fintype L] [CommRing A] [Algebra ℝ A]
variable {N : ℕ} {hN : 2 ≤ N} {C : Core (LieAxis L (N ^ 2 - 1)) A} {e : L}

/-- A fundamental matrix coefficient at one link. Only the squared length
of each row of the holonomy is needed from unitarity. -/
structure WilsonInsertion (C : Core (LieAxis L (N ^ 2 - 1)) A) (hN : 2 ≤ N) (e : L) where
  eval : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] A
  rotate : ∀ a M, C.X (e, a) (eval M) = eval (suNGen N hN a * M)
  unit : ∀ i, ∑ j : Fin N, (eval (Matrix.single j i 1) ^ 2 +
    eval (Matrix.single j i Complex.I) ^ 2) = 1

namespace WilsonInsertion

open scoped Matrix.Norms.Operator Matrix in
/-- Construct the insertion law by differentiating an actual right rotation.
Here `ev` evaluates observables on configurations, `R` rotates the chosen link,
and `U` is the oriented holonomy. Only the product rule for the holonomy
under rotation and unitarity at each configuration need to be checked. -/
def ofHolonomy {Ω : Type*} (ev : Ω → A →ₐ[ℝ] ℝ)
    (sep : Function.Injective fun f : A => fun x => ev x f)
    (R : Ω → Fin (N ^ 2 - 1) → ℝ → Ω)
    (hX : ∀ x a f, ev x (C.X (e, a) f) = deriv (fun t => ev (R x a t) f) 0)
    (U : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hu : ∀ x, U x * (U x)ᴴ = 1)
    (hr : ∀ x a t, U (R x a t) = U x * NormedSpace.exp (t • suNGen N hN a))
    (F : Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] A)
    (hf : ∀ x M, ev x (F M) = (U x * M).trace.re) : WilsonInsertion C hN e where
  eval := F
  rotate a M := by
    apply sep
    funext x
    simp only [hX, hf, hr]
    let φ := Complex.reCLM.comp (Matrix.traceLinearMap (Fin N) ℝ ℂ).toContinuousLinearMap
    have d := hasDerivAt_exp_smul_const (suNGen N hN a) (0 : ℝ)
    have h := φ.hasFDerivAt.comp_hasDerivAt 0 ((d.const_mul (U x)).mul_const M)
    simpa [φ, Function.comp_def, Matrix.mul_assoc] using! h.deriv
  unit i := by
    apply sep
    funext x
    have h := congrArg Complex.reCLM (congrFun (congrFun (hu x) i) i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, Matrix.one_apply_eq, map_sum, Complex.reCLM_apply, Complex.ofReal_re,
      Complex.normSq_apply, Complex.one_re] at h
    simpa only [map_sum, map_add, map_pow, map_one, hf, Matrix.trace_mul_single,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_one, Complex.mul_I_re,
      neg_sq, sq (Complex.re _), sq (Complex.im _)] using h

variable (W : WilsonInsertion C hN e)

/-- Normalized real trace. -/
def trace : A := (N : ℝ)⁻¹ • W.eval 1

theorem trace_le_one : C.avg W.trace ≤ 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have diag (i : Fin N) : C.avg (W.eval (Matrix.single i i 1)) ≤ 1 := by
    have h := Finset.single_le_sum (s := Finset.univ)
      (f := fun j => C.avg (W.eval (Matrix.single j i 1) ^ 2 +
        W.eval (Matrix.single j i Complex.I) ^ 2))
      (fun j _ => by rw [map_add, sq (W.eval _), sq (W.eval _)]; exact add_nonneg (C.pos _) (C.pos _))
      (Finset.mem_univ i)
    rw [← map_sum, W.unit, C.one, map_add, sq (W.eval _), sq (W.eval _)] at h
    have hp := C.pos (W.eval (Matrix.single i i 1) - 1)
    rw [sub_mul, mul_sub, mul_one, one_mul, map_sub, map_sub, map_sub, C.one] at hp
    linarith only [h, hp, C.pos (W.eval (Matrix.single i i Complex.I))]
  rw [trace, map_smul, smul_eq_mul, inv_mul_le_iff₀ hn, mul_one,
    ← Matrix.sum_single_one, map_sum, map_sum]
  exact (Finset.sum_le_sum fun i _ => diag i).trans_eq (by simp)

theorem link_lap :
    ∑ a, C.X (e, a) (C.X (e, a) W.trace) = (-fundCasimir N) • W.trace := by
  have cas : ∑ a, suNGen N hN a * suNGen N hN a =
      (-fundCasimir N) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [suN_fundCasimir hN, ← Complex.coe_smul]
    simp [fundCasimir]
  simp only [trace, map_smul, W.rotate, mul_one, ← Finset.smul_sum, ← map_sum, cas]
  rw [smul_comm]

end WilsonInsertion

/-- Two moment estimates in one direction. For `u = Xℓ` and `D = Xu`,
integration by parts gives `E D = -2 E u²` and `3 E(Du²) = -2 E u⁴`.
Test positivity on `D - E D` and `3 D + 2 u²`. -/
theorem score_moments {ι : Type} [Fintype ι] (B : Core ι A) (i : ι) :
    4 * (B.avg (B.score i ^ 2)) ^ 2 ≤ B.raw B.ℓ i ∧
    4 * B.avg (B.score i ^ 4) ≤ 9 * B.raw B.ℓ i := by
  let u := B.score i
  let D := B.X i u
  have hraw : B.avg (D * D) ≤ B.raw B.ℓ i := by
    unfold Core.raw grad
    rw [map_sum]
    exact Finset.single_le_sum (f := fun j => B.avg (B.X j u * B.X j u))
      (fun _ _ => B.pos _) (Finset.mem_univ i)
  have hD : B.avg D = -2 * B.avg (u ^ 2) := by
    rw [sq]; exact B.parts i u
  have hc : 3 * B.avg (D * (u*u)) = -2 * B.avg (u^4) := by
    have h := B.parts i (u*u*u)
    rw [B.product, B.product, show B.X i B.ℓ * (u*u*u) = u^4 by change u * _ = _; ring,
        show (B.X i u * u + u * B.X i u) * u + u*u * B.X i u =
          D * (u*u) + D * (u*u) + D * (u*u) by unfold D; ring, map_add, map_add] at h
    linarith only [h]
  constructor
  · have h := B.pos (D - B.avg D • (1 : A))
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      map_sub, map_smul, B.one, smul_eq_mul, hD] at h
    change 4 * (B.avg (u ^ 2)) ^ 2 ≤ _
    linarith only [h, hraw]
  · have h := B.pos ((3 : ℝ) • D + (2 : ℝ) • (u*u))
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul,
      smul_eq_mul, mul_comm (u*u) D, show u*u * (u*u) = u^4 by ring] at h
    change 4 * B.avg (u^4) ≤ _
    linarith only [h, hc, hraw]

variable {b : ℝ} {rest : A}

/-- Local virial identity. The rest of the potential may include all
constant terms, all nonincident faces and arbitrary spectator interactions. -/
theorem wilson_link_virial {P : Type} [Fintype P] (W : P → WilsonInsertion C hN e)
    (hV : C.V = rest - b • ∑ p, (W p).trace)
    (hrest : ∀ a, C.X (e, a) rest = 0) :
    ∑ a, C.raw C.ℓ (e, a) = (fundCasimir N / 2) * b * ∑ p, C.avg (W p).trace := by
  have force (a) : C.force (e, a) = b • ∑ p, C.X (e, a) (W p).trace := by
    rw [Core.force, hV, map_sub, hrest, zero_sub, neg_neg, map_smul, map_sum]
  have term (a) : C.raw C.ℓ (e, a) = -C.avg (C.X (e, a) (C.force (e, a))) / 2 :=
    C.contact _
  simp only [term, force, map_sum, map_smul, smul_eq_mul, ← Finset.sum_div,
    Finset.sum_neg_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, WilsonInsertion.link_lap, ← Finset.smul_sum, map_smul, smul_eq_mul]
  ring

/-- Volume-independent bound on a spatial link with four incident faces.
The mean squared link gradient grows at most as `√b`, even as `b → ∞`.
No spectral gap, virial equality or a priori moment estimate is required. -/
theorem wilson_link_bounds (W : Fin 4 → WilsonInsertion C hN e)
    (hV : C.V = rest - b • ∑ p, (W p).trace)
    (hrest : ∀ a, C.X (e, a) rest = 0) (hb : 0 ≤ b) :
    (∑ a, C.raw C.ℓ (e, a)) ≤ 2 * fundCasimir N * b ∧
    (∑ a, C.avg (C.score (e, a) ^ 2)) ^ 2 ≤
      ((N : ℝ)^2 - 1)^2 / (4 * N) * b ∧
    (∑ a, C.avg (C.score (e, a) ^ 4)) ≤ 9 / 2 * fundCasimir N * b := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn' : 0 < (N : ℝ) := by linarith
  have hcf : 0 ≤ fundCasimir N := div_nonneg (by nlinarith) (by positivity)
  have vir : (∑ a, C.raw C.ℓ (e, a)) ≤ 2 * fundCasimir N * b := by
    rw [wilson_link_virial W hV hrest]
    have htr : ∑ p, C.avg (W p).trace ≤ 4 :=
      (Finset.sum_le_sum fun p _ => (W p).trace_le_one).trans_eq (by norm_num)
    exact (mul_le_mul_of_nonneg_left htr (by positivity : 0 ≤ fundCasimir N / 2 * b)).trans_eq
      (by ring)
  refine ⟨vir, ?_, ?_⟩
  · have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin (N ^ 2 - 1) => (1 : ℝ)) (fun a => C.avg (C.score (e, a) ^ 2))
    have hcard : (1 : ℕ) ≤ N ^ 2 := by nlinarith
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub hcard, Nat.cast_pow, Nat.cast_one] at hs
    have hg := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => (score_moments C (e, a)).1)
    rw [← Finset.mul_sum] at hg
    refine hs.trans ?_
    have h := mul_le_mul_of_nonneg_left (hg.trans vir) (by nlinarith : 0 ≤ (N : ℝ)^2 - 1)
    unfold fundCasimir at h
    linarith only [h, show ((N : ℝ)^2 - 1)^2 / (4 * N) * b =
      ((N : ℝ)^2 - 1) * (2 * (((N : ℝ)^2 - 1) / (2 * N)) * b) / 4 by ring]
  · have hg := Finset.sum_le_sum (s := Finset.univ)
      (fun a _ => (score_moments C (e, a)).2)
    rw [← Finset.mul_sum, ← Finset.mul_sum] at hg
    linarith only [hg, vir]

/-- A square with four distinct links. The real trace may be evaluated
with each of its four links placed last, and has no dependence on other links. -/
def IsWilsonSquare (C : Core (LieAxis L (N ^ 2 - 1)) A) (hN : 2 ≤ N) (f : A) : Prop :=
  ∃ edges : Finset L, edges.card = 4 ∧
    (∀ e ∈ edges, ∃ W : WilsonInsertion C hN e, f = W.trace) ∧
    (∀ e ∉ edges, ∀ a, C.X (e, a) f = 0)

theorem IsWilsonSquare.laplacian {f : A} (h : IsWilsonSquare C hN f) :
    lap C.X f = (-(4 * fundCasimir N)) • f := by
  obtain ⟨edges, hcard, hface, hoff⟩ := h
  rw [lap, Fintype.sum_prod_type, ← Finset.sum_subset (Finset.subset_univ edges)
    (fun e _ he => Finset.sum_eq_zero fun a _ => by rw [hoff e he a, map_zero])]
  calc
    _ = ∑ _e ∈ edges, (-fundCasimir N) • f := by
      refine Finset.sum_congr rfl fun e he => ?_
      obtain ⟨W, rfl⟩ := hface e he
      exact W.link_lap
    _ = _ := by
      rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      norm_num

/-- The Wilson potential is a constant plus an eigenfunction of the
full link Laplacian. This follows for every coupling, including zero. -/
theorem wilson_potential_lap {P : Type} [Fintype P] {v : ℝ} {f : P → A}
    (hV : C.V = v • (1 : A) - b • ∑ p, f p)
    (hs : ∀ p, IsWilsonSquare C hN (f p)) :
    lap C.X C.V = (4 * fundCasimir N * v) • (1 : A) - (4 * fundCasimir N) • C.V := by
  have hx (i) : C.X i 1 = 0 := by
    have h := C.product i 1 1
    simpa using h
  have hsum : ∑ i, ∑ p, C.X i (C.X i (f p)) =
      (-(4 * fundCasimir N)) • ∑ p, f p := by
    rw [Finset.sum_comm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun p _ => (hs p).laplacian
  simp only [hV, lap, map_sub, map_smul, map_sum, hx, smul_zero, zero_sub, map_neg,
    Finset.sum_neg_distrib, ← Finset.smul_sum, hsum, neg_smul, smul_neg,
    neg_neg, smul_sub, smul_smul, sub_sub_cancel]
  rw [mul_comm b]

/-- Discharge the character hypothesis of both screened residual equations. -/
theorem su2_wilson_character {B : Core (Axis L) A} {P : Type} [Fintype P]
    {v : ℝ} {f : P → A} (hV : B.V = v • (1 : A) - b • ∑ p, f p)
    (hs : ∀ p, IsWilsonSquare (N := 2) B (by decide) (f p)) :
    B.Character := by
  refine ⟨3 * v, ?_⟩
  have h := wilson_potential_lap (N := 2) hV hs
  rw [fundCasimir_su2, show 4 * (3/4 : ℝ) = 3 by norm_num, show (3 : ℝ) • B.V =
    B.V + B.V + B.V by rw [show (3 : ℝ) = 2 + 1 by norm_num, add_smul, two_smul, one_smul]] at h
  exact h

end YMMassGap.Infrared
