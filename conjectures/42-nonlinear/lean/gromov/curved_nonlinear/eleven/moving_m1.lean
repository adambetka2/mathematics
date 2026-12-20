module

public import gromov.curved_nonlinear.eleven.prescribe5
public import gromov.curved_nonlinear.moving_m1

@[expose] public section

/-! # Unconditional Moving-Ratio Exclusion (M1) at `loss = 5` (`11 → 67` and `11 ≤ n`)

Rules out every varying-ratio `Mixed.Direction` (`atAxis r ≠ 0`) under `Many.Room ... 5` at
`11 ≤ n, 0 < q` (covering `11 → 67`, `13 → 93`, and the entire loss-five region), proving
`no_moving_loss5`:
1. **Universal fourth-order identity at arbitrary `y : K` (`HUniv_eq_zero`)**:
   Since `H_poly : R[X]` vanishes identically under `Polynomial.map (eval₂Hom p ξ)` via
   `(hEv.along i₀).free`, its evaluation `HUniv B k y` vanishes for EVERY `y : K`.
2. **Exact factored pure-4th-order derivative (`deriv_HUniv_fourth2`)**:
   Under a linear combination `x5 • (p ∘ B.V m0 u₁ 2) + x6 • (p ∘ B.V m0 u₂ 2)` of pure
   fourth-order variations (`δ ω = 0`), for every `y : K` with `δ y = 0`,
   `δ (HUniv B k y) = p A.scale * (x5 * P₄(m0, w₁; y) + x6 * P₄(m0, w₂; y))`, where
   `P₄(m0, w; y) = L(y)(w) * (a_{m0}(y) * L(y)(w) * quad c w + M(y)(w) * quad (member B k y) w)`.
3. **Hyperplane quadratic-linear contradiction (`no_quad_linear_relation_hyperplane`)**:
   Uses the two-vector `Many.motion` rank lower bound `rank_vary_comb_ge_five` (`rank ≥ 5`)
   to forbid `L₁ w * quad c w + L₂ w * quad (member B k y₁) w = 0` on any hyperplane
   `ker L₀` whenever `L₁|_{ker L₀} ≠ 0`.
4. **All three span strata (`dim span(a₀, d, c) = 3, 1, 2`) closed**:
   - `dim = 3` (`Surjective (Coupled.compute U)`): 5 `couple` proposals + 1 pure 4th-order
     proposal kill `x₁..x₅ = 0`, isolating `P₄(i, w; r) = 0` for all `w`.
   - `dim = 1` (collinear): 4 collinearity-breaking proposals + 1 `couple` + 1 pure 4th-order
     proposal kill `x₁..x₅ = 0`, isolating `P₄(i, w; r) = 0` for all `w`.
   - `dim = 2` (strictly planar): 3 `couple` + 1 plane-breaking `P₄` + **2** pure 4th-order
     proposals force `P₄(i, w; y) = λ(y) * P₄(i, w; r)` for all `(y, w)`. Using `five5`
     (`dim span(df, dg) ≥ 5`), `L(y)` cannot remain proportional to `L(r)` for all `y`,
     yielding `y₁` with `a_i(y₁) ≠ 0` and `L(y₁)|_{ker L(r)} ≠ 0`, which contradicts
     `no_quad_linear_relation_hyperplane`.
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled Polynomial
open Pencil (raw reads brackets atSymbol_field samples)
open Gromov.CurvedNonlinear.TenFiftySix
open Gromov.CurvedNonlinear.MovingM1

/-! ### 1. Universal Fourth-Order Identity `HUniv B k y = 0` for Arbitrary `y : K` -/

section UniversalFourthY

/-- Universal fourth-order identity at arbitrary `y : K` for any moving-ratio `Direction`. -/
theorem universal_fourth_abstract_at {R K L : Type} [CommRing R] [Field K] [Field L]
    [CharZero K] [CharZero L]
    {P : R → R → R} {p : R →+* K} {φ : R →+* L} {f g : H → R} {u : L} {t : K}
    {D : H → Derivation ℚ L L}
    (hd : Mixed.Direction p φ f g u t)
    (hEv : Evolution P p φ f g u D)
    (hD : ∀ h x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse P f g (prv h) x) * φ (g (nxt h)))
    (hg : ∀ i, p (g i) = 0)
    (hh : ∃ i, atAxis p t (axis P f g) i ≠ 0) (y : K) :
    let ay : H → K := atAxis p y (axis P f g)
    let By : Block K := atBlock p y (crossBlock P f g)
    let Ty : Block K := atBlock p y (triple P f g)
    let pBy : H → H → H → K := fun m i j => eval₂RingHom p y (pulseCross P f g m i j)
    (∑ i : H, ∑ j : H, ∑ m : H, ay i * ay j * ay m * pBy m i j) +
    (∑ i : H, ∑ j : H, ∑ l : H, ay l * Ty i l * ay j * By i j) +
    2 * (∑ i : H, ∑ j : H, ∑ l : H, ay i * By i j * Ty j l * ay l) = 0 := by
  classical
  let e := eval₂RingHom φ u
  let a := axis P f g
  let Bp := crossBlock P f g
  let Tp := triple P f g
  obtain ⟨h, hgh⟩ := hd.live
  let Lh : Derivation ℚ L L := e (a (nxt h)) • D (prv h) - e (a (prv h)) • D (nxt h)
  have hLu : Lh u = 0 := by
    change e (a (nxt h)) * D (prv h) u - e (a (prv h)) * D (nxt h) u = 0
    rw [(hEv.along (prv h)).2, (hEv.along (nxt h)).2]
    change e (a (nxt h)) * e (a (prv h)) - e (a (prv h)) * e (a (nxt h)) = 0
    ring
  have h_orth : e (a 0) * φ (g 0) + e (a 1) * φ (g 1) + e (a 2) * φ (g 2) = 0 := hEv.orthogonal
  have hLx (x : R) :
      Lh (φ x) = -(∑ m : H, e (a m) * e (Mixed.pulse P f g m x)) * φ (g h) := by
    change e (a (nxt h)) * D (prv h) (φ x) - e (a (prv h)) * D (nxt h) (φ x) = _
    rw [hD, hD, Fin.sum_univ_three]
    change e (a (nxt h)) * (e (Mixed.pulse P f g (nxt (prv h)) x) * φ (g (prv (prv h))) -
        e (Mixed.pulse P f g (prv (prv h)) x) * φ (g (nxt (prv h)))) -
      e (a (prv h)) * (e (Mixed.pulse P f g (nxt (nxt h)) x) * φ (g (prv (nxt h))) -
        e (Mixed.pulse P f g (prv (nxt h)) x) * φ (g (nxt (nxt h)))) = _
    fin_cases h <;> simp [nxt, prv]
    · linear_combination e (Mixed.pulse P f g 0 x) * h_orth
    · linear_combination e (Mixed.pulse P f g 1 x) * h_orth
    · linear_combination e (Mixed.pulse P f g 2 x) * h_orth
  have hLa (i : H) : Lh (e (a i)) = -(∑ l : H, e (a l) * e (Tp i l)) * φ (g h) := by
    change e (a (nxt h)) * D (prv h) (e (a i)) - e (a (prv h)) * D (nxt h) (e (a i)) = _
    have hm1 := hEv.motion (prv h) i
    have hm2 := hEv.motion (nxt h) i
    change D (prv h) (e (a i)) = axial (atBlock φ u Bp) i * e (a (prv h)) +
      (e (Tp i (nxt (prv h))) * φ (g (prv (prv h))) - e (Tp i (prv (prv h))) * φ (g (nxt (prv h)))) at hm1
    change D (nxt h) (e (a i)) = axial (atBlock φ u Bp) i * e (a (nxt h)) +
      (e (Tp i (nxt (nxt h))) * φ (g (prv (nxt h))) - e (Tp i (prv (nxt h))) * φ (g (nxt (nxt h)))) at hm2
    rw [hm1, hm2, Fin.sum_univ_three]
    fin_cases h <;> simp [nxt, prv]
    · linear_combination e (Tp i 0) * h_orth
    · linear_combination e (Tp i 1) * h_orth
    · linear_combination e (Tp i 2) * h_orth
  have hLB (i j : H) :
      Lh (e (Bp i j)) = -(∑ m : H, e (a m) * e (pulseCross P f g m i j)) * φ (g h) := by
    have hBp : e (Bp i j) = φ (P (f i) (g j)) - u * φ (P (g i) (g j)) := by
      simp [e, Bp, crossBlock, Mixed.pulse]; ring
    rw [hBp, map_sub, Derivation.leibniz, hLu, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
      hLx, hLx]
    have hpc (m : H) : e (pulseCross P f g m i j) =
        e (Mixed.pulse P f g m (P (f i) (g j))) - u * e (Mixed.pulse P f g m (P (g i) (g j))) := by
      simp [e, pulseCross]
    simp_rw [hpc, Fin.sum_univ_three]
    ring
  have hLg (j : H) : Lh (φ (g j)) = -(∑ m : H, e (a m) * e (Bp m j)) * φ (g h) :=
    hLx (g j)
  have hLe (Q : R[X]) :
      Lh (e Q) = -(∑ m : H, e (a m) * e (liftPulse P f g m Q)) * φ (g h) := by
    have h1 : e Q = Q.sum fun d c => φ c * u ^ d := Polynomial.eval₂_eq_sum
    rw [h1, Polynomial.sum, map_sum]
    have hterm (d : ℕ) : Lh (φ (Q.coeff d) * u ^ d) =
        -(∑ m : H, e (a m) * (e (Mixed.pulse P f g m (Q.coeff d)) * u ^ d)) * φ (g h) := by
      rw [Derivation.leibniz, deriv_pow_zero Lh hLu d, smul_eq_mul, smul_eq_mul, mul_zero,
        zero_add, hLx]
      simp only [Fin.sum_univ_three]
      ring
    simp_rw [hterm]
    have hlp (m : H) : e (liftPulse P f g m Q) =
        ∑ d ∈ Q.support, e (Mixed.pulse P f g m (Q.coeff d)) * u ^ d := by
      simp only [liftPulse, Polynomial.sum, map_sum, map_mul, map_pow, e, send_X]
    simp_rw [hlp, Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  have hF0 : (∑ i : H, ∑ j : H, e (a i) * e (a j) * e (Bp i j)) +
      (∑ i : H, ∑ j : H, e (a i) * e (Tp j i) * φ (g j)) = 0 := by
    have hs := Mixed.scalar hd.live hEv.orthogonal hEv.column hEv.motion
    simp only [pairing, response, atAxis, atBlock] at hs
    simp only [Fin.sum_univ_three, e, a, Bp, Tp]
    linear_combination hs
  let H_poly : R[X] :=
    (∑ i : H, ∑ j : H, ∑ l : H, a l * Tp i l * a j * Bp i j) +
    (∑ i : H, ∑ j : H, ∑ l : H, a i * a l * Tp j l * Bp i j) +
    (∑ i : H, ∑ j : H, ∑ m : H, a i * a j * a m * pulseCross P f g m i j) +
    (∑ i : H, ∑ j : H, ∑ l : H, a l * Tp i l * Tp j i * Polynomial.C (g j)) +
    (∑ i : H, ∑ j : H, ∑ m : H, a i * a m * liftPulse P f g m (Tp j i) * Polynomial.C (g j)) +
    (∑ i : H, ∑ j : H, ∑ m : H, a i * Tp j i * a m * Bp m j)
  have hLH : Lh ((∑ i : H, ∑ j : H, e (a i) * e (a j) * e (Bp i j)) +
      (∑ i : H, ∑ j : H, e (a i) * e (Tp j i) * φ (g j))) = -(e H_poly) * φ (g h) := by
    rw [map_add, map_sum, map_sum]
    have hA (i : H) : Lh (∑ j : H, e (a i) * e (a j) * e (Bp i j)) =
        ∑ j : H, -(
          (∑ l : H, e (a l) * e (Tp i l) * e (a j) * e (Bp i j)) +
          (∑ l : H, e (a i) * e (a l) * e (Tp j l) * e (Bp i j)) +
          (∑ m : H, e (a i) * e (a j) * e (a m) * e (pulseCross P f g m i j))) * φ (g h) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hLa i, hLa j, hLB i j]
      simp only [Fin.sum_univ_three]
      ring
    have hB (i : H) : Lh (∑ j : H, e (a i) * e (Tp j i) * φ (g j)) =
        ∑ j : H, -(
          (∑ l : H, e (a l) * e (Tp i l) * e (Tp j i) * φ (g j)) +
          (∑ m : H, e (a i) * e (a m) * e (liftPulse P f g m (Tp j i)) * φ (g j)) +
          (∑ m : H, e (a i) * e (Tp j i) * e (a m) * e (Bp m j))) * φ (g h) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul, hLa i, hLe (Tp j i), hLg j]
      simp only [Fin.sum_univ_three]
      ring
    simp_rw [hA, hB]
    simp only [H_poly, map_add, map_mul, e, send_C, Fin.sum_univ_three]
    ring
  have heH : e H_poly = 0 := by
    have h0 := congrArg Lh hF0
    rw [map_zero, hLH] at h0
    have hneg : -(e H_poly) = 0 := (mul_eq_zero.mp h0).resolve_right hgh
    exact neg_eq_zero.mp hneg
  obtain ⟨i₀, hi₀⟩ := hh
  have hzH : eval₂RingHom p y H_poly = 0 := by
    rw [← send_eval, (hEv.along i₀).free hi₀ hd.passes heH, Polynomial.eval_zero]
  have hg0 (j : H) : eval₂RingHom p y (Polynomial.C (g j)) = 0 := by
    simp [send_C, hg j]
  simp only [H_poly, map_add, map_sum, map_mul, hg0, mul_zero,
    Finset.sum_const_zero, add_zero] at hzH
  dsimp only
  have hswap : (∑ i : H, ∑ j : H, ∑ m : H,
        atAxis p y a i * atBlock p y Tp j i * atAxis p y a m * atBlock p y Bp m j) =
      ∑ i : H, ∑ j : H, ∑ l : H,
        atAxis p y a i * atBlock p y Bp i j * atBlock p y Tp j l * atAxis p y a l := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hterm2 : (∑ i : H, ∑ j : H, ∑ l : H,
        atAxis p y a i * atAxis p y a l * atBlock p y Tp j l * atBlock p y Bp i j) =
      ∑ i : H, ∑ j : H, ∑ l : H,
        atAxis p y a i * atBlock p y Bp i j * atBlock p y Tp j l * atAxis p y a l :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  change (∑ i : H, ∑ j : H, ∑ l : H, atAxis p y a l * atBlock p y Tp i l * atAxis p y a j * atBlock p y Bp i j) +
    (∑ i : H, ∑ j : H, ∑ l : H, atAxis p y a i * atAxis p y a l * atBlock p y Tp j l * atBlock p y Bp i j) +
    (∑ i : H, ∑ j : H, ∑ m : H, atAxis p y a i * atAxis p y a j * atAxis p y a m * eval₂RingHom p y (pulseCross P f g m i j)) +
    (∑ i : H, ∑ j : H, ∑ m : H, atAxis p y a i * atBlock p y Tp j i * atAxis p y a m * atBlock p y Bp m j) = 0 at hzH
  rw [hswap, hterm2] at hzH
  linear_combination hzH

end UniversalFourthY

/-! ### 2. Board Functional `HUniv`, Factored Derivative `P4`, and Hyperplane Contradiction -/

section BoardM1Loss5

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {A : Adapter p ν} (B : Board A ξ d)

/-- Universal fourth-order expression at arbitrary parameter `y : K`. -/
def HUniv (k : Bool) (y : K) : K :=
  let ay := quadLine (info B k) y
  let By := blockB B k y
  let Ty := blockT B k y
  let pBy : H → H → H → K := fun m i j =>
    eval₂RingHom (eval₂Hom p ξ) y
      (pulseCross (poisson (horizontal q)) (column B k) (column B (!k)) m i j)
  (∑ i : H, ∑ j : H, ∑ m : H, ay i * ay j * ay m * pBy m i j) +
  (∑ i : H, ∑ j : H, ∑ l : H, ay l * Ty i l * ay j * By i j) +
  2 * (∑ i : H, ∑ j : H, ∑ l : H, ay i * By i j * Ty j l * ay l)

theorem HUniv_eq_zero (k : Bool) (r : K)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r)
    (hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i ≠ 0) (y : K) :
    HUniv B k y = 0 := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, hEv, hD⟩ := hamilton_with_pulse hd hj (he k) (he (!k))
  have hz := universal_fourth_abstract_at hd hEv hD (he (!k)) hh y
  have hay : atAxis (eval₂Hom p ξ) y (axis (poisson (horizontal q))
      (column B k) (column B (!k))) = quadLine (info B k) y := by
    simpa only [info] using read_axis anti y
  dsimp only at hz
  rw [hay] at hz
  exact hz

/-- Linear functional `L(y)(w) = ∑ m, a(y) m * projection B.F (member B k y) w m`. -/
def dotADfY (k : Bool) (y : K) : Vec n K →ₗ[K] K :=
  ∑ m : H, quadLine (info B k) y m • ((LinearMap.proj m).comp (projection B.F (member B k y)))

/-- Linear functional `M(y)(w)` multiplying `quad (member B k y) w` in `δ (HUniv B k y)`. -/
def coeffQuadBY (k : Bool) (m0 : H) (y : K) : Vec n K →ₗ[K] K :=
  let a := quadLine (info B k) y
  let By := blockB B k y
  let u : H → K := fun i => ∑ j : H, (a j * By i j + 2 * a j * By j i)
  let dy := projection B.F (member B k y)
  let dg := projection B.F (B.vec (!k))
  (-a m0) • (∑ j : H, a j • ((LinearMap.proj j).comp dg)) +
  (u (nxt m0)) • ((LinearMap.proj (prv m0)).comp dy) -
  (u (prv m0)) • ((LinearMap.proj (nxt m0)).comp dy)

/-- Factored cubic-in-`w` fourth-order response `P₄(m0, w; y)` (without the `p A.scale` factor). -/
def P4Val (k : Bool) (m0 : H) (y : K) (w : Vec n K) : K :=
  dotADfY B k y w *
    (quadLine (info B k) y m0 * dotADfY B k y w * quad (B.vec (!k)) w +
      coeffQuadBY B k m0 y w * quad (member B k y) w)

private lemma proj_member_eq (k : Bool) (y : K) (w : Vec n K) (j : H) :
    projection B.F (member B k y) w j =
      projection B.F (B.vec k) w j - y * projection B.F (B.vec (!k)) w j := by
  rw [read_projection B k y w j]
  have h1 := read_projection B k 0 w j
  have h2 := read_projection B (!k) 0 w j
  simp only [member, zero_smul, sub_zero, zero_mul] at h1 h2
  rw [h1, h2]

private lemma quad_member_eq (k : Bool) (y : K) (w : Vec n K) :
    quad (member B k y) w = quad (B.vec k) w - y * quad (B.vec (!k)) w := by
  change quad (B.vec k - y • B.vec (!k)) w = _
  rw [sub_eq_add_neg, quad_plus, ← neg_one_smul K (y • B.vec (!k)), quad_scale, quad_scale]
  ring

private lemma deriv_HUniv_abstract2 {K : Type} [Field K] [CharZero K]
    (a df1 dg1 df2 dg2 : H → K) (By Ty : Block K) (pBy : H → H → H → K) (m0 : H)
    (x5 x6 sc qb1 qc1 qb2 qc2 : K) (δ : Derivation ℚ K K)
    (ha0 : ∀ i, δ (a i) = 0) (hB0 : ∀ i j, δ (By i j) = 0)
    (hdpB : ∀ m i j, δ (pBy m i j) =
      x5 * sc * df1 m * (df1 i * (qc1 * (Mixed.unit m0 : H → K) j) -
        dg1 j * (qb1 * (Mixed.unit m0 : H → K) i)) +
      x6 * sc * df2 m * (df2 i * (qc2 * (Mixed.unit m0 : H → K) j) -
        dg2 j * (qb2 * (Mixed.unit m0 : H → K) i)))
    (hdT : ∀ i l, δ (Ty i l) =
      x5 * sc * qb1 * df1 l * (df1 (nxt i) * (Mixed.unit m0 : H → K) (prv i) -
        df1 (prv i) * (Mixed.unit m0 : H → K) (nxt i)) +
      x6 * sc * qb2 * df2 l * (df2 (nxt i) * (Mixed.unit m0 : H → K) (prv i) -
        df2 (prv i) * (Mixed.unit m0 : H → K) (nxt i))) :
    δ ((∑ i : H, ∑ j : H, ∑ m : H, a i * a j * a m * pBy m i j) +
        (∑ i : H, ∑ j : H, ∑ l : H, a l * Ty i l * a j * By i j) +
        2 * (∑ i : H, ∑ j : H, ∑ l : H, a i * By i j * Ty j l * a l)) =
      x5 * sc * (∑ m : H, a m * df1 m) *
        (a m0 * (∑ m : H, a m * df1 m) * qc1 +
          ((-a m0) * (∑ j : H, a j * dg1 j) +
            (∑ j : H, (a j * By (nxt m0) j + 2 * a j * By j (nxt m0))) * df1 (prv m0) -
            (∑ j : H, (a j * By (prv m0) j + 2 * a j * By j (prv m0))) * df1 (nxt m0)) * qb1) +
      x6 * sc * (∑ m : H, a m * df2 m) *
        (a m0 * (∑ m : H, a m * df2 m) * qc2 +
          ((-a m0) * (∑ j : H, a j * dg2 j) +
            (∑ j : H, (a j * By (nxt m0) j + 2 * a j * By j (nxt m0))) * df2 (prv m0) -
            (∑ j : H, (a j * By (prv m0) j + 2 * a j * By j (prv m0))) * df2 (nxt m0)) * qb2) := by
  have hd2 : δ (2 : K) = 0 := by rw [← one_add_one_eq_two]; simp
  rw [map_add, map_add, Derivation.leibniz, hd2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, ha0, hB0, mul_zero, add_zero,
    zero_add, hdpB, hdT]
  fin_cases m0 <;> simp [Fin.sum_univ_three, nxt, prv, Mixed.unit] <;> ring

/-- Fourth-order derivative of `HUniv B k y` (when `δ y = 0`) under a combination of TWO pure
fourth-order variations `x5 • (p ∘ B.V m0 u₁ 2) + x6 • (p ∘ B.V m0 u₂ 2)`. -/
lemma deriv_HUniv_fourth2 (k : Bool) (m0 : H) (y : K)
    (u1 u2 : Fin n → Pol n q) (hu1 : Integral u1) (hu2 : Integral u2)
    (x5 x6 : K) (δ : Derivation ℚ K K)
    (hy : δ y = 0)
    (hω : ∀ a b, δ (B.omegaForm a b) = 0)
    (hnest : ∀ a b c, δ (eval₂Hom p ξ (nest B a b c)) =
      x5 * eval₂Hom p ξ (dx (B.V m0 u1 2) (nest B a b c)) +
      x6 * eval₂Hom p ξ (dx (B.V m0 u2 2) (nest B a b c))) :
    δ (HUniv B k y) =
      p A.scale * (x5 * P4Val B k m0 y (p ∘ u1) + x6 * P4Val B k m0 y (p ∘ u2)) := by
  let f := Mixed.index k
  let g := Mixed.index (!k)
  let w1 := p ∘ u1
  let w2 := p ∘ u2
  have ha0 (i : H) : δ (quadLine (info B k) y i) = 0 := by
    have h1 : δ ((info B k).1 i) = 0 := by rw [← extract_info]; exact hω _ _
    have h2 : δ (axial (info B k).2.1 i) = 0 := by
      simp only [axial, map_sub]
      rw [← extract_info]
      change δ (B.omegaForm (f (prv i)) (g (nxt i))) - δ (B.omegaForm (f (nxt i)) (g (prv i))) = 0
      rw [hω, hω, sub_self]
    have h3 : δ ((info B k).2.2 i) = 0 := by rw [← extract_info]; exact hω _ _
    simp only [quadLine, map_add, sq, Derivation.leibniz, smul_eq_mul, hy, h1, h2, h3]
    ring
  have hB0 (i j : H) : δ (blockB B k y i j) = 0 := by
    have hB : blockB B k y i j = B.omegaForm (f i) (g j) - y * B.omegaForm (g i) (g j) := by
      simp only [blockB, atBlock, crossBlock, Mixed.pulse, map_sub, map_mul, send_C, send_X]
      rw [← Mixed.view B k i, ← Mixed.view B (!k) j, ← Mixed.view B (!k) i]
      rfl
    rw [hB, map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hy, hω, hω]
    ring
  have hdnest (r1 r2 r3 : Quadratic.I) :
      δ (eval₂Hom p ξ (nest B r1 r2 r3)) =
        x5 * (momentum B w1 r1 * (momentum B w1 r2 * amplitude B m0 w1 r3 -
          momentum B w1 r3 * amplitude B m0 w1 r2)) +
        x6 * (momentum B w2 r1 * (momentum B w2 r2 * amplitude B m0 w2 r3 -
          momentum B w2 r3 * amplitude B m0 w2 r2)) := by
    rw [hnest, Coupled.fourth B m0 u1 hu1, Coupled.fourth B m0 u2 hu2]
  have hpB_eq (m i j : H) :
      eval₂RingHom (eval₂Hom p ξ) y
          (pulseCross (poisson (horizontal q)) (column B k) (column B (!k)) m i j) =
        eval₂Hom p ξ (nest B (f m) (f i) (g j)) - y * eval₂Hom p ξ (nest B (g m) (f i) (g j)) -
        y * (eval₂Hom p ξ (nest B (f m) (g i) (g j)) - y * eval₂Hom p ξ (nest B (g m) (g i) (g j))) := by
    simp only [pulseCross, Mixed.pulse, map_sub, map_mul, send_C, send_X]
    rw [← Mixed.view B k m, ← Mixed.view B (!k) m, ← Mixed.view B k i, ← Mixed.view B (!k) i,
      ← Mixed.view B (!k) j]
    rfl
  have hT_eq (i l : H) :
      blockT B k y i l =
        (eval₂Hom p ξ (nest B (f l) (f (nxt i)) (f (prv i))) -
          y * eval₂Hom p ξ (nest B (g l) (f (nxt i)) (f (prv i)))) -
        y * (eval₂Hom p ξ (nest B (f l) (g (nxt i)) (f (prv i))) -
          y * eval₂Hom p ξ (nest B (g l) (g (nxt i)) (f (prv i)))) -
        y * ((eval₂Hom p ξ (nest B (f l) (f (nxt i)) (g (prv i))) -
          y * eval₂Hom p ξ (nest B (g l) (f (nxt i)) (g (prv i)))) -
          y * (eval₂Hom p ξ (nest B (f l) (g (nxt i)) (g (prv i))) -
            y * eval₂Hom p ξ (nest B (g l) (g (nxt i)) (g (prv i))))) := by
    simp only [blockT, atBlock, triple, Mixed.pulse, map_sub, map_mul, send_C, send_X]
    rw [← Mixed.view B k l, ← Mixed.view B (!k) l, ← Mixed.view B k (nxt i),
      ← Mixed.view B (!k) (nxt i), ← Mixed.view B k (prv i), ← Mixed.view B (!k) (prv i)]
    rfl
  have hdpB (m i j : H) :
      δ (eval₂RingHom (eval₂Hom p ξ) y
          (pulseCross (poisson (horizontal q)) (column B k) (column B (!k)) m i j)) =
        x5 * p A.scale * projection B.F (member B k y) w1 m *
          (projection B.F (member B k y) w1 i * (quad (B.vec (!k)) w1 * (Mixed.unit m0 : H → K) j) -
            projection B.F (B.vec (!k)) w1 j * (quad (member B k y) w1 * (Mixed.unit m0 : H → K) i)) +
        x6 * p A.scale * projection B.F (member B k y) w2 m *
          (projection B.F (member B k y) w2 i * (quad (B.vec (!k)) w2 * (Mixed.unit m0 : H → K) j) -
            projection B.F (B.vec (!k)) w2 j * (quad (member B k y) w2 * (Mixed.unit m0 : H → K) i)) := by
    rw [hpB_eq]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hy, hdnest,
      f, g, momentum_eq_projection, Coupled.row_entry, proj_member_eq, quad_member_eq]
    ring
  have hdT (i l : H) :
      δ (blockT B k y i l) =
        x5 * p A.scale * quad (member B k y) w1 * projection B.F (member B k y) w1 l *
          (projection B.F (member B k y) w1 (nxt i) * (Mixed.unit m0 : H → K) (prv i) -
            projection B.F (member B k y) w1 (prv i) * (Mixed.unit m0 : H → K) (nxt i)) +
        x6 * p A.scale * quad (member B k y) w2 * projection B.F (member B k y) w2 l *
          (projection B.F (member B k y) w2 (nxt i) * (Mixed.unit m0 : H → K) (prv i) -
            projection B.F (member B k y) w2 (prv i) * (Mixed.unit m0 : H → K) (nxt i)) := by
    rw [hT_eq]
    simp only [map_sub, Derivation.leibniz, smul_eq_mul, hy, hdnest,
      f, g, momentum_eq_projection, Coupled.row_entry, proj_member_eq, quad_member_eq]
    ring
  have hres := deriv_HUniv_abstract2 (quadLine (info B k) y)
    (projection B.F (member B k y) w1) (projection B.F (B.vec (!k)) w1)
    (projection B.F (member B k y) w2) (projection B.F (B.vec (!k)) w2)
    (blockB B k y) (blockT B k y)
    (fun m i j => eval₂RingHom (eval₂Hom p ξ) y
      (pulseCross (poisson (horizontal q)) (column B k) (column B (!k)) m i j))
    m0 x5 x6 (p A.scale) (quad (member B k y) w1) (quad (B.vec (!k)) w1)
    (quad (member B k y) w2) (quad (B.vec (!k)) w2) δ ha0 hB0 hdpB hdT
  have hdot (w : Vec n K) : dotADfY B k y w =
      ∑ m : H, quadLine (info B k) y m * projection B.F (member B k y) w m := by
    simp [dotADfY]
  have hcoeff (w : Vec n K) : coeffQuadBY B k m0 y w =
      (-quadLine (info B k) y m0) * (∑ j : H, quadLine (info B k) y j * projection B.F (B.vec (!k)) w j) +
      (∑ j : H, (quadLine (info B k) y j * blockB B k y (nxt m0) j +
        2 * quadLine (info B k) y j * blockB B k y j (nxt m0))) * projection B.F (member B k y) w (prv m0) -
      (∑ j : H, (quadLine (info B k) y j * blockB B k y (prv m0) j +
        2 * quadLine (info B k) y j * blockB B k y j (prv m0))) * projection B.F (member B k y) w (nxt m0) := by
    simp [coeffQuadBY]
  rw [HUniv, hres]
  simp only [P4Val, hdot, hcoeff]
  ring

/-- Polynomial representation of `y ↦ P4Val B k m0 y w` as an element of `K[X]`. -/
def P4Poly (k : Bool) (m0 : H) (w : Vec n K) : K[X] :=
  let aP : H → K[X] := fun i =>
    Polynomial.C ((info B k).1 i) + Polynomial.X * Polynomial.C (axial (info B k).2.1 i) +
      Polynomial.X ^ 2 * Polynomial.C ((info B k).2.2 i)
  let BP : H → H → K[X] := fun i j =>
    Polynomial.C (B.omegaForm (Mixed.index k i) (Mixed.index (!k) j)) -
      Polynomial.X * Polynomial.C (B.omegaForm (Mixed.index (!k) i) (Mixed.index (!k) j))
  let dyP : H → K[X] := fun j =>
    Polynomial.C (projection B.F (B.vec k) w j) -
      Polynomial.X * Polynomial.C (projection B.F (B.vec (!k)) w j)
  let dgC : H → K[X] := fun j => Polynomial.C (projection B.F (B.vec (!k)) w j)
  let LP : K[X] := ∑ m : H, aP m * dyP m
  let uP : H → K[X] := fun i => ∑ j : H, (aP j * BP i j + 2 * aP j * BP j i)
  let MP : K[X] :=
    (-aP m0) * (∑ j : H, aP j * dgC j) +
    uP (nxt m0) * dyP (prv m0) - uP (prv m0) * dyP (nxt m0)
  let qbP : K[X] := Polynomial.C (quad (B.vec k) w) - Polynomial.X * Polynomial.C (quad (B.vec (!k)) w)
  let qcP : K[X] := Polynomial.C (quad (B.vec (!k)) w)
  LP * (aP m0 * LP * qcP + MP * qbP)

lemma eval_P4Poly (k : Bool) (m0 : H) (w : Vec n K) (y : K) :
    Polynomial.eval y (P4Poly B k m0 w) = P4Val B k m0 y w := by
  have ha (i : H) : Polynomial.eval y (Polynomial.C ((info B k).1 i) +
      Polynomial.X * Polynomial.C (axial (info B k).2.1 i) +
      Polynomial.X ^ 2 * Polynomial.C ((info B k).2.2 i)) = quadLine (info B k) y i := by
    simp [quadLine]; ring
  have hBP (i j : H) : Polynomial.eval y
      (Polynomial.C (B.omegaForm (Mixed.index k i) (Mixed.index (!k) j)) -
        Polynomial.X * Polynomial.C (B.omegaForm (Mixed.index (!k) i) (Mixed.index (!k) j))) =
      blockB B k y i j := by
    simp only [blockB, atBlock, crossBlock, Mixed.pulse, map_sub, map_mul, send_C, send_X,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [← Mixed.view B k i, ← Mixed.view B (!k) j, ← Mixed.view B (!k) i]
    rfl
  have hdy (j : H) : Polynomial.eval y
      (Polynomial.C (projection B.F (B.vec k) w j) -
        Polynomial.X * Polynomial.C (projection B.F (B.vec (!k)) w j)) =
      projection B.F (member B k y) w j := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (proj_member_eq B k y w j).symm
  have hqb : Polynomial.eval y
      (Polynomial.C (quad (B.vec k) w) - Polynomial.X * Polynomial.C (quad (B.vec (!k)) w)) =
      quad (member B k y) w := by
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact (quad_member_eq B k y w).symm
  have heval_sum {ι : Type} (s : Finset ι) (F : ι → K[X]) :
      Polynomial.eval y (∑ i ∈ s, F i) = ∑ i ∈ s, Polynomial.eval y (F i) :=
    map_sum (Polynomial.evalRingHom y) F s
  simp only [P4Poly, P4Val, dotADfY, coeffQuadBY, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_neg, heval_sum, Polynomial.eval_C,
    Polynomial.eval_ofNat, ha, hBP, hdy, hqb, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply,
    smul_eq_mul]

/-- If a polynomial in `K[X]` (`CharZero K`) vanishes at every integer `(m : K)`, it is zero. -/
lemma poly_eq_zero_of_eval_int {P : K[X]} (h : ∀ m : ℤ, Polynomial.eval (m : K) P = 0) :
    P = 0 := by
  classical
  by_contra hne
  have hinf : Set.Infinite (Set.range (fun m : ℤ => (m : K))) :=
    Set.infinite_range_of_injective (Int.cast_injective (α := K))
  have hsub : Set.range (fun m : ℤ => (m : K)) ⊆ (P.roots.toFinset : Set K) := by
    rintro _ ⟨m, rfl⟩
    simp [Polynomial.mem_roots hne, h m]
  exact hinf (Set.Finite.subset (Finset.finite_toSet _) hsub)

/-- Polarization helper: if `quad u` vanishes on `H₁` and `L₁, L₂` cut out `H₁`, then
`finrank K (range (Adapter.vary u)) ≤ 2 * (codim H₁)`. -/
private lemma quad_zero_on_ker_imp_rank_le_two {u : Sym n K} {L₀ : Vec n K →ₗ[K] K}
    (hL₀ : L₀ ≠ 0) (hq : ∀ x : Vec n K, L₀ x = 0 → quad u x = 0) :
    finrank K (range (Adapter.vary u)) ≤ 2 := by
  have hpol (x y : Vec n K) (hx : L₀ x = 0) (hy : L₀ y = 0) : y ⬝ᵥ Adapter.vary u x = 0 := by
    have hxy := hq (x + y) (by simp [map_add, hx, hy])
    have hx0 := hq x hx
    have hy0 := hq y hy
    have hexp : quad u (x + y) = quad u x + quad u y + 2 * (y ⬝ᵥ Adapter.vary u x) := by
      simp only [quad, map_add, add_dotProduct, dotProduct_add]
      rw [vary_dot_symm u x y]; ring
    rw [hexp, hx0, hy0, zero_add, zero_add] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left two_ne_zero
  obtain ⟨e1, he1⟩ : ∃ e1, L₀ e1 ≠ 0 := by by_contra! hz; exact hL₀ (LinearMap.ext hz)
  let e0 : Vec n K := (L₀ e1)⁻¹ • e1
  have he0 : L₀ e0 = 1 := by simp [e0, map_smul, inv_mul_cancel₀ he1]
  let Φ : Vec n K →ₗ[K] (K × K) := L₀.prod (Adapter.scalar (Adapter.vary u e0))
  have hker_le : LinearMap.ker Φ ≤ LinearMap.ker (Adapter.vary u) := by
    intro x hx
    have hx0 : L₀ x = 0 := congrArg Prod.fst hx
    have hxe : Adapter.vary u e0 ⬝ᵥ x = 0 := congrArg Prod.snd hx
    change Adapter.vary u x = 0
    apply dotProduct_eq_zero
    intro w
    have hdecomp : w = (w - L₀ w • e0) + L₀ w • e0 := by abel
    have hw0 : L₀ (w - L₀ w • e0) = 0 := by simp [map_sub, map_smul, he0]
    rw [dotProduct_comm, hdecomp, add_dotProduct, smul_dotProduct, smul_eq_mul,
      hpol x (w - L₀ w • e0) hx0 hw0, vary_dot_symm u e0 x, dotProduct_comm x (Adapter.vary u e0),
      hxe, mul_zero, add_zero]
  have hr1 := (Adapter.vary u).finrank_range_add_finrank_ker
  have hr2 := Φ.finrank_range_add_finrank_ker
  have h3 : finrank K (LinearMap.ker Φ) ≤ finrank K (LinearMap.ker (Adapter.vary u)) :=
    Submodule.finrank_mono hker_le
  have h4 : finrank K (range Φ) ≤ 2 := by
    have := (range Φ).finrank_le
    simpa [finrank_prod, finrank_self] using this
  have hdom : finrank K (Vec n K) = finrank K (Fin n → K) := rfl
  rw [hdom, ← hr1] at hr2
  linarith

private lemma quad_zero_on_codim2_imp_rank_le_four {u : Sym n K} {L₀ L₂ : Vec n K →ₗ[K] K}
    {e₁ e₂ : Vec n K}
    (he1_0 : L₀ e₁ = 0) (he1_2 : L₂ e₁ = 1) (he2_0 : L₀ e₂ = 1) (he2_2 : L₂ e₂ = 0)
    (hq : ∀ x : Vec n K, L₀ x = 0 → L₂ x = 0 → quad u x = 0) :
    finrank K (range (Adapter.vary u)) ≤ 4 := by
  have hpol (x y : Vec n K) (hx0 : L₀ x = 0) (hx2 : L₂ x = 0) (hy0 : L₀ y = 0) (hy2 : L₂ y = 0) :
      y ⬝ᵥ Adapter.vary u x = 0 := by
    have hxy := hq (x + y) (by simp [map_add, hx0, hy0]) (by simp [map_add, hx2, hy2])
    have hx := hq x hx0 hx2
    have hy := hq y hy0 hy2
    have hexp : quad u (x + y) = quad u x + quad u y + 2 * (y ⬝ᵥ Adapter.vary u x) := by
      simp only [quad, map_add, add_dotProduct, dotProduct_add]
      rw [vary_dot_symm u x y]; ring
    rw [hexp, hx, hy, zero_add, zero_add] at hxy
    exact (mul_eq_zero.mp hxy).resolve_left two_ne_zero
  let Φ : Vec n K →ₗ[K] (K × K × K × K) :=
    L₀.prod (L₂.prod ((Adapter.scalar (Adapter.vary u e₁)).prod (Adapter.scalar (Adapter.vary u e₂))))
  have hker_le : LinearMap.ker Φ ≤ LinearMap.ker (Adapter.vary u) := by
    intro x hx
    have hx0 : L₀ x = 0 := congrArg Prod.fst hx
    have hx2 : L₂ x = 0 := congrArg (fun p => p.2.1) hx
    have hxe1 : Adapter.vary u e₁ ⬝ᵥ x = 0 := congrArg (fun p => p.2.2.1) hx
    have hxe2 : Adapter.vary u e₂ ⬝ᵥ x = 0 := congrArg (fun p => p.2.2.2) hx
    change Adapter.vary u x = 0
    apply dotProduct_eq_zero
    intro w
    let w0 := w - L₂ w • e₁ - L₀ w • e₂
    have hw_decomp : w = w0 + L₂ w • e₁ + L₀ w • e₂ := by simp only [w0]; abel
    have hw0_0 : L₀ w0 = 0 := by simp [w0, map_sub, map_smul, he1_0, he2_0]
    have hw0_2 : L₂ w0 = 0 := by simp [w0, map_sub, map_smul, he1_2, he2_2]
    rw [dotProduct_comm, hw_decomp, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_eq_mul, smul_eq_mul, hpol x w0 hx0 hx2 hw0_0 hw0_2,
      vary_dot_symm u e₁ x, dotProduct_comm x (Adapter.vary u e₁), hxe1,
      vary_dot_symm u e₂ x, dotProduct_comm x (Adapter.vary u e₂), hxe2]
    ring
  have hr1 := (Adapter.vary u).finrank_range_add_finrank_ker
  have hr2 := Φ.finrank_range_add_finrank_ker
  have h3 : finrank K (LinearMap.ker Φ) ≤ finrank K (LinearMap.ker (Adapter.vary u)) :=
    Submodule.finrank_mono hker_le
  have h4 : finrank K (range Φ) ≤ 4 := by
    have := (range Φ).finrank_le
    simpa [finrank_prod, finrank_self] using this
  have hdom : finrank K (Vec n K) = finrank K (Fin n → K) := rfl
  rw [hdom, ← hr1] at hr2
  linarith

/-- **Hyperplane quadratic-linear contradiction**:
Under `Room ... 5` and `11 ≤ n`, if `L₀ ≠ 0`, `L₁|_{ker L₀} ≠ 0`, and
`∀ w ∈ ker L₀, L₁ w * quad (B.vec (!k)) w + L₂ w * quad (member B k y₁) w = 0`,
we reach `False` via `rank_vary_comb_ge_five`. -/
lemma no_quad_linear_relation_hyperplane (k : Bool) (y₁ : K)
    {b c_sym : Sym n K} {t : SymSlot n} (h : Room A.mat ξ b c_sym t 5) (hn : 11 ≤ n)
    {L₀ L₁ L₂ : Vec n K →ₗ[K] K} (hL₀ : L₀ ≠ 0)
    (hL₁_ker : ∃ wstar : Vec n K, L₀ wstar = 0 ∧ L₁ wstar ≠ 0)
    (hrel : ∀ w : Vec n K, L₀ w = 0 →
      L₁ w * quad (B.vec (!k)) w + L₂ w * quad (member B k y₁) w = 0) : False := by
  let c := B.vec (!k)
  let b₁ := member B k y₁
  have hquad_zero_of_open {u : Sym n K} {w0 : Vec n K} {P : Vec n K → Prop}
      (hadd : ∀ x (t : K), P x → P (x + t • w0))
      (hL : L₁ w0 ≠ 0)
      (hvan : ∀ x, P x → L₁ x ≠ 0 → quad u x = 0) :
      ∀ x, P x → quad u x = 0 := by
    intro x hx
    let t0 : K := -(L₁ x) / L₁ w0
    have hqt (s : K) (hs : s ≠ 0) : quad u (x + (t0 + s) • w0) = 0 := by
      apply hvan _ (hadd x (t0 + s) hx)
      simp only [map_add, map_smul, smul_eq_mul]
      have hlin : L₁ x + (t0 + s) * L₁ w0 = s * L₁ w0 := by
        dsimp only [t0]; field_simp [hL]; ring
      rw [hlin]
      exact mul_ne_zero hs hL
    have hexp (r : K) :
        quad u (x + r • w0) = quad u x + 2 * r * (x ⬝ᵥ Adapter.vary u w0) + r ^ 2 * quad u w0 := by
      simp only [quad, map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
        dotProduct_smul, smul_eq_mul]
      rw [vary_dot_symm u w0 x]; ring
    have h1 := hqt 1 one_ne_zero
    have h2 := hqt 2 two_ne_zero
    have h3 := hqt 3 (by norm_num)
    rw [hexp] at h1 h2 h3
    set A0 := quad u x
    set A1 := 2 * (x ⬝ᵥ Adapter.vary u w0)
    set A2 := quad u w0
    have hA2 : A2 = 0 := by linear_combination (h1 - 2 * h2 + h3) / 2
    have hA1 : A1 = 0 := by linear_combination (h2 - h1) - (2 * t0 + 3) * hA2
    linear_combination h1 - (t0 + 1) * hA1 - (t0 + 1) ^ 2 * hA2
  by_cases hdep : ∃ s : K, ∀ w : Vec n K, L₀ w = 0 → L₂ w = s * L₁ w
  · obtain ⟨s, hs⟩ := hdep
    obtain ⟨wstar, hwstar0, hwstar1⟩ := hL₁_ker
    have hq_ker : ∀ w : Vec n K, L₀ w = 0 → quad (c + s • b₁) w = 0 := by
      apply hquad_zero_of_open (w0 := wstar) (P := fun x => L₀ x = 0)
      · intro x t hx; simp [map_add, map_smul, hx, hwstar0]
      · exact hwstar1
      · intro x hx hL1x
        have hr := hrel x hx
        rw [hs x hx] at hr
        have hfac : L₁ x * quad (c + s • b₁) x = 0 := by
          rw [quad_plus, quad_scale]; linear_combination hr
        exact (mul_eq_zero.mp hfac).resolve_left hL1x
    have hrk2 : finrank K (range (Adapter.vary (c + s • b₁))) ≤ 2 :=
      quad_zero_on_ker_imp_rank_le_two hL₀ hq_ker
    have hcomb : c + s • b₁ = s • B.vec k + (1 - s * y₁) • B.vec (!k) := by
      ext slot
      simp only [c, b₁, member, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hne : s ≠ 0 ∨ 1 - s * y₁ ≠ 0 := by
      by_cases hs0 : s = 0
      · right; simp [hs0]
      · left; exact hs0
    have hrk5 : 5 ≤ finrank K (range (Adapter.vary (c + s • b₁))) := by
      rw [hcomb]; exact rank_vary_comb_ge_five B k h hn hne
    omega
  · push Not at hdep
    have hL2_ker : ∃ e1' : Vec n K, L₀ e1' = 0 ∧ L₂ e1' ≠ 0 := by
      obtain ⟨w, hw0, hw2⟩ := hdep 0
      exact ⟨w, hw0, by simpa using hw2⟩
    obtain ⟨e1', he1'_0, he1'_2⟩ := hL2_ker
    let e₁ : Vec n K := (L₂ e1')⁻¹ • e1'
    have he1_0 : L₀ e₁ = 0 := by simp [e₁, map_smul, he1'_0]
    have he1_2 : L₂ e₁ = 1 := by simp [e₁, map_smul, inv_mul_cancel₀ he1'_2]
    obtain ⟨e2', he2'⟩ : ∃ e2', L₀ e2' ≠ 0 := by by_contra! hz; exact hL₀ (LinearMap.ext hz)
    let e2'' : Vec n K := (L₀ e2')⁻¹ • e2'
    have he2''_0 : L₀ e2'' = 1 := by simp [e2'', map_smul, inv_mul_cancel₀ he2']
    let e₂ : Vec n K := e2'' - (L₂ e2'') • e₁
    have he2_0 : L₀ e₂ = 1 := by simp [e₂, map_sub, map_smul, he2''_0, he1_0]
    have he2_2 : L₂ e₂ = 0 := by simp [e₂, map_sub, map_smul, he1_2]
    have hw0_ex : ∃ w0 : Vec n K, L₀ w0 = 0 ∧ L₂ w0 = 0 ∧ L₁ w0 ≠ 0 := by
      by_contra! hker
      obtain ⟨w, hw0, hwne⟩ := hdep (L₂ e₁ / L₁ e₁)
      by_cases hL1e1 : L₁ e₁ = 0
      · obtain ⟨wstar, hwstar0, hwstar1⟩ := hL₁_ker
        have hwsub : L₀ (wstar - L₂ wstar • e₁) = 0 := by simp [map_sub, map_smul, hwstar0, he1_0]
        have hwsub2 : L₂ (wstar - L₂ wstar • e₁) = 0 := by simp [map_sub, map_smul, he1_2]
        have h1 := hker _ hwsub hwsub2
        simp [map_sub, map_smul, hL1e1] at h1
        exact hwstar1 h1
      · have hwsub0 : L₀ (w - L₂ w • e₁) = 0 := by simp [map_sub, map_smul, hw0, he1_0]
        have hwsub2 : L₂ (w - L₂ w • e₁) = 0 := by simp [map_sub, map_smul, he1_2]
        have h1 := hker _ hwsub0 hwsub2
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
        apply hwne
        rw [h1, he1_2]
        field_simp [hL1e1]
    obtain ⟨w0, hw0_0, hw0_2, hw0_1⟩ := hw0_ex
    have hqc : ∀ x : Vec n K, L₀ x = 0 → L₂ x = 0 → quad c x = 0 := by
      intro x hx0 hx2
      exact hquad_zero_of_open (u := c) (w0 := w0) (P := fun y => L₀ y = 0 ∧ L₂ y = 0)
        (fun y t ⟨hy0, hy2⟩ => ⟨by simp [map_add, map_smul, hy0, hw0_0],
          by simp [map_add, map_smul, hy2, hw0_2]⟩)
        hw0_1
        (fun y ⟨hy0, hy2⟩ hL1y => by
          have hr := hrel y hy0
          rw [hy2, zero_mul, add_zero] at hr
          exact (mul_eq_zero.mp hr).resolve_left hL1y)
        x ⟨hx0, hx2⟩
    have hrk4 : finrank K (range (Adapter.vary c)) ≤ 4 :=
      quad_zero_on_codim2_imp_rank_le_four he1_0 he1_2 he2_0 he2_2 hqc
    have hrk5 : 5 ≤ finrank K (range (Adapter.vary c)) := by
      have hc_eq : c = (0 : K) • B.vec k + (1 : K) • B.vec (!k) := by simp [c]
      rw [hc_eq]
      exact rank_vary_comb_ge_five B k h hn (Or.inr one_ne_zero)
    omega

/-- Direct contradiction whenever `P4Val B k i r w = 0` for all integral `w` with `quadLine U r i ≠ 0`. -/
lemma contra_of_P4Val_zero (k : Bool) (i : H) (r : K)
    {b c_sym : Sym n K} {t : SymSlot n} (h : Room A.mat ξ b c_sym t 5) (hn : 11 ≤ n)
    (hi : quadLine (info B k) r i ≠ 0)
    (hint : ∀ w : Vec n K, Integral w → P4Val B k i r w = 0) : False := by
  have hsurj_b : Function.Surjective (projection B.F (member B k r)) :=
    project5 B.F (member_room5 B k r h) hn
  have hsurj_c : Function.Surjective (projection B.F (B.vec (!k))) := by
    have hmem : member B (!k) 0 = B.vec (!k) := by simp [member]
    simpa only [hmem] using project5 B.F (member_room5 B (!k) 0 h) hn
  let P_df : Poly n K := linPoly (dotADfY B k r)
  let P_rem : Poly n K :=
    MvPolynomial.C (quadLine (info B k) r i) * P_df * normPoly (B.vec (!k)) +
      linPoly (coeffQuadBY B k i r) * normPoly (member B k r)
  have hprod0 : P_df * P_rem = 0 := by
    apply funext_set (fun _ => Set.range (fun z : ℤ => (z : K)))
      (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
    intro w' hw'
    have hI : Integral w' := fun l => by
      obtain ⟨z, hz⟩ := hw' l (Set.mem_univ _); exact ⟨z, hz.symm⟩
    simp only [P_df, P_rem, map_mul, map_add, eval_linPoly, MvPolynomial.eval_C, eval_norm, map_zero]
    exact hint w' hI
  have hdot_ne : dotADfY B k r ≠ 0 := by
    obtain ⟨w1, hw1⟩ := hsurj_b (Mixed.unit i)
    intro h0
    have hev := LinearMap.congr_fun h0 w1
    simp only [dotADfY, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul, hw1] at hev
    have hsum : ∑ m : H, quadLine (info B k) r m * (Mixed.unit i : H → K) m =
        quadLine (info B k) r i := by
      fin_cases i <;> simp [Fin.sum_univ_three, Mixed.unit]
    rw [hsum] at hev
    exact hi hev
  have hPdf_ne : P_df ≠ 0 := by
    obtain ⟨w1, hw1⟩ : ∃ w1, dotADfY B k r w1 ≠ 0 := by
      by_contra! hz; exact hdot_ne (LinearMap.ext hz)
    intro h0
    have hev := congrArg (MvPolynomial.eval w1) h0
    simp only [P_df, eval_linPoly, map_zero] at hev
    exact hw1 hev
  have hPrem0 : P_rem = 0 := (mul_eq_zero.mp hprod0).resolve_left hPdf_ne
  have hrel : ∀ w' : Vec n K,
      (quadLine (info B k) r i • dotADfY B k r) w' * quad (B.vec (!k)) w' +
      coeffQuadBY B k i r w' * quad (member B k r) w' = 0 := fun w' => by
    have hev := congrArg (MvPolynomial.eval w') hPrem0
    simpa only [P_rem, P_df, map_add, map_mul, MvPolynomial.eval_C, eval_linPoly, eval_norm,
      map_zero, LinearMap.smul_apply, smul_eq_mul] using hev
  -- Pick any nonzero linear functional `L₀` not annihilating some `w*` with `dotADfY B k r w* ≠ 0`,
  -- or directly reuse `no_quad_linear_relation_hyperplane` on a hyperplane `ker L₀` containing `w*`:
  obtain ⟨wstar, hwstar⟩ : ∃ wstar, dotADfY B k r wstar ≠ 0 := by
    by_contra! hz; exact hdot_ne (LinearMap.ext hz)
  have hne_dim : ∃ L₀ : Vec n K →ₗ[K] K, L₀ ≠ 0 ∧ L₀ wstar = 0 := by
    have hwne : wstar ≠ 0 := fun h0 => hwstar (by rw [h0, map_zero])
    obtain ⟨i0, hi0⟩ : ∃ i0 : Fin n, wstar i0 ≠ 0 := Function.ne_iff.mp hwne
    let j0 : Fin n := if i0 = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj0 : j0 ≠ i0 := by
      dsimp only [j0]; split_ifs with h0
      · subst h0; intro heq; have := congrArg Fin.val heq; simp at this
      · exact Ne.symm h0
    let L₀ : Vec n K →ₗ[K] K := LinearMap.proj j0 - (wstar j0 / wstar i0) • LinearMap.proj i0
    refine ⟨L₀, ?_, ?_⟩
    · intro h0
      have := LinearMap.congr_fun h0 (unitRows K j0)
      simp [L₀, unitRows, hj0] at this
    · simp [L₀, div_mul_cancel₀ _ hi0]
  obtain ⟨L₀, hL₀, hL₀w⟩ := hne_dim
  exact no_quad_linear_relation_hyperplane B k r h hn hL₀
    ⟨wstar, hL₀w, by simp [mul_ne_zero hi hwstar]⟩
    (fun w _ => hrel w)

/-- Helper: given 5 third-order proposals `P1..P5` whose nontrivial evolution kills `x1..x5 = 0`,
combine with a 6th pure 4th-order proposal to conclude `False` via `contra_of_P4Val_zero`. -/
lemma contra_of_five_killers (k : Bool) (i : H) (r : K)
    {b c_sym : Sym n K} {t : SymSlot n} (hn : 11 ≤ n) (hq : 0 < q)
    (h : Room A.mat ξ b c_sym t 5) (hf : Slice.Freedom p ξ)
    (hi : quadLine (info B k) r i ≠ 0)
    (hHy : ∀ y : K, HUniv B k y = 0)
    (P1 P2 P3 P4 P5 : Data K)
    (hkill : ∀ (x1 x2 x3 x4 x5 : K) (δ : Derivation ℚ K K),
      Evolves (info B k) δ (x1 • P1 + x2 • P2 + x3 • P3 + x4 • P4 + x5 • P5) →
      x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 ∧ x5 = 0) : False := by
  classical
  apply contra_of_P4Val_zero B k i r h hn hi
  intro w hw
  choose z hz using hw
  let u_pol : Fin n → Pol n q := fun l => (z l : Pol n q)
  have hpu : p ∘ u_pol = w := by ext l; simp [u_pol, hz]
  have hu_int : Integral u_pol := fun l => ⟨z l, rfl⟩
  obtain ⟨a1, ha1, ha1'⟩ := raw_data5 B k hn h P1
  obtain ⟨a2, ha2, ha2'⟩ := raw_data5 B k hn h P2
  obtain ⟨a3, ha3, ha3'⟩ := raw_data5 B k hn h P3
  obtain ⟨a4, ha4, ha4'⟩ := raw_data5 B k hn h P4
  obtain ⟨a5, ha5, ha5'⟩ := raw_data5 B k hn h P5
  let a6 : Pol n q → K := p ∘ B.V i u_pol 2
  have ha6 : a6 ∈ raw A := raw_fourth _ _ (by omega)
  have ha6' : readData B k a6 = 0 := by
    change extract k (reads B (p ∘ B.V i u_pol 2)) = 0
    rw [fourth_zero B i u_pol hu_int]; rfl
  let L_set := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
  obtain ⟨O, ho, hs⟩ := h.control hq hf (fun f : ↥L_set => f.val)
  obtain ⟨x1, x2, x3, x4, x5, x6, hnz, hm⟩ :=
    six_comb O ho ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩ ⟨a5, ha5⟩ ⟨a6, ha6⟩
  obtain ⟨δ, hi_δ, hδ⟩ := hs _ hm
  let v_tot := x1 • a1 + x2 • a2 + x3 • a3 + x4 • a4 + x5 • a5 + x6 • a6
  have hread (a b : Quadratic.I) : δ (B.omegaForm a b) = reads B v_tot a b :=
    atSymbol_field (F := brackets B) (v := v_tot) δ hi_δ
      (fun f hm' => hδ ⟨f, Finset.mem_union_left _ hm'⟩) a b
  have hev : Evolves (info B k) δ (readData B k v_tot) := by
    rw [← extract_info]
    exact ⟨fun _ => hread _ _, fun _ _ => hread _ _, fun _ => hread _ _⟩
  have hv_data : readData B k v_tot =
      x1 • P1 + x2 • P2 + x3 • P3 + x4 • P4 + x5 • P5 := by
    simp only [v_tot, map_add, map_smul, ha1', ha2', ha3', ha4', ha5', ha6', smul_zero, add_zero]
  rw [hv_data] at hev
  obtain ⟨hx1, hx2, hx3, hx4, hx5⟩ := hkill x1 x2 x3 x4 x5 δ hev
  subst hx1 hx2 hx3 hx4 hx5
  have hx6 : x6 ≠ 0 := by simpa using hnz
  have hv_eq : v_tot = x6 • a6 := by simp [v_tot]
  have hω0 (a b : Quadratic.I) : δ (B.omegaForm a b) = 0 := by
    rw [hread, hv_eq]
    change Pencil.atSymbol ξ (brackets B a b) (x6 • a6) = 0
    rw [map_smul, smul_eq_mul]
    have h0 : reads B (p ∘ B.V i u_pol 2) a b = 0 := by
      rw [fourth_zero B i u_pol hu_int]; rfl
    simpa [reads, a6] using mul_eq_zero_of_right x6 h0
  have hnest (a b c : Quadratic.I) :
      δ (eval₂Hom p ξ (nest B a b c)) =
        0 * eval₂Hom p ξ (dx (B.V i u_pol 2) (nest B a b c)) +
        x6 * eval₂Hom p ξ (dx (B.V i u_pol 2) (nest B a b c)) := by
    rw [zero_mul, zero_add, atSymbol_field (F := nest B a) (v := v_tot) δ hi_δ
      (fun f hm' => hδ ⟨f, Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hm'⟩)⟩) b c,
      hv_eq, map_smul, smul_eq_mul, Pencil.atSymbol_push]
  have hP_int (m : ℤ) : Polynomial.eval (m : K) (P4Poly B k i w) = 0 := by
    rw [eval_P4Poly]
    have hdH := congrArg δ (hHy (m : K))
    rw [map_zero, deriv_HUniv_fourth2 B k i (m : K) u_pol u_pol hu_int hu_int 0 x6 δ
      (by simp) hω0 hnest, hpu, zero_mul, zero_add] at hdH
    have hxs : p A.scale * x6 ≠ 0 := mul_ne_zero A.unit hx6
    rw [← mul_assoc] at hdH
    exact (mul_eq_zero.mp hdH).resolve_left hxs
  have hP0 : P4Poly B k i w = 0 := poly_eq_zero_of_eval_int hP_int
  simpa only [eval_P4Poly, Polynomial.eval_zero] using congrArg (Polynomial.eval r) hP0

/-! ### 3. Linear Independence Helpers for Case 3 (Strictly Planar) -/

private lemma independent_products_at {P Q : K[X]} {y0 : K}
    (hP : Polynomial.eval y0 P ≠ 0) (hQ0 : Polynomial.eval y0 Q = 0) (hQne : Q ≠ 0)
    {x1 x2 x3 : K}
    (h : ∀ m : ℤ,
      x1 * (Polynomial.eval (m : K) P) ^ 2 +
      x2 * Polynomial.eval (m : K) P * Polynomial.eval (m : K) Q +
      x3 * (Polynomial.eval (m : K) Q) ^ 2 = 0) :
    x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
  let R : K[X] := Polynomial.C x1 * P ^ 2 + Polynomial.C x2 * P * Q + Polynomial.C x3 * Q ^ 2
  have hR0 : R = 0 := poly_eq_zero_of_eval_int fun m => by
    simpa [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C] using h m
  have hx1 : x1 = 0 := by
    have hev := congrArg (Polynomial.eval y0) hR0
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_zero, hQ0, mul_zero, zero_pow two_ne_zero, add_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right (pow_ne_zero 2 hP)
  subst hx1
  simp only [R, map_zero, zero_mul, zero_add] at hR0
  have hfac : Q * (Polynomial.C x2 * P + Polynomial.C x3 * Q) = 0 := by
    linear_combination hR0
  have hlin : Polynomial.C x2 * P + Polynomial.C x3 * Q = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hQne
  have hx2 : x2 = 0 := by
    have hev := congrArg (Polynomial.eval y0) hlin
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_zero,
      hQ0, mul_zero, add_zero] at hev
    exact (mul_eq_zero.mp hev).resolve_right hP
  subst hx2
  simp only [map_zero, zero_mul, zero_add] at hlin
  have hx3 : x3 = 0 := by
    rcases mul_eq_zero.mp hlin with hC | hQ
    · exact Polynomial.C_eq_zero.mp hC
    · exact (hQne hQ).elim
  exact ⟨rfl, rfl, hx3⟩

private lemma deriv_det3Vec_a (δ : Derivation ℚ K K) {a b c da : H → K}
    (ha : ∀ i, δ (a i) = da i) (hb : ∀ i, δ (b i) = 0) (hc : ∀ i, δ (c i) = 0) :
    δ (det3Vec a b c) = pairing (cross3 b c) da := by
  simp only [det3Vec, pairing, cross3, nxt, prv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul, ha, hb, hc, mul_zero, zero_add]
  ring

private lemma join_comp_fstCol {α : Type} (a b : Cut → α) :
    Quadratic.join a b ∘ fstCol = a := funext fun i => by fin_cases i <;> rfl

private lemma join_comp_sndCol {α : Type} (a b : Cut → α) :
    Quadratic.join a b ∘ sndCol = b := funext fun i => by fin_cases i <;> rfl

private lemma finrank_frame_space_symm {d : ℕ} {A : Adapter p ν} (B : Board A ξ d) (k : Bool) :
    B.F.space (B.vec k) (B.vec (!k)) = B.F.space (B.vec false) (B.vec true) := by
  cases k
  · rfl
  · ext w
    simp only [Frame.space, LinearMap.mem_range]
    constructor <;> rintro ⟨x, rfl⟩
    · refine ⟨Quadratic.join (x ∘ sndCol) (x ∘ fstCol), ?_⟩
      rw [Frame.levels, Frame.levels, join_comp_fstCol, join_comp_sndCol]
      exact add_comm _ _
    · refine ⟨Quadratic.join (x ∘ sndCol) (x ∘ fstCol), ?_⟩
      rw [Frame.levels, Frame.levels, join_comp_fstCol, join_comp_sndCol]
      exact add_comm _ _

omit [CharZero K] in
/-- If `a₀, a₁, a₂ : H → K` are not collinear (`∃ 2×2` nonzero minor), then the 4 vectors
`(a₀, 0), (a₁, -a₀), (a₂, -a₁), (0, -a₂) ∈ (H → K) × (H → K)` span a subspace of dimension `≥ 3`. -/
private lemma dim_shift_ge_three {a0 a1 a2 : H → K}
    (hnc : (∃ i j, a0 i * a1 j - a0 j * a1 i ≠ 0) ∨
           (∃ i j, a0 i * a2 j - a0 j * a2 i ≠ 0) ∨
           (∃ i j, a1 i * a2 j - a1 j * a2 i ≠ 0)) :
    let v0 : (H → K) × (H → K) := (a0, 0)
    let v1 : (H → K) × (H → K) := (a1, -a0)
    let v2 : (H → K) × (H → K) := (a2, -a1)
    let v3 : (H → K) × (H → K) := (0, -a2)
    3 ≤ finrank K (Submodule.span K ({v0, v1, v2, v3} : Set ((H → K) × (H → K)))) := by
  intro v0 v1 v2 v3
  set V := Submodule.span K ({v0, v1, v2, v3} : Set ((H → K) × (H → K)))
  by_contra! hle
  have hle2 : finrank K V ≤ 2 := by omega
  let π₁ : V →ₗ[K] (H → K) := (LinearMap.fst K (H → K) (H → K)).comp V.subtype
  have hv0 : v0 ∈ V := Submodule.subset_span (by simp)
  have hv1 : v1 ∈ V := Submodule.subset_span (by simp)
  have hv2 : v2 ∈ V := Submodule.subset_span (by simp)
  have hv3 : v3 ∈ V := Submodule.subset_span (by simp)
  have ha0_mem : a0 ∈ range π₁ := ⟨⟨v0, hv0⟩, rfl⟩
  have ha1_mem : a1 ∈ range π₁ := ⟨⟨v1, hv1⟩, rfl⟩
  have ha2_mem : a2 ∈ range π₁ := ⟨⟨v2, hv2⟩, rfl⟩
  have hrk2 : 2 ≤ finrank K (range π₁) := by
    have h2ind (u w : H → K) (hu : u ∈ range π₁) (hw : w ∈ range π₁)
        (hdet : ∃ i j, u i * w j - u j * w i ≠ 0) : 2 ≤ finrank K (range π₁) := by
      obtain ⟨i, j, hij⟩ := hdet
      let φ : (Fin 2 → K) →ₗ[K] range π₁ :=
        Fintype.linearCombination K ![⟨u, hu⟩, ⟨w, hw⟩]
      have hinj : Function.Injective φ := by
        rw [injective_iff_map_eq_zero]
        intro c hc
        have hci : c 0 * u i + c 1 * w i = 0 := by
          have := congrFun (congrArg Subtype.val hc) i
          simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_two] using this
        have hcj : c 0 * u j + c 1 * w j = 0 := by
          have := congrFun (congrArg Subtype.val hc) j
          simpa [φ, Fintype.linearCombination_apply, Fin.sum_univ_two] using this
        have hc0 : c 0 = 0 := by
          have : c 0 * (u i * w j - u j * w i) = 0 := by linear_combination w j * hci - w i * hcj
          exact (mul_eq_zero.mp this).resolve_right hij
        have hc1 : c 1 = 0 := by
          have : c 1 * (u i * w j - u j * w i) = 0 := by linear_combination u i * hcj - u j * hci
          exact (mul_eq_zero.mp this).resolve_right hij
        funext m; fin_cases m <;> assumption
      have := finrank_le_finrank_of_injective hinj
      simpa [finrank_pi, Fintype.card_fin] using this
    rcases hnc with h01 | h02 | h12
    · exact h2ind a0 a1 ha0_mem ha1_mem h01
    · exact h2ind a0 a2 ha0_mem ha2_mem h02
    · exact h2ind a1 a2 ha1_mem ha2_mem h12
  have hker0 : finrank K (LinearMap.ker π₁) = 0 := by
    have := π₁.finrank_range_add_finrank_ker
    omega
  have hinj : Function.Injective π₁ :=
    LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hker0)
  have hv3_zero : (⟨v3, hv3⟩ : V) = 0 := hinj (by simp [π₁, v3])
  have ha2_zero : a2 = 0 := neg_eq_zero.mp (congrArg (fun x : V => x.val.2) hv3_zero)
  have hv2_zero : (⟨v2, hv2⟩ : V) = 0 := hinj (by simp [π₁, v2, ha2_zero])
  have ha1_zero : a1 = 0 := neg_eq_zero.mp (congrArg (fun x : V => x.val.2) hv2_zero)
  rcases hnc with ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, j, h⟩ <;> simp [ha1_zero, ha2_zero] at h

/-- Using `five5` (`5 ≤ finrank (B.F.space)`), in the non-collinear case there exist `wstar` and
`y₁` with `dotADfY B k r wstar = 0`, `dotADfY B k y₁ wstar ≠ 0`, and `quadLine (info B k) y₁ i_r ≠ 0`. -/
private lemma exists_nonprop_dotADfY (k : Bool) (i_r : H) (r : K)
    {b c_sym : Sym n K} {t : SymSlot n} (hn : 11 ≤ n) (h : Room A.mat ξ b c_sym t 5)
    (hi_r : quadLine (info B k) r i_r ≠ 0)
    (hnc : (∃ i j, (info B k).1 i * axial (info B k).2.1 j - (info B k).1 j * axial (info B k).2.1 i ≠ 0) ∨
           (∃ i j, (info B k).1 i * (info B k).2.2 j - (info B k).1 j * (info B k).2.2 i ≠ 0) ∨
           (∃ i j, axial (info B k).2.1 i * (info B k).2.2 j - axial (info B k).2.1 j * (info B k).2.2 i ≠ 0)) :
    ∃ (wstar : Vec n K) (y₁ : K),
      dotADfY B k r wstar = 0 ∧ dotADfY B k y₁ wstar ≠ 0 ∧ quadLine (info B k) y₁ i_r ≠ 0 := by
  let U : Data K := info B k
  let Emap : ((H → K) × (H → K)) →ₗ[K] Vec n K := {
    toFun := fun p => Fintype.linearCombination K (B.F.gradients (B.vec k) (B.vec (!k)))
      (Quadratic.join p.1 p.2)
    map_add' := fun p q => by
      rw [← map_add]; congr 1
      ext i; fin_cases i <;> rfl
    map_smul' := fun s p => by
      rw [← map_smul]; congr 1
      ext i; fin_cases i <;> rfl
  }
  have hE_dot (p1 p2 : H → K) (x : Vec n K) :
      Emap (p1, p2) ⬝ᵥ x =
        (∑ m : H, p1 m * projection B.F (B.vec k) x m) +
        (∑ m : H, p2 m * projection B.F (B.vec (!k)) x m) := by
    have hlev : Emap (p1, p2) =
        Adapter.contract (B.F.combine p1) (B.vec k) +
        Adapter.contract (B.F.combine p2) (B.vec (!k)) := by
      change Fintype.linearCombination K (B.F.gradients (B.vec k) (B.vec (!k)))
          (Quadratic.join p1 p2) = _
      rw [Frame.levels, join_comp_fstCol, join_comp_sndCol]
    rw [hlev, add_dotProduct]
    have hpart (b' : Sym n K) (q : H → K) :
        Adapter.contract (B.F.combine q) b' ⬝ᵥ x = ∑ m : H, q m * projection B.F b' x m := by
      change Adapter.vary b' (∑ m : H, q m • B.F.u m) ⬝ᵥ x = _
      rw [map_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_smul, smul_dotProduct, smul_eq_mul]; rfl
    rw [hpart, hpart]
  have hE_L (y : K) (x : Vec n K) :
      dotADfY B k y x = Emap (quadLine U y, (-y) • quadLine U y) ⬝ᵥ x := by
    rw [hE_dot]
    simp only [dotADfY, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.proj_apply, smul_eq_mul, proj_member_eq, Pi.smul_apply, U]
    simp only [Fin.sum_univ_three]; ring
  have hE_range : range Emap = B.F.space (B.vec k) (B.vec (!k)) := by
    ext x
    simp only [LinearMap.mem_range, Frame.space, Emap, LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · rintro ⟨⟨p1, p2⟩, rfl⟩; exact ⟨Quadratic.join p1 p2, rfl⟩
    · rintro ⟨z, rfl⟩
      refine ⟨(z ∘ fstCol, z ∘ sndCol), ?_⟩
      congr 1; ext i; fin_cases i <;> rfl
  have hE_rk : 5 ≤ finrank K (range Emap) := by
    rw [hE_range, finrank_frame_space_symm B k]
    exact five5 B.F (Many.change_basis B h) hn
  have hE_ker : finrank K (LinearMap.ker Emap) ≤ 1 := by
    have hr := Emap.finrank_range_add_finrank_ker
    have hd : finrank K ((H → K) × (H → K)) = 6 := by
      rw [finrank_prod, finrank_pi, Fintype.card_fin]
    omega
  let v0 : (H → K) × (H → K) := (U.1, 0)
  let v1 : (H → K) × (H → K) := (axial U.2.1, -U.1)
  let v2 : (H → K) × (H → K) := (U.2.2, -axial U.2.1)
  let v3 : (H → K) × (H → K) := (0, -U.2.2)
  let V := Submodule.span K ({v0, v1, v2, v3} : Set ((H → K) × (H → K)))
  have hV3 : 3 ≤ finrank K V := dim_shift_ge_three hnc
  have hEV2 : 2 ≤ finrank K (V.map Emap) := by
    let fV : V →ₗ[K] Vec n K := Emap.comp V.subtype
    have hr := fV.finrank_range_add_finrank_ker
    have hker_le : finrank K (LinearMap.ker fV) ≤ finrank K (LinearMap.ker Emap) := by
      let emb : LinearMap.ker fV →ₗ[K] LinearMap.ker Emap :=
        (V.subtype.comp (LinearMap.ker fV).subtype).codRestrict (LinearMap.ker Emap)
          (fun z => z.2)
      have hinj : Function.Injective emb := fun a b hab =>
        Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker Emap => z.val) hab))
      exact finrank_le_finrank_of_injective hinj
    have hrng : range fV = V.map Emap := by
      ext x; simp [fV, Submodule.mem_map]
    rw [hrng] at hr
    omega
  let gr : Vec n K := Emap (quadLine U r, (-r) • quadLine U r)
  have hnot_in_line : ¬ (Emap v0 ∈ K ∙ gr ∧ Emap v1 ∈ K ∙ gr ∧ Emap v2 ∈ K ∙ gr ∧ Emap v3 ∈ K ∙ gr) := by
    intro ⟨h0, h1, h2, h3⟩
    have hsub : V.map Emap ≤ K ∙ gr := by
      rintro _ ⟨z, hz, rfl⟩
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun s _ _ ha => by rw [map_smul]; exact Submodule.smul_mem _ s ha) hz
      intro z hz
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
      · exact h3
    have hle := Submodule.finrank_mono hsub
    have hline : finrank K (K ∙ gr) ≤ 1 := by
      have h1 := (LinearMap.toSpanSingleton K (Vec n K) gr).finrank_range_le
      rw [LinearMap.range_toSpanSingleton, finrank_self] at h1
      exact h1
    omega
  have hwstar_ex : ∃ wstar : Vec n K, gr ⬝ᵥ wstar = 0 ∧
      (Emap v0 ⬝ᵥ wstar ≠ 0 ∨ Emap v1 ⬝ᵥ wstar ≠ 0 ∨
        Emap v2 ⬝ᵥ wstar ≠ 0 ∨ Emap v3 ⬝ᵥ wstar ≠ 0) := by
    have hex_not (g : Vec n K) (hg : g ∉ K ∙ gr) :
        ∃ wstar : Vec n K, gr ⬝ᵥ wstar = 0 ∧ g ⬝ᵥ wstar ≠ 0 := by
      obtain ⟨L, hLg, hLgr⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hg inferInstance
      let wstar : Vec n K := fun idx => L (unitRows K idx)
      have hdot (x : Vec n K) : x ⬝ᵥ wstar = L x := by
        have hsum : ∑ idx : Fin n, x idx • unitRows K idx = x := by
          ext j; simp [unitRows, Finset.sum_apply, Pi.single_apply, mul_ite]
        conv_rhs => rw [← hsum, map_sum]
        simp only [dotProduct, map_smul, smul_eq_mul, wstar]
      refine ⟨wstar, ?_, ?_⟩
      · rw [hdot]
        have hmem : L gr ∈ (K ∙ gr).map L := ⟨gr, Submodule.mem_span_singleton_self gr, rfl⟩
        rwa [hLgr, Submodule.mem_bot] at hmem
      · rwa [hdot]
    by_cases h0 : Emap v0 ∈ K ∙ gr
    · by_cases h1 : Emap v1 ∈ K ∙ gr
      · by_cases h2 : Emap v2 ∈ K ∙ gr
        · have h3 : Emap v3 ∉ K ∙ gr := fun h3 => hnot_in_line ⟨h0, h1, h2, h3⟩
          obtain ⟨w, hw1, hw2⟩ := hex_not _ h3
          exact ⟨w, hw1, Or.inr (Or.inr (Or.inr hw2))⟩
        · obtain ⟨w, hw1, hw2⟩ := hex_not _ h2
          exact ⟨w, hw1, Or.inr (Or.inr (Or.inl hw2))⟩
      · obtain ⟨w, hw1, hw2⟩ := hex_not _ h1
        exact ⟨w, hw1, Or.inr (Or.inl hw2)⟩
    · obtain ⟨w, hw1, hw2⟩ := hex_not _ h0
      exact ⟨w, hw1, Or.inl hw2⟩
  obtain ⟨wstar, hwstar_gr, hwstar_vj⟩ := hwstar_ex
  have hLr_wstar : dotADfY B k r wstar = 0 := by rw [hE_L]; exact hwstar_gr
  let PL : K[X] :=
    Polynomial.C (Emap v0 ⬝ᵥ wstar) +
    Polynomial.X * Polynomial.C (Emap v1 ⬝ᵥ wstar) +
    Polynomial.X ^ 2 * Polynomial.C (Emap v2 ⬝ᵥ wstar) +
    Polynomial.X ^ 3 * Polynomial.C (Emap v3 ⬝ᵥ wstar)
  have hPL_eval (y : K) : Polynomial.eval y PL = dotADfY B k y wstar := by
    rw [hE_L]
    have hvec : (quadLine U y, (-y) • quadLine U y) =
        v0 + y • v1 + y ^ 2 • v2 + y ^ 3 • v3 := by
      refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
      · simp only [v0, v1, v2, v3, quadLine, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
      · simp only [v0, v1, v2, v3, quadLine, Prod.snd_add, Prod.smul_snd, Pi.add_apply,
          Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; ring
    rw [hvec, map_add, map_add, map_add, map_smul, map_smul, map_smul,
      add_dotProduct, add_dotProduct, add_dotProduct, smul_dotProduct, smul_dotProduct,
      smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    simp only [PL, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPL_ne : PL ≠ 0 := by
    intro h0
    have c0 : Emap v0 ⬝ᵥ wstar = 0 := by
      have := congrArg (fun Q : K[X] => Q.coeff 0) h0
      simpa [PL, Polynomial.coeff_X_pow] using this
    have c1 : Emap v1 ⬝ᵥ wstar = 0 := by
      have := congrArg (fun Q : K[X] => Q.coeff 1) h0
      simpa [PL, Polynomial.coeff_X_pow] using this
    have c2 : Emap v2 ⬝ᵥ wstar = 0 := by
      have := congrArg (fun Q : K[X] => Q.coeff 2) h0
      simpa [PL, Polynomial.coeff_X_pow] using this
    have c3 : Emap v3 ⬝ᵥ wstar = 0 := by
      have := congrArg (fun Q : K[X] => Q.coeff 3) h0
      simpa [PL, Polynomial.coeff_X_pow] using this
    rcases hwstar_vj with h' | h' | h' | h'
    · exact h' c0
    · exact h' c1
    · exact h' c2
    · exact h' c3
  let Pa : K[X] :=
    Polynomial.C (U.1 i_r) + Polynomial.X * Polynomial.C (axial U.2.1 i_r) +
      Polynomial.X ^ 2 * Polynomial.C (U.2.2 i_r)
  have hPa_eval (y : K) : Polynomial.eval y Pa = quadLine U y i_r := by
    simp only [Pa, quadLine, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
  have hPa_ne : Pa ≠ 0 := fun h0 => hi_r (by
    rw [← hPa_eval]; simpa using congrArg (Polynomial.eval r) h0)
  have hprod_ne : Pa * PL ≠ 0 := mul_ne_zero hPa_ne hPL_ne
  have hy1_ex : ∃ m : ℤ, Polynomial.eval (m : K) (Pa * PL) ≠ 0 := by
    by_contra! hall
    exact hprod_ne (poly_eq_zero_of_eval_int hall)
  obtain ⟨m1, hm1⟩ := hy1_ex
  rw [Polynomial.eval_mul, hPa_eval, hPL_eval] at hm1
  exact ⟨wstar, (m1 : K), hLr_wstar, (mul_ne_zero_iff.mp hm1).2, (mul_ne_zero_iff.mp hm1).1⟩

/-- **Unconditional Moving-Ratio Exclusion (M1) at `loss = 5` (`11 ≤ n, 0 < q`, covering `11 → 67`)**:
no varying-ratio `Mixed.Direction` can occur under `Many.Room A.mat ξ b c t 5`. -/
theorem no_moving_loss5 (k : Bool) (r : K) {b c_sym : Sym n K} {t : SymSlot n}
    (hn : 11 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c_sym t 5) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (column B k) (column B (!k)) u r)
    (hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (column B k) (column B (!k))) i ≠ 0) : False := by
  classical
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, hEv⟩ := hamilton hd hj (he k) (he (!k))
  let U : Data K := info B k
  have hid : Coupled.Identity U := fun y => by
    simpa only [U, info, read_axis anti, test_axis anti] using continuum hd hEv (he (!k)) hh y
  have hHy : ∀ y : K, HUniv B k y = 0 := HUniv_eq_zero B k r hj hd hh
  obtain ⟨i_r, hi_r'⟩ := hh
  have hi_r : quadLine U r i_r ≠ 0 := by
    have hay : atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
        (column B k) (column B (!k))) = quadLine U r := by
      simpa only [U, info] using read_axis anti r
    rwa [hay] at hi_r'
  -- CASE 1: `Coupled.compute U` is surjective (`dim span = 3`)
  by_cases hsurj : Function.Surjective (Coupled.compute U)
  · obtain ⟨a, ha⟩ := hsurj ![1, 0, 0]
    obtain ⟨b, hb⟩ := hsurj ![0, 1, 0]
    obtain ⟨c, hc⟩ := hsurj ![0, 0, 1]
    have hp (s : K) : pairing a (quadLine U s) = 1 ∧ pairing b (quadLine U s) = s ∧
        pairing c (quadLine U s) = s ^ 2 := by
      have he' (v : H → K) : pairing v (quadLine U s) =
          Coupled.compute U v 0 + s * Coupled.compute U v 1 + s ^ 2 * Coupled.compute U v 2 := by
        simp [Coupled.compute, pairing, quadLine]; ring
      rw [he', he', he', ha, hb, hc]; simp
    apply contra_of_five_killers B k i_r r hn hq h hf hi_r hHy
      (couple a a) (couple a b) (couple a c) (couple b c) (couple c c)
    intro x1 x2 x3 x4 x5 δ hv
    have hev (s : K) (hs : δ s = 0) :
        x1 + x2 * s + x3 * s ^ 2 + x4 * s ^ 3 + x5 * s ^ 4 = 0 := by
      have hq' (j : H) : δ (quadLine U s j) = 0 := by
        rw [hv.line, hs]
        simp only [line_add, line_scale, couple_zero, mul_zero, add_zero, zero_mul]
      have htf := test_field hv hq'
      rw [hid s, map_zero] at htf
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, test_add, test_scale,
        couple_test, (hp s).1, (hp s).2.1, (hp s).2.2] at htf
      linear_combination -htf / 2
    have h2 : δ (2 : K) = 0 := by rw [← one_add_one_eq_two]; simp
    have h0 := hev 0 (by simp)
    have h1 := hev 1 (by simp)
    have hm1 := hev (-1) (by simp)
    have hp2 := hev 2 h2
    have hm2 := hev (-2) (by rw [map_neg, h2, neg_zero])
    exact ⟨by simpa using h0,
      by linear_combination (4 * (h1 - hm1) - (hp2 - hm2) / 2) / 6,
      by linear_combination (4 * (h1 + hm1) - (hp2 + hm2) / 4 - 15 * h0 / 2) / 6,
      by linear_combination ((hp2 - hm2) / 2 - (h1 - hm1)) / 6,
      by linear_combination ((hp2 + hm2) / 4 - (h1 + hm1) + 3 * h0 / 2) / 6⟩
  -- NOT surjective: all three vectors lie in a common 2-plane (`v ≠ 0`)
  have hni : ¬ Function.Injective (Coupled.compute U) :=
    mt LinearMap.injective_iff_surjective.mp hsurj
  rw [injective_iff_map_eq_zero] at hni
  push Not at hni
  obtain ⟨v, hv_comp, hvne⟩ := hni
  obtain ⟨m0, hm0⟩ := Function.ne_iff.mp hvne
  have hv1 : pairing v U.1 = 0 := congrFun hv_comp 0
  have hv2 : pairing v (axial U.2.1) = 0 := congrFun hv_comp 1
  have hv3 : pairing v U.2.2 = 0 := congrFun hv_comp 2
  have hdet0 : det3Vec U.1 (axial U.2.1) U.2.2 = 0 :=
    det3Vec_eq_zero_of_ortho hm0 hv1 hv2 hv3
  have hca (a' b' : H → K) (l : H) : axial (couple a' b').2.1 l = 0 := by
    simp only [couple, axial]; ring
  -- Split into CASE 2 (collinear) vs CASE 3 (strictly planar)
  by_cases hnc : (∃ i j, U.1 i * axial U.2.1 j - U.1 j * axial U.2.1 i ≠ 0) ∨
                 (∃ i j, U.1 i * U.2.2 j - U.1 j * U.2.2 i ≠ 0) ∨
                 (∃ i j, axial U.2.1 i * U.2.2 j - axial U.2.1 j * U.2.2 i ≠ 0)
  · -- CASE 3: Strictly planar (`dim span = 2`)
    -- Build 2 linearly independent polynomials `P_pol, Q_pol` from a nonzero 2×2 minor
    have hPQ_ex : ∃ (u1 u2 : H → K) (y0 : K),
        pairing u1 (quadLine U y0) ≠ 0 ∧
        pairing u2 (quadLine U y0) = 0 ∧
        (∃ s : K, pairing u2 (quadLine U s) ≠ 0) := by
      have hfrom2 (i1 i2 : H) (hneq : ∃ s1 s2 : K,
          quadLine U s1 i1 * quadLine U s2 i2 - quadLine U s2 i1 * quadLine U s1 i2 ≠ 0) :
          ∃ (u1 u2 : H → K) (y0 : K),
            pairing u1 (quadLine U y0) ≠ 0 ∧
            pairing u2 (quadLine U y0) = 0 ∧
            (∃ s : K, pairing u2 (quadLine U s) ≠ 0) := by
        obtain ⟨s1, s2, hs12⟩ := hneq
        have hp_ne : quadLine U s1 i1 ≠ 0 ∨ quadLine U s2 i1 ≠ 0 := by
          by_contra! hz; apply hs12; rw [hz.1, hz.2]; ring
        have hpair_comb (a b : K) (z : H → K) :
            pairing (a • Mixed.unit i2 - b • Mixed.unit i1) z = a * z i2 - b * z i1 := by
          have h1 : pairing (a • Mixed.unit i2 - b • Mixed.unit i1) z =
              a * pairing (Mixed.unit i2) z - b * pairing (Mixed.unit i1) z := by
            simp only [pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
          rw [h1, pairing_unit, pairing_unit]
        rcases hp_ne with h1 | h2
        · refine ⟨Mixed.unit i1, quadLine U s1 i1 • Mixed.unit i2 - quadLine U s1 i2 • Mixed.unit i1,
            s1, ?_, ?_, ⟨s2, ?_⟩⟩
          · rwa [pairing_unit]
          · rw [hpair_comb]; ring
          · rw [hpair_comb]; intro h0; apply hs12; linear_combination h0
        · refine ⟨Mixed.unit i1, quadLine U s2 i1 • Mixed.unit i2 - quadLine U s2 i2 • Mixed.unit i1,
            s2, ?_, ?_, ⟨s1, ?_⟩⟩
          · rwa [pairing_unit]
          · rw [hpair_comb]; ring
          · rw [hpair_comb]; intro h0; apply hs12; linear_combination -h0
      have hdet_eval (i1 i2 : H) (h0 : ∀ s1 s2 : K,
          quadLine U s1 i1 * quadLine U s2 i2 - quadLine U s2 i1 * quadLine U s1 i2 = 0) :
          (U.1 i1 * axial U.2.1 i2 - U.1 i2 * axial U.2.1 i1 = 0) ∧
          (U.1 i1 * U.2.2 i2 - U.1 i2 * U.2.2 i1 = 0) ∧
          (axial U.2.1 i1 * U.2.2 i2 - axial U.2.1 i2 * U.2.2 i1 = 0) := by
        have h01 := h0 0 1
        have h0m1 := h0 0 (-1)
        have h1m1 := h0 1 (-1)
        simp only [quadLine, zero_mul, zero_pow two_ne_zero, add_zero, one_mul, one_pow,
          neg_one_mul, neg_sq] at h01 h0m1 h1m1
        exact ⟨by linear_combination (h01 - h0m1) / 2,
          by linear_combination (h01 + h0m1) / 2,
          by linear_combination h1m1 / 2 + (h01 - h0m1) / 2⟩
      rcases hnc with ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩ | ⟨i1, i2, h⟩
      · exact hfrom2 i1 i2 (by by_contra! hz; exact h (hdet_eval i1 i2 hz).1)
      · exact hfrom2 i1 i2 (by by_contra! hz; exact h (hdet_eval i1 i2 hz).2.1)
      · exact hfrom2 i1 i2 (by by_contra! hz; exact h (hdet_eval i1 i2 hz).2.2)
    obtain ⟨u1, u2, y0, hu1_y0, hu2_y0, ⟨s_ne, hu2_ne⟩⟩ := hPQ_ex
    let P_pol : K[X] :=
      Polynomial.C (pairing u1 U.1) + Polynomial.X * Polynomial.C (pairing u1 (axial U.2.1)) +
        Polynomial.X ^ 2 * Polynomial.C (pairing u1 U.2.2)
    let Q_pol : K[X] :=
      Polynomial.C (pairing u2 U.1) + Polynomial.X * Polynomial.C (pairing u2 (axial U.2.1)) +
        Polynomial.X ^ 2 * Polynomial.C (pairing u2 U.2.2)
    have hP_eval (s : K) : Polynomial.eval s P_pol = pairing u1 (quadLine U s) := by
      simp [P_pol, pairing, quadLine]; ring
    have hQ_eval (s : K) : Polynomial.eval s Q_pol = pairing u2 (quadLine U s) := by
      simp [Q_pol, pairing, quadLine]; ring
    have hPy0 : Polynomial.eval y0 P_pol ≠ 0 := by rwa [hP_eval]
    have hQy0 : Polynomial.eval y0 Q_pol = 0 := by rwa [hQ_eval]
    have hQne : Q_pol ≠ 0 := fun h0 => hu2_ne (by
      rw [← hQ_eval]; simpa using congrArg (Polynomial.eval s_ne) h0)
    -- Build the plane-breaking proposal `P4`
    have hP4_ex : ∃ P4 : Data K,
        ∀ (x1 x2 x3 x4 : K) (δ : Derivation ℚ K K),
          Evolves U δ (x1 • couple u1 u1 + x2 • couple u1 u2 + x3 • couple u2 u2 + x4 • P4) →
          x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
      have hkill3 {x1 x2 x3 : K} {δ : Derivation ℚ K K}
          (hv : Evolves U δ (x1 • couple u1 u1 + x2 • couple u1 u2 + x3 • couple u2 u2)) :
          x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
        apply independent_products_at hPy0 hQy0 hQne
        intro m
        have hdm : δ (m : K) = 0 := by simp
        have ha (l : H) : δ (quadLine U (m : K) l) = 0 := by
          rw [hv.line, hdm]
          simp only [line_add, line_scale, couple_zero, mul_zero, add_zero, zero_mul]
        have htf := test_field hv ha
        rw [hid m, map_zero] at htf
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, test_add, test_scale,
          couple_test, ← hP_eval, ← hQ_eval] at htf
        linear_combination -htf / 2
      rcases hnc with ⟨i1, i2, h12⟩ | ⟨i1, i2, h12⟩ | ⟨i1, i2, h12⟩
      · refine ⟨(0, 0, Mixed.unit m0), fun x1 x2 x3 x4 δ hv => ?_⟩
        obtain ⟨k0, hk0⟩ := exists_cross3_ne_zero h12
        have hcm0 : cross3 U.1 (axial U.2.1) m0 ≠ 0 := fun hz => by
          have hprop := cross3_prop_of_ortho hv1 hv2 k0 m0
          rw [hz, zero_mul] at hprop; exact mul_ne_zero hk0 hm0 hprop.symm
        have hd1 (l : H) : δ (U.1 l) = 0 := by simp [hv.1, couple]
        have hd2 (l : H) : δ (axial U.2.1 l) = 0 := by
          rw [hv.ax]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add,
            axial_scale, hca, mul_zero, add_zero]; simp [axial]
        have hd3 (l : H) : δ (U.2.2 l) = x4 * Mixed.unit m0 l := by simp [hv.2.2, couple]
        have hdd := congrArg δ hdet0
        rw [map_zero, deriv_det3Vec_c δ hd1 hd2 hd3] at hdd
        have hpair : pairing (cross3 U.1 (axial U.2.1)) (fun l => x4 * Mixed.unit m0 l) =
            x4 * cross3 U.1 (axial U.2.1) m0 := by
          fin_cases m0 <;> simp [pairing, Mixed.unit] <;> ring
        rw [hpair] at hdd
        have hx4 : x4 = 0 := (mul_eq_zero.mp hdd).resolve_right hcm0
        subst hx4; simp only [zero_smul, add_zero] at hv
        exact ⟨(hkill3 hv).1, (hkill3 hv).2.1, (hkill3 hv).2.2, rfl⟩
      · refine ⟨(0, arrow (Mixed.unit m0), 0), fun x1 x2 x3 x4 δ hv => ?_⟩
        obtain ⟨k0, hk0⟩ := exists_cross3_ne_zero h12
        have hcm0 : cross3 U.1 U.2.2 m0 ≠ 0 := fun hz => by
          have hprop := cross3_prop_of_ortho hv1 hv3 k0 m0
          rw [hz, zero_mul] at hprop; exact mul_ne_zero hk0 hm0 hprop.symm
        have hd1 (l : H) : δ (U.1 l) = 0 := by simp [hv.1, couple]
        have hd2 (l : H) : δ (axial U.2.1 l) = x4 * Mixed.unit m0 l := by
          rw [hv.ax]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add,
            axial_scale, hca, axial_arrow, mul_zero, add_zero, zero_add]
        have hd3 (l : H) : δ (U.2.2 l) = 0 := by simp [hv.2.2, couple]
        have hdd := congrArg δ hdet0
        rw [map_zero, deriv_det3Vec_b δ hd1 hd2 hd3] at hdd
        have hpair : pairing (cross3 U.1 U.2.2) (fun l => x4 * Mixed.unit m0 l) =
            x4 * cross3 U.1 U.2.2 m0 := by
          fin_cases m0 <;> simp [pairing, Mixed.unit] <;> ring
        rw [hpair] at hdd
        have hx4 : x4 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hdd)).resolve_right hcm0
        subst hx4; simp only [zero_smul, add_zero] at hv
        exact ⟨(hkill3 hv).1, (hkill3 hv).2.1, (hkill3 hv).2.2, rfl⟩
      · refine ⟨Mixed.spike m0, fun x1 x2 x3 x4 δ hv => ?_⟩
        obtain ⟨k0, hk0⟩ := exists_cross3_ne_zero h12
        have hcm0 : cross3 (axial U.2.1) U.2.2 m0 ≠ 0 := fun hz => by
          have hprop := cross3_prop_of_ortho hv2 hv3 k0 m0
          rw [hz, zero_mul] at hprop; exact mul_ne_zero hk0 hm0 hprop.symm
        have hd1 (l : H) : δ (U.1 l) = x4 * Mixed.unit m0 l := by simp [hv.1, couple, Mixed.spike]
        have hd2 (l : H) : δ (axial U.2.1 l) = 0 := by
          rw [hv.ax]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add,
            axial_scale, hca, Mixed.spike, mul_zero, add_zero]; simp [axial]
        have hd3 (l : H) : δ (U.2.2 l) = 0 := by simp [hv.2.2, couple, Mixed.spike]
        have hdd := congrArg δ hdet0
        rw [map_zero, deriv_det3Vec_a δ hd1 hd2 hd3] at hdd
        have hpair : pairing (cross3 (axial U.2.1) U.2.2) (fun l => x4 * Mixed.unit m0 l) =
            x4 * cross3 (axial U.2.1) U.2.2 m0 := by
          fin_cases m0 <;> simp [pairing, Mixed.unit] <;> ring
        rw [hpair] at hdd
        have hx4 : x4 = 0 := (mul_eq_zero.mp hdd).resolve_right hcm0
        subst hx4; simp only [zero_smul, add_zero] at hv
        exact ⟨(hkill3 hv).1, (hkill3 hv).2.1, (hkill3 hv).2.2, rfl⟩
    obtain ⟨P4, hkill4⟩ := hP4_ex
    -- Pick a reference integral `w1` with `P4Val B k i_r r w1 ≠ 0`
    have hw1_ex : ∃ w1 : Vec n K, Integral w1 ∧ P4Val B k i_r r w1 ≠ 0 := by
      by_contra! hall
      exact contra_of_P4Val_zero B k i_r r h hn hi_r hall
    obtain ⟨w1, hw1_int, hw1_ne⟩ := hw1_ex
    choose z1 hz1 using hw1_int
    let u1_pol : Fin n → Pol n q := fun l => (z1 l : Pol n q)
    have hpu1 : p ∘ u1_pol = w1 := by ext l; simp [u1_pol, hz1]
    have hu1_int : Integral u1_pol := fun l => ⟨z1 l, rfl⟩
    -- For every integral `w` and every `y : K`, `P4Val(y, w) * P4Val(r, w1) = P4Val(y, w1) * P4Val(r, w)`
    have hprop_int : ∀ (w : Vec n K), Integral w → ∀ y : K,
        P4Val B k i_r y w * P4Val B k i_r r w1 = P4Val B k i_r y w1 * P4Val B k i_r r w := by
      intro w hw_int
      choose z2 hz2 using hw_int
      let u2_pol : Fin n → Pol n q := fun l => (z2 l : Pol n q)
      have hpu2 : p ∘ u2_pol = w := by ext l; simp [u2_pol, hz2]
      have hu2_int : Integral u2_pol := fun l => ⟨z2 l, rfl⟩
      obtain ⟨a1, ha1, ha1'⟩ := raw_data5 B k hn h (couple u1 u1)
      obtain ⟨a2, ha2, ha2'⟩ := raw_data5 B k hn h (couple u1 u2)
      obtain ⟨a3, ha3, ha3'⟩ := raw_data5 B k hn h (couple u2 u2)
      obtain ⟨a4, ha4, ha4'⟩ := raw_data5 B k hn h P4
      let a5 : Pol n q → K := p ∘ B.V i_r u1_pol 2
      let a6 : Pol n q → K := p ∘ B.V i_r u2_pol 2
      have ha5 : a5 ∈ raw A := raw_fourth _ _ (by omega)
      have ha6 : a6 ∈ raw A := raw_fourth _ _ (by omega)
      have ha5' : readData B k a5 = 0 := by
        change extract k (reads B (p ∘ B.V i_r u1_pol 2)) = 0
        rw [fourth_zero B i_r u1_pol hu1_int]; rfl
      have ha6' : readData B k a6 = 0 := by
        change extract k (reads B (p ∘ B.V i_r u2_pol 2)) = 0
        rw [fourth_zero B i_r u2_pol hu2_int]; rfl
      let L_set := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
      obtain ⟨O, ho, hs⟩ := h.control hq hf (fun f : ↥L_set => f.val)
      obtain ⟨x1, x2, x3, x4, x5, x6, hnz, hm⟩ :=
        six_comb O ho ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩ ⟨a5, ha5⟩ ⟨a6, ha6⟩
      obtain ⟨δ, hi_δ, hδ⟩ := hs _ hm
      let v_tot := x1 • a1 + x2 • a2 + x3 • a3 + x4 • a4 + x5 • a5 + x6 • a6
      have hread (a b : Quadratic.I) : δ (B.omegaForm a b) = reads B v_tot a b :=
        atSymbol_field (F := brackets B) (v := v_tot) δ hi_δ
          (fun f hm' => hδ ⟨f, Finset.mem_union_left _ hm'⟩) a b
      have hev : Evolves U δ (readData B k v_tot) := by
        change Evolves (info B k) δ (readData B k v_tot)
        rw [← extract_info]
        exact ⟨fun _ => hread _ _, fun _ _ => hread _ _, fun _ => hread _ _⟩
      have hv_data : readData B k v_tot =
          x1 • couple u1 u1 + x2 • couple u1 u2 + x3 • couple u2 u2 + x4 • P4 := by
        simp only [v_tot, map_add, map_smul, ha1', ha2', ha3', ha4', ha5', ha6', smul_zero, add_zero]
      rw [hv_data] at hev
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hkill4 x1 x2 x3 x4 δ hev
      subst hx1 hx2 hx3 hx4
      have hx56 : x5 ≠ 0 ∨ x6 ≠ 0 := by simpa using hnz
      have hv_eq : v_tot = x5 • a5 + x6 • a6 := by simp [v_tot]
      have hω0 (a b : Quadratic.I) : δ (B.omegaForm a b) = 0 := by
        rw [hread, hv_eq]
        change Pencil.atSymbol ξ (brackets B a b) (x5 • a5 + x6 • a6) = 0
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h01 : reads B (p ∘ B.V i_r u1_pol 2) a b = 0 := by
          rw [fourth_zero B i_r u1_pol hu1_int]; rfl
        have h02 : reads B (p ∘ B.V i_r u2_pol 2) a b = 0 := by
          rw [fourth_zero B i_r u2_pol hu2_int]; rfl
        change x5 * reads B (p ∘ B.V i_r u1_pol 2) a b +
          x6 * reads B (p ∘ B.V i_r u2_pol 2) a b = 0
        rw [h01, h02]; ring
      have hnest (a b c : Quadratic.I) :
          δ (eval₂Hom p ξ (nest B a b c)) =
            x5 * eval₂Hom p ξ (dx (B.V i_r u1_pol 2) (nest B a b c)) +
            x6 * eval₂Hom p ξ (dx (B.V i_r u2_pol 2) (nest B a b c)) := by
        rw [atSymbol_field (F := nest B a) (v := v_tot) δ hi_δ
          (fun f hm' => hδ ⟨f, Finset.mem_union_right _
            (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hm'⟩)⟩) b c,
          hv_eq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          Pencil.atSymbol_push, Pencil.atSymbol_push]
      let Qcomb : K[X] := Polynomial.C x5 * P4Poly B k i_r w1 + Polynomial.C x6 * P4Poly B k i_r w
      have hQ0 : Qcomb = 0 := poly_eq_zero_of_eval_int fun m => by
        simp only [Qcomb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, eval_P4Poly]
        have hdH := congrArg δ (hHy (m : K))
        rw [map_zero, deriv_HUniv_fourth2 B k i_r (m : K) u1_pol u2_pol hu1_int hu2_int x5 x6 δ
          (by simp) hω0 hnest, hpu1, hpu2] at hdH
        exact (mul_eq_zero.mp hdH).resolve_left A.unit
      have hcomb_y (y : K) : x5 * P4Val B k i_r y w1 + x6 * P4Val B k i_r y w = 0 := by
        simpa only [Qcomb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          eval_P4Poly, Polynomial.eval_zero] using congrArg (Polynomial.eval y) hQ0
      have hx6_ne : x6 ≠ 0 := by
        intro hx60
        have hx5 : x5 ≠ 0 := hx56.resolve_right (not_not.mpr hx60)
        have hr := hcomb_y r
        rw [hx60, zero_mul, add_zero] at hr
        exact mul_ne_zero hx5 hw1_ne hr
      intro y
      have hy' := hcomb_y y
      have hr' := hcomb_y r
      apply mul_left_cancel₀ hx6_ne
      linear_combination P4Val B k i_r r w1 * hy' - P4Val B k i_r y w1 * hr'
    -- Extend `P4Val(y, w) * P4Val(r, w1) = P4Val(y, w1) * P4Val(r, w)` to ALL `w : Vec n K`
    have hprop_all (y : K) (w : Vec n K) :
        P4Val B k i_r y w * P4Val B k i_r r w1 = P4Val B k i_r y w1 * P4Val B k i_r r w := by
      let polyP4 (s : K) : Poly n K :=
        linPoly (dotADfY B k s) *
          (MvPolynomial.C (quadLine U s i_r) * linPoly (dotADfY B k s) * normPoly (B.vec (!k)) +
            linPoly (coeffQuadBY B k i_r s) * normPoly (member B k s))
      have heval_poly (s : K) (x : Vec n K) : MvPolynomial.eval x (polyP4 s) = P4Val B k i_r s x := by
        simp [polyP4, P4Val, eval_linPoly, eval_norm, U]
      let diff : Poly n K :=
        polyP4 y * MvPolynomial.C (P4Val B k i_r r w1) -
          MvPolynomial.C (P4Val B k i_r y w1) * polyP4 r
      have hdiff0 : diff = 0 := by
        apply funext_set (fun _ => Set.range (fun z : ℤ => (z : K)))
          (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
        intro x hx
        have hI : Integral x := fun l => by
          obtain ⟨z, hz⟩ := hx l (Set.mem_univ _); exact ⟨z, hz.symm⟩
        simp only [diff, map_sub, map_mul, MvPolynomial.eval_C, heval_poly, map_zero, sub_eq_zero]
        exact hprop_int x hI y
      have hev := congrArg (MvPolynomial.eval w) hdiff0
      simp only [diff, map_sub, map_mul, MvPolynomial.eval_C, heval_poly, map_zero, sub_eq_zero] at hev
      exact hev
    obtain ⟨wstar, y₁, hLr_wstar, hLy1_wstar, hay1_ne⟩ :=
      exists_nonprop_dotADfY B k i_r r hn h hi_r hnc
    -- On `H₀ = ker (dotADfY B k r)`, `P4Val B k i_r y₁ w = 0` for all `w ∈ H₀`
    have hP4_H0 (w : Vec n K) (hw : dotADfY B k r w = 0) : P4Val B k i_r y₁ w = 0 := by
      have hp := hprop_all y₁ w
      have hr0 : P4Val B k i_r r w = 0 := by simp [P4Val, hw]
      rw [hr0, mul_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_right hw1_ne
    -- Cancel the linear factor `dotADfY B k y₁` on `H₀` via 4-point evaluation along `w + t • wstar`
    have hQ_H0 (w : Vec n K) (hw : dotADfY B k r w = 0) :
        (quadLine U y₁ i_r • dotADfY B k y₁) w * quad (B.vec (!k)) w +
          coeffQuadBY B k i_r y₁ w * quad (member B k y₁) w = 0 := by
      let L1 := quadLine U y₁ i_r • dotADfY B k y₁
      let L2 := coeffQuadBY B k i_r y₁
      let Qfun (x : Vec n K) : K := L1 x * quad (B.vec (!k)) x + L2 x * quad (member B k y₁) x
      have hQ_van (x : Vec n K) (hx0 : dotADfY B k r x = 0) (hx1 : dotADfY B k y₁ x ≠ 0) :
          Qfun x = 0 := by
        have hp := hP4_H0 x hx0
        simp only [P4Val] at hp
        have := (mul_eq_zero.mp hp).resolve_left hx1
        simpa only [Qfun, L1, L2, LinearMap.smul_apply, smul_eq_mul, U] using this
      let t0 : K := -(dotADfY B k y₁ w) / dotADfY B k y₁ wstar
      have hQt (s : K) (hs : s ≠ 0) : Qfun (w + (t0 + s) • wstar) = 0 := by
        apply hQ_van
        · simp [map_add, map_smul, hw, hLr_wstar]
        · simp only [map_add, map_smul, smul_eq_mul]
          have hlin : dotADfY B k y₁ w + (t0 + s) * dotADfY B k y₁ wstar =
              s * dotADfY B k y₁ wstar := by
            dsimp only [t0]; field_simp [hLy1_wstar]; ring
          rw [hlin]
          exact mul_ne_zero hs hLy1_wstar
      -- `t ↦ Qfun (w + t • wstar)` is cubic in `t`, vanishing at `t0 + 1, t0 + 2, t0 + 3, t0 + 4`
      have hcubic (s : K) :
          Qfun (w + s • wstar) =
            Qfun w +
            s * (L1 w * (2 * (w ⬝ᵥ Adapter.vary (B.vec (!k)) wstar)) + L1 wstar * quad (B.vec (!k)) w +
                 L2 w * (2 * (w ⬝ᵥ Adapter.vary (member B k y₁) wstar)) + L2 wstar * quad (member B k y₁) w) +
            s ^ 2 * (L1 w * quad (B.vec (!k)) wstar + L1 wstar * (2 * (w ⬝ᵥ Adapter.vary (B.vec (!k)) wstar)) +
                     L2 w * quad (member B k y₁) wstar + L2 wstar * (2 * (w ⬝ᵥ Adapter.vary (member B k y₁) wstar))) +
            s ^ 3 * (L1 wstar * quad (B.vec (!k)) wstar + L2 wstar * quad (member B k y₁) wstar) := by
        have hqexp (u : Sym n K) :
            quad u (w + s • wstar) = quad u w + s * (2 * (w ⬝ᵥ Adapter.vary u wstar)) + s ^ 2 * quad u wstar := by
          simp only [quad, map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
            dotProduct_smul, smul_eq_mul]
          rw [vary_dot_symm u wstar w]; ring
        simp only [Qfun, map_add, map_smul, smul_eq_mul, hqexp]; ring
      have h1 := hQt 1 one_ne_zero
      have h2 := hQt 2 two_ne_zero
      have h3 := hQt 3 (by norm_num)
      have h4 := hQt 4 (by norm_num)
      rw [hcubic] at h1 h2 h3 h4
      set c0 := Qfun w
      set c1 := L1 w * (2 * (w ⬝ᵥ Adapter.vary (B.vec (!k)) wstar)) + L1 wstar * quad (B.vec (!k)) w +
        L2 w * (2 * (w ⬝ᵥ Adapter.vary (member B k y₁) wstar)) + L2 wstar * quad (member B k y₁) w
      set c2 := L1 w * quad (B.vec (!k)) wstar + L1 wstar * (2 * (w ⬝ᵥ Adapter.vary (B.vec (!k)) wstar)) +
        L2 w * quad (member B k y₁) wstar + L2 wstar * (2 * (w ⬝ᵥ Adapter.vary (member B k y₁) wstar))
      set c3 := L1 wstar * quad (B.vec (!k)) wstar + L2 wstar * quad (member B k y₁) wstar
      have hc3 : c3 = 0 := by linear_combination (-h1 + 3 * h2 - 3 * h3 + h4) / 6
      have hc2 : c2 = 0 := by linear_combination (h1 - 2 * h2 + h3) / 2 - (3 * t0 + 6) * hc3
      have hc1 : c1 = 0 := by
        linear_combination (h2 - h1) - (2 * t0 + 3) * hc2 - (3 * t0 ^ 2 + 9 * t0 + 7) * hc3
      linear_combination h1 - (t0 + 1) * hc1 - (t0 + 1) ^ 2 * hc2 - (t0 + 1) ^ 3 * hc3
    -- `dotADfY B k r ≠ 0` by `project5` and `hi_r`
    have hLr_ne : dotADfY B k r ≠ 0 := by
      obtain ⟨w0, hw0⟩ := project5 B.F (member_room5 B k r h) hn (Mixed.unit i_r)
      intro h0
      have hev := LinearMap.congr_fun h0 w0
      simp only [dotADfY, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul, hw0] at hev
      have hsum : ∑ m : H, quadLine U r m * (Mixed.unit i_r : H → K) m = quadLine U r i_r := by
        fin_cases i_r <;> simp [Fin.sum_univ_three, Mixed.unit]
      rw [show (∑ m : H, quadLine (info B k) r m * (Mixed.unit i_r : H → K) m) = quadLine U r i_r from hsum] at hev
      exact hi_r hev
    exact no_quad_linear_relation_hyperplane B k y₁ h hn hLr_ne
      ⟨wstar, hLr_wstar, by
        change quadLine (info B k) y₁ i_r * dotADfY B k y₁ wstar ≠ 0
        exact mul_ne_zero hay1_ne hLy1_wstar⟩ hQ_H0
  · -- CASE 2: Collinear (`dim span = 1`)
    push Not at hnc
    obtain ⟨h01, h02, h12⟩ := hnc
    by_cases hU1 : ∃ i0, U.1 i0 ≠ 0
    · obtain ⟨i0, hi0⟩ := hU1
      obtain ⟨hn', hp, hnp⟩ := cycle i0
      apply contra_of_five_killers B k i_r r hn hq h hf hi_r hHy
        (0, 0, Mixed.unit (nxt i0)) (0, 0, Mixed.unit (prv i0))
        (0, arrow (Mixed.unit (nxt i0)), 0) (0, arrow (Mixed.unit (prv i0)), 0)
        (couple (Mixed.unit i0) (Mixed.unit i0))
      intro x1 x2 x3 x4 x5 δ hv
      have hdU1 (l : H) : δ (U.1 l) = 0 := by
        have := hv.1 l
        simpa [couple] using this
      have hdAx (l : H) : δ (axial U.2.1 l) =
          x3 * Mixed.unit (nxt i0) l + x4 * Mixed.unit (prv i0) l := by
        rw [hv.ax]
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add, axial_scale,
          hca, axial_arrow, mul_zero, add_zero]
        have ha0 : axial (0 : Block K) l = 0 := sub_self _
        simp [ha0]
      have hdU2 (l : H) : δ (U.2.2 l) =
          x1 * Mixed.unit (nxt i0) l + x2 * Mixed.unit (prv i0) l := by
        have := hv.2.2 l
        simpa [couple] using this
      have hx1 : x1 = 0 := by
        have e := congrArg δ (h02 i0 (nxt i0))
        rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz] at e
        simp only [smul_eq_mul, hdU1, hdU2, Mixed.unit, Pi.single_apply,
          Ne.symm hn', Ne.symm hp, hnp, ↓reduceIte] at e
        have e' : U.1 i0 * x1 = 0 := by linear_combination e
        exact (mul_eq_zero.mp e').resolve_left hi0
      have hx2 : x2 = 0 := by
        have e := congrArg δ (h02 i0 (prv i0))
        rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz] at e
        simp only [smul_eq_mul, hdU1, hdU2, Mixed.unit, Pi.single_apply,
          Ne.symm hn', Ne.symm hp, Ne.symm hnp, ↓reduceIte] at e
        have e' : U.1 i0 * x2 = 0 := by linear_combination e
        exact (mul_eq_zero.mp e').resolve_left hi0
      have hx3 : x3 = 0 := by
        have e := congrArg δ (h01 i0 (nxt i0))
        rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz] at e
        simp only [smul_eq_mul, hdU1, hdAx, Mixed.unit, Pi.single_apply,
          Ne.symm hn', Ne.symm hp, hnp, ↓reduceIte] at e
        have e' : U.1 i0 * x3 = 0 := by linear_combination e
        exact (mul_eq_zero.mp e').resolve_left hi0
      have hx4 : x4 = 0 := by
        have e := congrArg δ (h01 i0 (prv i0))
        rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz] at e
        simp only [smul_eq_mul, hdU1, hdAx, Mixed.unit, Pi.single_apply,
          Ne.symm hn', Ne.symm hp, Ne.symm hnp, ↓reduceIte] at e
        have e' : U.1 i0 * x4 = 0 := by linear_combination e
        exact (mul_eq_zero.mp e').resolve_left hi0
      subst hx1 hx2 hx3 hx4
      simp only [zero_smul, zero_add] at hv
      have hq0 (l : H) : δ (quadLine U 0 l) = 0 := by
        rw [hv.line]; simp only [line_scale, couple_zero, map_zero, mul_zero, add_zero, zero_mul]
      have htf := test_field hv hq0
      rw [hid 0, map_zero] at htf
      simp only [Prod.smul_snd, Prod.smul_fst, test_scale, couple_test, pairing_unit, quadLine,
        zero_mul, add_zero] at htf
      have hx5 : x5 = 0 := by
        have hfac : (2 * (U.1 i0 * U.1 i0)) * x5 = 0 := by linear_combination -htf
        exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero (mul_ne_zero hi0 hi0))
      exact ⟨rfl, rfl, rfl, rfl, hx5⟩
    · push Not at hU1
      by_cases hAx : ∃ i0, axial U.2.1 i0 ≠ 0
      · obtain ⟨i0, hi0⟩ := hAx
        obtain ⟨hn', hp, hnp⟩ := cycle i0
        apply contra_of_five_killers B k i_r r hn hq h hf hi_r hHy
          (Mixed.spike (nxt i0)) (Mixed.spike (prv i0))
          (0, 0, Mixed.unit (nxt i0)) (0, 0, Mixed.unit (prv i0))
          (couple (Mixed.unit i0) (Mixed.unit i0))
        intro x1 x2 x3 x4 x5 δ hv
        have hdU1 (l : H) : δ (U.1 l) =
            x1 * Mixed.unit (nxt i0) l + x2 * Mixed.unit (prv i0) l := by
          have := hv.1 l
          simpa [Mixed.spike, couple] using this
        have hdAx (l : H) : δ (axial U.2.1 l) = 0 := by
          rw [hv.ax]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add, axial_scale,
            hca, Mixed.spike, mul_zero, add_zero]
          have ha0 : axial (0 : Block K) l = 0 := sub_self _
          simp [ha0]
        have hdU2 (l : H) : δ (U.2.2 l) =
            x3 * Mixed.unit (nxt i0) l + x4 * Mixed.unit (prv i0) l := by
          have := hv.2.2 l
          simpa [Mixed.spike, couple] using this
        have hx1 : x1 = 0 := by
          have e := congrArg δ (h01 (nxt i0) i0)
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdU1, hdU1, hdAx, hdAx] at e
          simp only [smul_eq_mul, hU1, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, hnp, ↓reduceIte] at e
          have e' : axial U.2.1 i0 * x1 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        have hx2 : x2 = 0 := by
          have e := congrArg δ (h01 (prv i0) i0)
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdU1, hdU1, hdAx, hdAx] at e
          simp only [smul_eq_mul, hU1, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, Ne.symm hnp, ↓reduceIte] at e
          have e' : axial U.2.1 i0 * x2 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        have hx3 : x3 = 0 := by
          have e := congrArg δ (h12 i0 (nxt i0))
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdAx, hdAx, hdU2, hdU2] at e
          simp only [smul_eq_mul, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, hnp, ↓reduceIte] at e
          have e' : axial U.2.1 i0 * x3 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        have hx4 : x4 = 0 := by
          have e := congrArg δ (h12 i0 (prv i0))
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdAx, hdAx, hdU2, hdU2] at e
          simp only [smul_eq_mul, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, Ne.symm hnp, ↓reduceIte] at e
          have e' : axial U.2.1 i0 * x4 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        subst hx1 hx2 hx3 hx4
        simp only [zero_smul, zero_add] at hv
        have heval_s (s : K) (hs : δ s = 0) : x5 * (quadLine U s i0) ^ 2 = 0 := by
          have hq' (l : H) : δ (quadLine U s l) = 0 := by
            rw [hv.line, hs]; simp only [line_scale, couple_zero, mul_zero, add_zero, zero_mul]
          have htf := test_field hv hq'
          rw [hid s, map_zero] at htf
          simp only [Prod.smul_snd, Prod.smul_fst, test_scale, couple_test, pairing_unit] at htf
          linear_combination -htf / 2
        have h1 := heval_s 1 (by simp)
        have h2 := heval_s 2 (by rw [← one_add_one_eq_two]; simp)
        have hne12 : quadLine U 1 i0 ≠ 0 ∨ quadLine U 2 i0 ≠ 0 := by
          by_contra! hz
          have ha1 := hz.1; have ha2 := hz.2
          simp only [quadLine, hU1, zero_add, one_mul, one_pow] at ha1 ha2
          apply hi0
          linear_combination 2 * ha1 - ha2 / 2
        have hx5 : x5 = 0 := by
          rcases hne12 with hne1 | hne2
          · exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 hne1)
          · exact (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 hne2)
        exact ⟨rfl, rfl, rfl, rfl, hx5⟩
      · push Not at hAx
        have hi0 : U.2.2 i_r ≠ 0 := by
          intro h0; apply hi_r; simp [quadLine, hU1, hAx, h0]
        obtain ⟨hn', hp, hnp⟩ := cycle i_r
        apply contra_of_five_killers B k i_r r hn hq h hf hi_r hHy
          (Mixed.spike (nxt i_r)) (Mixed.spike (prv i_r))
          (0, arrow (Mixed.unit (nxt i_r)), 0) (0, arrow (Mixed.unit (prv i_r)), 0)
          (couple (Mixed.unit i_r) (Mixed.unit i_r))
        intro x1 x2 x3 x4 x5 δ hv
        have hdU1 (l : H) : δ (U.1 l) =
            x1 * Mixed.unit (nxt i_r) l + x2 * Mixed.unit (prv i_r) l := by
          have := hv.1 l
          simpa [Mixed.spike, couple] using this
        have hdAx (l : H) : δ (axial U.2.1 l) =
            x3 * Mixed.unit (nxt i_r) l + x4 * Mixed.unit (prv i_r) l := by
          rw [hv.ax]
          simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add, axial_scale,
            hca, axial_arrow, Mixed.spike, mul_zero, add_zero]
          have ha0 : axial (0 : Block K) l = 0 := sub_self _
          simp [ha0]
        have hdU2 (l : H) : δ (U.2.2 l) = 0 := by
          have := hv.2.2 l
          simpa [Mixed.spike, couple] using this
        have hx1 : x1 = 0 := by
          have e := congrArg δ (h02 (nxt i_r) i_r)
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdU1, hdU1, hdU2, hdU2] at e
          simp only [smul_eq_mul, hU1, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, hnp, ↓reduceIte] at e
          have e' : U.2.2 i_r * x1 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        have hx2 : x2 = 0 := by
          have e := congrArg δ (h02 (prv i_r) i_r)
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdU1, hdU1, hdU2, hdU2] at e
          simp only [smul_eq_mul, hU1, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, Ne.symm hnp, ↓reduceIte] at e
          have e' : U.2.2 i_r * x2 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        have hx3 : x3 = 0 := by
          have e := congrArg δ (h12 (nxt i_r) i_r)
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdAx, hdAx, hdU2, hdU2] at e
          simp only [smul_eq_mul, hAx, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, hnp, ↓reduceIte] at e
          have e' : U.2.2 i_r * x3 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        have hx4 : x4 = 0 := by
          have e := congrArg δ (h12 (prv i_r) i_r)
          rw [map_sub, map_zero, Derivation.leibniz, Derivation.leibniz, hdAx, hdAx, hdU2, hdU2] at e
          simp only [smul_eq_mul, hAx, Mixed.unit, Pi.single_apply,
            Ne.symm hn', Ne.symm hp, Ne.symm hnp, ↓reduceIte] at e
          have e' : U.2.2 i_r * x4 = 0 := by linear_combination e
          exact (mul_eq_zero.mp e').resolve_left hi0
        subst hx1 hx2 hx3 hx4
        simp only [zero_smul, zero_add] at hv
        have hq1 (l : H) : δ (quadLine U 1 l) = 0 := by
          rw [hv.line, Derivation.map_one_eq_zero]
          simp only [line_scale, couple_zero, mul_zero, add_zero, zero_mul]
        have htf := test_field hv hq1
        rw [hid 1, map_zero] at htf
        simp only [Prod.smul_snd, Prod.smul_fst, test_scale, couple_test, pairing_unit, quadLine,
          hU1, hAx, zero_add, mul_zero, one_pow, one_mul] at htf
        have hx5 : x5 = 0 := by
          have hfac : (2 * (U.2.2 i_r * U.2.2 i_r)) * x5 = 0 := by linear_combination -htf
          exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero (mul_ne_zero hi0 hi0))
        exact ⟨rfl, rfl, rfl, rfl, hx5⟩

end BoardM1Loss5

end Gromov.CurvedNonlinear.Eleven
end
