module

public import gromov.curved_nonlinear.ten_fifty_six

@[expose] public section

/-! # Unconditional Moving-Ratio Exclusion (M1) at `10 → 56` (`loss = 4`)

Rules out every varying-ratio `Mixed.Direction` under `Many.Room ... 4` at `10 ≤ n, 0 < q`
(in particular `10 → 56`), proving `no_moving_ten_fifty_six`:
1. `Free5.visible`: under `Free5 U` and `Identity U`, the constant term `U.1` is nonzero.
2. `HUniv0_eq_zero`: applying the ratio-killing derivation
   `L_h = a_{nxt h} D_{prv h} - a_{prv h} D_{nxt h}` to `Compatibility.scalar` and specializing
   at `y = 0` yields the universal fourth-order identity `HUniv0 B k = 0`.
3. `no_moving_ten_fifty_six`: combining the 4 third-order `raw A` variations (`couple e_i e_i`,
   `couple e_i w`, `couple w w`, and a plane-breaking variation killing `det[U.1, axial, U.2.2]`)
   with a 5th pure fourth-order variation `p ∘ B.V i u 2` isolates `δ(HUniv0 B k) = 0` for all
   integral `w = p ∘ u`, yielding a polynomial identity
   `L₁(w) * quad c w + L₂(w) * quad b w = 0` that contradicts the rank-3 surjectivity of
   `projection B.F (B.vec (!k))` (`project4`) via elementary linear algebra. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.MovingM1

open Gromov.Curved.Conormal
open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled Polynomial
open Pencil (raw reads brackets atSymbol_field samples)
open Gromov.CurvedNonlinear.TenFiftySix

/-! ### 1. `Free5.visible` and 3D determinant helpers -/

section VisibleAndDet

variable {K : Type} [Field K] [CharZero K]

/-- Under `Free5 U` and `Identity U`, the constant term `U.1` cannot vanish identically. -/
theorem visible_of_free5 {U : Data K} (h : Free5 U) (hz : Coupled.Identity U) :
    ∃ i, U.1 i ≠ 0 := by
  by_contra! h0
  have hq0 : ∀ j, quadLine U 0 j = 0 := fun j => by simp [quadLine, h0]
  obtain ⟨i, hi⟩ := h.simple hq0
  have hax : axial U.2.1 i ≠ 0 := by simpa [Mixed.slope] using hi
  have hdiv : ∃ j, axial U.2.1 i * U.2.2 j - axial U.2.1 j * U.2.2 i ≠ 0 := by
    by_contra! hcol
    obtain ⟨x, y, z, w, u, δ, hn, hv⟩ :=
      h (Mixed.spike 0) (Mixed.spike 1) (Mixed.spike 2) (0, 0, Mixed.unit (nxt i)) (0, 0, Mixed.unit (prv i))
    have he (k : H) := hv.1 k
    have hx : x = 0 := by simpa [h0, Mixed.spike, Mixed.unit] using (he 0).symm
    have hy : y = 0 := by simpa [h0, Mixed.spike, Mixed.unit] using (he 1).symm
    have hz' : z = 0 := by simpa [h0, Mixed.spike, Mixed.unit] using (he 2).symm
    subst x y z
    simp only [zero_smul, zero_add] at hv
    have hwu : w ≠ 0 ∨ u ≠ 0 := by simpa using hn
    have hda (k : H) : δ (axial U.2.1 k) = 0 := by
      rw [hv.ax]
      simp [axial]
    have hdu (k : H) : δ (U.2.2 k) = w * Mixed.unit (nxt i) k + u * Mixed.unit (prv i) k := by
      simpa using hv.2.2 k
    obtain ⟨hn', hp, hnp⟩ := cycle i
    have h1 := congrArg δ (hcol (nxt i))
    have h2 := congrArg δ (hcol (prv i))
    simp only [map_sub, map_zero, Derivation.leibniz, smul_eq_mul, hda, hdu,
      add_zero, mul_zero, Mixed.unit, Pi.single_apply, hnp, Ne.symm hn', Ne.symm hp,
      Ne.symm hnp, ↓reduceIte, mul_one, zero_add, sub_zero] at h1 h2
    have hw0 : w = 0 := (mul_eq_zero.mp h1).resolve_left hax
    have hu0 : u = 0 := (mul_eq_zero.mp h2).resolve_left hax
    exact hwu.elim (fun h => h hw0) (fun h => h hu0)
  obtain ⟨j, hj⟩ := hdiv
  obtain ⟨x, y, z, w, u, δ, hn, hv⟩ :=
    h (Mixed.spike 0) (Mixed.spike 1) (Mixed.spike 2)
      (couple (Mixed.unit i) (Mixed.unit i)) (couple (Mixed.unit i) (Mixed.unit j))
  have he (k : H) := hv.1 k
  have hx : x = 0 := by simpa [h0, Mixed.spike, couple, Mixed.unit] using (he 0).symm
  have hy : y = 0 := by simpa [h0, Mixed.spike, couple, Mixed.unit] using (he 1).symm
  have hz' : z = 0 := by simpa [h0, Mixed.spike, couple, Mixed.unit] using (he 2).symm
  subst x y z
  simp only [zero_smul, zero_add] at hv
  have hwu : w ≠ 0 ∨ u ≠ 0 := by simpa using hn
  have hquad (t : K) (ht : δ t = 0) (ht0 : t ≠ 0) :
      (axial U.2.1 i + t * U.2.2 i) *
        (w * (axial U.2.1 i + t * U.2.2 i) + u * (axial U.2.1 j + t * U.2.2 j)) = 0 := by
    have hq (k : H) : δ (quadLine U t k) = 0 := by
      rw [hv.line, ht]
      simp only [line_add, line_scale, couple_zero, mul_zero, add_zero, zero_mul]
    have ht' := test_field hv hq
    rw [hz t, map_zero] at ht'
    simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, test_add, test_scale,
      couple_test, pairing_unit, quadLine, h0, zero_add] at ht'
    have hfac : 2 * t ^ 2 * ((axial U.2.1 i + t * U.2.2 i) *
        (w * (axial U.2.1 i + t * U.2.2 i) + u * (axial U.2.1 j + t * U.2.2 j))) = 0 := by
      linear_combination -ht'
    exact (mul_eq_zero.mp hfac).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0))
  have hd2 : δ (2 : K) = 0 := by rw [← one_add_one_eq_two]; simp
  have hd3 : δ (3 : K) = 0 := by
    rw [show (3 : K) = 2 + 1 by norm_num]; simp [hd2]
  have h1 := hquad 1 (by simp) one_ne_zero
  have h2 := hquad 2 hd2 two_ne_zero
  have h3 := hquad 3 hd3 (by norm_num)
  set a0 := axial U.2.1 i
  set a1 := U.2.2 i
  set b0 := w * axial U.2.1 i + u * axial U.2.1 j
  set b1 := w * U.2.2 i + u * U.2.2 j
  have hc0 : a0 * b0 = 0 := by linear_combination 3 * h1 - 3 * h2 + h3
  have hc1 : a0 * b1 + a1 * b0 = 0 := by linear_combination (-5 * h1 + 8 * h2 - 3 * h3) / 2
  have hb0 : b0 = 0 := (mul_eq_zero.mp hc0).resolve_left hax
  have hb1 : b1 = 0 := by
    rw [hb0, mul_zero, add_zero] at hc1
    exact (mul_eq_zero.mp hc1).resolve_left hax
  have hu0 : u = 0 := by
    have hlin : u * (axial U.2.1 i * U.2.2 j - axial U.2.1 j * U.2.2 i) = 0 := by
      change u * (a0 * U.2.2 j - axial U.2.1 j * a1) = 0
      linear_combination a0 * hb1 - a1 * hb0
    exact (mul_eq_zero.mp hlin).resolve_right hj
  have hw0 : w = 0 := by
    have : w * a0 = 0 := by linear_combination hb0 - axial U.2.1 j * hu0
    exact (mul_eq_zero.mp this).resolve_right hax
  exact hwu.elim (fun h => h hw0) (fun h => h hu0)

def cross3 (a b : H → K) : H → K :=
  fun k => a (nxt k) * b (prv k) - a (prv k) * b (nxt k)

def det3Vec (a b c : H → K) : K :=
  pairing (cross3 a b) c

omit [CharZero K] in
lemma cross3_prop_of_ortho {a b v : H → K} (ha : pairing v a = 0) (hb : pairing v b = 0)
    (k0 m0 : H) : cross3 a b m0 * v k0 = cross3 a b k0 * v m0 := by
  simp only [pairing] at ha hb
  fin_cases k0 <;> fin_cases m0 <;> simp [cross3, nxt, prv]
  · linear_combination -b 2 * ha + a 2 * hb
  · linear_combination b 1 * ha - a 1 * hb
  · linear_combination b 2 * ha - a 2 * hb
  · linear_combination -b 0 * ha + a 0 * hb
  · linear_combination -b 1 * ha + a 1 * hb
  · linear_combination b 0 * ha - a 0 * hb

omit [CharZero K] in
lemma det3Vec_eq_zero_of_ortho {a b c v : H → K} {m0 : H} (hv : v m0 ≠ 0)
    (ha : pairing v a = 0) (hb : pairing v b = 0) (hc : pairing v c = 0) :
    det3Vec a b c = 0 := by
  apply mul_left_cancel₀ hv
  rw [mul_zero]
  simp only [pairing] at ha hb hc
  fin_cases m0 <;> simp [-mul_eq_zero, det3Vec, pairing, cross3, nxt, prv]
  · linear_combination (b 1 * c 2 - b 2 * c 1) * ha + (a 2 * c 1 - a 1 * c 2) * hb +
      (a 1 * b 2 - a 2 * b 1) * hc
  · linear_combination (b 2 * c 0 - b 0 * c 2) * ha + (a 0 * c 2 - a 2 * c 0) * hb +
      (a 2 * b 0 - a 0 * b 2) * hc
  · linear_combination (b 0 * c 1 - b 1 * c 0) * ha + (a 1 * c 0 - a 0 * c 1) * hb +
      (a 0 * b 1 - a 1 * b 0) * hc

omit [CharZero K] in
lemma exists_cross3_ne_zero {a b : H → K} {i j : H} (h : a i * b j - a j * b i ≠ 0) :
    ∃ k0 : H, cross3 a b k0 ≠ 0 := by
  fin_cases i <;> fin_cases j
  · exact (h (by ring)).elim
  · exact ⟨2, by simpa [cross3, nxt, prv] using h⟩
  · exact ⟨1, fun h0 => h (by simp [cross3, nxt, prv] at h0 ⊢; linear_combination -h0)⟩
  · exact ⟨2, fun h0 => h (by simp [cross3, nxt, prv] at h0 ⊢; linear_combination -h0)⟩
  · exact (h (by ring)).elim
  · exact ⟨0, by simpa [cross3, nxt, prv] using h⟩
  · exact ⟨1, by simpa [cross3, nxt, prv] using h⟩
  · exact ⟨0, fun h0 => h (by simp [cross3, nxt, prv] at h0 ⊢; linear_combination -h0)⟩
  · exact (h (by ring)).elim

lemma deriv_det3Vec_c (δ : Derivation ℚ K K) {a b c dc : H → K}
    (ha : ∀ i, δ (a i) = 0) (hb : ∀ i, δ (b i) = 0) (hc : ∀ i, δ (c i) = dc i) :
    δ (det3Vec a b c) = pairing (cross3 a b) dc := by
  simp only [det3Vec, pairing, cross3, map_add, map_sub, Derivation.leibniz, smul_eq_mul,
    ha, hb, hc, mul_zero, add_zero, sub_self]

lemma deriv_det3Vec_b (δ : Derivation ℚ K K) {a b c db : H → K}
    (ha : ∀ i, δ (a i) = 0) (hb : ∀ i, δ (b i) = db i) (hc : ∀ i, δ (c i) = 0) :
    δ (det3Vec a b c) = -pairing (cross3 a c) db := by
  simp only [det3Vec, pairing, cross3, nxt, prv, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add, map_sub,
    Derivation.leibniz, smul_eq_mul, ha, hb, hc, mul_zero, add_zero, zero_add]
  ring

end VisibleAndDet

/-! ### 2. Universal Fourth-Order Identity `HUniv0 B k = 0` -/

section UniversalFourth

lemma deriv_pow_zero {L : Type} [CommRing L] [Algebra ℚ L] (D : Derivation ℚ L L) {u : L}
    (hu : D u = 0) (d : ℕ) : D (u ^ d) = 0 := by
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, Derivation.leibniz, ih, hu]; simp

/-- Coefficientwise lift of `Mixed.pulse P f g m` to `R[X]`. -/
def liftPulse {R : Type} [CommRing R] (P : R → R → R) (f g : H → R) (m : H) (Q : R[X]) : R[X] :=
  Q.sum fun d c => Mixed.pulse P f g m c * Polynomial.X ^ d

/-- Explicit pulse of `crossBlock P f g i j`. -/
def pulseCross {R : Type} [CommRing R] (P : R → R → R) (f g : H → R) (m i j : H) : R[X] :=
  Mixed.pulse P f g m (P (f i) (g j)) - Polynomial.X * Mixed.pulse P f g m (P (g i) (g j))

lemma hamilton_with_pulse {ι S K L : Type} [Fintype ι] [CommRing S] [Algebra ℚ S]
    [Field K] [Field L] [CharZero L]
    {d : ι → Derivation ℚ S S} {p : MvPolynomial ι S →+* K} {φ : MvPolynomial ι S →+* L}
    {f g : H → MvPolynomial ι S} {u : L} {t : K}
    (hd : Mixed.Direction p φ f g u t)
    (hj : Quadratic.Closed d (RingHom.ker φ))
    (hf : ∀ i, p (f i) = 0) (hg : ∀ i, p (g i) = 0) :
    ∃ D : H → Derivation ℚ L L,
      Evolution (poisson d) p φ f g u D ∧
      (∀ h x, D h (φ x) =
        eval₂RingHom φ u (Mixed.pulse (poisson d) f g (nxt h) x) * φ (g (prv h)) -
        eval₂RingHom φ u (Mixed.pulse (poisson d) f g (prv h) x) * φ (g (nxt h))) := by
  let M := fun h => f (nxt h) * g (prv h) - f (prv h) * g (nxt h)
  have he (h) : M h ∈ RingHom.ker φ := by
    simp only [M, RingHom.mem_ker, map_sub, map_mul, hd.proportional]
    ring
  have hh (h) : ∃ δ : Derivation ℚ L L, ∀ x, δ (φ x) = φ (poisson d (M h) x) := by
    simp_rw [← hamiltonian_apply]
    apply Gromov.Curved.Conormal.extend
    intro x hx
    rw [hamiltonian_apply]
    exact hj _ (he h) _ hx
  choose D hD using hh
  have hc : ∀ h x, ∃ y, D h (φ x) = φ y ∧ p y = 0 := fun h x => by
    refine ⟨_, hD h x, ?_⟩
    simp only [M, Quadratic.p_sub, Quadratic.p_left, map_sub, map_add, map_mul, hf, hg,
      mul_zero, add_zero, sub_zero]
  have hpulse : ∀ h x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse (poisson d) f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse (poisson d) f g (prv h) x) * φ (g (nxt h)) := fun h x => by
    simp only [hD, M, Quadratic.p_sub, Quadratic.p_left, map_sub, map_add, map_mul,
      hd.proportional, Mixed.pulse, send_C, send_X]
    ring
  exact ⟨D, evolve hd anti hc hpulse, hpulse⟩

/-- Universal fourth-order identity at `y = 0` for any moving-ratio `Direction`. -/
theorem universal_fourth_abstract {R K L : Type} [CommRing R] [Field K] [Field L]
    [CharZero K] [CharZero L]
    {P : R → R → R} {p : R →+* K} {φ : R →+* L} {f g : H → R} {u : L} {t : K}
    {D : H → Derivation ℚ L L}
    (hd : Mixed.Direction p φ f g u t)
    (hEv : Evolution P p φ f g u D)
    (hD : ∀ h x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse P f g (prv h) x) * φ (g (nxt h)))
    (hg : ∀ i, p (g i) = 0)
    (hh : ∃ i, atAxis p t (axis P f g) i ≠ 0) :
    let a0 : H → K := fun i => p (P (f (nxt i)) (f (prv i)))
    let B0 : Block K := fun i j => p (P (f i) (g j))
    let T0 : Block K := fun i l => p (P (f l) (P (f (nxt i)) (f (prv i))))
    let pB0 : H → H → H → K := fun m i j => p (P (f m) (P (f i) (g j)))
    (∑ i : H, ∑ j : H, ∑ m : H, a0 i * a0 j * a0 m * pB0 m i j) +
    (∑ i : H, ∑ j : H, ∑ l : H, a0 l * T0 i l * a0 j * B0 i j) +
    2 * (∑ i : H, ∑ j : H, ∑ l : H, a0 i * B0 i j * T0 j l * a0 l) = 0 := by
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
  have hzH : eval₂RingHom p 0 H_poly = 0 := by
    rw [← send_eval, (hEv.along i₀).free hi₀ hd.passes heH, Polynomial.eval_zero]
  have ha0 (i : H) : eval₂RingHom p 0 (a i) = p (P (f (nxt i)) (f (prv i))) := by
    simp [a, axis, Mixed.residual, Mixed.pulse]
  have hB0 (i j : H) : eval₂RingHom p 0 (Bp i j) = p (P (f i) (g j)) := by
    simp [Bp, crossBlock, Mixed.pulse]
  have hT0 (i l : H) : eval₂RingHom p 0 (Tp i l) = p (P (f l) (P (f (nxt i)) (f (prv i)))) := by
    simp [Tp, triple, Mixed.pulse]
  have hpB0 (m i j : H) : eval₂RingHom p 0 (pulseCross P f g m i j) =
      p (P (f m) (P (f i) (g j))) := by
    simp [pulseCross, Mixed.pulse]
  have hg0 (j : H) : eval₂RingHom p 0 (Polynomial.C (g j)) = 0 := by
    simp [send_C, hg j]
  simp only [H_poly, map_add, map_sum, map_mul, ha0, hB0, hT0, hpB0, hg0, mul_zero,
    Finset.sum_const_zero, add_zero] at hzH
  dsimp only
  have hswap : (∑ i : H, ∑ j : H, ∑ m : H,
        p (P (f (nxt i)) (f (prv i))) * p (P (f i) (P (f (nxt j)) (f (prv j)))) *
          p (P (f (nxt m)) (f (prv m))) * p (P (f m) (g j))) =
      ∑ i : H, ∑ j : H, ∑ l : H,
        p (P (f (nxt i)) (f (prv i))) * p (P (f i) (g j)) *
          p (P (f l) (P (f (nxt j)) (f (prv j)))) * p (P (f (nxt l)) (f (prv l))) := by
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hterm2 : (∑ i : H, ∑ j : H, ∑ l : H,
        p (P (f (nxt i)) (f (prv i))) * p (P (f (nxt l)) (f (prv l))) *
          p (P (f l) (P (f (nxt j)) (f (prv j)))) * p (P (f i) (g j))) =
      ∑ i : H, ∑ j : H, ∑ l : H,
        p (P (f (nxt i)) (f (prv i))) * p (P (f i) (g j)) *
          p (P (f l) (P (f (nxt j)) (f (prv j)))) * p (P (f (nxt l)) (f (prv l))) :=
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [hswap, hterm2] at hzH
  linear_combination hzH

end UniversalFourth

/-! ### 3. Board Fourth-Order Functional `HUniv0`, Its Fourth-Order Derivative, and Linear Contradiction -/

section BoardM1

variable {n q d : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {A : Adapter p ν} (B : Board A ξ d)

/-- The universal fourth-order expression at `y = 0` on a board `B` and column orientation `k`. -/
def HUniv0 (k : Bool) : K :=
  let f := Mixed.index k
  let g := Mixed.index (!k)
  let a := (info B k).1
  let B0 := (info B k).2.1
  let T0 : Block K := fun i l => eval₂Hom p ξ (nest B (f l) (f (nxt i)) (f (prv i)))
  let pB0 : H → H → H → K := fun m i j => eval₂Hom p ξ (nest B (f m) (f i) (g j))
  (∑ i : H, ∑ j : H, ∑ m : H, a i * a j * a m * pB0 m i j) +
  (∑ i : H, ∑ j : H, ∑ l : H, a l * T0 i l * a j * B0 i j) +
  2 * (∑ i : H, ∑ j : H, ∑ l : H, a i * B0 i j * T0 j l * a l)

/-- Abstract fourth-order derivative identity for `HUniv0` (avoids unfolding `Board` in the kernel). -/
lemma deriv_HUniv0_abstract {K : Type} [Field K] [CharZero K]
    (a df dg : H → K) (B0 T0 : Block K) (pB0 : H → H → H → K) (m0 : H)
    (x5 sc qb qc : K) (δ : Derivation ℚ K K)
    (ha0 : ∀ i, δ (a i) = 0) (hB0 : ∀ i j, δ (B0 i j) = 0)
    (hdpB : ∀ m i j, δ (pB0 m i j) =
      x5 * sc * df m * (df i * (qc * (Mixed.unit m0 : H → K) j) -
        dg j * (qb * (Mixed.unit m0 : H → K) i)))
    (hdT : ∀ i l, δ (T0 i l) =
      x5 * sc * qb * df l * (df (nxt i) * (Mixed.unit m0 : H → K) (prv i) -
        df (prv i) * (Mixed.unit m0 : H → K) (nxt i))) :
    δ ((∑ i : H, ∑ j : H, ∑ m : H, a i * a j * a m * pB0 m i j) +
        (∑ i : H, ∑ j : H, ∑ l : H, a l * T0 i l * a j * B0 i j) +
        2 * (∑ i : H, ∑ j : H, ∑ l : H, a i * B0 i j * T0 j l * a l)) =
      x5 * sc * (∑ m : H, a m * df m) *
        (a m0 * (∑ m : H, a m * df m) * qc +
          ((-a m0) * (∑ j : H, a j * dg j) +
            (∑ j : H, (a j * B0 (nxt m0) j + 2 * a j * B0 j (nxt m0))) * df (prv m0) -
            (∑ j : H, (a j * B0 (prv m0) j + 2 * a j * B0 j (prv m0))) * df (nxt m0)) * qb) := by
  have hd2 : δ (2 : K) = 0 := by rw [← one_add_one_eq_two]; simp
  rw [map_add, map_add, Derivation.leibniz, hd2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero]
  simp only [map_sum, Derivation.leibniz, smul_eq_mul, ha0, hB0, mul_zero, add_zero,
    zero_add, hdpB, hdT]
  fin_cases m0 <;> simp [Fin.sum_univ_three, nxt, prv, Mixed.unit] <;> ring

/-- Under a moving-ratio `Direction` on `(column B k, column B (!k))`, `HUniv0 B k = 0`. -/
theorem HUniv0_eq_zero (k : Bool) (r : K)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (Mixed.column B k) (Mixed.column B (!k)) u r)
    (hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (Mixed.column B k) (Mixed.column B (!k))) i ≠ 0) :
    HUniv0 B k = 0 := by
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (Mixed.column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, hEv, hD⟩ := hamilton_with_pulse hd hj (he k) (he (!k))
  have hz := universal_fourth_abstract hd hEv hD (he (!k)) hh
  have ha (i : H) : eval₂Hom p ξ (poisson (horizontal q) (Mixed.column B k (nxt i))
      (Mixed.column B k (prv i))) = (info B k).1 i := by
    rw [← extract_info, ← Mixed.view B k (nxt i), ← Mixed.view B k (prv i)]; rfl
  have hB (i j : H) : eval₂Hom p ξ (poisson (horizontal q) (Mixed.column B k i)
      (Mixed.column B (!k) j)) = (info B k).2.1 i j := by
    rw [← extract_info, ← Mixed.view B k i, ← Mixed.view B (!k) j]; rfl
  have hT (i l : H) : eval₂Hom p ξ (poisson (horizontal q) (Mixed.column B k l)
      (poisson (horizontal q) (Mixed.column B k (nxt i)) (Mixed.column B k (prv i)))) =
      eval₂Hom p ξ (nest B (Mixed.index k l) (Mixed.index k (nxt i)) (Mixed.index k (prv i))) := by
    rw [← Mixed.view B k l, ← Mixed.view B k (nxt i), ← Mixed.view B k (prv i)]; rfl
  have hpB (m i j : H) : eval₂Hom p ξ (poisson (horizontal q) (Mixed.column B k m)
      (poisson (horizontal q) (Mixed.column B k i) (Mixed.column B (!k) j))) =
      eval₂Hom p ξ (nest B (Mixed.index k m) (Mixed.index k i) (Mixed.index (!k) j)) := by
    rw [← Mixed.view B k m, ← Mixed.view B k i, ← Mixed.view B (!k) j]; rfl
  dsimp only at hz
  simp_rw [ha, hB, hT, hpB] at hz
  exact hz

lemma momentum_eq_projection (k : Bool) (w : Vec n K) (j : H) :
    momentum B w (Mixed.index k j) = projection B.F (B.vec k) w j := by
  have h := read_projection B k 0 w j
  simpa [member, momentum] using h.symm

/-- Linear form appearing as the coefficient of `quad (B.vec k) w` in `δ (HUniv0 B k)`. -/
def coeffQuadB (k : Bool) (m0 : H) : Vec n K →ₗ[K] K :=
  let a := (info B k).1
  let B0 := (info B k).2.1
  let u : H → K := fun i => ∑ j : H, (a j * B0 i j + 2 * a j * B0 j i)
  let df := projection B.F (B.vec k)
  let dg := projection B.F (B.vec (!k))
  (-a m0) • (∑ j : H, a j • ((LinearMap.proj j).comp dg)) +
  (u (nxt m0)) • ((LinearMap.proj (prv m0)).comp df) -
  (u (prv m0)) • ((LinearMap.proj (nxt m0)).comp df)

/-- Linear form `w ↦ ∑ m, a m * projection B.F (B.vec k) w m`. -/
def dotADf (k : Bool) : Vec n K →ₗ[K] K :=
  ∑ m : H, (info B k).1 m • ((LinearMap.proj m).comp (projection B.F (B.vec k)))

/-- Fourth-order derivative of `HUniv0 B k` under a pure fourth-order variation `x5 • (p ∘ B.V m0 u 2)`. -/
lemma deriv_HUniv0_fourth (k : Bool) (m0 : H) (u : Fin n → Pol n q) (hu : Integral u)
    (x5 : K) (δ : Derivation ℚ K K)
    (hω : ∀ a b, δ (B.omegaForm a b) = 0)
    (hnest : ∀ a b c, δ (eval₂Hom p ξ (nest B a b c)) =
      x5 * eval₂Hom p ξ (dx (B.V m0 u 2) (nest B a b c))) :
    δ (HUniv0 B k) =
      x5 * p A.scale * dotADf B k (p ∘ u) *
        ((info B k).1 m0 * dotADf B k (p ∘ u) * quad (B.vec (!k)) (p ∘ u) +
          coeffQuadB B k m0 (p ∘ u) * quad (B.vec k) (p ∘ u)) := by
  let f := Mixed.index k
  let g := Mixed.index (!k)
  let w := p ∘ u
  have ha0 (i : H) : δ ((info B k).1 i) = 0 := by
    rw [← extract_info]; exact hω _ _
  have hB0 (i j : H) : δ ((info B k).2.1 i j) = 0 := by
    rw [← extract_info]; exact hω _ _
  have hdnest (r1 r2 r3 : Quadratic.I) :
      δ (eval₂Hom p ξ (nest B r1 r2 r3)) =
        x5 * (momentum B w r1 * (momentum B w r2 * amplitude B m0 w r3 -
          momentum B w r3 * amplitude B m0 w r2)) := by
    rw [hnest, Coupled.fourth B m0 u hu]
  have hdpB (m i j : H) :
      δ (eval₂Hom p ξ (nest B (f m) (f i) (g j))) =
        x5 * p A.scale * projection B.F (B.vec k) w m *
          (projection B.F (B.vec k) w i * (quad (B.vec (!k)) w * (Mixed.unit m0 : H → K) j) -
            projection B.F (B.vec (!k)) w j * (quad (B.vec k) w * (Mixed.unit m0 : H → K) i)) := by
    rw [hdnest, momentum_eq_projection B k w m, momentum_eq_projection B k w i,
      momentum_eq_projection B (!k) w j, Coupled.row_entry B (!k) m0 w j,
      Coupled.row_entry B k m0 w i]
    ring
  have hdT (i l : H) :
      δ (eval₂Hom p ξ (nest B (f l) (f (nxt i)) (f (prv i)))) =
        x5 * p A.scale * quad (B.vec k) w * projection B.F (B.vec k) w l *
          (projection B.F (B.vec k) w (nxt i) * (Mixed.unit m0 : H → K) (prv i) -
            projection B.F (B.vec k) w (prv i) * (Mixed.unit m0 : H → K) (nxt i)) := by
    rw [hdnest, momentum_eq_projection B k w l, momentum_eq_projection B k w (nxt i),
      momentum_eq_projection B k w (prv i), Coupled.row_entry B k m0 w (prv i),
      Coupled.row_entry B k m0 w (nxt i)]
    ring
  have hres := deriv_HUniv0_abstract (info B k).1 (projection B.F (B.vec k) w)
    (projection B.F (B.vec (!k)) w) (info B k).2.1
    (fun i l => eval₂Hom p ξ (nest B (f l) (f (nxt i)) (f (prv i))))
    (fun m i j => eval₂Hom p ξ (nest B (f m) (f i) (g j)))
    m0 x5 (p A.scale) (quad (B.vec k) w) (quad (B.vec (!k)) w) δ
    ha0 hB0 hdpB hdT
  have hdot : dotADf B k w = ∑ m : H, (info B k).1 m * projection B.F (B.vec k) w m := by
    simp [dotADf]
  have hcoeff : coeffQuadB B k m0 w =
      (-(info B k).1 m0) * (∑ j : H, (info B k).1 j * projection B.F (B.vec (!k)) w j) +
      (∑ j : H, ((info B k).1 j * (info B k).2.1 (nxt m0) j +
        2 * (info B k).1 j * (info B k).2.1 j (nxt m0))) * projection B.F (B.vec k) w (prv m0) -
      (∑ j : H, ((info B k).1 j * (info B k).2.1 (prv m0) j +
        2 * (info B k).1 j * (info B k).2.1 j (prv m0))) * projection B.F (B.vec k) w (nxt m0) := by
    simp [coeffQuadB]
  rw [HUniv0, hres, hdot, hcoeff]

omit [CharZero K] in
lemma vary_dot_symm (c : Sym n K) (u v : Vec n K) :
    u ⬝ᵥ Adapter.vary c v = v ⬝ᵥ Adapter.vary c u := by
  simp only [dotProduct, Adapter.vary, Adapter.contract, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Sym2.eq_swap]
  ring

/-- Polynomial representation of any linear functional `L : Vec n K →ₗ[K] K`. -/
def linPoly (L : Vec n K →ₗ[K] K) : Poly n K :=
  ∑ i : Fin n, MvPolynomial.C (L (unitRows K i)) * MvPolynomial.X i

omit [CharZero K] in
lemma eval_linPoly (L : Vec n K →ₗ[K] K) (w : Vec n K) :
    eval w (linPoly L) = L w := by
  have hsum : ∑ i : Fin n, w i • unitRows K i = w := by
    ext j; simp [unitRows, Finset.sum_apply, Pi.single_apply, mul_ite]
  conv_rhs => rw [← hsum, map_sum]
  simp only [linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, map_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Elementary linear-algebra contradiction: two independent quadratic forms `quad b, quad c`
cannot satisfy `L₁ w * quad c w + L₂ w * quad b w = 0` for all `w` when `L₁ ≠ 0` and
`projection B.F c` is surjective (rank 3). -/
lemma no_quad_linear_relation (k : Bool) {L₁ L₂ : Vec n K →ₗ[K] K}
    (hL₁ : L₁ ≠ 0)
    (hsurj_c : Function.Surjective (projection B.F (B.vec (!k))))
    (hrel : ∀ w : Vec n K, L₁ w * quad (B.vec (!k)) w + L₂ w * quad (B.vec k) w = 0) :
    False := by
  let b := B.vec k
  let c := B.vec (!k)
  by_cases hdep : ∃ s : K, L₂ = s • L₁
  · obtain ⟨s, rfl⟩ := hdep
    let v₁ : Vec n K := fun i => L₁ (unitRows K i)
    have hv₁ : v₁ ≠ 0 := by
      intro h0
      apply hL₁
      apply LinearMap.ext
      intro w
      rw [← eval_linPoly L₁ w]
      simp [linPoly, show ∀ i, L₁ (unitRows K i) = 0 from fun i => congrFun h0 i]
    have hdot (w : Vec n K) : L₁ w = w ⬝ᵥ v₁ := by
      rw [← eval_linPoly L₁ w]
      simp [linPoly, dotProduct, v₁, mul_comm]
    have hcb : c + s • b = 0 := by
      apply detect hv₁
      intro u
      have hr := hrel u.val
      rw [LinearMap.smul_apply, smul_eq_mul, hdot] at hr
      rw [quad_plus, quad_scale]
      linear_combination hr
    have htag := congrFun hcb (B.tag (!k))
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, b, c] at htag
    have h1 := B.tags (!k) (!k)
    have h2 := B.tags k (!k)
    have hne_k : (!k) ≠ k := by cases k <;> decide
    simp only [↓reduceIte, ite_eq_right_iff.mpr (fun h => (hne_k h).elim)] at h1 h2
    rw [h1, h2, mul_zero, add_zero] at htag
    exact B.determinant htag
  · push Not at hdep
    have hL₂ : L₂ ≠ 0 := fun h0 => hdep 0 (by simp [h0])
    have hw0_ex : ∃ w0 : Vec n K, L₂ w0 = 0 ∧ L₁ w0 ≠ 0 := by
      by_contra! hker
      obtain ⟨e0, he0⟩ : ∃ e0, L₂ e0 ≠ 0 := by
        by_contra! hz; exact hL₂ (LinearMap.ext hz)
      have hscale : L₁ = (L₁ e0 / L₂ e0) • L₂ := by
        apply LinearMap.ext
        intro w
        have hmem : L₂ (w - (L₂ w / L₂ e0) • e0) = 0 := by
          rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ he0, sub_self]
        have h1 := hker _ hmem
        simp only [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h1
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [h1]
        ring
      by_cases h10 : L₁ e0 = 0
      · exact hL₁ (by simpa [h10] using hscale)
      · exact hdep (L₂ e0 / L₁ e0) (by
          apply LinearMap.ext
          intro w
          have hw := LinearMap.congr_fun hscale w
          simp only [LinearMap.smul_apply, smul_eq_mul] at hw ⊢
          field_simp [he0, h10] at hw ⊢
          linear_combination -hw)
    obtain ⟨w0, hw0_2, hw0_1⟩ := hw0_ex
    have hqc_ker : ∀ x : Vec n K, L₂ x = 0 → quad c x = 0 := by
      intro x hx
      let t0 : K := -(L₁ x) / L₁ w0
      have hqt (s : K) (hs : s ≠ 0) : quad c (x + (t0 + s) • w0) = 0 := by
        have h2 : L₂ (x + (t0 + s) • w0) = 0 := by
          simp [map_add, map_smul, hx, hw0_2]
        have h1 : L₁ (x + (t0 + s) • w0) ≠ 0 := by
          simp only [map_add, map_smul, smul_eq_mul]
          have hlin : L₁ x + (t0 + s) * L₁ w0 = s * L₁ w0 := by
            dsimp only [t0]; field_simp [hw0_1]; ring
          rw [hlin]
          exact mul_ne_zero hs hw0_1
        have hr := hrel (x + (t0 + s) • w0)
        rw [h2, zero_mul, add_zero] at hr
        exact (mul_eq_zero.mp hr).resolve_left h1
      have hquad_exp (r : K) :
          quad c (x + r • w0) = quad c x + 2 * r * (x ⬝ᵥ Adapter.vary c w0) + r ^ 2 * quad c w0 := by
        simp only [quad, map_add, map_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
          dotProduct_smul, smul_eq_mul]
        rw [vary_dot_symm c w0 x]
        ring
      have h1 := hqt 1 one_ne_zero
      have h2 := hqt 2 two_ne_zero
      have h3 := hqt 3 (by norm_num)
      rw [hquad_exp] at h1 h2 h3
      set A0 := quad c x
      set A1 := 2 * (x ⬝ᵥ Adapter.vary c w0)
      set A2 := quad c w0
      have hA2 : A2 = 0 := by linear_combination (h1 - 2 * h2 + h3) / 2
      have hA1 : A1 = 0 := by linear_combination (h2 - h1) - (2 * t0 + 3) * hA2
      linear_combination h1 - (t0 + 1) * hA1 - (t0 + 1) ^ 2 * hA2
    have hpol : ∀ x y : Vec n K, L₂ x = 0 → L₂ y = 0 → y ⬝ᵥ Adapter.vary c x = 0 := by
      intro x y hx hy
      have hxy := hqc_ker (x + y) (by simp [map_add, hx, hy])
      have hx0 := hqc_ker x hx
      have hy0 := hqc_ker y hy
      have hexp : quad c (x + y) = quad c x + quad c y + 2 * (y ⬝ᵥ Adapter.vary c x) := by
        simp only [quad, map_add, add_dotProduct, dotProduct_add]
        rw [vary_dot_symm c x y]
        ring
      rw [hexp, hx0, hy0, zero_add, zero_add] at hxy
      exact (mul_eq_zero.mp hxy).resolve_left two_ne_zero
    obtain ⟨e1, he1⟩ : ∃ e1, L₂ e1 ≠ 0 := by
      by_contra! hz; exact hL₂ (LinearMap.ext hz)
    let e0 : Vec n K := (L₂ e1)⁻¹ • e1
    have he0 : L₂ e0 = 1 := by simp [e0, map_smul, inv_mul_cancel₀ he1]
    let Φ : Vec n K →ₗ[K] K × K := L₂.prod (Adapter.scalar (Adapter.vary c e0))
    have hker_le : LinearMap.ker Φ ≤ LinearMap.ker (projection B.F c) := by
      intro w hw
      have hw2 : L₂ w = 0 := congrArg Prod.fst hw
      have hw_e0 : Adapter.vary c e0 ⬝ᵥ w = 0 := congrArg Prod.snd hw
      change projection B.F c w = 0
      funext j
      change Adapter.vary c (B.F.u j) ⬝ᵥ w = 0
      let u := B.F.u j
      have hu_decomp : u = (u - L₂ u • e0) + L₂ u • e0 := by abel
      have hu_ker : L₂ (u - L₂ u • e0) = 0 := by simp [map_sub, map_smul, he0]
      rw [dotProduct_comm]
      change w ⬝ᵥ Adapter.vary c u = 0
      rw [hu_decomp, map_add, map_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [vary_dot_symm c w (u - L₂ u • e0), hpol w (u - L₂ u • e0) hw2 hu_ker,
        dotProduct_comm w (Adapter.vary c e0), hw_e0, mul_zero, add_zero]
    have hrank_proj : finrank K (range (projection B.F c)) = 3 := by
      rw [LinearMap.range_eq_top.mpr hsurj_c, finrank_top, finrank_pi, Fintype.card_fin]
    have h1 := (projection B.F c).finrank_range_add_finrank_ker
    have h2 := Φ.finrank_range_add_finrank_ker
    have h3 : finrank K (LinearMap.ker Φ) ≤ finrank K (LinearMap.ker (projection B.F c)) :=
      Submodule.finrank_mono hker_le
    have h4 : finrank K (range Φ) ≤ 2 := by
      have := (range Φ).finrank_le
      simpa [finrank_prod, finrank_self] using this
    omega

/-- **Unconditional Moving-Ratio Exclusion (M1) at `10 ≤ n, 0 < q`** (covering `10 → 56`):
no varying-ratio `Mixed.Direction` can occur under `Many.Room A.mat ξ b c t 4`. -/
theorem no_moving_ten_fifty_six (k : Bool) (r : K) {b c : Sym n K} {t : SymSlot n}
    (hn : 10 ≤ n) (hq : 0 < q) (h : Room A.mat ξ b c t 4) (hf : Slice.Freedom p ξ)
    {E : Type} [Field E] [CharZero E] {w : RingS n q →+* E} {u : E}
    (hj : Quadratic.Closed (horizontal q) (RingHom.ker w))
    (hd : Mixed.Direction (eval₂Hom p ξ) w (Mixed.column B k) (Mixed.column B (!k)) u r)
    (hh : ∃ i, atAxis (eval₂Hom p ξ) r (axis (poisson (horizontal q))
      (Mixed.column B k) (Mixed.column B (!k))) i ≠ 0) : False := by
  classical
  have he (m : Bool) : ∀ i, eval₂Hom p ξ (Mixed.column B m i) = 0 := fun i => B.zero_out i m
  obtain ⟨D, hEv⟩ := hamilton hd hj (he k) (he (!k))
  let U : Data K := info B k
  have hfree : Free5 U := (Five.lift B k r hn hq h hf).plain
  have hid : Coupled.Identity U := fun y => by
    simpa only [U, info, read_axis anti, test_axis anti] using continuum hd hEv (he (!k)) hh y
  have hH0 : HUniv0 B k = 0 := HUniv0_eq_zero B k r hj hd hh
  obtain ⟨v, hvne, hv0⟩ := hfree.planar_of_identity hid
  obtain ⟨i, hi⟩ := visible_of_free5 hfree hid
  obtain ⟨j, y, hy⟩ := hfree.diverge hid hi
  obtain ⟨m0, hm0⟩ := Function.ne_iff.mp hvne
  have hv1 : pairing v U.1 = 0 := by simpa [pairing, quadLine] using hv0 0
  have hv_p1 := hv0 1
  have hv_m1 := hv0 (-1)
  have hv2 : pairing v (axial U.2.1) = 0 := by
    simp only [pairing, quadLine] at hv1 hv_p1 hv_m1 ⊢
    linear_combination (hv_p1 - hv_m1) / 2
  have hv3 : pairing v U.2.2 = 0 := by
    simp only [pairing, quadLine] at hv1 hv_p1 hv_m1 ⊢
    linear_combination (hv_p1 + hv_m1) / 2 - hv1
  have hdet0 : det3Vec U.1 (axial U.2.1) U.2.2 = 0 :=
    det3Vec_eq_zero_of_ortho hm0 hv1 hv2 hv3
  let P_pol : K[X] := scalarLine U i
  let Q_pol : K[X] := Polynomial.C (U.1 i) * scalarLine U j - Polynomial.C (U.1 j) * scalarLine U i
  have hp0 : Polynomial.eval 0 P_pol ≠ 0 := by simpa [P_pol, eval_scalarLine, quadLine] using hi
  have hq0 : Polynomial.eval 0 Q_pol = 0 := by simp [Q_pol, eval_scalarLine, quadLine, mul_comm]
  have hQne : Q_pol ≠ 0 := fun h0 => hy (by
    simpa only [Q_pol, Polynomial.eval_sub, Polynomial.eval_mul, eval_scalarLine,
      Polynomial.eval_C, Polynomial.eval_zero] using congrArg (Polynomial.eval y) h0)
  let w_vec : H → K := U.1 i • Mixed.unit j - U.1 j • Mixed.unit i
  have hw_pair (s : K) : pairing w_vec (quadLine U s) = Polynomial.eval s Q_pol := by
    have hlin (z : H → K) : pairing w_vec z = U.1 i * pairing (Mixed.unit j) z -
        U.1 j * pairing (Mixed.unit i) z := by
      simp only [w_vec, pairing, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [hlin, pairing_unit, pairing_unit]
    simp [Q_pol, eval_scalarLine]
  have hM_or : U.1 i * axial U.2.1 j - U.1 j * axial U.2.1 i ≠ 0 ∨
      U.1 i * U.2.2 j - U.1 j * U.2.2 i ≠ 0 := by
    by_contra! hboth
    apply hy
    simp only [quadLine]
    linear_combination y * hboth.1 + y ^ 2 * hboth.2
  have hP4_ex : ∃ P4 : Data K,
      ∀ (x1 x2 x3 x4 : K) (δ : Derivation ℚ K K),
        Evolves U δ (x1 • couple (Mixed.unit i) (Mixed.unit i) +
          x2 • couple (Mixed.unit i) w_vec + x3 • couple w_vec w_vec + x4 • P4) →
        x1 = 0 ∧ x2 = 0 ∧ x3 = 0 ∧ x4 = 0 := by
    have hkill3 {x1 x2 x3 : K} {δ : Derivation ℚ K K}
        (hv : Evolves U δ (x1 • couple (Mixed.unit i) (Mixed.unit i) +
          x2 • couple (Mixed.unit i) w_vec + x3 • couple w_vec w_vec)) :
        x1 = 0 ∧ x2 = 0 ∧ x3 = 0 := by
      apply independent_products hp0 hq0 hQne (x := x1) (y := x2) (z := x3)
      intro m
      have hdm : δ (m : K) = 0 := by simp
      have ha (l : H) : δ (quadLine U (m : K) l) = 0 := by
        rw [hv.line, hdm]
        simp only [line_add, line_scale, couple_zero, mul_zero, add_zero, zero_mul]
      have htf := test_field hv ha
      rw [hid m, map_zero] at htf
      simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, test_add, test_scale,
        couple_test, hw_pair, pairing_unit] at htf
      rw [show Polynomial.eval (m : K) P_pol = quadLine U (m : K) i from eval_scalarLine i (m : K)]
      linear_combination -htf / 2
    have hca (a' b' : H → K) (l : H) : axial (couple a' b').2.1 l = 0 := by
      simp only [couple, axial]; ring
    rcases hM_or with hM1 | hM2
    · refine ⟨(0, 0, Mixed.unit m0), fun x1 x2 x3 x4 δ hv => ?_⟩
      obtain ⟨k0, hk0⟩ := exists_cross3_ne_zero hM1
      have hcm0 : cross3 U.1 (axial U.2.1) m0 ≠ 0 := by
        intro hz
        have hprop := cross3_prop_of_ortho hv1 hv2 k0 m0
        rw [hz, zero_mul] at hprop
        exact mul_ne_zero hk0 hm0 hprop.symm
      have hd1 (l : H) : δ (U.1 l) = 0 := by simp [hv.1, couple]
      have hd2 (l : H) : δ (axial U.2.1 l) = 0 := by
        rw [hv.ax]
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add, axial_scale,
          hca, mul_zero, add_zero]
        simp [axial]
      have hd3 (l : H) : δ (U.2.2 l) = x4 * Mixed.unit m0 l := by simp [hv.2.2, couple]
      have hdd := congrArg δ hdet0
      rw [map_zero, deriv_det3Vec_c δ hd1 hd2 hd3] at hdd
      have hpair : pairing (cross3 U.1 (axial U.2.1)) (fun l => x4 * Mixed.unit m0 l) =
          x4 * cross3 U.1 (axial U.2.1) m0 := by
        fin_cases m0 <;> simp [pairing, Mixed.unit] <;> ring
      rw [hpair] at hdd
      have hx4 : x4 = 0 := (mul_eq_zero.mp hdd).resolve_right hcm0
      subst hx4
      simp only [zero_smul, add_zero] at hv
      exact ⟨(hkill3 hv).1, (hkill3 hv).2.1, (hkill3 hv).2.2, rfl⟩
    · refine ⟨(0, arrow (Mixed.unit m0), 0), fun x1 x2 x3 x4 δ hv => ?_⟩
      obtain ⟨k0, hk0⟩ := exists_cross3_ne_zero hM2
      have hcm0 : cross3 U.1 U.2.2 m0 ≠ 0 := by
        intro hz
        have hprop := cross3_prop_of_ortho hv1 hv3 k0 m0
        rw [hz, zero_mul] at hprop
        exact mul_ne_zero hk0 hm0 hprop.symm
      have hd1 (l : H) : δ (U.1 l) = 0 := by simp [hv.1, couple]
      have hd2 (l : H) : δ (axial U.2.1 l) = x4 * Mixed.unit m0 l := by
        rw [hv.ax]
        simp only [Prod.snd_add, Prod.fst_add, Prod.smul_snd, Prod.smul_fst, axial_add, axial_scale,
          hca, axial_arrow, mul_zero, add_zero, zero_add]
      have hd3 (l : H) : δ (U.2.2 l) = 0 := by simp [hv.2.2, couple]
      have hdd := congrArg δ hdet0
      rw [map_zero, deriv_det3Vec_b δ hd1 hd2 hd3] at hdd
      have hpair : pairing (cross3 U.1 U.2.2) (fun l => x4 * Mixed.unit m0 l) =
          x4 * cross3 U.1 U.2.2 m0 := by
        fin_cases m0 <;> simp [pairing, Mixed.unit] <;> ring
      rw [hpair] at hdd
      have hx4 : x4 = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hdd)).resolve_right hcm0
      subst hx4
      simp only [zero_smul, add_zero] at hv
      exact ⟨(hkill3 hv).1, (hkill3 hv).2.1, (hkill3 hv).2.2, rfl⟩
  obtain ⟨P4, hkill4⟩ := hP4_ex
  have hint_zero : ∀ w : Vec n K, Integral w →
      dotADf B k w * (U.1 i * dotADf B k w * quad (B.vec (!k)) w +
        coeffQuadB B k i w * quad (B.vec k) w) = 0 := by
    intro w hw
    choose z hz using hw
    let u_pol : Fin n → Pol n q := fun l => (z l : Pol n q)
    have hpu : p ∘ u_pol = w := by ext l; simp [u_pol, hz]
    have hu_int : Integral u_pol := fun l => ⟨z l, rfl⟩
    obtain ⟨a1, ha1, ha1'⟩ := raw_data4 B k hn h (couple (Mixed.unit i) (Mixed.unit i))
    obtain ⟨a2, ha2, ha2'⟩ := raw_data4 B k hn h (couple (Mixed.unit i) w_vec)
    obtain ⟨a3, ha3, ha3'⟩ := raw_data4 B k hn h (couple w_vec w_vec)
    obtain ⟨a4, ha4, ha4'⟩ := raw_data4 B k hn h P4
    let a5 : Pol n q → K := p ∘ B.V i u_pol 2
    have ha5 : a5 ∈ raw A := raw_fourth _ _ (by omega)
    have ha5' : readData B k a5 = 0 := by
      change extract k (reads B (p ∘ B.V i u_pol 2)) = 0
      rw [fourth_zero B i u_pol hu_int]; rfl
    let L_set := samples (brackets B) ∪ Finset.univ.biUnion (fun a => samples (nest B a))
    obtain ⟨O, ho, hs⟩ := h.control hq hf (fun f : ↥L_set => f.val)
    obtain ⟨x1, x2, x3, x4, x5, hnz, hm⟩ :=
      five_comb O ho ⟨a1, ha1⟩ ⟨a2, ha2⟩ ⟨a3, ha3⟩ ⟨a4, ha4⟩ ⟨a5, ha5⟩
    obtain ⟨δ, hi_δ, hδ⟩ := hs _ hm
    let v_tot := x1 • a1 + x2 • a2 + x3 • a3 + x4 • a4 + x5 • a5
    have hread (a b : Quadratic.I) : δ (B.omegaForm a b) = reads B v_tot a b :=
      atSymbol_field (F := brackets B) (v := v_tot) δ hi_δ
        (fun f hm' => hδ ⟨f, Finset.mem_union_left _ hm'⟩) a b
    have hev : Evolves U δ (readData B k v_tot) := by
      change Evolves (info B k) δ (readData B k v_tot)
      rw [← extract_info]
      exact ⟨fun _ => hread _ _, fun _ _ => hread _ _, fun _ => hread _ _⟩
    have hv_data : readData B k v_tot =
        x1 • couple (Mixed.unit i) (Mixed.unit i) + x2 • couple (Mixed.unit i) w_vec +
        x3 • couple w_vec w_vec + x4 • P4 := by
      simp only [v_tot, map_add, map_smul, ha1', ha2', ha3', ha4', ha5', smul_zero, add_zero]
    rw [hv_data] at hev
    obtain ⟨hx1, hx2, hx3, hx4⟩ := hkill4 x1 x2 x3 x4 δ hev
    subst hx1 hx2 hx3 hx4
    have hx5 : x5 ≠ 0 := by simpa using hnz
    have hv_eq : v_tot = x5 • a5 := by simp [v_tot]
    have hω0 (a b : Quadratic.I) : δ (B.omegaForm a b) = 0 := by
      rw [hread, hv_eq]
      change Pencil.atSymbol ξ (brackets B a b) (x5 • a5) = 0
      rw [map_smul, smul_eq_mul]
      have h0 : reads B (p ∘ B.V i u_pol 2) a b = 0 := by
        rw [fourth_zero B i u_pol hu_int]; rfl
      simpa [reads, a5] using mul_eq_zero_of_right x5 h0
    have hnest (a b c : Quadratic.I) :
        δ (eval₂Hom p ξ (nest B a b c)) = x5 * eval₂Hom p ξ (dx (B.V i u_pol 2) (nest B a b c)) := by
      rw [atSymbol_field (F := nest B a) (v := v_tot) δ hi_δ
        (fun f hm' => hδ ⟨f, Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, hm'⟩)⟩) b c,
        hv_eq, map_smul, smul_eq_mul, Pencil.atSymbol_push]
    have hdH := congrArg δ hH0
    rw [map_zero, deriv_HUniv0_fourth B k i u_pol hu_int x5 δ hω0 hnest, hpu] at hdH
    have hxs : x5 * p A.scale ≠ 0 := mul_ne_zero hx5 A.unit
    rw [mul_assoc (x5 * p A.scale)] at hdH
    exact (mul_eq_zero.mp hdH).resolve_left hxs
  have hsurj_b : Function.Surjective (projection B.F (B.vec k)) := by
    have hmem : member B k 0 = B.vec k := by simp [member]
    simpa only [hmem] using project4 B.F (member_room4 B k 0 h) hn
  have hsurj_c : Function.Surjective (projection B.F (B.vec (!k))) := by
    have hmem : member B (!k) 0 = B.vec (!k) := by simp [member]
    simpa only [hmem] using project4 B.F (member_room4 B (!k) 0 h) hn
  let P_df : Poly n K := linPoly (dotADf B k)
  let P_rem : Poly n K :=
    MvPolynomial.C (U.1 i) * P_df * normPoly (B.vec (!k)) +
      linPoly (coeffQuadB B k i) * normPoly (B.vec k)
  have hprod0 : P_df * P_rem = 0 := by
    apply funext_set (fun _ => Set.range (fun z : ℤ => (z : K)))
      (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := K)))
    intro w' hw'
    have hint : Integral w' := fun l => by
      obtain ⟨z, hz⟩ := hw' l (Set.mem_univ _)
      exact ⟨z, hz.symm⟩
    simp only [P_df, P_rem, map_mul, map_add, eval_linPoly, MvPolynomial.eval_C, eval_norm, map_zero]
    exact hint_zero w' hint
  have hPdf_ne : P_df ≠ 0 := by
    obtain ⟨w1, hw1⟩ := hsurj_b (Mixed.unit i)
    intro h0
    have hev := congrArg (MvPolynomial.eval w1) h0
    simp only [P_df, eval_linPoly, map_zero, dotADf, LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, smul_eq_mul, hw1] at hev
    have hsum : ∑ m : H, U.1 m * (Mixed.unit i : H → K) m = U.1 i := by
      fin_cases i <;> simp [Fin.sum_univ_three, Mixed.unit]
    rw [hsum] at hev
    exact hi hev
  have hPrem0 : P_rem = 0 := (mul_eq_zero.mp hprod0).resolve_left hPdf_ne
  have hL1_ne : (U.1 i • dotADf B k) ≠ 0 := by
    obtain ⟨w1, hw1⟩ := hsurj_b (Mixed.unit i)
    intro h0
    have hev := LinearMap.congr_fun h0 w1
    simp only [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, dotADf,
      LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, hw1] at hev
    have hsum : ∑ m : H, U.1 m * (Mixed.unit i : H → K) m = U.1 i := by
      fin_cases i <;> simp [Fin.sum_univ_three, Mixed.unit]
    rw [hsum] at hev
    exact mul_ne_zero hi hi hev
  exact no_quad_linear_relation B k hL1_ne hsurj_c fun w' => by
    have hev := congrArg (MvPolynomial.eval w') hPrem0
    simpa only [P_rem, P_df, map_add, map_mul, MvPolynomial.eval_C, eval_linPoly, eval_norm,
      map_zero, LinearMap.smul_apply, smul_eq_mul] using hev

end BoardM1

end Gromov.CurvedNonlinear.MovingM1
end
