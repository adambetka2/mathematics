module

public import gromov.curved_nonlinear.eleven.statement
public import gromov.curved_nonlinear.moving_m1
public import gromov.curved_nonlinear.moving_m2_cert
public import gromov.curved_nonlinear.moving_m2_r3

@[expose] public section

/-! # 21-Dimensional 4-Operator Stationary System `Hidden21L` and Kernel Certificates

Constructs and certifies the 21-dimensional stationary witness system `Hidden21L` on
`(a ⊗ a, a ⊗ g, g ⊗ g)` closed under `{D₀, D₁, D₂, L̄}`:

1. **`stationary_witness21L`**: at any stationary root `atAxis p t (axis P f g) = 0`,
   the divided ratio-killing derivation `L̄ = (φ (g h))⁻¹ • (e(a_{nxt h}) D_{prv h} - e(a_{prv h}) D_{nxt h})`
   maps `e(R[X])` into `e(ker(eval₂RingHom p t))` and acts linearly on `(a ⊗ a, a ⊗ g, g ⊗ g)`
   via `Lbar21`, producing a nonzero `State21 K` satisfying `Hidden21L`.
2. **`GL₃` covariance, scaling, and valuation-ring pole descent**:
   - `Hidden21L_conj` and `conjState21_ne_zero`,
   - `hidden21L_scale_BT`, `hidden21L_scale_v`, `hidden21L_scale21T`, `hidden21L_down`,
   - `fixedB_pole_limit21_single` (for `B₄ₐ` fixed-`B` single-`T` descent),
   - `simultaneous_pole_limit21` (for repeated-root simultaneous `(B, T) → (I₃, H₀₁)` descent).
3. **Packed 21-coordinate DAG framework (`ℤ` and `PolyZ`) & three kernel-verified (`decide`)
   certificates**:
   - `hidden21L_I3_H01_zero` (`B = I₃, T = H₀₁`),
   - `hidden21L_B4a_par_zero` (`B = [[1, 1, 0], [-1, 0, 0], [0, 0, 0]], T = E₀₂ + E₁₀`),
   - `hidden21L_B4a_lam_zero` (`B = [[λ, 1, 0], [-1, λ, 0], [0, 0, 0]], T = E₀₂ + E₁₀`,
     `λ² + 1 ≠ 0`).
-/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Eleven.Hidden21L

open Gromov.Curved.Conormal
open Mixed Coupled Polynomial IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red pole red_scale)
open Gromov.CurvedNonlinear.TenFiftySix (PolyZ pTrim pAdd pNeg pSub pScale pMul
  pAddT pSubT pScaleT pMulT pEval pEval_trim pEval_addT pEval_subT pEval_scaleT pEval_mulT)
open Gromov.CurvedNonlinear.MovingM1 (deriv_pow_zero liftPulse)
open Gromov.CurvedNonlinear.MovingM2Cert (tPair tIdx castBlock constBlockP H01Z E02Z E10Z)
open Gromov.CurvedNonlinear.MovingM2R3 (matMul3 matT3 det3 cof3 adj3 conjB conjT
  matMul3_assoc matMul3_smul_left cof3_mul_matT3 matT3_mul_cof3 mul_adj3 adj3_mul
  sum_pair_cof3_G sum_pair_G_cof3 cross_G axial_conjB transport_conjB_vec change_conjT_vec)
open Gromov.CurvedNonlinear.Eleven

/-! ### 1. Stationary Witness Construction for `Hidden21L` -/

section StationaryWitness21

variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {v : State21 R} {z : State21 K} {B T : Block R}

private lemma rep_sub {x y : R} {a b : K} (h : Rep p v z x a) (k : Rep p v z y b) :
    Rep p v z (x - y) (a - b) := by
  simpa [sub_eq_add_neg] using h.add (k.smul (-1))

private lemma rep_neg {x : R} {a : K} (h : Rep p v z x a) : Rep p v z (-x) (-a) := by
  simpa using h.smul (-1)

private lemma carry21_step (h : H) (idx : At21) :
    Rep p v z (step21 B T h v idx) (step21 (push p B) (push p T) h z idx) := by
  rcases idx with ⟨b, i, j⟩
  fin_cases b
  · simp only [step21, axial, push, sub_mul]
    refine Rep.add (Rep.add (Rep.add ?_ ?_) ?_) ?_ <;>
      exact rep_sub ((Rep.base _).smul _) ((Rep.base _).smul _)
  · simp only [step21, axial, push, sub_mul]
    refine Rep.add (Rep.add ?_ ?_) ?_ <;>
      exact rep_sub ((Rep.base _).smul _) ((Rep.base _).smul _)
  · simp only [step21, push]
    refine Rep.add ?_ ?_ <;> exact rep_sub ((Rep.base _).smul _) ((Rep.base _).smul _)

private lemma carry21_Lbar (idx : At21) :
    Rep p v z (Lbar21 B T v idx) (Lbar21 (push p B) (push p T) z idx) := by
  rcases idx with ⟨b, i, j⟩
  fin_cases b
  · dsimp only [Lbar21, push]
    exact rep_sub (rep_neg (Rep.sum fun l => (Rep.base _).smul _))
      (Rep.sum fun l => (Rep.base _).smul _)
  · dsimp only [Lbar21, push]
    exact rep_sub (rep_neg (Rep.sum fun l => (Rep.base _).smul _))
      (Rep.sum fun m => (Rep.base _).smul _)
  · dsimp only [Lbar21, push]
    exact rep_sub (rep_neg (Rep.sum fun m => (Rep.base _).smul _))
      (Rep.sum fun m => (Rep.base _).smul _)

private lemma carry21_op (op : Fin 4) (idx : At21) :
    Rep p v z (op21 B T op v idx) (op21 (push p B) (push p T) op z idx) := by
  fin_cases op
  · exact carry21_step 0 idx
  · exact carry21_step 1 idx
  · exact carry21_step 2 idx
  · exact carry21_Lbar idx

private lemma stable21 [CharZero L] {δ : Derivation ℚ L L} {op : Fin 4}
    (hd : ∀ x, ∃ y, δ (φ x) = φ y ∧ p y = 0)
    (hv : ∀ idx, δ (φ (v idx)) = φ (op21 B T op v idx))
    (hw : Witness p (RingHom.ker φ) v z) :
    Witness p (RingHom.ker φ) v (op21 (push p B) (push p T) op z) := by
  intro c hc
  choose d he hz using fun idx => hd (c idx)
  have he' (idx : At21) : Rep p v z (d idx * v idx + c idx * op21 B T op v idx)
      (p (c idx) * op21 (push p B) (push p T) op z idx) := by
    have hh := ((Rep.base (p := p) (v := v) (x := z) idx).smul (d idx)).add
      ((carry21_op (B := B) (T := T) op idx).smul (c idx))
    rw [hz, zero_mul, zero_add] at hh
    exact hh
  apply (Rep.sum he').zero hw
  change φ (∑ idx, (d idx * v idx + c idx * op21 B T op v idx)) = 0
  rw [← map_zero δ, ← show φ (∑ idx, c idx • v idx) = 0 from hc, map_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun idx _ => by
    rw [smul_eq_mul, map_add, map_mul, map_mul, map_mul, Derivation.leibniz, he, hv,
      smul_eq_mul, smul_eq_mul, mul_comm (φ (d idx)), add_comm]

def products21 (a w : H → R) : State21 R
  | (0, i, j) => a i * a j
  | (1, i, j) => a i * w j
  | (2, i, j) => w i * w j

lemma blind21L [CharZero L] {D : Fin 4 → Derivation ℚ L L} {a w : H → R}
    (hl : RingHom.ker φ ≤ RingHom.ker p)
    (hw : ∃ i, φ (w i) ≠ 0) (ha : φ (see21 (products21 a w)) = 0)
    (hd : ∀ op x, ∃ y, D op (φ x) = φ y ∧ p y = 0)
    (hv : ∀ op idx, D op (φ (products21 a w idx)) = φ (op21 B T op (products21 a w) idx)) :
    ∃ z : State21 K, z ≠ 0 ∧ Hidden21L (push p B) (push p T) z := by
  obtain ⟨i, hi⟩ := hw
  have hm : multipliers (RingHom.ker φ) (products21 a w) ≤ RingHom.ker p := by
    intro x hx
    apply hl
    have he : φ (x * (w i * w i)) = 0 := hx (2, i, i)
    rw [map_mul, map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hi hi)
  obtain ⟨z, hz, h⟩ := witness hm
  have Hstep := fun {y : State21 K} (hy : Witness p (RingHom.ker φ) (products21 a w) y)
    (op : Fin 4) => stable21 (hd op) (hv op) hy
  have ht {y : State21 K} (hy : Witness p (RingHom.ker φ) (products21 a w) y) : see21 y = 0 :=
    (((Rep.base (1, 0, 0)).add (Rep.base (1, 1, 1))).add (Rep.base (1, 2, 2))).zero hy ha
  refine ⟨z, hz, ?_, ?_, ht h, fun op1 => ht (Hstep h op1),
    fun op1 op2 => ht (Hstep (Hstep h op2) op1),
    fun op1 op2 op3 => ht (Hstep (Hstep (Hstep h op3) op2) op1),
    fun op1 op2 op3 op4 => ht (Hstep (Hstep (Hstep (Hstep h op4) op3) op2) op1)⟩
  · intro j k
    apply (Rep.base (0, j, k)).eq _ h
    rw [show products21 a w (0, j, k) = products21 a w (0, k, j) from mul_comm _ _]
    exact Rep.base _
  · intro j k
    apply (Rep.base (2, j, k)).eq _ h
    rw [show products21 a w (2, j, k) = products21 a w (2, k, j) from mul_comm _ _]
    exact Rep.base _

/-- **Stationary 21-dimensional 4-operator witness**: at any stationary root `atAxis p t a = 0`,
combining `D₀, D₁, D₂` with the divided ratio-killing operator `L̄` produces a nonzero `State21 K`
satisfying `Hidden21L`. -/
theorem stationary_witness21L [CharZero K] [CharZero L]
    {P : R → R → R} {f g : H → R} {u : L} {t : K} {D : H → Derivation ℚ L L}
    (hd : Mixed.Direction p φ f g u t)
    (hEv : Evolution P p φ f g u D)
    (hD : ∀ h x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse P f g (prv h) x) * φ (g (nxt h)))
    (hz : ∀ i, atAxis p t (axis P f g) i = 0) :
    ∃ z : State21 K, z ≠ 0 ∧
      Hidden21L (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) z := by
  classical
  let e := eval₂RingHom φ u
  let p0 := eval₂RingHom p t
  let a := axis P f g
  let w := Polynomial.C ∘ g
  let v := products21 a w
  let Bp := crossBlock P f g
  let Tp := triple P f g
  obtain ⟨h, hgh⟩ := hd.live
  let Lh : Derivation ℚ L L := e (a (nxt h)) • D (prv h) - e (a (prv h)) • D (nxt h)
  let Lbar : Derivation ℚ L L := (φ (g h))⁻¹ • Lh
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
  have hLbar_e (Q : R[X]) :
      Lbar (e Q) = e (-(∑ m : H, a m * liftPulse P f g m Q)) := by
    have hLe : Lh (e Q) = -(∑ m : H, e (a m) * e (liftPulse P f g m Q)) * φ (g h) := by
      have h1 : e Q = Q.sum fun d c => φ c * u ^ d := Polynomial.eval₂_eq_sum
      rw [h1, Polynomial.sum, map_sum]
      have hterm (d : ℕ) : Lh (φ (Q.coeff d) * u ^ d) =
          -(∑ m : H, e (a m) * (e (Mixed.pulse P f g m (Q.coeff d)) * u ^ d)) * φ (g h) := by
        rw [Derivation.leibniz, deriv_pow_zero Lh hLu d, smul_eq_mul, smul_eq_mul, mul_zero,
          zero_add, hLx]
        simp only [Fin.sum_univ_three]; ring
      simp_rw [hterm]
      have hlp (m : H) : e (liftPulse P f g m Q) =
          ∑ d ∈ Q.support, e (Mixed.pulse P f g m (Q.coeff d)) * u ^ d := by
        simp only [liftPulse, Polynomial.sum, map_sum, map_mul, map_pow, e, send_X]
      simp_rw [hlp, Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_neg_distrib]
      rw [Finset.sum_comm]
    change (φ (g h))⁻¹ * Lh (e Q) = _
    rw [hLe, map_neg, map_sum]
    have hinv : (φ (g h))⁻¹ * (-(∑ m : H, e (a m) * e (liftPulse P f g m Q)) * φ (g h)) =
        -(∑ m : H, e (a m) * e (liftPulse P f g m Q)) := by
      field_simp [hgh]
    rw [hinv]
    simp only [map_mul]
  have hLbar_a (i : H) : Lbar (e (a i)) = -(∑ l : H, e (Tp i l) * e (a l)) := by
    have hLa : Lh (e (a i)) = -(∑ l : H, e (a l) * e (Tp i l)) * φ (g h) := by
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
    change (φ (g h))⁻¹ * Lh (e (a i)) = _
    rw [hLa]
    have hinv : (φ (g h))⁻¹ * (-(∑ l : H, e (a l) * e (Tp i l)) * φ (g h)) =
        -(∑ l : H, e (a l) * e (Tp i l)) := by field_simp [hgh]
    rw [hinv]
    congr 1
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have hLbar_g (j : H) : Lbar (φ (g j)) = -(∑ m : H, e (Bp m j) * e (a m)) := by
    change (φ (g h))⁻¹ * Lh (φ (g j)) = _
    rw [hLx (g j)]
    have hBp_eq : ∀ m : H, Mixed.pulse P f g m (g j) = Bp m j := fun _ => rfl
    simp_rw [hBp_eq]
    have hinv : (φ (g h))⁻¹ * (-(∑ m : H, e (a m) * e (Bp m j)) * φ (g h)) =
        -(∑ m : H, e (a m) * e (Bp m j)) := by field_simp [hgh]
    rw [hinv]
    congr 1
    exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  let Ops : Fin 4 → Derivation ℚ L L
    | ⟨0, _⟩ => D 0
    | ⟨1, _⟩ => D 1
    | ⟨2, _⟩ => D 2
    | ⟨3, _⟩ => Lbar
  have hhw : ∃ i, e (w i) ≠ 0 := ⟨h, by rwa [show e (w h) = φ (g h) from send_C _ _ _]⟩
  have hha : e (see21 v) = 0 := by
    simpa only [e, v, a, w, see21, products21, pairing, atAxis, Function.comp_apply,
      map_add, map_mul, send_C] using hEv.orthogonal
  have hhd (op : Fin 4) (Q : R[X]) : ∃ y : R[X], Ops op (e Q) = e y ∧ p0 y = 0 := by
    fin_cases op
    · exact (hEv.along 0).fixed (hz 0) Q
    · exact (hEv.along 1).fixed (hz 1) Q
    · exact (hEv.along 2).fixed (hz 2) Q
    · refine ⟨-(∑ m : H, a m * liftPulse P f g m Q), hLbar_e Q, ?_⟩
      simp only [p0, map_neg, map_sum, map_mul]
      rw [Finset.sum_eq_zero, neg_zero]
      intro m _
      rw [show eval₂RingHom p t (a m) = 0 from hz m, zero_mul]
  have hstep_ev (j : H) (idx : At21) : D j (e (v idx)) = e (step21 Bp Tp j v idx) := by
    have H (k) : D j (e (a k)) =
        axial (atBlock φ u Bp) k * e (a j) + change (atBlock φ u Tp) j k (φ ∘ g) := hEv.motion j k
    rcases idx with ⟨b, i, k⟩
    fin_cases b <;>
      simp only [v, w, products21, step21, axial, Function.comp_apply,
        map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul] <;>
      simp only [e, send_C, hEv.column, show ∀ k, D j (eval₂RingHom φ u (a k)) = _ from H,
        transport, change, axial, Function.comp_apply, atBlock, Bp] <;> ring
  have hLbar_ev (idx : At21) : Lbar (e (v idx)) = e (Lbar21 Bp Tp v idx) := by
    have hew (m : H) : e (w m) = φ (g m) := send_C _ _ _
    rcases idx with ⟨b, i, k⟩
    fin_cases b
    · simp only [v, products21, Lbar21, Fin.sum_univ_three, map_mul, map_sub, map_neg, map_add,
        Derivation.leibniz, smul_eq_mul, hLbar_a]
      ring
    · simp only [v, products21, Lbar21, Fin.sum_univ_three, map_mul, map_sub, map_neg, map_add,
        Derivation.leibniz, smul_eq_mul, hew, hLbar_a, hLbar_g]
      ring
    · simp only [v, products21, Lbar21, Fin.sum_univ_three, map_mul, map_sub, map_neg, map_add,
        Derivation.leibniz, smul_eq_mul, hew, hLbar_g]
      ring
  have hhv (op : Fin 4) (idx : At21) : Ops op (e (v idx)) = e (op21 Bp Tp op v idx) := by
    fin_cases op
    · exact hstep_ev 0 idx
    · exact hstep_ev 1 idx
    · exact hstep_ev 2 idx
    · exact hLbar_ev idx
  exact blind21L (D := Ops) hd.passes hhw hha hhd hhv

end StationaryWitness21

/-! ### 2. `GL₃` Covariance, Scaling, and Valuation-Ring Pole Descent for `Hidden21L` -/

section Structural21

variable {K : Type} [CommRing K]

def conjState21 (G : Block K) (v : State21 K) : State21 K
  | (0, i, j) => matMul3 (matMul3 (cof3 G) (fun a b => v (0, a, b))) (matT3 (cof3 G)) i j
  | (1, i, j) => matMul3 (matMul3 (cof3 G) (fun a b => v (1, a, b))) (matT3 G) i j
  | (2, i, j) => matMul3 (matMul3 G (fun a b => v (2, a, b))) (matT3 G) i j

lemma conjState21_sym0 (G : Block K) (v : State21 K)
    (hs : ∀ i j, v (0, i, j) = v (0, j, i)) (i j : H) :
    conjState21 G v (0, i, j) = conjState21 G v (0, j, i) := by
  simp only [conjState21, matMul3, matT3, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs b a]; ring

lemma conjState21_sym2 (G : Block K) (v : State21 K)
    (hs : ∀ i j, v (2, i, j) = v (2, j, i)) (i j : H) :
    conjState21 G v (2, i, j) = conjState21 G v (2, j, i) := by
  simp only [conjState21, matMul3, matT3, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs b a]; ring

lemma conjState21_see (G : Block K) (v : State21 K) :
    see21 (conjState21 G v) = det3 G * see21 v := by
  have h2 : ∑ i : H, conjState21 G v (1, i, i) =
      ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * v (1, a, b) := by
    simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
  have h3 : ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * v (1, a, b) =
      det3 G * ∑ a : H, v (1, a, a) := by
    simp_rw [matT3_mul_cof3]; simp [Finset.mul_sum]
  simpa [see21, Fin.sum_univ_three] using h2.trans h3

lemma see21_add (v w : State21 K) : see21 (v + w) = see21 v + see21 w := by
  simp only [see21, Pi.add_apply]; ring

lemma see21_smul (c : K) (v : State21 K) : see21 (c • v) = c * see21 v := by
  simp only [see21, Pi.smul_apply, smul_eq_mul]; ring

lemma see21_sum {ι : Type} (s : Finset ι) (f : ι → State21 K) :
    see21 (∑ x ∈ s, f x) = ∑ x ∈ s, see21 (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [see21]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, see21_add, ih]

lemma op21_add (B T : Block K) (op : Fin 4) (v w : State21 K) :
    op21 B T op (v + w) = op21 B T op v + op21 B T op w := by
  funext ⟨b, i, j⟩
  fin_cases op <;> fin_cases b <;>
    simp only [op21, step21, Lbar21, Pi.add_apply, Fin.sum_univ_three] <;> ring

lemma op21_smul (B T : Block K) (op : Fin 4) (c : K) (v : State21 K) :
    op21 B T op (c • v) = c • op21 B T op v := by
  funext ⟨b, i, j⟩
  fin_cases op <;> fin_cases b <;>
    simp only [op21, step21, Lbar21, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] <;> ring

lemma op21_sum {ι : Type} (B T : Block K) (op : Fin 4) (s : Finset ι) (f : ι → State21 K) :
    op21 B T op (∑ x ∈ s, f x) = ∑ x ∈ s, op21 B T op (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext ⟨b, i, j⟩
    fin_cases op <;> fin_cases b <;> simp [op21, step21, Lbar21]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, op21_add, ih]

lemma step21_conjState21 (G B T : Block K) (h : H) (v : State21 K) :
    step21 (conjB G B) (conjT G T) h (conjState21 G v) =
      ∑ r : H, cof3 G h r • conjState21 G (step21 B T r v) := by
  funext ⟨b, i, j⟩
  fin_cases b
  · simp only [step21, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ht1 : axial (conjB G B) i * conjState21 G v (0, h, j) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H, cof3 G i a * cof3 G j c * (axial B a * v (0, r, c)) := by
      rw [axial_conjB]; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht2 : axial (conjB G B) j * conjState21 G v (0, i, h) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H, cof3 G i a * cof3 G j c * (axial B c * v (0, a, r)) := by
      rw [axial_conjB]; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht3 : Mixed.change (conjT G T) h i (fun l => conjState21 G v (1, j, l)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          cof3 G i a * cof3 G j c * Mixed.change T r a (fun l => v (1, c, l)) := by
      have harg : (fun l => conjState21 G v (1, j, l)) =
          fun l => ∑ s : H, G l s * ∑ c : H, cof3 G j c * v (1, c, s) := by
        funext l; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, change_conjT_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Mixed.change, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have ht4 : Mixed.change (conjT G T) h j (fun l => conjState21 G v (1, i, l)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          cof3 G i a * cof3 G j c * Mixed.change T r c (fun l => v (1, a, l)) := by
      have harg : (fun l => conjState21 G v (1, i, l)) =
          fun l => ∑ s : H, G l s * ∑ a : H, cof3 G i a * v (1, a, s) := by
        funext l; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, change_conjT_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hpull (c : H) : cof3 G j c * Mixed.change T r c (fun s => ∑ a : H, cof3 G i a * v (1, a, s)) =
          ∑ a : H, cof3 G i a * cof3 G j c * Mixed.change T r c (fun l => v (1, a, l)) := by
        simp only [Mixed.change, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpull]; rw [Finset.sum_comm]
    change (axial (conjB G B) i * conjState21 G v (0, h, j) +
        Mixed.change (conjT G T) h i (fun l => conjState21 G v (1, j, l))) +
        axial (conjB G B) j * conjState21 G v (0, i, h) +
        Mixed.change (conjT G T) h j (fun l => conjState21 G v (1, i, l)) = _
    rw [ht1, ht2, ht3, ht4, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add]
    congr 1
    simp only [conjState21, matMul3, matT3, step21, Mixed.change, Fin.sum_univ_three]; ring
  · simp only [step21, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ht1 : axial (conjB G B) i * conjState21 G v (1, h, j) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H, cof3 G i a * G j c * (axial B a * v (1, r, c)) := by
      rw [axial_conjB]; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht2 : Mixed.change (conjT G T) h i (fun l => conjState21 G v (2, l, j)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          cof3 G i a * G j c * Mixed.change T r a (fun l => v (2, l, c)) := by
      have harg : (fun l => conjState21 G v (2, l, j)) =
          fun l => ∑ s : H, G l s * ∑ c : H, G j c * v (2, s, c) := by
        funext l; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, change_conjT_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Mixed.change, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have ht3 : transport (conjB G B) h j (fun l => conjState21 G v (1, i, l)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          cof3 G i a * G j c * transport B r c (fun l => v (1, a, l)) := by
      have harg : (fun l => conjState21 G v (1, i, l)) =
          fun l => ∑ s : H, G l s * ∑ a : H, cof3 G i a * v (1, a, s) := by
        funext l; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, transport_conjB_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hpull (c : H) : G j c * transport B r c (fun s => ∑ a : H, cof3 G i a * v (1, a, s)) =
          ∑ a : H, cof3 G i a * G j c * transport B r c (fun l => v (1, a, l)) := by
        simp only [transport, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpull]; rw [Finset.sum_comm]
    change axial (conjB G B) i * conjState21 G v (1, h, j) +
        Mixed.change (conjT G T) h i (fun l => conjState21 G v (2, l, j)) +
        transport (conjB G B) h j (fun l => conjState21 G v (1, i, l)) = _
    rw [ht1, ht2, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← mul_add]
    congr 1
    simp only [conjState21, matMul3, matT3, step21, Mixed.change, transport, Fin.sum_univ_three]; ring
  · simp only [step21, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ht1 : transport (conjB G B) h i (fun l => conjState21 G v (2, l, j)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          G i a * G j c * transport B r a (fun l => v (2, l, c)) := by
      have harg : (fun l => conjState21 G v (2, l, j)) =
          fun l => ∑ s : H, G l s * ∑ c : H, G j c * v (2, s, c) := by
        funext l; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, transport_conjB_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [transport, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    have ht2 : transport (conjB G B) h j (fun l => conjState21 G v (2, i, l)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          G i a * G j c * transport B r c (fun l => v (2, a, l)) := by
      have harg : (fun l => conjState21 G v (2, i, l)) =
          fun l => ∑ s : H, G l s * ∑ a : H, G i a * v (2, a, s) := by
        funext l; simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, transport_conjB_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hpull (c : H) : G j c * transport B r c (fun s => ∑ a : H, G i a * v (2, a, s)) =
          ∑ a : H, G i a * G j c * transport B r c (fun l => v (2, a, l)) := by
        simp only [transport, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpull]; rw [Finset.sum_comm]
    change transport (conjB G B) h i (fun l => conjState21 G v (2, l, j)) +
        transport (conjB G B) h j (fun l => conjState21 G v (2, i, l)) = _
    rw [ht1, ht2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add]
    congr 1
    simp only [conjState21, matMul3, matT3, step21, transport, Fin.sum_univ_three]; ring

lemma Lbar21_conjState21 (G B T : Block K) (v : State21 K) :
    Lbar21 (conjB G B) (conjT G T) (conjState21 G v) =
      det3 G • conjState21 G (Lbar21 B T v) := by
  funext ⟨b, i, j⟩
  have hT_form (a l : H) : conjT G T a l = ∑ r : H, G l r * ∑ p : H, cof3 G a p * T p r := by
    simp only [conjT, matMul3, matT3, Fin.sum_univ_three]; ring
  have hB_form (m c : H) : conjB G B m c = ∑ r : H, G m r * ∑ q : H, G c q * B r q := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  fin_cases b
  · simp only [Lbar21, Pi.smul_apply, smul_eq_mul]
    have hV0L (l : H) : conjState21 G v (0, l, j) =
        ∑ s : H, cof3 G l s * ∑ q : H, cof3 G j q * v (0, s, q) := by
      simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have hV0R (l : H) : conjState21 G v (0, i, l) =
        ∑ s : H, cof3 G l s * ∑ p : H, cof3 G i p * v (0, p, s) := by
      simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht1 : ∑ l : H, conjT G T i l * conjState21 G v (0, l, j) =
        det3 G * ∑ r : H, (∑ p : H, cof3 G i p * T p r) * (∑ q : H, cof3 G j q * v (0, r, q)) := by
      simp_rw [hT_form i, hV0L]
      exact sum_pair_G_cof3 G _ _
    have ht2 : ∑ l : H, conjT G T j l * conjState21 G v (0, i, l) =
        det3 G * ∑ r : H, (∑ q : H, cof3 G j q * T q r) * (∑ p : H, cof3 G i p * v (0, p, r)) := by
      simp_rw [hT_form j, hV0R]
      exact sum_pair_G_cof3 G _ _
    rw [ht1, ht2]
    simp only [conjState21, matMul3, matT3, Lbar21, Fin.sum_univ_three]; ring
  · simp only [Lbar21, Pi.smul_apply, smul_eq_mul]
    have hV1L (l : H) : conjState21 G v (1, l, j) =
        ∑ s : H, cof3 G l s * ∑ q : H, G j q * v (1, s, q) := by
      simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have hV0R (m : H) : conjState21 G v (0, i, m) =
        ∑ s : H, cof3 G m s * ∑ p : H, cof3 G i p * v (0, p, s) := by
      simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht1 : ∑ l : H, conjT G T i l * conjState21 G v (1, l, j) =
        det3 G * ∑ r : H, (∑ p : H, cof3 G i p * T p r) * (∑ q : H, G j q * v (1, r, q)) := by
      simp_rw [hT_form i, hV1L]
      exact sum_pair_G_cof3 G _ _
    have ht2 : ∑ m : H, conjB G B m j * conjState21 G v (0, i, m) =
        det3 G * ∑ r : H, (∑ q : H, G j q * B r q) * (∑ p : H, cof3 G i p * v (0, p, r)) := by
      simp_rw [hB_form _ j, hV0R]
      exact sum_pair_G_cof3 G _ _
    rw [ht1, ht2]
    simp only [conjState21, matMul3, matT3, Lbar21, Fin.sum_univ_three]; ring
  · simp only [Lbar21, Pi.smul_apply, smul_eq_mul]
    have hV1a (m c : H) : conjState21 G v (1, m, c) =
        ∑ s : H, cof3 G m s * ∑ q : H, G c q * v (1, s, q) := by
      simp only [conjState21, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht1 : ∑ m : H, conjB G B m i * conjState21 G v (1, m, j) =
        det3 G * ∑ r : H, (∑ p : H, G i p * B r p) * (∑ q : H, G j q * v (1, r, q)) := by
      simp_rw [hB_form _ i, hV1a _ j]
      exact sum_pair_G_cof3 G _ _
    have ht2 : ∑ m : H, conjB G B m j * conjState21 G v (1, m, i) =
        det3 G * ∑ r : H, (∑ q : H, G j q * B r q) * (∑ p : H, G i p * v (1, r, p)) := by
      simp_rw [hB_form _ j, hV1a _ i]
      exact sum_pair_G_cof3 G _ _
    rw [ht1, ht2]
    simp only [conjState21, matMul3, matT3, Lbar21, Fin.sum_univ_three]; ring

private def opMat21 (G : Block K) (a b : Fin 4) : K :=
  if ha : a.val < 3 then
    if hb : b.val < 3 then cof3 G ⟨a.val, ha⟩ ⟨b.val, hb⟩ else 0
  else
    if b.val = 3 then det3 G else 0

private lemma op21_conjState21 (G B T : Block K) (a : Fin 4) (v : State21 K) :
    op21 (conjB G B) (conjT G T) a (conjState21 G v) =
      ∑ b : Fin 4, opMat21 G a b • conjState21 G (op21 B T b v) := by
  fin_cases a
  · rw [Fin.sum_univ_four]; simp [op21, opMat21, step21_conjState21, Fin.sum_univ_three]
  · rw [Fin.sum_univ_four]; simp [op21, opMat21, step21_conjState21, Fin.sum_univ_three]
  · rw [Fin.sum_univ_four]; simp [op21, opMat21, step21_conjState21, Fin.sum_univ_three]
  · rw [Fin.sum_univ_four]; simp [op21, opMat21, Lbar21_conjState21]

/-- `GL₃` covariance of `Hidden21L`. -/
theorem Hidden21L_conj (G B T : Block K) {v : State21 K} (hh : Hidden21L B T v) :
    Hidden21L (conjB G B) (conjT G T) (conjState21 G v) := by
  rcases hh with ⟨hs0, hs2, h0, h1, h2, h3, h4⟩
  refine ⟨conjState21_sym0 G v hs0, conjState21_sym2 G v hs2, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conjState21_see, h0, mul_zero]
  · intro a
    rw [op21_conjState21, see21_sum]
    exact Finset.sum_eq_zero fun b _ => by rw [see21_smul, conjState21_see, h1 b, mul_zero, mul_zero]
  · intro a b
    rw [op21_conjState21, op21_sum, see21_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [op21_smul, op21_conjState21, see21_smul, see21_sum]
    rw [Finset.sum_eq_zero fun s _ => by rw [see21_smul, conjState21_see, h2 s r, mul_zero, mul_zero],
      mul_zero]
  · intro a b c
    rw [op21_conjState21, op21_sum, op21_sum, see21_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [op21_smul, op21_conjState21, op21_smul, op21_sum, see21_smul, see21_sum]
    rw [Finset.sum_eq_zero (fun s _ => by
      rw [op21_smul, op21_conjState21, see21_smul, see21_sum]
      rw [Finset.sum_eq_zero fun t _ => by
        rw [see21_smul, conjState21_see, h3 t s r, mul_zero, mul_zero], mul_zero]), mul_zero]
  · intro a b c d
    rw [op21_conjState21, op21_sum, op21_sum, op21_sum, see21_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [op21_smul, op21_conjState21, op21_smul, op21_sum, op21_smul, op21_sum, see21_smul, see21_sum]
    rw [Finset.sum_eq_zero (fun s _ => by
      rw [op21_smul, op21_conjState21, op21_smul, op21_sum, see21_smul, see21_sum]
      rw [Finset.sum_eq_zero (fun t _ => by
        rw [op21_smul, op21_conjState21, see21_smul, see21_sum]
        rw [Finset.sum_eq_zero fun u _ => by
          rw [see21_smul, conjState21_see, h4 u t s r, mul_zero, mul_zero], mul_zero]), mul_zero]),
      mul_zero]

lemma conjState21_ne_zero {F : Type} [Field F] {G : Block F} (hG : det3 G ≠ 0) {v : State21 F}
    (hv : v ≠ 0) : conjState21 G v ≠ 0 := by
  intro h0
  apply hv
  have hmul_left (A B M : Block F) (hAB : ∀ i j, matMul3 A B i j = if i = j then det3 G else 0)
      (i j : H) : matMul3 A (matMul3 B M) i j = det3 G * M i j := by
    rw [← matMul3_assoc]; change ∑ k : H, matMul3 A B i k * M k j = _; simp_rw [hAB]; simp
  have hmul_right (M A B : Block F) (hAB : ∀ i j, matMul3 A B i j = if i = j then det3 G else 0)
      (i j : H) : matMul3 (matMul3 M A) B i j = det3 G * M i j := by
    rw [matMul3_assoc]; change ∑ k : H, M i k * matMul3 A B k j = _; simp_rw [hAB]; simp [mul_comm]
  funext ⟨b, i, j⟩
  fin_cases b
  · let M : Block F := fun a c => v (0, a, c)
    have hM0 : matMul3 (matMul3 (cof3 G) M) (matT3 (cof3 G)) = 0 := by
      funext a c; exact congrFun h0 (0, a, c)
    have h1 := congrFun (congrFun (congrArg (fun X => matMul3 (matMul3 (matT3 G) X) G) hM0) i) j
    have hzero : matMul3 (matMul3 (matT3 G) (0 : Block F)) G i j = 0 := by simp [matMul3]
    rw [hzero] at h1
    have h2 : matMul3 (matMul3 (matT3 G) (matMul3 (matMul3 (cof3 G) M) (matT3 (cof3 G)))) G i j =
        (det3 G) ^ 2 * M i j := by
      rw [← matMul3_assoc (matT3 G)]
      have hl : matMul3 (matT3 G) (matMul3 (cof3 G) M) = det3 G • M := by
        funext a c; exact hmul_left (matT3 G) (cof3 G) M (matT3_mul_cof3 G) a c
      rw [hl, matMul3_smul_left, matMul3_smul_left]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hr : matMul3 (matMul3 M (matT3 (cof3 G))) G i j = det3 G * M i j :=
        hmul_right M (matT3 (cof3 G)) G (adj3_mul G) i j
      rw [hr]; ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hG)
  · let M : Block F := fun a c => v (1, a, c)
    have hM0 : matMul3 (matMul3 (cof3 G) M) (matT3 G) = 0 := by
      funext a c; exact congrFun h0 (1, a, c)
    have h1 := congrFun (congrFun (congrArg (fun X => matMul3 (matMul3 (matT3 G) X) (cof3 G)) hM0) i) j
    have hzero : matMul3 (matMul3 (matT3 G) (0 : Block F)) (cof3 G) i j = 0 := by simp [matMul3]
    rw [hzero] at h1
    have h2 : matMul3 (matMul3 (matT3 G) (matMul3 (matMul3 (cof3 G) M) (matT3 G))) (cof3 G) i j =
        (det3 G) ^ 2 * M i j := by
      rw [← matMul3_assoc (matT3 G)]
      have hl : matMul3 (matT3 G) (matMul3 (cof3 G) M) = det3 G • M := by
        funext a c; exact hmul_left (matT3 G) (cof3 G) M (matT3_mul_cof3 G) a c
      rw [hl, matMul3_smul_left, matMul3_smul_left]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hmul_right M (matT3 G) (cof3 G) (matT3_mul_cof3 G) i j]; ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hG)
  · let M : Block F := fun a c => v (2, a, c)
    have hM0 : matMul3 (matMul3 G M) (matT3 G) = 0 := by
      funext a c; exact congrFun h0 (2, a, c)
    have h1 := congrFun (congrFun (congrArg (fun X => matMul3 (matMul3 (adj3 G) X) (cof3 G)) hM0) i) j
    have hzero : matMul3 (matMul3 (adj3 G) (0 : Block F)) (cof3 G) i j = 0 := by simp [matMul3]
    rw [hzero] at h1
    have h2 : matMul3 (matMul3 (adj3 G) (matMul3 (matMul3 G M) (matT3 G))) (cof3 G) i j =
        (det3 G) ^ 2 * M i j := by
      rw [← matMul3_assoc (adj3 G)]
      have hl : matMul3 (adj3 G) (matMul3 G M) = det3 G • M := by
        funext a c; exact hmul_left (adj3 G) G M (adj3_mul G) a c
      rw [hl, matMul3_smul_left, matMul3_smul_left]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hmul_right M (matT3 G) (cof3 G) (matT3_mul_cof3 G) i j]; ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hG)

lemma op21_scale_BT (B T : Block K) (s : K) (op : Fin 4) (v : State21 K) :
    op21 (s • B) (s • T) op v = s • op21 B T op v := by
  funext ⟨b, i, j⟩
  fin_cases op <;> fin_cases b <;>
    simp only [op21, step21, Lbar21, axial, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three] <;> ring

lemma hidden21L_scale_BT {B T : Block K} {v : State21 K} (s : K) (hh : Hidden21L B T v) :
    Hidden21L (s • B) (s • T) v := by
  rcases hh with ⟨hs0, hs2, h0, h1, h2, h3, h4⟩
  refine ⟨hs0, hs2, h0, ?_, ?_, ?_, ?_⟩
  · intro a; simp only [op21_scale_BT, see21_smul, h1 a, mul_zero]
  · intro a b; simp only [op21_scale_BT, op21_smul, see21_smul, h2 a b, mul_zero]
  · intro a b c; simp only [op21_scale_BT, op21_smul, see21_smul, h3 a b c, mul_zero]
  · intro a b c d; simp only [op21_scale_BT, op21_smul, see21_smul, h4 a b c d, mul_zero]

lemma hidden21L_scale_v {B T : Block K} {v : State21 K} (t : K) (hh : Hidden21L B T v) :
    Hidden21L B T (t • v) := by
  rcases hh with ⟨hs0, hs2, h0, h1, h2, h3, h4⟩
  refine ⟨fun i j => by simp [hs0 i j], fun i j => by simp [hs2 i j],
    by rw [see21_smul, h0, mul_zero], ?_, ?_, ?_, ?_⟩
  · intro a; simp [op21_smul, see21_smul, h1 a]
  · intro a b; simp [op21_smul, see21_smul, h2 a b]
  · intro a b c; simp [op21_smul, see21_smul, h3 a b c]
  · intro a b c d; simp [op21_smul, see21_smul, h4 a b c d]

/-- Weight-graded `T`-scaling `(V₀, V₁, V₂) ↦ (s² V₀, s V₁, V₂)` intertwining `Hidden21L B T`
with `Hidden21L B (s • T)`. -/
def scale21T (s : K) (v : State21 K) : State21 K
  | (0, i, j) => s ^ 2 * v (0, i, j)
  | (1, i, j) => s * v (1, i, j)
  | (2, i, j) => v (2, i, j)

lemma scale21T_ne_zero {F : Type} [Field F] {s : F} (hs : s ≠ 0) {v : State21 F} (hv : v ≠ 0) :
    scale21T s v ≠ 0 := by
  intro h0; apply hv; funext ⟨b, i, j⟩
  have hij := congrFun h0 (b, i, j)
  fin_cases b
  · exact (mul_eq_zero.mp hij).resolve_left (pow_ne_zero 2 hs)
  · exact (mul_eq_zero.mp hij).resolve_left hs
  · exact hij

lemma see21_scale21T (s : K) (v : State21 K) : see21 (scale21T s v) = s * see21 v := by
  simp only [see21, scale21T]; ring

private def opScale21T (s : K) (op : Fin 4) : K := if op.val = 3 then s else 1

private lemma op21_scale21T (B T : Block K) (s : K) (op : Fin 4) (v : State21 K) :
    op21 B (s • T) op (scale21T s v) = opScale21T s op • scale21T s (op21 B T op v) := by
  funext ⟨b, i, j⟩
  fin_cases op <;> fin_cases b <;>
    simp only [op21, step21, Lbar21, scale21T, opScale21T, Pi.smul_apply, smul_eq_mul,
      Fin.sum_univ_three, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff,
      ↓reduceIte, one_mul] <;> ring

lemma hidden21L_scale21T {B T : Block K} {v : State21 K} (s : K) (hh : Hidden21L B T v) :
    Hidden21L B (s • T) (scale21T s v) := by
  rcases hh with ⟨hs0, hs2, h0, h1, h2, h3, h4⟩
  refine ⟨fun i j => by simp [scale21T, hs0 i j], fun i j => by simp [scale21T, hs2 i j],
    by rw [see21_scale21T, h0, mul_zero], ?_, ?_, ?_, ?_⟩
  · intro a
    rw [op21_scale21T, see21_smul, see21_scale21T, h1 a, mul_zero, mul_zero]
  · intro a b
    rw [op21_scale21T, op21_smul, op21_scale21T, see21_smul, see21_smul, see21_scale21T, h2 a b]
    ring
  · intro a b c
    simp only [op21_scale21T, op21_smul, see21_smul, see21_scale21T, h3 a b c, mul_zero]
  · intro a b c d
    simp only [op21_scale21T, op21_smul, see21_smul, see21_scale21T, h4 a b c d, mul_zero]

private lemma red_neg {F : Type} [Field F] {V : ValuationSubring F}
    {a : F} {b : ResidueField V} (h : Red V a b) : Red V (-a) (-b) := by
  have h0 : Red V (0 : F) (0 : ResidueField V) := ⟨0, rfl, map_zero _⟩
  simpa using h0.sub h

private lemma op21_red {F : Type} [Field F] {V : ValuationSubring F}
    {B T : Block F} {v : State21 F}
    {B' T' : Block (ResidueField V)} {w : State21 (ResidueField V)}
    (hb : ∀ i j, Red V (B i j) (B' i j)) (ht : ∀ i j, Red V (T i j) (T' i j))
    (hv : ∀ idx, Red V (v idx) (w idx)) (op : Fin 4) (idx : At21) :
    Red V (op21 B T op v idx) (op21 B' T' op w idx) := by
  have hax (i : H) : Red V (axial B i) (axial B' i) := (hb _ _).sub (hb _ _)
  rcases idx with ⟨b, i, j⟩
  fin_cases op <;> fin_cases b
  all_goals
    simp only [op21, step21, Lbar21, Fin.sum_univ_three]
    first
    | exact ((((hax _).mul (hv _)).add (((ht _ _).mul (hv _)).sub ((ht _ _).mul (hv _)))).add
        ((hax _).mul (hv _))).add (((ht _ _).mul (hv _)).sub ((ht _ _).mul (hv _)))
    | exact (((hax _).mul (hv _)).add (((ht _ _).mul (hv _)).sub ((ht _ _).mul (hv _)))).add
        (((hb _ _).mul (hv _)).sub ((hb _ _).mul (hv _)))
    | exact (((hb _ _).mul (hv _)).sub ((hb _ _).mul (hv _))).add
        (((hb _ _).mul (hv _)).sub ((hb _ _).mul (hv _)))
    | exact (red_neg ((((ht _ _).mul (hv _)).add ((ht _ _).mul (hv _))).add ((ht _ _).mul (hv _)))).sub
        ((((ht _ _).mul (hv _)).add ((ht _ _).mul (hv _))).add ((ht _ _).mul (hv _)))
    | exact (red_neg ((((ht _ _).mul (hv _)).add ((ht _ _).mul (hv _))).add ((ht _ _).mul (hv _)))).sub
        ((((hb _ _).mul (hv _)).add ((hb _ _).mul (hv _))).add ((hb _ _).mul (hv _)))
    | exact (red_neg ((((hb _ _).mul (hv _)).add ((hb _ _).mul (hv _))).add ((hb _ _).mul (hv _)))).sub
        ((((hb _ _).mul (hv _)).add ((hb _ _).mul (hv _))).add ((hb _ _).mul (hv _)))

theorem hidden21L_down {F : Type} [Field F] {V : ValuationSubring F}
    {B T : Block F} {v : State21 F}
    {B' T' : Block (ResidueField V)} {w : State21 (ResidueField V)}
    (hh : Hidden21L B T v)
    (hb : ∀ i j, Red V (B i j) (B' i j)) (ht : ∀ i j, Red V (T i j) (T' i j))
    (hv : ∀ idx, Red V (v idx) (w idx)) :
    Hidden21L B' T' w := by
  have hsee {u : State21 F} {u' : State21 (ResidueField V)}
      (hr : ∀ idx, Red V (u idx) (u' idx)) (hz : see21 u = 0) : see21 u' = 0 :=
    (((hr (1, 0, 0)).add (hr (1, 1, 1))).add (hr (1, 2, 2))).zero hz
  rcases hh with ⟨hs0, hs2, h0, h1, h2, h3, h4⟩
  refine ⟨fun i j => sub_eq_zero.mp (((hv (0, i, j)).sub (hv (0, j, i))).zero (sub_eq_zero.mpr (hs0 i j))),
    fun i j => sub_eq_zero.mp (((hv (2, i, j)).sub (hv (2, j, i))).zero (sub_eq_zero.mpr (hs2 i j))),
    hsee hv h0,
    fun a => hsee (op21_red hb ht hv a) (h1 a),
    fun a b => hsee (op21_red hb ht (op21_red hb ht hv b) a) (h2 a b),
    fun a b c => hsee (op21_red hb ht (op21_red hb ht (op21_red hb ht hv c) b) a) (h3 a b c),
    fun a b c d => hsee (op21_red hb ht (op21_red hb ht (op21_red hb ht (op21_red hb ht hv d) c) b) a) (h4 a b c d)⟩

private lemma red_int_of_ker {F : Type} [Field F] [CharZero F] {δ : Derivation ℚ F F}
    {V : ValuationSubring F} (hV : ∀ a, δ a = 0 → a ∈ V) (m : ℤ) :
    Red V (m : F) (m : ResidueField V) := by
  have hm : (m : F) ∈ V := hV _ (by simp)
  refine ⟨⟨(m : F), hm⟩, rfl, ?_⟩
  have h1 : (⟨(m : F), hm⟩ : V) = (m : V) := Subtype.ext (by simp)
  rw [h1, map_intCast]

/-- **Fixed-`B` single-`T` pole valuation descent for `Hidden21L`** (used for `B₄ₐ`). -/
theorem fixedB_pole_limit21_single {F : Type} [Field F] [CharZero F] {e : ℕ}
    {B T : Block F} {C0 : Block ℤ} {v : State21 F} {δ : Derivation ℚ F F} {w : F}
    (i0 j0 : H) (extras : Fin e → F)
    (hB : ∀ i j, δ (B i j) = 0)
    (hT : ∀ i j, δ (T i j) = w * castBlock C0 i j)
    (hC0 : C0 i0 j0 = 1) (hw : w ≠ 0)
    (hex : ∀ r, δ (extras r) = 0 ∧ extras r ≠ 0)
    (hv : v ≠ 0) (hh : Hidden21L B T v) :
    ∃ (V : ValuationSubring F) (hV : ∀ a, δ a = 0 → a ∈ V)
      (_ : CharZero (ResidueField V)) (wbar : State21 (ResidueField V)),
      wbar ≠ 0 ∧
      (∀ r, residue V ⟨extras r, hV _ (hex r).1⟩ ≠ 0) ∧
      Hidden21L (fun i j => residue V ⟨B i j, hV _ (hB i j)⟩) (castBlock C0) wbar := by
  let u : F := T i0 j0
  have hdu : δ u ≠ 0 := by
    have h1 := hT i0 j0
    simp only [u, castBlock, hC0, Int.cast_one, mul_one] at h1 ⊢
    rwa [h1]
  have hu_ne : u ≠ 0 := fun h0 => hdu (by rw [h0, map_zero])
  obtain ⟨V, hV⟩ := pole hdu
  let ρ := residue V
  have hC : ∀ q : ℚ, algebraMap ℚ F q ∈ V := fun q => hV.1 _ (δ.map_algebraMap _)
  let rQ := (algebraMap ℚ F).codRestrict V.toSubring hC
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp rQ).injective).mp inferInstance
  let s : F := u⁻¹
  have hsu : Red V (s * u) 1 := by
    rw [inv_mul_cancel₀ hu_ne]; exact ⟨1, rfl, map_one _⟩
  have hs0 : Red V s 0 := red_scale hV hdu hsu
  have hB_red (i j : H) : Red V (B i j) (ρ ⟨B i j, hV.1 _ (hB i j)⟩) := ⟨_, rfl, rfl⟩
  have hZ (m : ℤ) : δ (m : F) = 0 := by simp
  have hT_red (i j : H) : Red V ((s • T) i j) (castBlock C0 i j) := by
    let rem : F := T i j - u * castBlock C0 i j
    have hrem_d : δ rem = 0 := by
      have hu_d : δ u = w := by
        have h1 := hT i0 j0; simp only [u, castBlock, hC0, Int.cast_one, mul_one] at h1 ⊢; exact h1
      simp only [rem, map_sub, Derivation.leibniz, smul_eq_mul, hT, hu_d, castBlock, hZ]
      ring
    have hrem : Red V rem (ρ ⟨rem, hV.1 _ hrem_d⟩) := ⟨_, rfl, rfl⟩
    have h1 := (hs0.mul hrem).add (hsu.mul (red_int_of_ker hV.1 (C0 i j)))
    have heq : s * rem + s * u * (C0 i j : F) = (s • T) i j := by
      simp only [rem, castBlock, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, zero_mul, zero_add, one_mul] at h1
    exact h1
  have hs_ne : s ≠ 0 := inv_ne_zero hu_ne
  let vs : State21 F := scale21T s v
  have hvs_ne : vs ≠ 0 := scale21T_ne_zero hs_ne hv
  obtain ⟨u', t', k', hk', hu'⟩ := normalize V vs (Function.ne_iff.mp hvs_ne)
  let wbar : State21 (ResidueField V) := fun idx => ρ (u' idx)
  have hwbar_ne : wbar ≠ 0 := by
    intro h0; have := congrFun h0 k'; simp [wbar, hk'] at this
  have hv_red (idx : At21) : Red V ((t' • vs) idx) (wbar idx) := ⟨u' idx, hu' idx, rfl⟩
  have hex_bar (r : Fin e) : ρ ⟨extras r, hV.1 _ (hex r).1⟩ ≠ 0 := by
    have hinv_d : δ (extras r)⁻¹ = 0 := MovingM2R3.deriv_inv_eq_zero (hex r).1
    have hmul : (⟨extras r, hV.1 _ (hex r).1⟩ : V) * ⟨(extras r)⁻¹, hV.1 _ hinv_d⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ (hex r).2)
    intro hz
    have h1 := congrArg ρ hmul
    rw [map_mul, map_one, hz, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨V, hV.1, inferInstance, wbar, hwbar_ne, hex_bar,
    hidden21L_down (hidden21L_scale_v t' (hidden21L_scale21T s hh)) hB_red hT_red hv_red⟩

/-- **Simultaneous `(B, T)` pole valuation descent for `Hidden21L`** (used at repeated roots
to descend directly to `(I₃, H₀₁)` without classifying symmetric `B₀`). -/
theorem simultaneous_pole_limit21 {F : Type} [Field F] [CharZero F]
    {B T : Block F} {B1 T1 : Block ℤ} {v : State21 F} {δ : Derivation ℚ F F} {x : F}
    (i0 j0 : H)
    (hB : ∀ i j, δ (B i j) = x * castBlock B1 i j)
    (hT : ∀ i j, δ (T i j) = x * castBlock T1 i j)
    (hB1 : B1 i0 j0 = 1) (hx : x ≠ 0)
    (hv : v ≠ 0) (hh : Hidden21L B T v) :
    ∃ (V : ValuationSubring F) (_ : CharZero (ResidueField V)) (wbar : State21 (ResidueField V)),
      wbar ≠ 0 ∧ Hidden21L (castBlock B1) (castBlock T1) wbar := by
  let u : F := B i0 j0
  have hu_d : δ u = x := by
    have h1 := hB i0 j0; simp only [u, castBlock, hB1, Int.cast_one, mul_one] at h1 ⊢; exact h1
  have hdu : δ u ≠ 0 := by rwa [hu_d]
  have hu_ne : u ≠ 0 := fun h0 => hdu (by rw [h0, map_zero])
  obtain ⟨V, hV⟩ := pole hdu
  let ρ := residue V
  have hC : ∀ q : ℚ, algebraMap ℚ F q ∈ V := fun q => hV.1 _ (δ.map_algebraMap _)
  let rQ := (algebraMap ℚ F).codRestrict V.toSubring hC
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp rQ).injective).mp inferInstance
  let s : F := u⁻¹
  have hsu : Red V (s * u) 1 := by
    rw [inv_mul_cancel₀ hu_ne]; exact ⟨1, rfl, map_one _⟩
  have hs0 : Red V s 0 := red_scale hV hdu hsu
  have hZ (m : ℤ) : δ (m : F) = 0 := by simp
  have hB_red (i j : H) : Red V ((s • B) i j) (castBlock B1 i j) := by
    let rem : F := B i j - u * castBlock B1 i j
    have hrem_d : δ rem = 0 := by
      simp only [rem, map_sub, Derivation.leibniz, smul_eq_mul, hB, hu_d, castBlock, hZ]
      ring
    have hrem : Red V rem (ρ ⟨rem, hV.1 _ hrem_d⟩) := ⟨_, rfl, rfl⟩
    have h1 := (hs0.mul hrem).add (hsu.mul (red_int_of_ker hV.1 (B1 i j)))
    have heq : s * rem + s * u * (B1 i j : F) = (s • B) i j := by
      simp only [rem, castBlock, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, zero_mul, zero_add, one_mul] at h1
    exact h1
  have hT_red (i j : H) : Red V ((s • T) i j) (castBlock T1 i j) := by
    let rem : F := T i j - u * castBlock T1 i j
    have hrem_d : δ rem = 0 := by
      simp only [rem, map_sub, Derivation.leibniz, smul_eq_mul, hT, hu_d, castBlock, hZ]
      ring
    have hrem : Red V rem (ρ ⟨rem, hV.1 _ hrem_d⟩) := ⟨_, rfl, rfl⟩
    have h1 := (hs0.mul hrem).add (hsu.mul (red_int_of_ker hV.1 (T1 i j)))
    have heq : s * rem + s * u * (T1 i j : F) = (s • T) i j := by
      simp only [rem, castBlock, Pi.smul_apply, smul_eq_mul]; ring
    rw [heq, zero_mul, zero_add, one_mul] at h1
    exact h1
  obtain ⟨u', t', k', hk', hu'⟩ := normalize V v (Function.ne_iff.mp hv)
  let wbar : State21 (ResidueField V) := fun idx => ρ (u' idx)
  have hwbar_ne : wbar ≠ 0 := by
    intro h0; have := congrFun h0 k'; simp [wbar, hk'] at this
  have hv_red (idx : At21) : Red V ((t' • v) idx) (wbar idx) := ⟨u' idx, hu' idx, rfl⟩
  refine ⟨V, inferInstance, wbar, hwbar_ne,
    hidden21L_down (hidden21L_scale_v t' (hidden21L_scale_BT s hh)) hB_red hT_red hv_red⟩

end Structural21

/-! ### 3. Packed 21-Coordinate Dual DAG Framework (`ℤ` and `PolyZ`) -/

section Packed21

def pack21 {R : Type} (v : State21 R) : Fin 21 → R := fun idx =>
  if h6 : idx.val < 6 then
    let s : Fin 6 := ⟨idx.val, h6⟩
    v (0, (tPair s).1, (tPair s).2)
  else if h15 : idx.val < 15 then
    let rem := idx.val - 6
    v (1, ⟨rem / 3, by omega⟩, ⟨rem % 3, by omega⟩)
  else
    let s : Fin 6 := ⟨idx.val - 15, by omega⟩
    v (2, (tPair s).1, (tPair s).2)

def g0 {R : Type} (w : Fin 21 → R) (i j : H) : R := w ⟨(tIdx i j).val, by have := (tIdx i j).isLt; omega⟩
def g1 {R : Type} (w : Fin 21 → R) (i j : H) : R := w ⟨6 + 3 * i.val + j.val, by omega⟩
def g2 {R : Type} (w : Fin 21 → R) (i j : H) : R := w ⟨15 + (tIdx i j).val, by have := (tIdx i j).isLt; omega⟩

lemma g0_pack {R : Type} (v : State21 R) (hs0 : ∀ i j, v (0, i, j) = v (0, j, i)) (i j : H) :
    g0 (pack21 v) i j = v (0, i, j) := by
  fin_cases i <;> fin_cases j <;> simp [g0, pack21, tIdx, tPair]
  · rw [hs0 0 1]
  · rw [hs0 0 2]
  · rw [hs0 1 2]

lemma g1_pack {R : Type} (v : State21 R) (i j : H) : g1 (pack21 v) i j = v (1, i, j) := by
  fin_cases i <;> fin_cases j <;> rfl

lemma g2_pack {R : Type} (v : State21 R) (hs2 : ∀ i j, v (2, i, j) = v (2, j, i)) (i j : H) :
    g2 (pack21 v) i j = v (2, i, j) := by
  fin_cases i <;> fin_cases j <;> simp [g2, pack21, tIdx, tPair]
  · rw [hs2 0 1]
  · rw [hs2 0 2]
  · rw [hs2 1 2]

lemma state21_eq_zero_of_pack {R : Type} [Zero R] {v : State21 R}
    (hs0 : ∀ i j, v (0, i, j) = v (0, j, i)) (hs2 : ∀ i j, v (2, i, j) = v (2, j, i))
    (hp : ∀ idx : Fin 21, pack21 v idx = 0) : v = 0 := by
  funext ⟨b, i, j⟩
  fin_cases b
  · change v (0, i, j) = 0; rw [← g0_pack v hs0]; exact hp _
  · change v (1, i, j) = 0; rw [← g1_pack v]; exact hp _
  · change v (2, i, j) = 0; rw [← g2_pack v hs2]; exact hp _

def op21Pack {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (w : Fin 21 → R) : Fin 21 → R :=
  fun idx =>
    if hop : op.val < 3 then
      let h : H := ⟨op.val, hop⟩
      if h6 : idx.val < 6 then
        let s : Fin 6 := ⟨idx.val, h6⟩
        let i := (tPair s).1; let j := (tPair s).2
        axial B i * g0 w h j + (T i (nxt h) * g1 w j (prv h) - T i (prv h) * g1 w j (nxt h)) +
        axial B j * g0 w i h + (T j (nxt h) * g1 w i (prv h) - T j (prv h) * g1 w i (nxt h))
      else if h15 : idx.val < 15 then
        let rem := idx.val - 6
        let i : H := ⟨rem / 3, by omega⟩; let j : H := ⟨rem % 3, by omega⟩
        axial B i * g1 w h j + (T i (nxt h) * g2 w (prv h) j - T i (prv h) * g2 w (nxt h) j) +
        (B (nxt h) j * g1 w i (prv h) - B (prv h) j * g1 w i (nxt h))
      else
        let s : Fin 6 := ⟨idx.val - 15, by omega⟩
        let i := (tPair s).1; let j := (tPair s).2
        (B (nxt h) i * g2 w (prv h) j - B (prv h) i * g2 w (nxt h) j) +
        (B (nxt h) j * g2 w i (prv h) - B (prv h) j * g2 w i (nxt h))
    else
      if h6 : idx.val < 6 then
        let s : Fin 6 := ⟨idx.val, h6⟩
        let i := (tPair s).1; let j := (tPair s).2
        (-(T i 0 * g0 w 0 j + T i 1 * g0 w 1 j + T i 2 * g0 w 2 j)) -
          (T j 0 * g0 w i 0 + T j 1 * g0 w i 1 + T j 2 * g0 w i 2)
      else if h15 : idx.val < 15 then
        let rem := idx.val - 6
        let i : H := ⟨rem / 3, by omega⟩; let j : H := ⟨rem % 3, by omega⟩
        (-(T i 0 * g1 w 0 j + T i 1 * g1 w 1 j + T i 2 * g1 w 2 j)) -
          (B 0 j * g0 w i 0 + B 1 j * g0 w i 1 + B 2 j * g0 w i 2)
      else
        let s : Fin 6 := ⟨idx.val - 15, by omega⟩
        let i := (tPair s).1; let j := (tPair s).2
        (-(B 0 i * g1 w 0 j + B 1 i * g1 w 1 j + B 2 i * g1 w 2 j)) -
          (B 0 j * g1 w 0 i + B 1 j * g1 w 1 i + B 2 j * g1 w 2 i)

lemma op21_sym0 {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (v : State21 R)
    (hs0 : ∀ i j, v (0, i, j) = v (0, j, i)) (i j : H) :
    op21 B T op v (0, i, j) = op21 B T op v (0, j, i) := by
  fin_cases op
  · simp only [op21, step21]; rw [hs0 0 j, hs0 i 0]; ring
  · simp only [op21, step21]; rw [hs0 1 j, hs0 i 1]; ring
  · simp only [op21, step21]; rw [hs0 2 j, hs0 i 2]; ring
  · simp only [op21, Lbar21, Fin.sum_univ_three]
    rw [hs0 0 j, hs0 1 j, hs0 2 j, hs0 0 i, hs0 1 i, hs0 2 i]; ring

lemma op21_sym2 {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (v : State21 R)
    (hs2 : ∀ i j, v (2, i, j) = v (2, j, i)) (i j : H) :
    op21 B T op v (2, i, j) = op21 B T op v (2, j, i) := by
  fin_cases op <;> simp only [op21, step21, Lbar21, Fin.sum_univ_three] <;>
    (try rw [hs2 (prv _) j, hs2 (nxt _) j, hs2 (prv _) i, hs2 (nxt _) i]) <;> ring

lemma op21Pack_pack {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (v : State21 R)
    (hs0 : ∀ i j, v (0, i, j) = v (0, j, i)) (hs2 : ∀ i j, v (2, i, j) = v (2, j, i)) :
    op21Pack B T op (pack21 v) = pack21 (op21 B T op v) := by
  funext idx
  fin_cases op
  · dsimp only [op21Pack, pack21, op21]
    split_ifs <;> first | omega | (simp only [step21, g0_pack v hs0, g1_pack v, g2_pack v hs2]; rfl)
  · dsimp only [op21Pack, pack21, op21]
    split_ifs <;> first | omega | (simp only [step21, g0_pack v hs0, g1_pack v, g2_pack v hs2]; rfl)
  · dsimp only [op21Pack, pack21, op21]
    split_ifs <;> first | omega | (simp only [step21, g0_pack v hs0, g1_pack v, g2_pack v hs2]; rfl)
  · dsimp only [op21Pack, pack21, op21]
    split_ifs <;> first | omega | simp only [Lbar21, Fin.sum_univ_three, g0_pack v hs0, g1_pack v]

lemma op21Pack_add {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (w₁ w₂ : Fin 21 → R) :
    op21Pack B T op (w₁ + w₂) = op21Pack B T op w₁ + op21Pack B T op w₂ := by
  have h0 : ∀ i j, g0 (w₁ + w₂) i j = g0 w₁ i j + g0 w₂ i j := fun _ _ => rfl
  have h1 : ∀ i j, g1 (w₁ + w₂) i j = g1 w₁ i j + g1 w₂ i j := fun _ _ => rfl
  have h2 : ∀ i j, g2 (w₁ + w₂) i j = g2 w₁ i j + g2 w₂ i j := fun _ _ => rfl
  funext idx; dsimp only [op21Pack, Pi.add_apply]
  split_ifs <;> simp only [h0, h1, h2] <;> ring

lemma op21Pack_smul {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (a : R) (w : Fin 21 → R) :
    op21Pack B T op (a • w) = a • op21Pack B T op w := by
  have h0 : ∀ i j, g0 (a • w) i j = a * g0 w i j := fun _ _ => rfl
  have h1 : ∀ i j, g1 (a • w) i j = a * g1 w i j := fun _ _ => rfl
  have h2 : ∀ i j, g2 (a • w) i j = a * g2 w i j := fun _ _ => rfl
  funext idx; dsimp only [op21Pack, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp only [h0, h1, h2] <;> ring

lemma op21Pack_sum {R : Type} [CommRing R] {ι : Type} (B T : Block R) (op : Fin 4)
    (s : Finset ι) (f : ι → Fin 21 → R) :
    op21Pack B T op (∑ x ∈ s, f x) = ∑ x ∈ s, op21Pack B T op (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext idx; dsimp only [op21Pack, Finset.sum_empty, Pi.zero_apply, g0, g1, g2]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, op21Pack_add, ih]

def basis21 {R : Type} [CommRing R] (c : Fin 21) : Fin 21 → R := fun r => if r = c then 1 else 0

def pullOp21 {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (ρ : Fin 21 → R) : Fin 21 → R :=
  fun c => ∑ r : Fin 21, ρ r * op21Pack B T op (basis21 c) r

lemma dot_pullOp21 {R : Type} [CommRing R] (B T : Block R) (op : Fin 4) (ρ w : Fin 21 → R) :
    (∑ c : Fin 21, pullOp21 B T op ρ c * w c) = ∑ r : Fin 21, ρ r * op21Pack B T op w r := by
  have hw : w = ∑ c : Fin 21, w c • basis21 c := by
    funext r; simp [basis21, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [hw, op21Pack_sum]
  simp_rw [op21Pack_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [pullOp21, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

def seeRow21 {R : Type} [CommRing R] : Fin 21 → R :=
  fun c => if c.val = 6 ∨ c.val = 10 ∨ c.val = 14 then 1 else 0

lemma dot_seeRow21 {R : Type} [CommRing R] (v : State21 R) :
    (∑ j : Fin 21, seeRow21 j * pack21 v j) = see21 v := by
  have hsub : ∑ j : Fin 21, seeRow21 j * pack21 v j =
      ∑ j ∈ ({6, 10, 14} : Finset (Fin 21)), seeRow21 j * pack21 v j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hne : ¬ (j.val = 6 ∨ j.val = 10 ∨ j.val = 14) := by
      rintro (h | h | h) <;> apply hj <;> simp only [Finset.mem_insert, Finset.mem_singleton]
      · left; exact Fin.ext h
      · right; left; exact Fin.ext h
      · right; right; exact Fin.ext h
    simp [seeRow21, hne]
  rw [hsub, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [seeRow21, pack21, see21]
  ring

def pullWord21 {R : Type} [CommRing R] (B T : Block R) : List (Fin 4) → Fin 21 → R
  | [] => seeRow21
  | op :: ops => pullOp21 B T op (pullWord21 B T ops)

lemma dot_pullWord21_zero {K : Type} [CommRing K] (B T : Block K) (v : State21 K)
    (hh : Hidden21L B T v) (w : List (Fin 4)) (hw : w.length ≤ 4) :
    ∑ j : Fin 21, pullWord21 B T w j * pack21 v j = 0 := by
  rcases hh with ⟨hs0, hs2, h0, h1, h2, h3, h4⟩
  match w with
  | [] => simpa only [pullWord21] using (dot_seeRow21 v).trans h0
  | [a] =>
    simp only [pullWord21]
    rw [dot_pullOp21, op21Pack_pack B T a v hs0 hs2, dot_seeRow21, h1 a]
  | [a, b] =>
    simp only [pullWord21]
    rw [dot_pullOp21, op21Pack_pack B T a v hs0 hs2, dot_pullOp21,
      op21Pack_pack B T b _ (op21_sym0 B T a v hs0) (op21_sym2 B T a v hs2), dot_seeRow21, h2 b a]
  | [a, b, c] =>
    simp only [pullWord21]
    rw [dot_pullOp21, op21Pack_pack B T a v hs0 hs2, dot_pullOp21,
      op21Pack_pack B T b _ (op21_sym0 B T a v hs0) (op21_sym2 B T a v hs2), dot_pullOp21,
      op21Pack_pack B T c _ (op21_sym0 B T b _ (op21_sym0 B T a v hs0))
        (op21_sym2 B T b _ (op21_sym2 B T a v hs2)), dot_seeRow21, h3 c b a]
  | [a, b, c, d] =>
    simp only [pullWord21]
    rw [dot_pullOp21, op21Pack_pack B T a v hs0 hs2, dot_pullOp21,
      op21Pack_pack B T b _ (op21_sym0 B T a v hs0) (op21_sym2 B T a v hs2), dot_pullOp21,
      op21Pack_pack B T c _ (op21_sym0 B T b _ (op21_sym0 B T a v hs0))
        (op21_sym2 B T b _ (op21_sym2 B T a v hs2)), dot_pullOp21,
      op21Pack_pack B T d _ (op21_sym0 B T c _ (op21_sym0 B T b _ (op21_sym0 B T a v hs0)))
        (op21_sym2 B T c _ (op21_sym2 B T b _ (op21_sym2 B T a v hs2))), dot_seeRow21, h4 d c b a]
  | _ :: _ :: _ :: _ :: _ :: _ => exact absurd hw (by simp)

lemma map_op21Pack {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (B T : Block R) (op : Fin 4) (w : Fin 21 → R) (idx : Fin 21) :
    φ (op21Pack B T op w idx) =
      op21Pack (fun i j => φ (B i j)) (fun i j => φ (T i j)) op (fun j => φ (w j)) idx := by
  dsimp only [op21Pack, g0, g1, g2, axial]
  split_ifs <;> simp only [map_add, map_sub, map_mul, map_neg]

lemma map_pullOp21 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (B T : Block R) (op : Fin 4) (ρ : Fin 21 → R) (c : Fin 21) :
    φ (pullOp21 B T op ρ c) =
      pullOp21 (fun i j => φ (B i j)) (fun i j => φ (T i j)) op (fun r => φ (ρ r)) c := by
  simp only [pullOp21, map_sum, map_mul, map_op21Pack]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hb : (fun j => φ (basis21 c j)) = basis21 c := by
    funext j; dsimp only [basis21]; split_ifs <;> simp
  rw [hb]

lemma map_pullWord21 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    (B T : Block R) (w : List (Fin 4)) (c : Fin 21) :
    φ (pullWord21 B T w c) =
      pullWord21 (fun i j => φ (B i j)) (fun i j => φ (T i j)) w c := by
  induction w generalizing c with
  | nil => dsimp only [pullWord21, seeRow21]; split_ifs <;> simp
  | cons op ops ih =>
    simp only [pullWord21]
    rw [map_pullOp21]
    have hfun : (fun r => φ (pullWord21 B T ops r)) =
        pullWord21 (fun i j => φ (B i j)) (fun i j => φ (T i j)) ops := funext ih
    rw [hfun]

/-! #### Fast `ℤ` DAG Checker for `Hidden21L` -/

def op21PackZ (B T : Block ℤ) (op : Fin 4) (w : Fin 21 → ℤ) : Fin 21 → ℤ :=
  fun idx =>
    if hop : op.val < 3 then
      let h : H := ⟨op.val, hop⟩
      let ax := fun i : H => B (prv i) (nxt i) - B (nxt i) (prv i)
      if h6 : idx.val < 6 then
        let s : Fin 6 := ⟨idx.val, h6⟩
        let i := (tPair s).1; let j := (tPair s).2
        ax i * g0 w h j + (T i (nxt h) * g1 w j (prv h) - T i (prv h) * g1 w j (nxt h)) +
        ax j * g0 w i h + (T j (nxt h) * g1 w i (prv h) - T j (prv h) * g1 w i (nxt h))
      else if h15 : idx.val < 15 then
        let rem := idx.val - 6
        let i : H := ⟨rem / 3, by omega⟩; let j : H := ⟨rem % 3, by omega⟩
        ax i * g1 w h j + (T i (nxt h) * g2 w (prv h) j - T i (prv h) * g2 w (nxt h) j) +
        (B (nxt h) j * g1 w i (prv h) - B (prv h) j * g1 w i (nxt h))
      else
        let s : Fin 6 := ⟨idx.val - 15, by omega⟩
        let i := (tPair s).1; let j := (tPair s).2
        (B (nxt h) i * g2 w (prv h) j - B (prv h) i * g2 w (nxt h) j) +
        (B (nxt h) j * g2 w i (prv h) - B (prv h) j * g2 w i (nxt h))
    else
      if h6 : idx.val < 6 then
        let s : Fin 6 := ⟨idx.val, h6⟩
        let i := (tPair s).1; let j := (tPair s).2
        (0 - (T i 0 * g0 w 0 j + T i 1 * g0 w 1 j + T i 2 * g0 w 2 j)) -
          (T j 0 * g0 w i 0 + T j 1 * g0 w i 1 + T j 2 * g0 w i 2)
      else if h15 : idx.val < 15 then
        let rem := idx.val - 6
        let i : H := ⟨rem / 3, by omega⟩; let j : H := ⟨rem % 3, by omega⟩
        (0 - (T i 0 * g1 w 0 j + T i 1 * g1 w 1 j + T i 2 * g1 w 2 j)) -
          (B 0 j * g0 w i 0 + B 1 j * g0 w i 1 + B 2 j * g0 w i 2)
      else
        let s : Fin 6 := ⟨idx.val - 15, by omega⟩
        let i := (tPair s).1; let j := (tPair s).2
        (0 - (B 0 i * g1 w 0 j + B 1 i * g1 w 1 j + B 2 i * g1 w 2 j)) -
          (B 0 j * g1 w 0 i + B 1 j * g1 w 1 i + B 2 j * g1 w 2 i)

lemma op21PackZ_eq (B T : Block ℤ) (op : Fin 4) (w : Fin 21 → ℤ) (idx : Fin 21) :
    op21PackZ B T op w idx = op21Pack B T op w idx := by
  dsimp only [op21PackZ, op21Pack, axial]
  split_ifs <;> ring

def basis21Z (c : Fin 21) : Fin 21 → ℤ := fun r => if r = c then 1 else 0

lemma basis21Z_eq (c : Fin 21) : basis21Z c = basis21 c := rfl

def pullOp21Z (B T : Block ℤ) (op : Fin 4) (ρ : Fin 21 → ℤ) : Fin 21 → ℤ :=
  fun c => (List.finRange 21).foldl
    (fun acc r => let v := ρ r; if v = 0 then acc else acc + v * op21PackZ B T op (basis21Z c) r) 0

private lemma foldl_add_int {α : Type} (l : List α) (f : α → ℤ) :
    ∀ init : ℤ, l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons a rest ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring

lemma pullOp21Z_eq (B T : Block ℤ) (op : Fin 4) (ρ : Fin 21 → ℤ) (c : Fin 21) :
    pullOp21Z B T op ρ c = pullOp21 B T op ρ c := by
  have hstep : ∀ (acc : ℤ) (r : Fin 21),
      (let v := ρ r; if v = 0 then acc else acc + v * op21PackZ B T op (basis21Z c) r) =
      acc + ρ r * op21Pack B T op (basis21 c) r := by
    intro acc r; dsimp only; rw [op21PackZ_eq, basis21Z_eq]; split_ifs with hv; simp [hv]; rfl
  simp only [pullOp21Z, hstep, foldl_add_int, zero_add, pullOp21, ← Fin.sum_univ_def]

def sparseDotZ21 {M : ℕ} (tab : Fin M → Fin 21 → ℤ) (cert : List (Fin M × ℤ)) (c : Fin 21) : ℤ :=
  cert.foldl (fun acc rc => let t := tab rc.1 c; if t = 0 then acc else acc + rc.2 * t) 0

lemma sparseDotZ21_eval {K : Type} [CommRing K] {M : ℕ} (tab : Fin M → Fin 21 → ℤ)
    (cert : List (Fin M × ℤ)) (c : Fin 21) :
    (sparseDotZ21 tab cert c : K) = (cert.map fun rc => (rc.2 : K) * (tab rc.1 c : K)).sum := by
  suffices ∀ init : ℤ,
      ((cert.foldl (fun acc rc => let t := tab rc.1 c; if t = 0 then acc else acc + rc.2 * t) init : ℤ) : K) =
        (init : K) + (cert.map fun rc => (rc.2 : K) * (tab rc.1 c : K)).sum by
    simpa [sparseDotZ21] using this 0
  induction cert with
  | nil => intro init; simp
  | cons rc rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with ht
    · rw [ih, ht, Int.cast_zero, mul_zero, zero_add]
    · rw [ih, Int.cast_add, Int.cast_mul]; ring

lemma tab21_eq_of_dag {M : ℕ} (B T : Block ℤ)
    (word : Fin M → List (Fin 4)) (par : Fin M → Option (Fin M × Fin 4))
    (tab : Fin M → Fin 21 → ℤ)
    (hnone : ∀ r : Fin M, par r = none → word r = [] ∧ ∀ c, tab r c = seeRow21 c)
    (hsome : ∀ (r p : Fin M) (op : Fin 4), par r = some (p, op) →
      p.val < r.val ∧ word r = op :: word p ∧ ∀ c, tab r c = pullOp21Z B T op (tab p) c) :
    ∀ r c, pullWord21 B T (word r) c = tab r c := by
  have hmain : ∀ m : ℕ, ∀ (hm : m < M) (c : Fin 21), pullWord21 B T (word ⟨m, hm⟩) c = tab ⟨m, hm⟩ c := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm c
      cases hp : par ⟨m, hm⟩ with
      | none =>
        have hs := hnone ⟨m, hm⟩ hp; rw [hs.1, hs.2 c]; rfl
      | some po =>
        rcases po with ⟨p, op⟩
        rcases hsome ⟨m, hm⟩ p op hp with ⟨hlt, hw, htab⟩
        rw [hw, pullWord21, htab c, pullOp21Z_eq]
        have hprev : pullWord21 B T (word p) = tab p := funext (ih p.val hlt p.isLt)
        rw [hprev]
  exact fun r c => hmain r.val r.isLt c

lemma zero21_of_dag_cert {K : Type} [Field K] [CharZero K] {M : ℕ}
    (BZ TZ : Block ℤ) (word : Fin M → List (Fin 4)) (tab : Fin M → Fin 21 → ℤ)
    (cert : Fin 21 → List (Fin M × ℤ)) (diag : Fin 21 → ℤ)
    (hlen : ∀ r : Fin M, (word r).length ≤ 4)
    (htab : ∀ r c, pullWord21 BZ TZ (word r) c = tab r c)
    (hcert : ∀ j c, sparseDotZ21 tab (cert j) c = if c = j then diag j else 0)
    (hdiag : ∀ j, diag j ≠ 0)
    {v : State21 K} (hh : Hidden21L (castBlock BZ) (castBlock TZ) v) : v = 0 := by
  have hrow_zero (r : Fin M) : ∑ x : Fin 21, (tab r x : K) * pack21 v x = 0 := by
    have h0 := dot_pullWord21_zero (castBlock BZ) (castBlock TZ) v hh (word r) (hlen r)
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← htab r x]
    exact congrArg (· * pack21 v x) (map_pullWord21 (Int.castRingHom K) BZ TZ (word r) x)
  apply state21_eq_zero_of_pack hh.1 hh.2.1
  intro j
  have hsum_zero : ((cert j).map fun rc =>
      (rc.2 : K) * ∑ x : Fin 21, (tab rc.1 x : K) * pack21 v x).sum = 0 := by
    have hmap : ((cert j).map fun rc =>
        (rc.2 : K) * ∑ x : Fin 21, (tab rc.1 x : K) * pack21 v x) = (cert j).map fun _ => (0 : K) :=
      List.map_congr_left fun rc _ => by rw [hrow_zero rc.1, mul_zero]
    rw [hmap]
    induction cert j with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hswap : ∀ l : List (Fin M × ℤ),
      (l.map fun rc => (rc.2 : K) * ∑ x : Fin 21, (tab rc.1 x : K) * pack21 v x).sum =
      ∑ x : Fin 21, ((l.map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum) * pack21 v x := by
    intro l; induction l with
    | nil => simp
    | cons rc rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hswap] at hsum_zero
  have heval : ∑ x : Fin 21,
      ((cert j).map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum * pack21 v x =
      (diag j : K) * pack21 v j := by
    have hterm (x : Fin 21) :
        ((cert j).map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum * pack21 v x =
        if x = j then (diag j : K) * pack21 v j else 0 := by
      rw [← sparseDotZ21_eval, hcert j x]
      split_ifs with hx
      · subst hx; rfl
      · simp
    simp_rw [hterm]; simp
  rw [heval] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (Int.cast_ne_zero.mpr (hdiag j))

/-! #### Fast `PolyZ` DAG Checker for `Hidden21L` -/

def pow1PlusSq : ℕ → PolyZ
  | 0 => [1]
  | k + 1 => pMulT [1, 0, 1] (pow1PlusSq k)

lemma pEval_pow1PlusSq {K : Type} [CommRing K] (lam : K) (k : ℕ) :
    pEval lam (pow1PlusSq k) = (lam ^ 2 + 1) ^ k := by
  induction k with
  | zero => simp [pow1PlusSq, pEval]
  | succ k ih =>
    rw [pow1PlusSq, pEval_mulT, ih, pow_succ' (lam ^ 2 + 1) k]
    have hq : pEval lam [1, 0, 1] = lam ^ 2 + 1 := by simp [pEval]; ring
    rw [hq]

def basis21P (c : Fin 21) : Fin 21 → PolyZ := fun r => if r = c then [1] else []

def seeRow21P : Fin 21 → PolyZ :=
  fun c => if c.val = 6 ∨ c.val = 10 ∨ c.val = 14 then [1] else []

def op21PackP (B T : Block PolyZ) (op : Fin 4) (w : Fin 21 → PolyZ) : Fin 21 → PolyZ :=
  fun idx =>
    if hop : op.val < 3 then
      let h : H := ⟨op.val, hop⟩
      let ax := fun i : H => pSubT (B (prv i) (nxt i)) (B (nxt i) (prv i))
      if h6 : idx.val < 6 then
        let s : Fin 6 := ⟨idx.val, h6⟩
        let i := (tPair s).1; let j := (tPair s).2
        pAddT (pAddT (pAddT (pMulT (ax i) (g0 w h j))
          (pSubT (pMulT (T i (nxt h)) (g1 w j (prv h))) (pMulT (T i (prv h)) (g1 w j (nxt h)))))
          (pMulT (ax j) (g0 w i h)))
          (pSubT (pMulT (T j (nxt h)) (g1 w i (prv h))) (pMulT (T j (prv h)) (g1 w i (nxt h))))
      else if h15 : idx.val < 15 then
        let rem := idx.val - 6
        let i : H := ⟨rem / 3, by omega⟩; let j : H := ⟨rem % 3, by omega⟩
        pAddT (pAddT (pMulT (ax i) (g1 w h j))
          (pSubT (pMulT (T i (nxt h)) (g2 w (prv h) j)) (pMulT (T i (prv h)) (g2 w (nxt h) j))))
          (pSubT (pMulT (B (nxt h) j) (g1 w i (prv h))) (pMulT (B (prv h) j) (g1 w i (nxt h))))
      else
        let s : Fin 6 := ⟨idx.val - 15, by omega⟩
        let i := (tPair s).1; let j := (tPair s).2
        pAddT (pSubT (pMulT (B (nxt h) i) (g2 w (prv h) j)) (pMulT (B (prv h) i) (g2 w (nxt h) j)))
          (pSubT (pMulT (B (nxt h) j) (g2 w i (prv h))) (pMulT (B (prv h) j) (g2 w i (nxt h))))
    else
      if h6 : idx.val < 6 then
        let s : Fin 6 := ⟨idx.val, h6⟩
        let i := (tPair s).1; let j := (tPair s).2
        pSubT (pSubT [] (pAddT (pAddT (pMulT (T i 0) (g0 w 0 j)) (pMulT (T i 1) (g0 w 1 j))) (pMulT (T i 2) (g0 w 2 j))))
          (pAddT (pAddT (pMulT (T j 0) (g0 w i 0)) (pMulT (T j 1) (g0 w i 1))) (pMulT (T j 2) (g0 w i 2)))
      else if h15 : idx.val < 15 then
        let rem := idx.val - 6
        let i : H := ⟨rem / 3, by omega⟩; let j : H := ⟨rem % 3, by omega⟩
        pSubT (pSubT [] (pAddT (pAddT (pMulT (T i 0) (g1 w 0 j)) (pMulT (T i 1) (g1 w 1 j))) (pMulT (T i 2) (g1 w 2 j))))
          (pAddT (pAddT (pMulT (B 0 j) (g0 w i 0)) (pMulT (B 1 j) (g0 w i 1))) (pMulT (B 2 j) (g0 w i 2)))
      else
        let s : Fin 6 := ⟨idx.val - 15, by omega⟩
        let i := (tPair s).1; let j := (tPair s).2
        pSubT (pSubT [] (pAddT (pAddT (pMulT (B 0 i) (g1 w 0 j)) (pMulT (B 1 i) (g1 w 1 j))) (pMulT (B 2 i) (g1 w 2 j))))
          (pAddT (pAddT (pMulT (B 0 j) (g1 w 0 i)) (pMulT (B 1 j) (g1 w 1 i))) (pMulT (B 2 j) (g1 w 2 i)))

lemma pEval_op21PackP {K : Type} [CommRing K] (lam : K) (B T : Block PolyZ) (op : Fin 4)
    (w : Fin 21 → PolyZ) (idx : Fin 21) :
    pEval lam (op21PackP B T op w idx) =
      op21Pack (fun i j => pEval lam (B i j)) (fun i j => pEval lam (T i j)) op
        (fun j => pEval lam (w j)) idx := by
  dsimp only [op21PackP, op21Pack, g0, g1, g2, axial]
  split_ifs <;>
    simp only [pEval_addT, pEval_subT, pEval_mulT, pEval] <;> ring

def pullOp21P (B T : Block PolyZ) (op : Fin 4) (ρ : Fin 21 → PolyZ) : Fin 21 → PolyZ :=
  fun c => (List.finRange 21).foldl
    (fun acc r =>
      let v := ρ r
      if v.isEmpty then acc
      else
        let s := op21PackP B T op (basis21P c) r
        if s.isEmpty then acc else pAddT acc (pMulT v s)) []

def pullWord21P (B T : Block PolyZ) : List (Fin 4) → Fin 21 → PolyZ
  | [] => seeRow21P
  | op :: ops => pullOp21P B T op (pullWord21P B T ops)

private lemma pEval_eq_zero_of_isEmpty {K : Type} [CommRing K] (lam : K) {p : PolyZ}
    (hp : p.isEmpty = true) : pEval lam p = 0 := by
  cases p with
  | nil => rfl
  | cons _ _ => simp at hp

private lemma foldl_pAddT_eval {K : Type} [CommRing K] {α : Type} (lam : K) (l : List α)
    (f : α → PolyZ) : ∀ init : PolyZ,
    pEval lam (l.foldl (fun acc x => let t := f x; if t.isEmpty then acc else pAddT acc t) init) =
      pEval lam init + (l.map fun x => pEval lam (f x)).sum := by
  induction l with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with he
    · rw [ih, pEval_eq_zero_of_isEmpty lam he, zero_add]
    · rw [ih, pEval_addT]; ring

lemma pEval_pullOp21P {K : Type} [CommRing K] (lam : K) (B T : Block PolyZ) (op : Fin 4)
    (ρ : Fin 21 → PolyZ) (c : Fin 21) :
    pEval lam (pullOp21P B T op ρ c) =
      pullOp21 (fun i j => pEval lam (B i j)) (fun i j => pEval lam (T i j)) op
        (fun r => pEval lam (ρ r)) c := by
  have hfold : ∀ (l : List (Fin 21)) (init : PolyZ),
      pEval lam (l.foldl (fun acc r =>
        let v := ρ r
        if v.isEmpty then acc
        else let s := op21PackP B T op (basis21P c) r
          if s.isEmpty then acc else pAddT acc (pMulT v s)) init) =
      pEval lam init + (l.map fun r =>
        pEval lam (ρ r) * pEval lam (op21PackP B T op (basis21P c) r)).sum := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      split_ifs with hv hs
      · rw [ih, pEval_eq_zero_of_isEmpty lam hv, zero_mul, zero_add]
      · rw [ih, pEval_eq_zero_of_isEmpty lam hs, mul_zero, zero_add]
      · rw [ih, pEval_addT, pEval_mulT]; ring
  rw [pullOp21P, hfold, show pEval lam [] = 0 from rfl, zero_add, pullOp21, ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pEval_op21PackP]
  have hb : (fun j => pEval lam (basis21P c j)) = basis21 c := by
    funext j; dsimp only [basis21P, basis21]; split_ifs <;> simp [pEval]
  rw [hb]

lemma pEval_pullWord21P {K : Type} [CommRing K] (lam : K) (B T : Block PolyZ)
    (w : List (Fin 4)) (c : Fin 21) :
    pEval lam (pullWord21P B T w c) =
      pullWord21 (fun i j => pEval lam (B i j)) (fun i j => pEval lam (T i j)) w c := by
  induction w generalizing c with
  | nil => dsimp only [pullWord21P, seeRow21P, pullWord21, seeRow21]; split_ifs <;> simp [pEval]
  | cons op ops ih =>
    simp only [pullWord21P, pullWord21]
    rw [pEval_pullOp21P]
    have hfun : (fun r => pEval lam (pullWord21P B T ops r)) =
        pullWord21 (fun i j => pEval lam (B i j)) (fun i j => pEval lam (T i j)) ops := funext ih
    rw [hfun]

def sparseDotP21 {M : ℕ} (tab : Fin M → Fin 21 → PolyZ) (cert : List (Fin M × PolyZ))
    (c : Fin 21) : PolyZ :=
  cert.foldl (fun acc rc =>
    let t := tab rc.1 c
    if t.isEmpty then acc else pAddT acc (pMulT rc.2 t)) []

lemma pEval_sparseDotP21 {K : Type} [CommRing K] {M : ℕ} (lam : K) (tab : Fin M → Fin 21 → PolyZ)
    (cert : List (Fin M × PolyZ)) (c : Fin 21) :
    pEval lam (sparseDotP21 tab cert c) =
      (cert.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 c)).sum := by
  suffices ∀ init : PolyZ,
      pEval lam (cert.foldl (fun acc rc =>
        let t := tab rc.1 c
        if t.isEmpty then acc else pAddT acc (pMulT rc.2 t)) init) =
      pEval lam init + (cert.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 c)).sum by
    simpa [sparseDotP21, pEval] using this []
  induction cert with
  | nil => intro init; simp
  | cons rc rest ih =>
    intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    split_ifs with ht
    · rw [ih, pEval_eq_zero_of_isEmpty lam ht, mul_zero, zero_add]
    · rw [ih, pEval_addT, pEval_mulT]; ring

lemma tab21P_eq_of_dag {M : ℕ} (B T : Block PolyZ)
    (word : Fin M → List (Fin 4)) (par : Fin M → Option (Fin M × Fin 4))
    (tab : Fin M → Fin 21 → PolyZ)
    (hnone : ∀ r : Fin M, par r = none → word r = [] ∧ ∀ c, tab r c = seeRow21P c)
    (hsome : ∀ (r p : Fin M) (op : Fin 4), par r = some (p, op) →
      p.val < r.val ∧ word r = op :: word p ∧ ∀ c, tab r c = pullOp21P B T op (tab p) c) :
    ∀ r c, pullWord21P B T (word r) c = tab r c := by
  have hmain : ∀ m : ℕ, ∀ (hm : m < M) (c : Fin 21), pullWord21P B T (word ⟨m, hm⟩) c = tab ⟨m, hm⟩ c := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm c
      cases hp : par ⟨m, hm⟩ with
      | none => have hs := hnone ⟨m, hm⟩ hp; rw [hs.1, hs.2 c]; rfl
      | some po =>
        rcases po with ⟨p, op⟩
        rcases hsome ⟨m, hm⟩ p op hp with ⟨hlt, hw, htab⟩
        rw [hw, pullWord21P, htab c]
        have hprev : pullWord21P B T (word p) = tab p := funext (ih p.val hlt p.isLt)
        rw [hprev]
  exact fun r c => hmain r.val r.isLt c

lemma zero21_of_poly_dag_cert {K : Type} [Field K] [CharZero K] {M : ℕ}
    (BP TP : Block PolyZ) (word : Fin M → List (Fin 4)) (tab : Fin M → Fin 21 → PolyZ)
    (cert : Fin 21 → List (Fin M × PolyZ)) (diag : Fin 21 → PolyZ)
    (hlen : ∀ r : Fin M, (word r).length ≤ 4)
    (htab : ∀ r c, pullWord21P BP TP (word r) c = tab r c)
    (hcert : ∀ j c, sparseDotP21 tab (cert j) c = if c = j then diag j else [])
    {lam : K} (hdiag : ∀ j, pEval lam (diag j) ≠ 0)
    {v : State21 K}
    (hh : Hidden21L (fun i j => pEval lam (BP i j)) (fun i j => pEval lam (TP i j)) v) : v = 0 := by
  have hrow_zero (r : Fin M) : ∑ x : Fin 21, pEval lam (tab r x) * pack21 v x = 0 := by
    have h0 := dot_pullWord21_zero (fun i j => pEval lam (BP i j))
      (fun i j => pEval lam (TP i j)) v hh (word r) (hlen r)
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← htab r x, pEval_pullWord21P]
  apply state21_eq_zero_of_pack hh.1 hh.2.1
  intro j
  have hsum_zero : ((cert j).map fun rc =>
      pEval lam rc.2 * ∑ x : Fin 21, pEval lam (tab rc.1 x) * pack21 v x).sum = 0 := by
    have hmap : ((cert j).map fun rc =>
        pEval lam rc.2 * ∑ x : Fin 21, pEval lam (tab rc.1 x) * pack21 v x) =
        (cert j).map fun _ => (0 : K) :=
      List.map_congr_left fun rc _ => by rw [hrow_zero rc.1, mul_zero]
    rw [hmap]
    induction cert j with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hswap : ∀ l : List (Fin M × PolyZ),
      (l.map fun rc => pEval lam rc.2 * ∑ x : Fin 21, pEval lam (tab rc.1 x) * pack21 v x).sum =
      ∑ x : Fin 21, ((l.map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum) * pack21 v x := by
    intro l; induction l with
    | nil => simp
    | cons rc rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
  rw [hswap] at hsum_zero
  have heval : ∑ x : Fin 21,
      ((cert j).map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum * pack21 v x =
      pEval lam (diag j) * pack21 v j := by
    have hterm (x : Fin 21) :
        ((cert j).map fun rc => pEval lam rc.2 * pEval lam (tab rc.1 x)).sum * pack21 v x =
        if x = j then pEval lam (diag j) * pack21 v j else 0 := by
      rw [← pEval_sparseDotP21, hcert j x]
      split_ifs with hx
      · subst hx; rfl
      · simp [pEval]
    simp_rw [hterm]; simp
  rw [heval] at hsum_zero
  exact (mul_eq_zero.mp hsum_zero).resolve_left (hdiag j)

end Packed21

/-! ### 4. Concrete Normal Forms and Three Kernel-Verified `Hidden21L` Certificates -/

def I3Z : Block ℤ := fun i j => if i = j then 1 else 0

def B4aParZ : Block ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | _, _ => 0

def TB4aZ : Block ℤ := fun i j =>
  match i.val, j.val with
  | 0, 2 => 1 | 1, 0 => 1 | _, _ => 0

def B4aLam {K : Type} [CommRing K] (lam : K) : Block K := fun i j =>
  match i.val, j.val with
  | 0, 0 => lam | 0, 1 => 1 | 1, 0 => -1 | 1, 1 => lam | _, _ => 0

def B4aLamP : Block PolyZ := fun i j =>
  match i.val, j.val with
  | 0, 0 => [0, 1] | 0, 1 => [1] | 1, 0 => [-1] | 1, 1 => [0, 1] | _, _ => []

lemma pEval_B4aLamP {K : Type} [CommRing K] (lam : K) (i j : H) :
    pEval lam (B4aLamP i j) = B4aLam lam i j := by
  fin_cases i <;> fin_cases j <;> simp [B4aLamP, B4aLam, pEval]

lemma pEval_constBlockP_TB4a {K : Type} [CommRing K] (lam : K) (i j : H) :
    pEval lam (constBlockP TB4aZ i j) = castBlock TB4aZ i j := by
  fin_cases i <;> fin_cases j <;> simp [constBlockP, TB4aZ, castBlock, pEval]

-- === I3_H01 ===
private def word_I3 (r : Fin 21) : List (Fin 4) :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [3]
  | 5 => [0, 0]
  | 6 => [1, 0]
  | 7 => [2, 0]
  | 8 => [3, 0]
  | 9 => [1, 1]
  | 10 => [2, 1]
  | 11 => [3, 1]
  | 12 => [2, 2]
  | 13 => [3, 3]
  | 14 => [2, 0, 0]
  | 15 => [3, 0, 0]
  | 16 => [2, 1, 0]
  | 17 => [3, 1, 0]
  | 18 => [3, 2, 0]
  | 19 => [3, 3, 0]
  | 20 => [3, 2, 2]
  | _ => []

private def par_I3 (r : Fin 21) : Option (Fin 21 × Fin 4) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (0, 3)
  | 5 => some (1, 0)
  | 6 => some (1, 1)
  | 7 => some (1, 2)
  | 8 => some (1, 3)
  | 9 => some (2, 1)
  | 10 => some (2, 2)
  | 11 => some (2, 3)
  | 12 => some (3, 2)
  | 13 => some (4, 3)
  | 14 => some (5, 2)
  | 15 => some (5, 3)
  | 16 => some (6, 2)
  | 17 => some (6, 3)
  | 18 => some (7, 3)
  | 19 => some (8, 3)
  | 20 => some (12, 3)
  | _ => none

private def tab_I3 (r : Fin 21) (c : Fin 21) : ℤ :=
  match r.val with
  | 0 => match c.val with | 6 => 1 | 10 => 1 | 14 => 1 | _ => 0
  | 1 => match c.val with | 11 => 1 | 13 => -1 | 19 => -1 | _ => 0
  | 2 => match c.val with | 8 => -1 | 12 => 1 | 17 => -1 | _ => 0
  | 3 => match c.val with | 7 => 1 | 9 => -1 | 16 => 2 | _ => 0
  | 4 => match c.val with | 0 => -1 | 3 => -1 | 5 => -1 | 6 => -1 | 10 => 1 | _ => 0
  | 5 => match c.val with | 10 => -1 | 14 => -1 | 18 => 1 | 20 => -2 | _ => 0
  | 6 => match c.val with | 9 => 1 | 16 => -1 | _ => 0
  | 7 => match c.val with | 12 => 1 | 17 => 2 | _ => 0
  | 8 => match c.val with | 11 => 2 | 13 => 1 | _ => 0
  | 9 => match c.val with | 6 => -1 | 14 => -1 | 15 => -1 | 20 => 2 | _ => 0
  | 10 => match c.val with | 13 => 1 | 19 => -2 | _ => 0
  | 11 => match c.val with | 8 => 2 | 12 => 1 | _ => 0
  | 12 => match c.val with | 6 => -1 | 10 => -1 | 15 => -3 | 18 => 3 | _ => 0
  | 13 => match c.val with | 0 => 3 | 3 => -3 | 6 => 1 | 10 => 1 | _ => 0
  | 14 => match c.val with | 9 => 1 | 16 => -3 | _ => 0
  | 15 => match c.val with | 3 => 1 | 5 => 1 | 10 => -3 | 14 => 4 | _ => 0
  | 16 => match c.val with | 10 => 1 | 15 => 2 | 18 => -1 | _ => 0
  | 17 => match c.val with | 1 => -1 | 7 => 1 | 9 => 2 | _ => 0
  | 18 => match c.val with | 2 => -1 | 8 => -2 | 12 => -2 | _ => 0
  | 19 => match c.val with | 4 => -3 | 11 => 2 | _ => 0
  | 20 => match c.val with | 0 => 1 | 3 => 1 | 6 => 7 | 10 => -7 | _ => 0
  | _ => 0

private def cert_I3 (j : Fin 21) : List (Fin 21 × ℤ) :=
  match j.val with
  | 0 => [(0, -180), (4, -42), (5, -174), (9, -174), (12, 58), (13, 1), (15, -42), (20, 3)]
  | 1 => [(3, 2), (6, 7), (14, -1), (17, -2)]
  | 2 => [(2, -2), (7, -1), (11, -5), (18, -4)]
  | 3 => [(0, -52), (4, -14), (5, -54), (9, -54), (12, 18), (13, -5), (15, -14), (20, 1)]
  | 4 => [(1, 2), (8, 3), (10, -1), (19, -4)]
  | 5 => [(0, 24), (4, 2), (5, 24), (9, 24), (12, -8), (13, 1), (15, 6), (20, -1)]
  | 6 => [(0, 60), (4, 6), (5, 42), (9, 42), (12, -14), (13, 1), (15, 6), (20, 3)]
  | 7 => [(3, 2), (6, 1), (14, 1)]
  | 8 => [(2, -2), (7, -1), (11, 3)]
  | 9 => [(6, 3), (14, -1)]
  | 10 => [(0, 12), (4, -6), (5, -6), (9, -6), (12, 2), (13, -1), (15, -6), (20, -3)]
  | 11 => [(1, 2), (8, 3), (10, -1)]
  | 12 => [(2, 2), (7, 1), (11, 1)]
  | 13 => [(1, -2), (8, 1), (10, 1)]
  | 14 => [(0, -2), (5, -3), (9, -3), (12, 1)]
  | 15 => [(0, 12), (4, 6), (5, 18), (9, 18), (12, 10), (13, 1), (15, 6), (16, 48), (20, 3)]
  | 16 => [(6, 1), (14, -1)]
  | 17 => [(2, -2), (7, 3), (11, -1)]
  | 18 => [(0, 36), (4, 6), (5, 30), (9, 30), (12, 22), (13, 1), (15, 6), (16, 48), (20, 3)]
  | 19 => [(1, -2), (8, 1), (10, -3)]
  | 20 => [(0, 24), (4, 6), (5, 12), (9, 36), (12, 4), (13, 1), (15, 6), (16, 24), (20, 3)]
  | _ => []

private def diag_I3 (j : Fin 21) : ℤ :=
  match j.val with
  | 0 => 48
  | 1 => 2
  | 2 => 4
  | 3 => 16
  | 4 => 12
  | 5 => 4
  | 6 => 48
  | 7 => 2
  | 8 => 8
  | 9 => 2
  | 10 => 48
  | 11 => 8
  | 12 => 4
  | 13 => 4
  | 14 => 4
  | 15 => 48
  | 16 => 2
  | 17 => 8
  | 18 => 48
  | 19 => 8
  | 20 => 48
  | _ => 0

private lemma word_I3_len : ∀ r : Fin 21, (word_I3 r).length ≤ 4 := by decide

private def tabCheck_I3 (r : Fin 21) : Bool :=
  match par_I3 r with
  | none => decide (word_I3 r = [] ∧ ∀ c : Fin 21, tab_I3 r c = seeRow21 c)
  | some (p, op) => decide (p.val < r.val ∧ word_I3 r = op :: word_I3 p ∧
      ∀ c : Fin 21, tab_I3 r c = pullOp21Z I3Z H01Z op (tab_I3 p) c)

private lemma tabCheck_I3_ok : ∀ r : Fin 21, tabCheck_I3 r = true := by decide

private lemma tab_I3_eq : ∀ r c, pullWord21 I3Z H01Z (word_I3 r) c = tab_I3 r c :=
  tab21_eq_of_dag I3Z H01Z word_I3 par_I3 tab_I3
    (fun r hp => by have h := tabCheck_I3_ok r; unfold tabCheck_I3 at h; rw [hp] at h; exact of_decide_eq_true h)
    (fun r p op hp => by have h := tabCheck_I3_ok r; unfold tabCheck_I3 at h; rw [hp] at h; exact of_decide_eq_true h)

private lemma cert_I3_ok : ∀ j c : Fin 21,
    sparseDotZ21 tab_I3 (cert_I3 j) c = if c = j then diag_I3 j else 0 := by decide
private lemma diag_I3_ne : ∀ j : Fin 21, diag_I3 j ≠ 0 := by decide

-- === B4a_par ===
private def word_B4aPar (r : Fin 21) : List (Fin 4) :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [3]
  | 5 => [0, 0]
  | 6 => [1, 0]
  | 7 => [2, 0]
  | 8 => [3, 0]
  | 9 => [1, 1]
  | 10 => [2, 1]
  | 11 => [3, 1]
  | 12 => [2, 2]
  | 13 => [3, 2]
  | 14 => [3, 3]
  | 15 => [3, 0, 0]
  | 16 => [3, 3, 0]
  | 17 => [3, 3, 1]
  | 18 => [2, 3, 2]
  | 19 => [3, 3, 2]
  | 20 => [3, 3, 3]
  | _ => []

private def par_B4aPar (r : Fin 21) : Option (Fin 21 × Fin 4) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (0, 3)
  | 5 => some (1, 0)
  | 6 => some (1, 1)
  | 7 => some (1, 2)
  | 8 => some (1, 3)
  | 9 => some (2, 1)
  | 10 => some (2, 2)
  | 11 => some (2, 3)
  | 12 => some (3, 2)
  | 13 => some (3, 3)
  | 14 => some (4, 3)
  | 15 => some (5, 3)
  | 16 => some (8, 3)
  | 17 => some (11, 3)
  | 18 => some (13, 2)
  | 19 => some (13, 3)
  | 20 => some (14, 3)
  | _ => none

private def tab_B4aPar (r : Fin 21) (c : Fin 21) : ℤ :=
  match r.val with
  | 0 => match c.val with | 6 => 1 | 10 => 1 | 14 => 1 | _ => 0
  | 1 => match c.val with | 8 => -3 | 16 => -1 | _ => 0
  | 2 => match c.val with | 8 => -1 | 11 => -3 | 15 => 1 | 19 => -1 | _ => 0
  | 3 => match c.val with | 6 => 1 | 7 => 1 | 10 => 1 | 14 => -2 | 18 => 1 | _ => 0
  | 4 => match c.val with | 0 => -1 | 7 => -1 | 12 => -1 | _ => 0
  | 5 => match c.val with | 19 => 4 | _ => 0
  | 6 => match c.val with | 17 => -2 | 19 => 1 | _ => 0
  | 7 => match c.val with | 16 => -2 | 18 => -1 | _ => 0
  | 8 => match c.val with | 6 => 1 | 7 => 1 | 10 => -1 | 14 => 3 | _ => 0
  | 9 => match c.val with | 17 => -3 | 20 => 4 | _ => 0
  | 10 => match c.val with | 15 => 2 | 16 => 2 | 19 => -4 | _ => 0
  | 11 => match c.val with | 6 => -2 | 8 => 4 | 9 => 2 | 14 => 1 | _ => 0
  | 12 => match c.val with | 6 => 1 | 7 => 2 | 10 => 1 | 14 => 4 | 18 => 3 | _ => 0
  | 13 => match c.val with | 0 => -2 | 7 => -3 | 12 => -1 | 13 => -1 | _ => 0
  | 14 => match c.val with | 0 => 1 | 2 => 3 | 4 => -1 | 13 => 1 | _ => 0
  | 15 => match c.val with | 8 => -4 | _ => 0
  | 16 => match c.val with | 0 => -2 | 1 => 2 | 7 => 1 | 12 => -1 | 13 => -1 | _ => 0
  | 17 => match c.val with | 0 => 2 | 1 => -4 | 3 => 2 | 6 => -2 | 12 => 2 | 14 => -4 | _ => 0
  | 18 => match c.val with | 7 => -3 | 12 => 1 | _ => 0
  | 19 => match c.val with | 0 => 3 | 2 => 6 | 4 => -1 | 13 => 3 | _ => 0
  | 20 => match c.val with | 2 => -2 | 5 => -3 | _ => 0
  | _ => 0

private def cert_B4aPar (j : Fin 21) : List (Fin 21 × ℤ) :=
  match j.val with
  | 0 => [(0, 8), (1, 32), (3, -4), (4, -3), (7, -16), (12, -4), (15, -24), (18, -3)]
  | 1 => [(0, 8), (1, 32), (3, -4), (7, -16), (12, -4), (13, -3), (15, -24), (16, 3)]
  | 2 => [(0, -8), (1, -32), (3, 4), (4, -6), (7, 16), (12, 4), (13, 6), (14, -3), (15, 24), (19, 3)]
  | 3 => [(0, 17), (1, 56), (3, -7), (4, 6), (7, -28), (8, 3), (12, -7), (13, -6), (15, -42), (16, 6), (17, 3)]
  | 4 => [(0, -4), (1, -16), (3, 2), (4, -3), (7, 8), (12, 2), (13, 3), (14, -6), (15, 12), (19, 3)]
  | 5 => [(0, 16), (1, 64), (3, -8), (4, 12), (7, -32), (12, -8), (13, -12), (14, 6), (15, -48), (19, -6), (20, -9)]
  | 6 => [(0, 11), (1, 32), (3, 5), (7, -16), (8, 9), (12, -7), (15, -24)]
  | 7 => [(0, -2), (1, -8), (3, 1), (7, 4), (12, 1), (15, 6)]
  | 8 => [(15, -1)]
  | 9 => [(0, 20), (1, 68), (3, 14), (7, -34), (8, 18), (11, 18), (12, -16), (15, -33)]
  | 10 => [(0, 5), (1, -28), (3, -1), (7, 14), (8, -9), (12, 5), (15, 21)]
  | 11 => [(1, 4), (2, -4), (5, 1), (10, 2), (15, -2)]
  | 12 => [(0, -2), (1, -8), (3, 1), (7, 4), (12, 1), (15, 6), (18, 1)]
  | 13 => [(0, -4), (1, -16), (3, 2), (4, 6), (7, 8), (12, 2), (13, -3), (15, 12), (18, 3)]
  | 14 => [(0, 2), (1, -4), (3, -4), (7, 2), (12, 2), (15, 3)]
  | 15 => [(1, 4), (5, 2), (10, 2), (15, -3)]
  | 16 => [(1, -4), (15, 3)]
  | 17 => [(5, 1), (6, -4)]
  | 18 => [(1, 4), (7, -2), (15, -3)]
  | 19 => [(5, 1)]
  | 20 => [(5, 3), (6, -12), (9, 8)]
  | _ => []

private def diag_B4aPar (j : Fin 21) : ℤ :=
  match j.val with
  | 0 => 3
  | 1 => 6
  | 2 => 9
  | 3 => 6
  | 4 => 3
  | 5 => 27
  | 6 => 18
  | 7 => 3
  | 8 => 4
  | 9 => 36
  | 10 => 18
  | 11 => 12
  | 12 => 1
  | 13 => 3
  | 14 => 18
  | 15 => 4
  | 16 => 4
  | 17 => 8
  | 18 => 2
  | 19 => 4
  | 20 => 32
  | _ => 0

private lemma word_B4aPar_len : ∀ r : Fin 21, (word_B4aPar r).length ≤ 4 := by decide

private def tabCheck_B4aPar (r : Fin 21) : Bool :=
  match par_B4aPar r with
  | none => decide (word_B4aPar r = [] ∧ ∀ c : Fin 21, tab_B4aPar r c = seeRow21 c)
  | some (p, op) => decide (p.val < r.val ∧ word_B4aPar r = op :: word_B4aPar p ∧
      ∀ c : Fin 21, tab_B4aPar r c = pullOp21Z B4aParZ TB4aZ op (tab_B4aPar p) c)

private lemma tabCheck_B4aPar_ok : ∀ r : Fin 21, tabCheck_B4aPar r = true := by decide

private lemma tab_B4aPar_eq : ∀ r c, pullWord21 B4aParZ TB4aZ (word_B4aPar r) c = tab_B4aPar r c :=
  tab21_eq_of_dag B4aParZ TB4aZ word_B4aPar par_B4aPar tab_B4aPar
    (fun r hp => by have h := tabCheck_B4aPar_ok r; unfold tabCheck_B4aPar at h; rw [hp] at h; exact of_decide_eq_true h)
    (fun r p op hp => by have h := tabCheck_B4aPar_ok r; unfold tabCheck_B4aPar at h; rw [hp] at h; exact of_decide_eq_true h)

private lemma cert_B4aPar_ok : ∀ j c : Fin 21,
    sparseDotZ21 tab_B4aPar (cert_B4aPar j) c = if c = j then diag_B4aPar j else 0 := by decide
private lemma diag_B4aPar_ne : ∀ j : Fin 21, diag_B4aPar j ≠ 0 := by decide

-- === B4a_lam ===
private def word_B4aLam (r : Fin 83) : List (Fin 4) :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [3]
  | 5 => [0, 0]
  | 6 => [1, 0]
  | 7 => [2, 0]
  | 8 => [3, 0]
  | 9 => [1, 1]
  | 10 => [2, 1]
  | 11 => [3, 1]
  | 12 => [0, 2]
  | 13 => [1, 2]
  | 14 => [2, 2]
  | 15 => [3, 2]
  | 16 => [0, 3]
  | 17 => [1, 3]
  | 18 => [2, 3]
  | 19 => [3, 3]
  | 20 => [3, 0, 0]
  | 21 => [2, 1, 0]
  | 22 => [3, 1, 0]
  | 23 => [0, 2, 0]
  | 24 => [1, 2, 0]
  | 25 => [2, 2, 0]
  | 26 => [0, 3, 0]
  | 27 => [3, 3, 0]
  | 28 => [2, 1, 1]
  | 29 => [3, 1, 1]
  | 30 => [0, 2, 1]
  | 31 => [1, 2, 1]
  | 32 => [3, 2, 1]
  | 33 => [0, 3, 1]
  | 34 => [3, 3, 1]
  | 35 => [0, 0, 2]
  | 36 => [1, 0, 2]
  | 37 => [2, 0, 2]
  | 38 => [0, 1, 2]
  | 39 => [1, 1, 2]
  | 40 => [3, 1, 2]
  | 41 => [3, 2, 2]
  | 42 => [2, 0, 3]
  | 43 => [3, 0, 3]
  | 44 => [0, 1, 3]
  | 45 => [1, 1, 3]
  | 46 => [3, 1, 3]
  | 47 => [2, 2, 3]
  | 48 => [3, 2, 3]
  | 49 => [1, 3, 3]
  | 50 => [2, 3, 3]
  | 51 => [3, 3, 3]
  | 52 => [0, 3, 0, 0]
  | 53 => [3, 3, 0, 0]
  | 54 => [0, 3, 1, 0]
  | 55 => [2, 3, 1, 0]
  | 56 => [1, 0, 2, 0]
  | 57 => [3, 1, 2, 0]
  | 58 => [1, 2, 2, 0]
  | 59 => [2, 3, 3, 0]
  | 60 => [3, 2, 1, 1]
  | 61 => [2, 3, 1, 1]
  | 62 => [3, 3, 1, 1]
  | 63 => [2, 0, 2, 1]
  | 64 => [3, 0, 2, 1]
  | 65 => [1, 1, 2, 1]
  | 66 => [3, 1, 2, 1]
  | 67 => [0, 3, 2, 1]
  | 68 => [1, 0, 3, 1]
  | 69 => [1, 3, 3, 1]
  | 70 => [3, 0, 0, 2]
  | 71 => [0, 1, 0, 2]
  | 72 => [3, 0, 1, 2]
  | 73 => [3, 1, 1, 2]
  | 74 => [0, 3, 1, 2]
  | 75 => [0, 0, 1, 3]
  | 76 => [1, 0, 1, 3]
  | 77 => [1, 3, 1, 3]
  | 78 => [2, 3, 2, 3]
  | 79 => [3, 3, 2, 3]
  | 80 => [0, 3, 3, 3]
  | 81 => [2, 3, 3, 3]
  | 82 => [3, 3, 3, 3]
  | _ => []

private def par_B4aLam (r : Fin 83) : Option (Fin 83 × Fin 4) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (0, 3)
  | 5 => some (1, 0)
  | 6 => some (1, 1)
  | 7 => some (1, 2)
  | 8 => some (1, 3)
  | 9 => some (2, 1)
  | 10 => some (2, 2)
  | 11 => some (2, 3)
  | 12 => some (3, 0)
  | 13 => some (3, 1)
  | 14 => some (3, 2)
  | 15 => some (3, 3)
  | 16 => some (4, 0)
  | 17 => some (4, 1)
  | 18 => some (4, 2)
  | 19 => some (4, 3)
  | 20 => some (5, 3)
  | 21 => some (6, 2)
  | 22 => some (6, 3)
  | 23 => some (7, 0)
  | 24 => some (7, 1)
  | 25 => some (7, 2)
  | 26 => some (8, 0)
  | 27 => some (8, 3)
  | 28 => some (9, 2)
  | 29 => some (9, 3)
  | 30 => some (10, 0)
  | 31 => some (10, 1)
  | 32 => some (10, 3)
  | 33 => some (11, 0)
  | 34 => some (11, 3)
  | 35 => some (12, 0)
  | 36 => some (12, 1)
  | 37 => some (12, 2)
  | 38 => some (13, 0)
  | 39 => some (13, 1)
  | 40 => some (13, 3)
  | 41 => some (14, 3)
  | 42 => some (16, 2)
  | 43 => some (16, 3)
  | 44 => some (17, 0)
  | 45 => some (17, 1)
  | 46 => some (17, 3)
  | 47 => some (18, 2)
  | 48 => some (18, 3)
  | 49 => some (19, 1)
  | 50 => some (19, 2)
  | 51 => some (19, 3)
  | 52 => some (20, 0)
  | 53 => some (20, 3)
  | 54 => some (22, 0)
  | 55 => some (22, 2)
  | 56 => some (23, 1)
  | 57 => some (24, 3)
  | 58 => some (25, 1)
  | 59 => some (27, 2)
  | 60 => some (28, 3)
  | 61 => some (29, 2)
  | 62 => some (29, 3)
  | 63 => some (30, 2)
  | 64 => some (30, 3)
  | 65 => some (31, 1)
  | 66 => some (31, 3)
  | 67 => some (32, 0)
  | 68 => some (33, 1)
  | 69 => some (34, 1)
  | 70 => some (35, 3)
  | 71 => some (36, 0)
  | 72 => some (38, 3)
  | 73 => some (39, 3)
  | 74 => some (40, 0)
  | 75 => some (44, 0)
  | 76 => some (44, 1)
  | 77 => some (46, 1)
  | 78 => some (48, 2)
  | 79 => some (48, 3)
  | 80 => some (51, 0)
  | 81 => some (51, 2)
  | 82 => some (51, 3)
  | _ => none

private def tab_B4aLam (r : Fin 83) (c : Fin 21) : PolyZ :=
  match r.val with
  | 0 => match c.val with | 6 => [1] | 10 => [1] | 14 => [1] | _ => []
  | 1 => match c.val with | 8 => [-3] | 11 => [0, 1] | 16 => [-1] | _ => []
  | 2 => match c.val with | 8 => [0, -1] | 11 => [-3] | 15 => [1] | 19 => [-1] | _ => []
  | 3 => match c.val with | 6 => [1] | 7 => [0, 1] | 9 => [0, -1] | 10 => [1] | 14 => [-2] | 18 => [1] | _ => []
  | 4 => match c.val with | 0 => [0, -1] | 3 => [0, -1] | 7 => [-1] | 12 => [-1] | _ => []
  | 5 => match c.val with | 17 => [0, -1] | 19 => [4] | _ => []
  | 6 => match c.val with | 17 => [-2] | 19 => [0, 1] | 20 => [0, -1] | _ => []
  | 7 => match c.val with | 15 => [0, 1] | 16 => [-2] | 18 => [0, -1] | 19 => [0, 1] | _ => []
  | 8 => match c.val with | 6 => [1] | 7 => [0, 1] | 8 => [0, -1] | 9 => [0, 1] | 10 => [-1] | 14 => [3] | _ => []
  | 9 => match c.val with | 17 => [0, -3] | 20 => [4] | _ => []
  | 10 => match c.val with | 15 => [2] | 16 => [0, 2] | 17 => [0, 1] | 19 => [-4] | _ => []
  | 11 => match c.val with | 6 => [0, -2] | 8 => [4] | 9 => [2] | 11 => [0, 1] | 14 => [0, 1] | _ => []
  | 12 => match c.val with | 8 => [3, 0, 1] | 11 => [0, 2] | 16 => [-1] | 18 => [0, -1] | 19 => [0, 2] | _ => []
  | 13 => match c.val with | 8 => [0, -2] | 11 => [3, 0, 1] | 15 => [1] | 16 => [0, 1] | 17 => [0, 1] | 19 => [-3] | _ => []
  | 14 => match c.val with | 6 => [1, 0, -1] | 7 => [0, 2] | 9 => [0, -2] | 10 => [1, 0, -1] | 14 => [4] | 16 => [0, -3] | 18 => [3] | _ => []
  | 15 => match c.val with | 0 => [0, -2] | 3 => [0, -2] | 6 => [0, 1] | 7 => [-3] | 10 => [0, -2] | 12 => [-1] | 13 => [0, -1] | _ => []
  | 16 => match c.val with | 6 => [2] | 7 => [0, 2] | 8 => [0, -1] | 14 => [1] | 18 => [1] | _ => []
  | 17 => match c.val with | 6 => [0, -2] | 8 => [1] | 9 => [2] | 11 => [0, 2] | 14 => [0, 1] | 16 => [-1] | _ => []
  | 18 => match c.val with | 6 => [0, 1] | 7 => [-1] | 10 => [0, -2] | 12 => [1] | 13 => [0, -1] | _ => []
  | 19 => match c.val with | 0 => [1] | 1 => [0, 3] | 2 => [0, 3] | 4 => [-1] | 13 => [1] | _ => []
  | 20 => match c.val with | 8 => [-4, 0, 1] | 11 => [0, -5] | _ => []
  | 21 => match c.val with | 17 => [-2, 0, -1] | 19 => [0, -1] | _ => []
  | 22 => match c.val with | 8 => [0, 1] | 11 => [-2, 0, -1] | _ => []
  | 23 => match c.val with | 17 => [0, -4] | 19 => [2, 0, -2] | 20 => [0, 0, 1] | _ => []
  | 24 => match c.val with | 17 => [2, 0, -2] | 19 => [0, 4] | 20 => [0, -1] | _ => []
  | 25 => match c.val with | 15 => [0, 4] | 16 => [-4, 0, 4] | 17 => [0, 0, -1] | 18 => [0, -4] | 19 => [0, 1] | _ => []
  | 26 => match c.val with | 8 => [-7, 0, 1] | 11 => [0, -2] | 16 => [-1] | 18 => [0, -1] | 19 => [0, 1] | _ => []
  | 27 => match c.val with | 0 => [0, -2] | 1 => [2, 0, -2] | 3 => [0, 2] | 6 => [0, -1] | 7 => [1] | 12 => [-1] | 13 => [0, -1] | 14 => [0, 1] | _ => []
  | 28 => match c.val with | 17 => [0, -3] | 19 => [0, 0, -3] | _ => []
  | 29 => match c.val with | 8 => [0, 0, 3] | 11 => [0, -3] | _ => []
  | 30 => match c.val with | 17 => [-4, 0, 2] | 19 => [0, -2] | 20 => [0, -5] | _ => []
  | 31 => match c.val with | 17 => [0, -6] | 19 => [0, 0, -2] | 20 => [4, 0, -1] | _ => []
  | 32 => match c.val with | 6 => [0, -6] | 7 => [0, 0, -2] | 8 => [4, 0, -1] | 9 => [4, 0, -2] | 10 => [0, 2] | 11 => [0, 5] | _ => []
  | 33 => match c.val with | 11 => [-2] | 16 => [0, 2] | 19 => [-4] | _ => []
  | 34 => match c.val with | 0 => [0, 0, 2] | 1 => [0, -4] | 3 => [2] | 6 => [-2] | 8 => [0, -1] | 12 => [0, 2] | 14 => [-4] | _ => []
  | 35 => match c.val with | 17 => [0, -1] | 19 => [-2, 0, -3] | 20 => [0, 0, 2] | _ => []
  | 36 => match c.val with | 17 => [4, 0, 1] | 19 => [0, 3] | 20 => [0, -4] | _ => []
  | 37 => match c.val with | 15 => [0, 1] | 16 => [-2, 0, 2] | 17 => [0, 0, -2] | 18 => [0, -3] | 19 => [0, 4] | _ => []
  | 38 => match c.val with | 17 => [-2, 0, 1] | 19 => [0, 1] | 20 => [0, -4] | _ => []
  | 39 => match c.val with | 17 => [0, -5] | 19 => [0, 0, -1] | 20 => [0, 0, -2] | _ => []
  | 40 => match c.val with | 6 => [0, -3] | 7 => [0, 0, -1] | 8 => [0, 0, -2] | 9 => [2, 0, -1] | 10 => [0, 1] | 11 => [0, 4] | 14 => [0, 2] | _ => []
  | 41 => match c.val with | 0 => [0, -3, 0, 1] | 3 => [0, -3, 0, 1] | 6 => [0, 5] | 7 => [-7, 0, 4] | 9 => [0, 0, 3] | 10 => [0, -9] | 12 => [-1, 0, 1] | 13 => [0, -2] | _ => []
  | 42 => match c.val with | 6 => [2, 0, -2] | 7 => [0, 4] | 14 => [-2] | 16 => [0, -2] | 18 => [2] | _ => []
  | 43 => match c.val with | 0 => [0, -4] | 1 => [2, 0, -2] | 7 => [-2] | 10 => [0, -2] | 12 => [-2] | 13 => [0, -2] | 14 => [0, 1] | _ => []
  | 44 => match c.val with | 11 => [-2] | 16 => [0, 2] | 17 => [0, -1] | _ => []
  | 45 => match c.val with | 8 => [0, 0, 2] | 11 => [0, -4] | 15 => [0, -2] | 19 => [0, 1] | 20 => [0, -2] | _ => []
  | 46 => match c.val with | 0 => [0, 0, 2] | 1 => [0, -4] | 3 => [2] | 6 => [-1] | 7 => [0, 1] | 8 => [0, -2] | 9 => [0, 1] | 10 => [-1] | 12 => [0, 2] | 14 => [-1] | _ => []
  | 47 => match c.val with | 6 => [0, 2] | 7 => [-1, 0, 1] | 9 => [0, 0, 2] | 10 => [0, -2] | 12 => [-1, 0, 1] | 13 => [0, 2] | 18 => [0, -2] | _ => []
  | 48 => match c.val with | 0 => [1, 0, -1] | 1 => [0, 4] | 3 => [0, 0, 2] | 4 => [1, 0, 1] | 7 => [0, 2] | 12 => [0, -1] | 13 => [1] | _ => []
  | 49 => match c.val with | 1 => [0, -6] | 3 => [2] | 6 => [2] | 8 => [0, -3] | 9 => [0, 3] | 10 => [-2] | 12 => [0, 3] | _ => []
  | 50 => match c.val with | 2 => [0, -6] | 4 => [2] | 7 => [0, 3] | 12 => [0, -1] | 13 => [-2] | _ => []
  | 51 => match c.val with | 0 => [0, -3] | 2 => [-2] | 4 => [0, -4] | 5 => [0, -3] | _ => []
  | 52 => match c.val with | 19 => [4, 0, -1] | _ => []
  | 53 => match c.val with | 8 => [0, 5] | 14 => [4, 0, -1] | _ => []
  | 54 => match c.val with | 19 => [0, -1] | _ => []
  | 55 => match c.val with | 19 => [-2, 0, -1] | _ => []
  | 56 => match c.val with | 20 => [-2, 0, 6] | _ => []
  | 57 => match c.val with | 8 => [0, -6, 0, 2] | 11 => [2, 0, -6] | _ => []
  | 58 => match c.val with | 17 => [4, 0, -12] | 19 => [0, 12, 0, -4] | 20 => [0, -1, 0, 1] | _ => []
  | 59 => match c.val with | 6 => [0, -2] | 7 => [3, 0, -3] | 10 => [0, 4] | 12 => [1, 0, 1] | 14 => [0, -2] | _ => []
  | 60 => match c.val with | 8 => [0, 0, 6] | 11 => [0, -3, 0, 3] | _ => []
  | 61 => match c.val with | 19 => [0, -3] | _ => []
  | 62 => match c.val with | 8 => [0, 3] | 14 => [0, 0, -3] | _ => []
  | 63 => match c.val with | 17 => [-4, 0, 4] | 19 => [0, -6, 0, 2] | _ => []
  | 64 => match c.val with | 8 => [0, 6, 0, -2] | 11 => [-4, 0, 4] | _ => []
  | 65 => match c.val with | 20 => [0, 0, 8] | _ => []
  | 66 => match c.val with | 8 => [0, 0, 8] | 11 => [0, -6, 0, 2] | _ => []
  | 67 => match c.val with | 8 => [0, 6, 0, -2] | 11 => [-4, 0, 4] | 16 => [0, 6] | 18 => [0, 0, 2] | 19 => [-4, 0, 1] | _ => []
  | 68 => match c.val with | 17 => [0, -2] | 19 => [0, 0, -2] | 20 => [6] | _ => []
  | 69 => match c.val with | 6 => [0, 0, 4] | 8 => [0, 6] | 9 => [0, -8] | 11 => [4] | 14 => [0, 0, -2] | 15 => [-2] | 17 => [0, -1] | _ => []
  | 70 => match c.val with | 8 => [2, 0, 4] | 11 => [0, 1, 0, 3] | _ => []
  | 71 => match c.val with | 20 => [-4, 0, 2] | _ => []
  | 72 => match c.val with | 8 => [0, 1, 0, -1] | 11 => [-2] | _ => []
  | 73 => match c.val with | 8 => [0, 0, 6] | 11 => [0, -5, 0, 1] | _ => []
  | 74 => match c.val with | 8 => [0, -1, 0, -1] | 11 => [-2, 0, 2] | 16 => [0, 3] | 18 => [0, 0, 1] | 19 => [0, 0, 2] | _ => []
  | 75 => match c.val with | 17 => [0, 0, 2] | 19 => [0, -2] | 20 => [0, 1] | _ => []
  | 76 => match c.val with | 17 => [0, -2] | 19 => [0, 0, -2] | 20 => [2, 0, 1] | _ => []
  | 77 => match c.val with | 6 => [0, 0, 4] | 8 => [0, 4] | 9 => [0, -8] | 11 => [-1, 0, -1] | 14 => [0, 0, -2] | 15 => [-1] | 16 => [0, 1] | 17 => [0, -3] | 19 => [1] | _ => []
  | 78 => match c.val with | 4 => [-2, 0, -2] | 6 => [0, 0, -2] | 7 => [0, 6] | 10 => [0, 0, 4] | _ => []
  | 79 => match c.val with | 0 => [0, -6] | 1 => [0, 0, -6] | 2 => [-4, 0, 2] | 4 => [0, -6] | 13 => [0, -2] | _ => []
  | 80 => match c.val with | 0 => [4] | 1 => [0, 8] | 2 => [0, 12] | 7 => [0, 6] | 13 => [2] | _ => []
  | 81 => match c.val with | 2 => [4] | 4 => [0, 8] | 5 => [0, 12] | 13 => [0, -4] | _ => []
  | 82 => match c.val with | 2 => [0, 10] | 5 => [2] | _ => []
  | _ => []

private def cert_B4aLam (j : Fin 21) : List (Fin 83 × PolyZ) :=
  match j.val with
  | 0 => [(0, [0, 0, 40552197607618203386880, 0, 74374175415084649535616, 0, -73010593469595245157984, 0, 1062423444685636071682944, 0, -217782365336139174552336, 0, -6340019811942772333335036, 0, -5927014495945876118405016, 0, 2235877065851496773762736, 0, 3129436283083265710889496, 0, -225333024061798616509620, 0, -144859175991626831024400]), (1, [0, 0, 0, -69365601170925874214400, 0, -21537989084421019005120, 0, -146582956264594796445168, 0, -1253164968437364796506192, 0, 2730528974037848749921548, 0, 7972685124039649441691784, 0, -256196716934511111961968, 0, -4309769248066389777826824, 0, 295758820374065796590676, 0, 165929601590408915537040]), (2, [0, 0, 0, 0, 6034676656171500618240, 0, -77252307673703201253120, 0, 30938243531878041223680, 0, 285603739647457480172760, 0, 470277747450479637306240, 0, 76426349135611218980400, 0, -293932057129610762527200, 0, -45121138601969475638280, 0, 26338031998477605640800]), (16, [0, 0, -69365601170925874214400, 0, -21537989084421019005120, 0, -146582956264594796445168, 0, -1253164968437364796506192, 0, 2730528974037848749921548, 0, 7972685124039649441691784, 0, -256196716934511111961968, 0, -4309769248066389777826824, 0, 295758820374065796590676, 0, 165929601590408915537040]), (18, [0, 1067163094937321141760, 0, 25311839464439451516096, 0, -45992273698651517920080, 0, 53467315681150993090752, 0, 484291190099590825938876, 0, -640085420729933506238868, 0, -1392852339038333025411480, 0, 299994464301639162148008, 0, 617463485339998241855484, 0, -89635857718891564774548, 0, -14924884799137309863120]), (20, [0, 0, 0, 92709793872679774190400, 0, -20460917269521961663680, 0, 251829900770620328115048, 0, 1554573625210839444350868, 0, -4375000402180828004978424, 0, -7487371262115083709317700, 0, 2487612241189200389191020, 0, -458229065872707011066400, 0, 45877395947580446075172, 0, 33185920318081783107408]), (22, [-82071602523932408408064, 0, 1224430072060102754847744, 0, -2473034820669688639050240, 0, -1073679676802704975946976, 0, -2652300330739758991598976, 0, 5840742425984334066120648, 0, -1877729300064660474521064, 0, -656572398974922669656040, 0, 412883169185289620376360, 0, -52676063996955211281600]), (33, [0, 0, -6034676656171500618240, 0, 74234969345617450944000, 0, 7687910304973559402880, 0, -301072861413396500784600, 0, -613079617274208377392620, 0, -311565222860851037633520, 0, 255718882561805153037000, 0, 192087167166774856901880, 0, -3777462697492867821660, 0, -13169015999238802820400]), (37, [0, 0, 0, -6034676656171500618240, 0, 77252307673703201253120, 0, -30938243531878041223680, 0, -285603739647457480172760, 0, -470277747450479637306240, 0, -76426349135611218980400, 0, 293932057129610762527200, 0, 45121138601969475638280, 0, -26338031998477605640800]), (42, [0, 0, 34682800585462937107200, 0, 1716979557953258575200, 0, 189169939642852200102264, 0, 580175118920865336417576, 0, -1793670096490110595219914, 0, -4691759183195544176805252, 0, 13458834763838727510384, 0, 2595782709727611032704212, 0, -80197702284078684837918, 0, -122471848792920866229720]), (43, [0, -8537304759498569134080, 0, 2553642898765579229184, 0, -27775882563784577573184, 0, -130684411290249212857344, 0, 386693969249536874739612, 0, 639162356754273220210338, 0, 7520858130929407099812, 0, -101075147427989784621888, 0, -66288758650349275568664, 0, -90688625929564456473954, 0, 27654933598401485922840]), (50, [2134326189874642283520, 0, 5637549307495180739712, 0, -10675215775265571730176, 0, 39847527869149919994600, 0, -26559131476158571663392, 0, -451758228311481458957574, 0, 168675580170892665078060, 0, 804748654427733335257386, 0, -144944415343392699066480, 0, -325151867140760633383386, 0, 83265848986268341776996, 0, -1426643399917536972210]), (51, [0, -1206935331234300123648, 0, 10019252544186289694208, 0, 59115154540637222450304, 0, -30888551736589492258680, 0, -372755685645122288473308, 0, -638457860285774153492628, 0, -339191726011463690691288, 0, 220064634742115728115856, 0, 241093858332804540715332, 0, 7880568222748787870076, 0, -18436622398934323948560]), (53, [0, 0, 18675354161403119980800, 0, 1150373195742135143520, 0, 26921622278973464220672, 0, 339410851002744175286100, 0, -864461804119164734791662, 0, -2099905237967536892412468, 0, 1202205626859460242300120, 0, 1498458836360440595666952, 0, -702608614185907437196266, 0, -58382637596625359170440]), (54, [0, 24138706624686002472960, 0, -315043907350984305630720, 0, 201005281801215366147840, 0, 1111476715057951879467360, 0, 1595507250154461069052200, 0, -164572350908034761384640, 0, -1252154577654054269089200, 0, 113447502721732859974080, 0, 150473266595879898201480, 0, -26338031998477605640800]), (56, [0, 0, 0, 0, -3017338328085750309120, 0, 29574138852594349699200, 0, 73253294791844028485760, 0, 76958014551803345370900, 0, -4264830069829782540420, 0, -51007664777294957111460, 0, -6056965767079490070780, 0, 4389671999746267606800]), (59, [0, -16007446424059817126400, 0, 1440442064646704808384, 0, -21675149268829913764848, 0, -253313461123669585045992, 0, 515851078046993936922948, 0, 950800827880004550779022, 0, 625768807591079953910142, 0, -323164912320965350044540, 0, -571820505663124142014752, 0, 154927244382126160458006, 0, -1426643399917536972210]), (62, [0, 0, 11667041535264901195264, 0, -158607632375289156704000, 0, 118524177031877932166656, 0, 552606849119358884083336, 0, 739528410577082248587112, 0, -181805964684639108165092, 0, -642857735291290671212544, 0, 118016489199105847054944, 0, 84691741406680418203800, 0, -18656105998921637328900]), (72, [82071602523932408408064, 0, -1177359594141965050025472, 0, 1511075515042600187171808, 0, 2458770936974724932605536, 0, 2740939435197842700011340, 0, -8842934800057213422317946, 0, 10866272181228619410541734, 0, 23929849360049564919549114, 0, -6182915012610443527617954, 0, -1091618309346669878874912, 0, 33185920318081783107408]), (75, [0, 0, 0, -6034676656171500618240, 0, 77252307673703201253120, 0, -30938243531878041223680, 0, -285603739647457480172760, 0, -470277747450479637306240, 0, -76426349135611218980400, 0, 293932057129610762527200, 0, 45121138601969475638280, 0, -26338031998477605640800]), (78, [2134326189874642283520, 0, -6101244736815351819648, 0, 3043719505010677307712, 0, -50900947852288542758040, 0, -25912907038395292945620, 0, 633742593117858389540472, 0, 163319075941687266535278, 0, -136344695705084154633084, 0, 65048798237132197435788, 0, -188756230190904516954852, 0, 44006461797456332758170]), (79, [0, 3201489284811963425280, 0, -6160036174856532777024, 0, 12222198453230426075328, 0, 32674973276993080202820, 0, -226992402522505659669750, 0, -3211449178808869084314, 0, 365362583689864211798772, 0, -96893234430676184971080, 0, -144575557705933779655350, 0, 73589746507348506629598, 0, -9218311199467161974280]), (80, [2134326189874642283520, 0, -371619950957064521856, 0, 2962354234495139617824, 0, 34893781021538978377536, 0, -104838365177201711747124, 0, -233361398768063331119994, 0, 155501787771729301464396, 0, 301170939157127956779504, 0, -81366523017417265991616, 0, -102331701459646539515190, 0, 25606419998519894373000]), (81, [0, -603467665617150061824, 0, 2294021776815969568896, 0, 16798037056134484420416, 0, -3501726764181251987292, 0, -91725166116704250100860, 0, -164540994804830480810127, 0, -90017493786116242335363, 0, 55774521016910910796914, 0, 62476369683699014082234, 0, 2128689646956642413817, 0, -4773768299724066022395]), (82, [0, 0, 1810402996851450185472, 0, 1264748155383617127936, 0, -12115490525851072847040, 0, -25322467019796726464268, 0, -8782531767457932104802, 0, 29559178400321654621820, 0, 31317373699501917975246, 0, -4550173988291872607700, 0, -13217430602987273420406, 0, -951285547616672677788, 0, 987676199942910211530])]
  | 1 => [(0, [0, 0, 0, -24779923749176573952, 0, 466443418380524497920, 0, 1543794597400154538240, 0, 602946398691610714656, 0, -2230175390226366692808, 0, -1851258532267693962864, 0, 507922934896175935752, 0, 683148449594045357952, 0, 73821180239656215624, 0, -36542569396055182128, 0, -5846233558011997320]), (1, [0, 0, 16272220751587196928, 0, 6752369869987811328, 0, -791282171654016980736, 0, -1752758235132334753536, 0, 745655512515327424368, 0, 2720533846765719584592, 0, 396475310790856702080, 0, -901641541498694997408, 0, -265564120489899308880, 0, 44070146647355332944, 0, 15399834738177944160]), (16, [0, 16272220751587196928, 0, 6752369869987811328, 0, -791282171654016980736, 0, -1752758235132334753536, 0, 745655512515327424368, 0, 2720533846765719584592, 0, 396475310790856702080, 0, -901641541498694997408, 0, -265564120489899308880, 0, 44070146647355332944, 0, 15399834738177944160]), (18, [16272220751587196928, 0, -25792071633186582528, 0, -212884881555008315136, 0, -48143614135859431680, 0, 367279534608331429584, 0, 144255029907634576632, 0, -198824311857071472912, 0, -73251666103719107016, 0, 38143535497539762864, 0, 11496205528095752616, 0, -1849987069585002864, 0, -427773187171609560]), (19, [0, -4253851498794688512, 0, 3970697258582850048, 0, 25334244161257731072, 0, 16674384262926504384, 0, -29291571791792772840, 0, -39643908856099540668, 0, 8994180836765264904, 0, 23083113577766111652, 0, -694014354117554136, 0, -4298172836761730196, 0, -88987353317980488, 0, 213886593585804780]), (20, [0, 0, -21357289736458195968, 0, 2451793036978970496, 0, 1108802574854225909280, 0, 1929791418949171481208, 0, -1358804836458462814776, 0, -1812551222789040646368, 0, -271232075368558749264, 0, 10101486361606537368, 0, -15404522771922499704, 0, 7582042550416831056, 0, 3079966947635588832]), (42, [0, -8136110375793598464, 0, 3004592313198127104, 0, 335448433329501936768, 0, 766174179343515487488, 0, -385293120415231785624, 0, -1202486533449847442460, 0, -87255072824487230268, 0, 394920285898286792088, 0, 92104741799639308128, 0, -20090817431169453180, 0, -5347164839645119500]), (43, [16272220751587196928, 0, -1383740505805787136, 0, -218011533704639595264, 0, -328373082136410598272, 0, 92796023550576374496, 0, 461417782122657816300, 0, 246525744430892884248, 0, -77047963207578046476, 0, -112036654786025548752, 0, -25519054807422533292, 0, 5473120565321782488, 0, 1924979342272243020]), (44, [0, 19142331744576098304, 0, -174197180244327628032, 0, -390807467165462221440, 0, -147601030695356109600, 0, 460875805641468976068, 0, 490728137645835712152, 0, -56718871982240999076, 0, -177932440186991745552, 0, -34844550767785706436, 0, 9002513480839771032, 0, 2352752529443852580]), (50, [0, -8136110375793598464, 0, 43406449725819285504, 0, 224364062270560983936, 0, 118389567273333716832, 0, -293402764936761894864, 0, -261696394088362205784, 0, 39966729006069527904, 0, 79212268331315691192, 0, 18879262588656968880, 0, 1792619802555325464, 0, -994440695241783744, 0, -427773187171609560]), (51, [-4253851498794688512, 0, 10351474506774882816, 0, 90630210878194488576, 0, 151974717184327734336, 0, 29960259108852731832, 0, -183031061421907760400, 0, -185419660604765562504, 0, 129077971117365648, 0, 72529873195458362088, 0, 22001702383593142800, 0, -3446831078945331480, 0, -1425910623905365200]), (53, [0, -4068055187896799232, 0, -671078670522753024, 0, 266382490427649870528, 0, 552844877143648148880, 0, -369835714549038045324, 0, -895992435995547652248, 0, 38343806305318359708, 0, 344079798271768218624, 0, 43683254212259058924, 0, -31958090755041856248, 0, -6202711213988338620]), (59, [16272220751587196928, 0, -1383740505805787136, 0, -178347995622645802752, 0, -205890492243754978176, 0, 142592572009910014416, 0, 342585197391009146688, 0, 87594209239485888936, 0, -128471740544853346968, 0, -54532836193421822208, 0, 10877783639137971888, 0, 3711064363645921416, 0, -427773187171609560]), (61, [0, 0, 1063462874698672128, 0, -460942877296376448, 0, -100148765452445768256, 0, -239134135025991873936, 0, -211090399210138598670, 0, 19858111821962733480, 0, 132221409452538718434, 0, 32410779481749198432, 0, -12184854988069776666, 0, -2420835302266459128, 0, 392125421573975430]), (62, [0, -7089752497991147520, 0, 69716625996425963008, 0, 95697641359610297600, 0, -35129567923880758080, 0, -180851706217821754680, 0, -53189362886373534264, 0, 111437242088263505472, 0, 20352360560984515184, 0, -20239092522924835352, 0, -1750055747156185848, 0, 1045667790863934480]), (63, [0, 0, -4785582936144024576, 0, 38763712124937882432, 0, 136465578916303437792, 0, 173365836590142465192, 0, 58146885179775221175, 0, -64535149231683706863, 0, -50355431236123457094, 0, -5872321189375520706, 0, 2838816502570905903, 0, 588188132360963145]), (64, [0, 19851306994375213056, 0, -194592107573500130304, 0, -267053847947454862080, 0, 18099523019879877888, 0, 457136518040061601968, 0, 196146581538829511412, 0, -167216714370596302008, 0, -75022696306884009072, 0, 8730182389549344840, 0, 3921254215739754300]), (72, [0, 0, 0, 61529334716939088384, 0, -2753297657453520576, 0, -3167647522962573263568, 0, -5700857664939096079788, 0, 3769839847403820749124, 0, 5891644980355461408216, 0, 876317843816825224200, 0, -476074486653363842124, 0, -94270753315143405180, 0, 3079966947635588832]), (73, [-18433356494776983552, 0, 184288188656517060096, 0, 211140188316535817472, 0, -48662587580351131968, 0, -409115832516338857464, 0, -106760718250273367160, 0, 158519587932780915024, 0, 41300212334983335120, 0, -10707180712780885848, 0, -1568501686295901720]), (74, [0, -12761554496384065536, 0, 120385304995013107200, 0, 220409876445303778560, 0, 24930728315136146880, 0, -315560779866024699672, 0, -221965165141882241544, 0, 111800969702121413232, 0, 81354636890620692624, 0, -3888511785016426584, 0, -4705505058887705160]), (78, [0, -6009184626396254208, 0, -153711066602309276928, 0, -368316505242418671360, 0, -63291392603358791040, 0, 517795056180728722980, 0, 399071140114348307448, 0, -73658807834839213716, 0, -153200835849332410224, 0, -36344503338715416132, 0, 7236144733236263928, 0, 2637934654224925620]), (79, [0, 0, 68465067941342693376, 0, 232616642845039017600, 0, 142687293058069655040, 0, -271680281401682916288, 0, -353954650701697760538, 0, -36922459563062183736, 0, 110417251235508178470, 0, 48128802252060956784, 0, 2409341041515751362, 0, -2653118041580868600, 0, -534716483964511950]), (80, [0, 14145295002189852672, 0, 108084792971643702528, 0, 192552527681250364800, 0, -4529700726791941056, 0, -284931311272360257852, 0, -196876512782294759640, 0, 49828764423534120540, 0, 82903943729580717552, 0, 14727457077189046524, 0, -4329223248263616600, 0, -1069432967929023900]), (81, [-2126925749397344256, 0, 6239200128086113536, 0, 36346459564211490816, 0, 47587760138804126688, 0, -5464920842276961204, 0, -67296359748379834134, 0, -47916001551723869484, 0, 9244888605538751850, 0, 20168636048334005556, 0, 4545340766329549230, 0, -1007247469147321428, 0, -320829890378707170]), (82, [0, 6380777248192032768, 0, -21907989008354356992, 0, -82133441067977212032, 0, -57564485056333158624, 0, 77729913716940864972, 0, 129231566357417364204, 0, 9366518403194873148, 0, -55275714676556462628, 0, -12217006496816490204, 0, 5730508977412418820, 0, 873238196465931348, 0, -213886593585804780])]
  | 2 => [(0, [0, 0, 0, -26549424, 0, -416175264, 0, 324649152, 0, 560800224, 0, -298099728, 0, -144624960]), (19, [0, 9956034, 0, 185933826, 0, 386277876, 0, 88556652, 0, -341999550, 0, -274490478, 0, -54234360]), (22, [0, 290842032, 0, -29102976, 0, -204688848, 0, -54234360]), (42, [0, 0, 0, 19912068, 0, 332043516, 0, 88556652, 0, -332043516, 0, -108468720]), (44, [0, 59736204, 0, 1016042616, 0, 597713472, 0, -907573896, 0, -657449676, 0, -108468720]), (50, [0, 0, 0, 72710508, 0, 138145272, 0, 6986808, 0, -123178758, 0, -78289392, 0, -13558590]), (51, [2212452, 0, 32468820, 0, -70585176, 0, -167254152, 0, 32216484, 0, 134785332, 0, 36156240]), (59, [0, 0, 0, 0, 72710508, 0, 65434764, 0, -58447956, 0, -64730802, 0, -13558590]), (61, [0, 0, 3318678, 0, 85208688, 0, 539374140, 0, 546768504, 0, 71206254, 0, -18078120]), (62, [0, -22124520, 0, -408561104, 0, 5555440, 0, 447261056, 0, 16099772, 0, -39169260]), (63, [0, 0, -14934051, 0, -268944705, 0, -418373073, 0, -191479599, 0, -27117180]), (64, [0, 61948656, 0, 1010162268, 0, -84830184, 0, -806499540, 0, -180781200]), (72, [0, -290842032, 0, -116318040, 0, 219240336, 0, 156578784, 0, 27117180]), (73, [-57523752, 0, -926787528, 0, 256761576, 0, 655237224, 0, 72312480]), (74, [0, -39824136, 0, -664087032, 0, -177113304, 0, 664087032, 0, 216937440]), (78, [0, 6637356, 0, 31333308, 0, -146597052, 0, -81752100, 0, 139255734, 0, 49714830]), (79, [-3871791, 0, -63457791, 0, 6205530, 0, 152494710, 0, 24783441, 0, -89036919, 0, -27117180]), (80, [0, -6637356, 0, -117318528, 0, -140200056, 0, 81162288, 0, 146837412, 0, 36156240]), (81, [1106226, 0, -16802166, 0, -45705960, 0, -17020452, 0, 37116477, 0, 33118656, 0, 6779295]), (82, [0, -3318678, 0, 149516226, 0, 168357996, 0, -148758516, 0, -174374136, 0, 3466062, 0, 13558590])]
  | 3 => [(0, [1393232462337171456, 0, 2499069950904560640, 0, 8960670853952423168, 0, 47825478523839953408, 0, 49900344771116777088, 0, -20791724650779494568, 0, -35871350729714624760, 0, 358228918096599744, 0, 6138249624981928432, 0, 396275847945966712, 0, -255680785704162168, 0, -21862393038072720]), (1, [0, -22482228622234847232, 0, -116019921402283815424, 0, -244302088616945586048, 0, -224552798021259152736, 0, 22546997913852043344, 0, 137674822410693118308, 0, 36553200999449438304, 0, -13210795149085544504, 0, -4333844083135524528, 0, 237093417951071940, 0, 126354448727383680, 0, 6692569297369200]), (2, [23634916437072605184, 0, 141548658462202030080, 0, 296032127701336711680, 0, 225265322794396756544, 0, -29880691908026812480, 0, -112547600012412561832, 0, -39961855987591300084, 0, 2106634783427401256, 0, 2834385655085143784, 0, 240232911016063080, 0, -18261916716782772, 0, 669256929736920]), (3, [0, 0, -833282310281405952, 0, -4552490205763050496, 0, -9476642923104775040, 0, -9278735091298461032, 0, -2027595901922434172, 0, 3620173459474077052, 0, 2527355887750530976, 0, 293327234534825024, 0, -137037766432309452, 0, -30147667867521108, 0, -669256929736920]), (4, [0, 0, 0, 681776435684786688, 0, 3232370621367119616, 0, 4781731116911573760, 0, 1848200019558156408, 0, -1418581345053068568, 0, -1308158411119270464, 0, -238069065336470736, 0, 52353975919186200, 0, 19247577377844456, 0, 1338513859473840]), (5, [-5908729109268151296, 0, -33171391199574950784, 0, -61523781918972700032, 0, -33157000092931194912, 0, 20399011033099364986, 0, 22112793174608297898, 0, 2379424537856648485, 0, -1985922495081691386, 0, -352454390404926800, 0, 43106875296594510, 0, 7496698570748721, 0, 501942697302690]), (6, [0, -2954364554634075648, 0, -17201188215336241152, 0, -34067711067587598272, 0, -22081638055531210776, 0, 8020757912017844392, 0, 12733080081962172708, 0, 2549923551050141560, 0, -763846417113909600, 0, -190866672455145864, 0, 8446148413974612, 0, -669256929736920]), (7, [0, -1969576369756050432, 0, -10911937270036556800, 0, -19523203785028126208, 0, -9877904722946478896, 0, 5358556467320508616, 0, 5903692584734177812, 0, 1095710548616407576, 0, -220240558783842328, 0, -73931246582431752, 0, -6723675326728908, 0, -669256929736920]), (8, [0, 0, -454517623789857792, 0, -1927654935683150848, 0, -3019399118398391552, 0, -3039015221644690256, 0, -1413061671750889928, 0, 909827707956603352, 0, 1103519151027202528, 0, 249092964591434048, 0, -41306942813255016, 0, -18355234804861896, 0, -1338513859473840]), (9, [0, 0, -738591138658518912, 0, -4300297053834060288, 0, -8516927766896899568, 0, -5520409513882802694, 0, 2005189478004461098, 0, 3183270020490543177, 0, 637480887762535390, 0, -190961604278477400, 0, -47716668113786466, 0, 2111537103493653, 0, -167314232434230]), (10, [-11817458218536302592, 0, -69789541046222989824, 0, -142560095215650077440, 0, -102871059504684315168, 0, 19879298315486645688, 0, 53594521772546026608, 0, 17029081701428561136, 0, -1601172666021904416, 0, -1307072548150650728, 0, -83150832216815664, 0, 12492796021755840]), (11, [0, -1044924346752878592, 0, -1748960475663363840, 0, 2275702053142647936, 0, 10471792111873585920, 0, 12878427802058012604, 0, 3911209376368856736, 0, -4200532568192306652, 0, -3389430560466411528, 0, -568995675381583740, 0, 140508728486887728, 0, 48788200374348060, 0, 3346284648684600]), (14, [0, 0, -378764686491548160, 0, -2119815688091168768, 0, -3348853620641117056, 0, -199723210549339288, 0, 2462050789747647596, 0, 761173041753366920, 0, -477215113044707800, 0, -171189264439555784, 0, 21035506616625900, 0, 7807997513597400]), (15, [0, 0, 0, -681776435684786688, 0, -3232370621367119616, 0, -4781731116911573760, 0, -1848200019558156408, 0, 1418581345053068568, 0, 1308158411119270464, 0, 238069065336470736, 0, -52353975919186200, 0, -19247577377844456, 0, -1338513859473840]), (16, [-2786464924674342912, 0, -310043156965309440, 0, -9806615562711064960, 0, -58389483056498706944, 0, -12532771348511444984, 0, 52081340746611234160, 0, 10095048278420238088, 0, -11199798882978534320, 0, -2496861124411089640, 0, 403512063719503056, 0, 119884965073260120, 0, 6692569297369200]), (17, [0, 0, 0, -909035247579715584, 0, -5218862742735875072, 0, -9776433736791875584, 0, -5439115934383196320, 0, 2402024342298870656, 0, 3125070459335006144, 0, 680777390765009408, 0, -115731851093335712, 0, -49542187861620096, 0, -3569370291930240]), (18, [0, 522462173376439296, 0, -5395065842685589632, 0, -5264106142526153088, 0, 4406285949657383448, 0, -1450684644970525008, 0, -5538447319401034728, 0, 1436109944705629104, 0, 1933121759492739144, 0, 71652981331134288, 0, -100127279687618040, 0, -9667044540644400]), (19, [0, 0, 0, 0, 681776435684786688, 0, 3232370621367119616, 0, 4781731116911573760, 0, 1848200019558156408, 0, -1418581345053068568, 0, -1308158411119270464, 0, -238069065336470736, 0, 52353975919186200, 0, 19247577377844456, 0, 1338513859473840]), (20, [0, 2525233837986123264, 0, -2968085029684920192, 0, 19328383941035982304, 0, 85777391413091998712, 0, 4954147076691779188, 0, -9440656155452806696, 0, 1351860554429246252, 0, -1385988446879056304, 0, -540538809366557204, 0, 94025331900374616, 0, 32931524773837332, 0, 2007770789210760]), (22, [-35452374655608907776, 0, -204444682214278843392, 0, -400589824815104614400, 0, -260069671053895963232, 0, 81997782169816101856, 0, 139923277630509339664, 0, 35179910340472093024, 0, -4395760525527542144, 0, -2378418962152440288, 0, -205363215903427632, 0, -2677027718947680]), (27, [0, 0, 0, 681776435684786688, 0, 3232370621367119616, 0, 4781731116911573760, 0, 1848200019558156408, 0, -1418581345053068568, 0, -1308158411119270464, 0, -238069065336470736, 0, 52353975919186200, 0, 19247577377844456, 0, 1338513859473840]), (42, [1393232462337171456, 0, 155021578482654720, 0, 4903307781355532480, 0, 29194741528249353472, 0, 6266385674255722492, 0, -26040670373305617080, 0, -5047524139210119044, 0, 5599899441489267160, 0, 1248430562205544820, 0, -201756031859751528, 0, -59942482536630060, 0, -3346284648684600]), (43, [0, 2089848693505757184, 0, -2771625129190543872, 0, -16220706850362467328, 0, -20130696423409711392, 0, -10893405050628092160, 0, 2623206276954747984, 0, 7339124193041666208, 0, 2546769539832932352, 0, -198238140091582272, 0, -164416557316881840, 0, -13385138594738400]), (49, [696616231168585728, 0, 1393232462337171456, 0, -326048422358594304, 0, -4848555932050679424, 0, -7172596675367360640, 0, -2772300029337234612, 0, 2127872017579602852, 0, 1962237616678905696, 0, 357103598004706104, 0, -78530963878779300, 0, -28871366066766684, 0, -2007770789210760]), (50, [0, 0, -261231086688219648, 0, 6369117494459988672, 0, 12223110507071626608, 0, 7775829036417295344, 0, 5355207352629643212, 0, 925320005920433604, 0, -4336347677583301104, 0, -2136275267188612824, 0, 70036084063668156, 0, 127863830165512548, 0, 11079920281200120]), (53, [1044924346752878592, 0, 616959100014412032, 0, 2556291247110363840, 0, 17173924835873559472, 0, -1409309583010068900, 0, -16809689902071520576, 0, 3324206396185271524, 0, 4134376494004014504, 0, -790477432475269276, 0, -392085241424029392, 0, 1196596481944860, 0, 3346284648684600]), (59, [0, 1567386520129317888, 0, -5474722973839763328, 0, -11122951201456127040, 0, -1994218174885440552, 0, 12799911800677314912, 0, 10238474168221494264, 0, -3762790184781436368, 0, -3537922088001927000, 0, -85439258795916768, 0, 181609976927621640, 0, 17103232648832400]), (72, [0, 0, -8228779230678918912, 0, 6390710757897963840, 0, -52086416607374164272, 0, -238402324005042557292, 0, -12212539464956164160, 0, 51597915450122062188, 0, -432393530959149912, 0, -3829643604524832164, 0, -181581376479943680, 0, 36947066352258852, 0, 2007770789210760]), (78, [0, 0, -261231086688219648, 0, -13694717768342988096, 0, -23547589786018886640, 0, -16596085452760806024, 0, -1207397326580443992, 0, 9649685892548708736, 0, 4453326633452733312, 0, -166488239329063464, 0, -267766185184714680, 0, -23052183135382800]), (79, [0, 0, 0, 6661392710549601024, 0, 15949744250249980512, 0, 15176212905580400376, 0, 7411530040730605008, 0, -2269225962507098952, 0, -5928426999341702640, 0, -2101359709548015768, 0, 159371173539284400, 0, 136352803265562600, 0, 11154282162282000]), (80, [0, 0, 2089848693505757184, 0, 7220463936633857664, 0, 7703909525012503440, 0, 2633622934960889172, 0, 223890010467815352, 0, -780632666805900444, 0, -1553516305970887752, 0, -605270024489091300, 0, 40818620217344328, 0, 40112647581462060, 0, 3346284648684600])]
  | 4 => [(0, [0, 0, -14228841265830948556800, 0, -14228841265830948556800, 0, 15950832455929880793600, 0, -443329802975904701370336, 0, -46415681162561708276904, 0, 420402394918644184654488, 0, -306394080267484364285088, 0, -396900008633813140821312, 0, 145742540958062181968616, 0, 181302571077759957583944, 0, -47408457597259690153440]), (1, [0, 0, 0, 21343261898746422835200, 0, -9052014984257250927360, 0, 119660710649610372819840, 0, 400584812935439805723792, 0, -644146155259932026209032, 0, 38431736539640114342112, 0, 1235390622954204011943312, 0, -261224930754847685529360, 0, -452889102113047854088776, 0, 110619734393605943691360]), (2, [0, 0, 0, 0, -3017338328085750309120, 0, 38626153836851600626560, 0, -15469121765939020611840, 0, -142801869823728740086380, 0, -235138873725239818653120, 0, -38213174567805609490200, 0, 146966028564805381263600, 0, 22560569300984737819140, 0, -13169015999238802820400]), (16, [0, 0, 21343261898746422835200, 0, -9052014984257250927360, 0, 119660710649610372819840, 0, 400584812935439805723792, 0, -644146155259932026209032, 0, 38431736539640114342112, 0, 1235390622954204011943312, 0, -261224930754847685529360, 0, -452889102113047854088776, 0, 110619734393605943691360]), (18, [0, -4268652379749284567040, 0, -4268652379749284567040, 0, 16531592310173488308480, 0, -52826242088583971168400, 0, 88135745257898657741556, 0, 479086799329671553910556, 0, 164581865259295392610200, 0, -313608415338035873540280, 0, -81605311347277240271676, 0, 67090339977495307494444, 0, -7901409599543281692240]), (20, [0, 0, 0, -27568379952547462828800, 0, 28922423491674446715840, 0, -191975038892662741236480, 0, -409941389887429075471392, 0, 934206762506510090396808, 0, -1135736387900223377135328, 0, -1009682032270305146224896, 0, 338559263994379209399936, 0, -99427399174098046313064, 0, 22123946878721188738272]), (22, [43449671924434804451328, 0, -626218864462252456194048, 0, 1184056630331131238023680, 0, 667614853955957385484512, 0, 1541439534885516844200912, 0, -2703601084229723904424176, 0, 729037170907994385980208, 0, 271191644311756144872240, 0, -183395806593976905252480, 0, 26338031998477605640800]), (33, [0, 0, 3017338328085750309120, 0, -37117484672808725472000, 0, -3843955152486779701440, 0, 150536430706698250392300, 0, 306539808637104188696310, 0, 155782611430425518816760, 0, -127859441280902576518500, 0, -96043583583387428450940, 0, 1888731348746433910830, 0, 6584507999619401410200]), (37, [0, 0, 0, 3017338328085750309120, 0, -38626153836851600626560, 0, 15469121765939020611840, 0, 142801869823728740086380, 0, 235138873725239818653120, 0, 38213174567805609490200, 0, -146966028564805381263600, 0, -22560569300984737819140, 0, 13169015999238802820400]), (42, [0, 0, -10671630949373211417600, 0, 9052014984257250927360, 0, -117769586080082587349760, 0, -177088723818811371944136, 0, 536275882365559123234086, 0, 333492442318039670808624, 0, -560375549625393591736356, 0, -89836577469784229130720, 0, 192603697105046820315678, 0, -35556343197944767615080]), (43, [0, 0, 0, 0, 0, 9604467854435890275840, 0, 17536645929564990203328, 0, 68813380105034375523024, 0, 301900185362207600815032, 0, 223454141620314952369032, 0, -176721930149196357079416, 0, -122283843639340336331832, 0, 36873244797868647897120]), (50, [0, 0, 2134326189874642283520, 0, 533581547468660570880, 0, -18706408899176029604256, 0, 5636581409900256509232, 0, -114421771203255184721814, 0, -397745873250408536163588, 0, -144831305222008416713394, 0, 256325488201600307858664, 0, 83032703508093446170422, 0, -52603852535317680303060, 0, 4938380999714551057650]), (53, [0, 0, -4980094443040831994880, 0, 5491486630294875498624, 0, -32351017882365461927904, 0, -92410257538614223901664, 0, 176961178048782156036648, 0, -288137900573261862186552, 0, -695515214256160179819384, 0, 207135162219188974036536, 0, 314217149674654785358224, 0, -73746489595737295794240]), (54, [0, -12069353312343001236480, 0, 157521953675492152815360, 0, -100502640900607683073920, 0, -555738357528975939733680, 0, -797753625077230534526100, 0, 82286175454017380692320, 0, 626077288827027134544600, 0, -56723751360866429987040, 0, -75236633297939949100740, 0, 13169015999238802820400]), (56, [0, 0, 0, 0, 1508669164042875154560, 0, -14787069426297174849600, 0, -36626647395922014242880, 0, -38479007275901672685450, 0, 2132415034914891270210, 0, 25503832388647478555730, 0, 3028482883539745035390, 0, -2194835999873133803400]), (59, [0, 4268652379749284567040, 0, 2134326189874642283520, 0, 1076598756292310530560, 0, 68116526292245611440240, 0, -12988929930175261626516, 0, 23280730121663724624210, 0, -138700185390737748659934, 0, -45966564791627508672012, 0, 139329677061824384138688, 0, -49640823935488949668470, 0, 4938380999714551057650]), (62, [0, 0, -6235832544710550638848, 0, 81235475815933324772480, 0, -48184653776619939371392, 0, -289355797151494744709932, 0, -427441602800248165278964, 0, 18893065962639474576284, 0, 320271759372627456046968, 0, -14521238882879416654788, 0, -36671074507167328265220, 0, 5487089999682834508500]), (72, [-43449671924434804451328, 0, 601476690171949303659264, 0, -749711125104325790501376, 0, -1390570510945628367988032, 0, -1462811757364823216916588, 0, 3065690194071746995297356, 0, -1837900913531939463701736, 0, 2408025811387236152900832, 0, 3065294917327143060905796, 0, -947380339365084559918620, 0, 22123946878721188738272]), (75, [0, 0, 0, 3017338328085750309120, 0, -38626153836851600626560, 0, 15469121765939020611840, 0, 142801869823728740086380, 0, 235138873725239818653120, 0, 38213174567805609490200, 0, -146966028564805381263600, 0, -22560569300984737819140, 0, 13169015999238802820400]), (78, [-2845768253166189711360, 0, -711442063291547427840, 0, 8003723212029908563200, 0, 25071126372221073419808, 0, 103067412902282205328032, 0, 262112163494614806574962, 0, 409316708897414012220822, 0, -99973605793535321432508, 0, -277709889794648717932596, 0, 56296973553730937968266, 0, 2963028599828730634590]), (79, [0, 0, 0, -3201489284811963425280, 0, -15450016497624220343616, 0, -40474439297909782044336, 0, -169446775225770242461368, 0, -376384899235645918271376, 0, -164546831570582833342560, 0, 217483211362309802523360, 0, 109992762040050787032792, 0, -36873244797868647897120]), (80, [0, 0, 0, 0, -4802233927217945137920, 0, -13570556892000440239584, 0, -43175013017299682863176, 0, -185356782733620988169028, 0, -262677163491261276592032, 0, -23366105735559297644808, 0, 149502886894268346705624, 0, 42705299420735844217356, 0, -18436622398934323948560]), (81, [0, 0, 0, 0, 0, 1357802247638587639104, 0, 269659992718419026400, 0, -7184744519289632689824, 0, -14994988016125099963689, 0, -9866521596465348131493, 0, 4610162574286265086578, 0, 6383166592785283740906, 0, 311030073817851303639, 0, -493838099971455105765]), (82, [0, 0, 0, 0, 0, 0, -8146813485831525834624, 0, -1617959956310514158400, 0, 43108467115737796138944, 0, 89969928096750599782134, 0, 59199129578792088788958, 0, -27660975445717590519468, 0, -38298999556711702445436, 0, -1866180442907107821834, 0, 2963028599828730634590])]
  | 5 => [(0, [0, 0, 0, 0, -138240, 0, 1555200, 0, -2453760, 0, -3214080, 0, 933120]), (16, [0, 0, 0, 0, 103680, 0, -1166400, 0, 1840320, 0, 2410560, 0, -699840]), (18, [0, 0, 0, -207360, 0, 259200, 0, 984960, 0, 362880, 0, -155520]), (22, [-205320, 0, 162720, 0, -858240, 0, 207360]), (26, [0, 0, 0, 103680, 0, -1166400, 0, 1840320, 0, 2410560, 0, -699840]), (29, [0, -460800, 0, 4654080, 0, -11640960, 0, 5736960, 0, -777600]), (44, [0, 0, 51840, 0, -583200, 0, 920160, 0, 1205280, 0, -349920]), (50, [0, 0, -51330, 0, -61980, 0, -184530, 0, -336600, 0, -110880, 0, 51840]), (51, [0, -184320, 0, -184320, 0, 1393920, 0, 2292480, 0, 587520, 0, -311040]), (52, [0, 0, 0, 0, -64800, 0, 609120, 0, -142560, 0, -816480]), (58, [0, 0, 0, 12960, 0, -106920, 0, -90720, 0, 29160]), (59, [0, 0, 0, 156030, 0, -477210, 0, -692280, 0, -7200, 0, 51840]), (60, [0, 426240, 0, -3908160, 0, 7896960, 0, 129600, 0, -466560]), (62, [0, 0, -115540, 0, 447740, 0, 257040, 0, -263040, 0, 43200]), (65, [0, 0, 1620, 0, -14985, 0, 2025, 0, 14985, 0, -3645]), (72, [205320, 0, -60060, 0, 776880, 0, 221760, 0, -103680]), (78, [0, 0, -225150, 0, 218010, 0, 1798200, 0, 992160, 0, -362880]), (79, [0, 184320, 0, 184320, 0, -1393920, 0, -2292480, 0, -587520, 0, 311040]), (80, [0, 0, 138240, 0, 138240, 0, -1045440, 0, -1719360, 0, -440640, 0, 233280]), (81, [0, 2625, 0, 59790, 0, 201705, 0, 208620, 0, 38160, 0, -25920]), (82, [35814, 0, -220602, 0, -599406, 0, 880650, 0, 2187000, 0, 652320, 0, -311040])]
  | 6 => [(0, [0, 0, 7832, 0, 6106, 0, -1631, 0, 273, 0, 159, 0, -19]), (1, [0, -29056, 0, -156448, 0, -97544, 0, -6636, 0, 1416, 0, 76]), (2, [136704, 0, 287296, 0, 120144, 0, 5096, 0, -2280]), (3, [0, 0, 3560, 0, 1934, 0, -2027, 0, -344, 0, 57]), (5, [-34176, 0, -59008, 0, -12002, 0, 1817, 0, 19]), (6, [0, -17088, 0, -33064, 0, -8380, 0, 1292]), (7, [0, -11392, 0, -13024, 0, -1328, 0, 304]), (8, [0, 0, 6408, 0, 8038, 0, 1561, 0, -88, 0, -19]), (9, [0, 0, -4272, 0, -8266, 0, -2095, 0, 323]), (10, [-68352, 0, -137952, 0, -53560, 0, -1884, 0, 988]), (14, [0, 0, -4984, 0, -4986, 0, 233, 0, 216, 0, -19]), (16, [84864, 0, 72048, 0, -16076, 0, -3122, 0, 176, 0, 38]), (17, [0, 0, 0, -6408, 0, -8038, 0, -1561, 0, 88, 0, 19]), (20, [0, -137904, 0, -68016, 0, -2336, 0, 1250, 0, 114]), (22, [-205056, 0, 1816, 0, -95716, 0, -10756, 0, 794, 0, 114]), (42, [-42432, 0, -36024, 0, 8038, 0, 1561, 0, -88, 0, -19]), (53, [-42432, 0, -46632, 0, -3620, 0, 656, 0, 76])]
  | 7 => [(0, [0, -2022348496896, 0, 152173207040, 0, 8655394399744, 0, 1933418175520, 0, -415122380768, 0, -162976355240, 0, -10315266488, 0, 2543692136, 0, 170810232]), (1, [-1076604155904, 0, -5117114699008, 0, -9940018983296, 0, -5865952564144, 0, 312899740896, 0, 489848370724, 0, 26129786684, 0, -6359230340, 0, -427025580]), (2, [0, -538302077952, 0, -1694762907264, 0, -3951100620032, 0, -1790618101112, 0, 254445300388, 0, 145186515952, 0, 993803224, 0, -1641934904, 0, -85405116]), (3, [0, -892212572160, 0, 833971534080, 0, 2542993947008, 0, -67100790608, 0, -172951519416, 0, -1918419208, 0, 1063336792, 0, 170810232]), (4, [2141310173184, 0, -2239455034368, 0, -6335491026432, 0, 1712426067648, 0, 715173618016, 0, -122315438272, 0, -24151449600, 0, 1493698048, 0, 227746976]), (5, [0, 0, 0, -1022739966976, 0, 1788457788352, 0, 1069524097960, 0, -99152352282, 0, -71765332797, 0, -3365413087, 0, 911181993, 0, 64053837]), (6, [0, 0, 0, 0, 227183756800, 0, -481004392224, 0, -48893783976, 0, 14951129948, 0, 9499721204, 0, -531668396, 0, -85405116]), (7, [538302077952, 0, 2263135360640, 0, 2954263798528, 0, 1179634865272, 0, -148524870020, 0, -103633973024, 0, -3689844248, 0, 1300314440, 0, 85405116]), (9, [0, 0, 0, 0, 0, 56795939200, 0, -120251098056, 0, -12223445994, 0, 3737782487, 0, 2374930301, 0, -132917099, 0, -21351279]), (11, [0, 0, -29740419072, 0, 556517612416, 0, -1039788906688, 0, -125381685720, 0, 81108586780, 0, 7081692548, 0, -987162348, 0, -85405116]), (12, [0, 0, 1477107480576, 0, -2693670633600, 0, -1287562763968, 0, 116831166184, 0, 94502557692, 0, 4677006596, 0, -1214909324, 0, -85405116]), (13, [0, 0, 0, -568372453376, 0, 996836821504, 0, 610983235840, 0, -105920430368, 0, -41552542928, 0, 2696041024, 0, 341620464]), (14, [0, -654289219584, 0, 902374333696, 0, 1110740462464, 0, 192631123312, 0, -95181657944, 0, -18390046856, 0, 1746577720, 0, 170810232]), (16, [0, 2316778152960, 0, -3250518259328, 0, -8073483201152, 0, -519129176888, 0, 624261228316, 0, 57766651588, 0, -7745726252, 0, -768646044]), (18, [1427540115456, 0, -1017123317760, 0, -4562701790208, 0, -379283218304, 0, 350354672576, 0, 35241265344, 0, -4353877952, 0, -455493952]), (20, [807453116928, 0, 4740458235840, 0, 8045368397168, 0, 3454592019544, 0, -60609041288, 0, -246642931216, 0, -36899668248, 0, -1537292088]), (22, [0, -1749481753344, 0, -10383139110560, 0, -15169552821064, 0, -1691316721532, 0, 972714179544, 0, 177162471208, 0, 6727766464, 0, -85405116]), (41, [-713770057728, 0, 508561658880, 0, 2281350895104, 0, 189641609152, 0, -175177336288, 0, -17620632672, 0, 2176938976, 0, 227746976]), (42, [0, 538302077952, 0, 1724833282688, 0, 1229430515840, 0, -49795650568, 0, -98729219452, 0, -4904753572, 0, 1214909324, 0, 85405116]), (52, [0, -269151038976, 0, -1198855440064, 0, -1776845759280, 0, -1034028872456, 0, -184244783104, 0, 5755790736, 0, 3283869808, 0, 170810232]), (53, [0, 403726558464, 0, 1259981082144, 0, 805859836744, 0, -143239407700, 0, -97407853872, 0, -3348223784, 0, 1300314440, 0, 85405116])]
  | 8 => [(60, [1, 0, 3]), (70, [3, 0, -3])]
  | 9 => [(1, [0, 0, 89856, 0, 113376, 0, 13704, 0, -11340, 0, -1248, 0, 276]), (11, [44928, 0, 89856, 0, 44928]), (16, [0, 89856, 0, 89856]), (20, [44928, 0, -69672, 0, -108708, 0, -47460, 0, -8544, 0, -552]), (22, [0, -89856, 0, 314844, 0, 202806, 0, 24690, 0, 198, 0, 414]), (42, [0, -44928, 0, -44928]), (44, [0, 0, 0, 11760, 0, 6852, 0, -5670, 0, -624, 0, 138]), (53, [0, -56160, 0, -96132, 0, -46770, 0, -6318, 0, 618, 0, 138]), (54, [0, 0, 0, 0, 11760, 0, 6852, 0, -5670, 0, -624, 0, 138]), (57, [0, -31752, 0, 5490, 0, 5673, 0, -102, 0, -69]), (62, [0, -19600, 0, -15340, 0, 7166, 0, 2930, 0, -22, 0, -46]), (66, [-10584, 0, 24174, 0, -927, 0, -4323, 0, -105, 0, 69]), (68, [0, 0, 0, -5880, 0, -3426, 0, 2835, 0, 312, 0, -69]), (71, [0, 0, 0, -8820, 0, -9549, 0, -522, 0, 207])]
  | 10 => [(0, [339456, 0, 641888, 0, 297128, 0, -12860, 0, -8780, 0, -996, 0, 228]), (1, [0, 59264, 0, 435360, 0, 217488, 0, -12592, 0, -4976, 0, 304]), (2, [-478464, 0, -911552, 0, -244704, 0, 48480, 0, 10176, 0, -1216]), (3, [0, 0, -2848, 0, 16680, 0, 22460, 0, 2400, 0, -532]), (5, [119616, 0, 183032, 0, 5266, 0, -13117, 0, 924, 0, 19]), (6, [0, 59808, 0, 103976, 0, 9580, 0, -8688, 0, 684]), (7, [0, 39872, 0, 39888, 0, -1864, 0, -1728, 0, 152]), (8, [0, 0, -25632, 0, -32152, 0, -6244, 0, 352, 0, 76]), (9, [0, 0, 14952, 0, 25994, 0, 2395, 0, -2172, 0, 171]), (10, [239232, 0, 435840, 0, 102408, 0, -23308, 0, -4224, 0, 532]), (14, [0, 0, 14240, 0, 7736, 0, -8108, 0, -1376, 0, 228]), (16, [-339456, 0, -288192, 0, 64304, 0, 12488, 0, -704, 0, -152]), (17, [0, 0, 0, 25632, 0, 32152, 0, 6244, 0, -352, 0, -76]), (20, [0, 445536, 0, 89184, 0, -80856, 0, -19160, 0, -1216]), (22, [717696, 0, -75728, 0, 425272, 0, 57680, 0, 3744, 0, 152]), (42, [169728, 0, 144096, 0, -32152, 0, -6244, 0, 352, 0, 76]), (53, [84864, 0, 8400, 0, -86024, 0, -8552, 0, 1160, 0, 152])]
  | 11 => [(20, [0, -1]), (22, [-3]), (72, [-1])]
  | 12 => [(0, [0, -2709093072461126400, 0, -2361700633812792768, 0, 1541742176924264448, 0, 10429057155550085232, 0, -4950011092237347504, 0, -5507920103602700400, 0, -534769834154912208, 0, 410212147348774032, 0, 113181757601210544, 0, 9341469536203056, 0, 185557282127568]), (1, [0, 0, 657642158894548800, 0, 1799368527863074896, 0, -1466350065459127728, 0, -2612494859486422164, 0, 647945233206109728, 0, 1676028392584838700, 0, 774601867439319120, 0, 163579118632351140, 0, 16743308945951232, 0, 674429352348276]), (2, [0, 0, 0, -143961467618707200, 0, 1466831512160957376, 0, -1318102572250024608, 0, -739668997442669184, 0, 554209487144262816, 0, 458057087480136384, 0, 125049509877794208, 0, 15611660954532864, 0, 770776402683744]), (3, [0, 176679982986595200, 0, -291283869822122016, 0, 1444130333101321056, 0, 1120238573195770632, 0, -3681202555635598848, 0, -248647846458747048, 0, 1765561440104643216, 0, 862412177582570424, 0, 164394444192114912, 0, 13522422130504200, 0, 385388201341872]), (4, [6360479387517427200, 0, 7181778985063127424, 0, -12122331621910493184, 0, -15818326222632821280, 0, 12226855982461869888, 0, 10101630127253293920, 0, 758155643155792704, 0, -779980236452356704, 0, -211088223102164544, 0, -18715030754168928, 0, -513850935122496]), (5, [0, 0, 0, 1019181753709711200, 0, -2003485342428680796, 0, 1352650564325651136, 0, -2810496068241573, 0, -548589703812096570, 0, 216910958023801617, 0, 245136372760539732, 0, 63420715708192989, 0, 6365894175339462, 0, 216780863254803]), (6, [0, 0, 0, 0, -437610143045502000, 0, 432430718775924960, 0, -179435515578785124, 0, 438528065097499800, 0, -167257916077645548, 0, -274762304222851920, 0, -82057077235597500, 0, -8744784368013864, 0, -289041151006404]), (9, [0, 0, 0, 0, 0, -109402535761375500, 0, 108107679693981240, 0, -44858878894696281, 0, 109632016274374950, 0, -41814479019411387, 0, -68690576055712980, 0, -20514269308899375, 0, -2186196092003466, 0, -72260287751601]), (11, [0, 0, 2267393114994638400, 0, 1339770589045651728, 0, -1768606024301582256, 0, -4813637192156707332, 0, 1290230916354437136, 0, 3243023710418076108, 0, 1389634485882477936, 0, 257989464478880436, 0, 21753355563395568, 0, 674429352348276]), (12, [0, 0, -1894402039800715200, 0, 2758944244219155216, 0, -1603413915789240144, 0, 835007747368544892, 0, 323705887931180424, 0, -808250045488916844, 0, -477941103287447712, 0, -101424553753120092, 0, -9130172569355736, 0, -289041151006404]), (13, [0, 0, 0, 143961467618707200, 0, -1466831512160957376, 0, 1318102572250024608, 0, 739668997442669184, 0, -554209487144262816, 0, -458057087480136384, 0, -125049509877794208, 0, -15611660954532864, 0, -770776402683744]), (14, [0, 412253293635388800, 0, -1471450434821174304, 0, 534310823029136832, 0, 1031863228122633960, 0, -77327374564873656, 0, -473995944746728224, 0, -251572617210669264, 0, -62401358252341752, 0, -7741599110376120, 0, -385388201341872]), (16, [0, 1413439863892761600, 0, 6199445997831425472, 0, -3259839891816553680, 0, -11833557436101192912, 0, 4283544379518836340, 0, 6397174902526481040, 0, 1450716073340830788, 0, -115944752650545456, 0, -76419915090925860, 0, -8552090267342928, 0, -289041151006404]), (18, [7067199319463808000, 0, 9589505383948008960, 0, -8986178241586801728, 0, -18564685047083435904, 0, 3503132679682933008, 0, 12459846994352851968, 0, 6460918022891739216, 0, 1580920401023995008, 0, 206687452642253616, 0, 13972041698736384, 0, 385388201341872]), (19, [0, -300714179764806720, 0, -478638351819645552, 0, 549954795397732704, 0, 1348184996386597116, 0, 357941056363569828, 0, -675612781301222820, 0, -575631377320870332, 0, -191442680143817580, 0, -31475358080920116, 0, -2491183121911164, 0, -74936594705364]), (41, [-2120159795839142400, 0, -3100646260300756608, 0, 3007228453869912192, 0, 6275184892167577824, 0, -1983890363431430688, 0, -4028506830228241536, 0, -1595554157794678080, 0, -271857973780773792, 0, -20256583559536416, 0, -513850935122496]), (42, [0, 0, 0, -601428359529613440, 0, 245580015419935776, 0, 1210177919485207296, 0, 30434138382843864, 0, -555164083523755368, 0, -271331533937778768, 0, -53435603242427760, 0, -4682619865000872, 0, -149873189410728]), (44, [0, -1804285078588840320, 0, 135311686730193888, 0, 3876113773875557664, 0, 1301480334633738888, 0, -1635058112188422240, 0, -1369158685337091672, 0, -431638343665062048, 0, -67483462837430376, 0, -5132239433233056, 0, -149873189410728]), (47, [1413439863892761600, 0, 1694106431673247872, 0, -1485860666923488672, 0, -3007157631374140128, 0, -232324023589964184, 0, 2201416666948184448, 0, 1634904853651191528, 0, 518602226731223712, 0, 83087142761590392, 0, 6472169914245696, 0, 192694100670936]), (51, [120285671905922688, 0, -642525317819872416, 0, -2714978535839066304, 0, -2507061297403555992, 0, 840887749044917400, 0, 2640624815728606248, 0, 1675084688610987480, 0, 502924378376675064, 0, 78542005813654536, 0, 6037421118147096, 0, 178420463584200]), (59, [0, 0, -280666567780486272, 0, 1485860666923488672, 0, 3007157631374140128, 0, 232324023589964184, 0, -2201416666948184448, 0, -1634904853651191528, 0, -518602226731223712, 0, -83087142761590392, 0, -6472169914245696, 0, -192694100670936]), (61, [0, 0, -100238059921602240, 0, -861212536724430864, 0, -231838136328713040, 0, 1345874776812048036, 0, 1092229960821012744, 0, 301716904069235148, 0, 23562938865751392, 0, -3243046445355972, 0, -605584589854296, 0, -24978864901788]), (62, [0, 855364777997672448, 0, -1530741954873193728, 0, -3240267213490796736, 0, 349158461396956160, 0, 2097986376717559536, 0, 1144676458576657264, 0, 284515917451167200, 0, 36845182472204448, 0, 2400141324397552, 0, 61852427375856]), (63, [0, 0, 451071269647210080, 0, 417243347964661608, 0, -551785095504227808, 0, -877155179162662530, 0, -468390651115556970, 0, -126100979781284052, 0, -18191393865018540, 0, -1320528155660946, 0, -37468297352682]), (64, [0, -2338888064837385600, 0, 4648249023300117216, 0, 3266217638780932128, 0, -2657901277513843416, 0, -2254893629563518240, 0, -591270881122727952, 0, -68039566953141312, 0, -3416147542085880, 0, -57094548346944]), (73, [2111681795681753856, 0, -4543891286106089664, 0, -581920335903875712, 0, 3158523907119658992, 0, 494843330413761168, 0, -457200018866262048, 0, -163052973086616096, 0, -18313558309253904, 0, -670860943076592]), (74, [0, 1202856719059226880, 0, -491160030839871552, 0, -2420355838970414592, 0, -60868276765687728, 0, 1110328167047510736, 0, 542663067875557536, 0, 106871206484855520, 0, 9365239730001744, 0, 299746378821456]), (78, [0, 80190447937281792, 0, -1203524541940305600, 0, -2685624996685716288, 0, -625571950624085328, 0, 2006217259645984704, 0, 1729515703513183728, 0, 591234203629674048, 0, 99338137220732688, 0, 7983085472775744, 0, 242651830474512]), (79, [-70166641945121568, 0, 722298376456480008, 0, 2623319403272777520, 0, 2282363798005789806, 0, -900544591772179038, 0, -2528022685511735778, 0, -1579146125724175758, 0, -471017265019372134, 0, -73296112800167850, 0, -5622223931161902, 0, -165931031133306]), (80, [0, 60142835952961344, 0, 721213164274727088, 0, 1761256504180433376, 0, 1206203474859368436, 0, -809636339965472964, 0, -1642662221145843276, 0, -968497827797805444, 0, -281471943710597508, 0, -43168825319780844, 0, -3282474277654740, 0, -96347050335468]), (81, [-10023805992160224, 0, -120202194045787848, 0, -293542750696738896, 0, -201033912476561406, 0, 134939389994245494, 0, 273777036857640546, 0, 161416304632967574, 0, 46911990618432918, 0, 7194804219963474, 0, 547079046275790, 0, 16057841722578]), (82, [0, 240571343811845376, 0, -242574812455081536, 0, -2311211299578166080, 0, -2554388471245965552, 0, 451695283601903136, 0, 2318275002447066096, 0, 1544129205118675776, 0, 472914623854415088, 0, 74644183400700960, 0, 5773657399565904, 0, 171283645040832])]
  | 13 => [(0, [0, 0, -7114420632915474278400, 0, -3379349800634850282240, 0, 43608626541658996303392, 0, -127887502987867954180248, 0, 326942896269028269163680, 0, 1306020656555841161755944, 0, 901290467712493270656216, 0, -440989410415988899446624, 0, -544723560463613312781432, 0, 17845254473475417985584, 0, 31605638398173126768960]), (1, [0, 0, 0, 10671630949373211417600, 0, -13330103025361524883200, 0, 6137597459496708476496, 0, 84535724571368664129156, 0, -855113689498159118104326, 0, -1266590817500939626366872, 0, 306193331654802311881572, 0, 644367214856344909349772, 0, -46561785262502177365326, 0, -27654933598401485922840]), (2, [0, 0, 0, 0, -1508669164042875154560, 0, 19313076918425800313280, 0, -7734560882969510305920, 0, -71400934911864370043190, 0, -117569436862619909326560, 0, -19106587283902804745100, 0, 73483014282402690631800, 0, 11280284650492368909570, 0, -6584507999619401410200]), (16, [0, 0, 10671630949373211417600, 0, -13330103025361524883200, 0, 6137597459496708476496, 0, 84535724571368664129156, 0, -855113689498159118104326, 0, -1266590817500939626366872, 0, 306193331654802311881572, 0, 644367214856344909349772, 0, -46561785262502177365326, 0, -27654933598401485922840]), (18, [0, -2134326189874642283520, 0, -6136187795889596565120, 0, 2559604993507313282160, 0, -49761471469519837782612, 0, -65870813105406861330816, 0, 213957549909664407484776, 0, 268642473469083904020120, 0, -79442725772413451386188, 0, -120727630816606368751464, 0, 9119749878557344313784, 0, 5267606399695521128160]), (20, [0, 0, 0, -14228841265830948556800, 0, 27233426885811827882160, 0, -27398485834472693108856, 0, -73138685888223336969708, 0, 1224133455721309732708614, 0, 1020209842584888448518684, 0, -353083978005331781069208, 0, 43955105298192926514504, 0, -7099962364628316599238, 0, -5530986719680297184568]), (22, [20517900630983102102016, 0, -297055503030768437784576, 0, 633634460928597496329600, 0, 187010162395567212609144, 0, 542908214976390378234084, 0, -1554101978626563732517272, 0, 577947516896725231112496, 0, 191153992131672068729520, 0, -114743681295656357561940, 0, 13169015999238802820400]), (33, [0, 0, 1508669164042875154560, 0, -18558742336404362736000, 0, -1921977576243389850720, 0, 75268215353349125196150, 0, 153269904318552094348155, 0, 77891305715212759408380, 0, -63929720640451288259250, 0, -48021791791693714225470, 0, 944365674373216955415, 0, 3292253999809700705100]), (37, [0, 0, 0, 1508669164042875154560, 0, -19313076918425800313280, 0, 7734560882969510305920, 0, 71400934911864370043190, 0, 117569436862619909326560, 0, 19106587283902804745100, 0, -73483014282402690631800, 0, -11280284650492368909570, 0, 6584507999619401410200]), (42, [0, 0, -5335815474686605708800, 0, 8928055258745075173440, 0, -32038414107387054708168, 0, -30666020961230066605698, 0, 534658247116876114116948, 0, 809649564044399677173276, 0, -124436784901546948823136, 0, -432408128851776490622586, 0, 6360465655512535318308, 0, 23704228798629845076720]), (43, [0, 0, 0, -3201489284811963425280, 0, -4244804000782348355136, 0, -20015019046750626807120, 0, -89164498436563471017840, 0, -24168016313070383987172, 0, 96149666986451277754644, 0, 11307626188247385930708, 0, -32671722205846272021012, 0, 6145540799644774649520]), (50, [-711442063291547427840, 0, 177860515822886856960, 0, 5570065308948682385952, 0, 6168612336759684874080, 0, 45318711974993947706490, 0, 61969340453360653276632, 0, -137490709715182590080490, 0, -194362595004905109326772, 0, 49915164653962620673950, 0, 84393661884211137134952, 0, -7547163973991561147310, 0, -3292253999809700705100]), (53, [0, 0, -2845768253166189711360, 0, 5786843613673636690368, 0, 675911396151708567240, 0, -14665398295217283482148, 0, 279133637418102641581680, 0, 300669541134616424242236, 0, -302368579365333856322556, 0, -222650673485987683713528, 0, 112981734170265113570484, 0, 18436622398934323948560]), (54, [0, -6034676656171500618240, 0, 78760976837746076407680, 0, -50251320450303841536960, 0, -277869178764487969866840, 0, -398876812538615267263050, 0, 41143087727008690346160, 0, 313038644413513567272300, 0, -28361875680433214993520, 0, -37618316648969974550370, 0, 6584507999619401410200]), (56, [0, 0, 0, 0, 754334582021437577280, 0, -7393534713148587424800, 0, -18313323697961007121440, 0, -19239503637950836342725, 0, 1066207517457445635105, 0, 12751916194323739277865, 0, 1514241441769872517695, 0, -1097417999936566901700]), (59, [0, 1422884126583094855680, 0, -1511814384494538284160, 0, -3967333301628789322320, 0, 19867379014407058364772, 0, -87006850807133191363146, 0, -113317391275311330819342, 0, -100516457936052607771980, 0, 8211841080055721692812, 0, 97087509978820723690578, 0, -9522516373877381570370, 0, -3292253999809700705100]), (62, [0, 0, -2916760383816225298816, 0, 38143238929779414021440, 0, -33702339382208247624064, 0, -127146045439184105219074, 0, -151285998558660828639568, 0, 81132031144331374650068, 0, 158281297197809351720616, 0, -52091803011193380730026, 0, -23754269249771346025560, 0, 6584507999619401410200]), (72, [-20517900630983102102016, 0, 285287883551234011579008, 0, -423377044691480624868672, 0, -605623649388471603540144, 0, -628514656887138757265538, 0, 1461593946193855678605708, 0, -3190324162057080151096098, 0, -3571358164226420123389014, 0, 992770566438640610088756, 0, 238633876181167744029426, 0, -5530986719680297184568]), (75, [0, 0, 0, 1508669164042875154560, 0, -19313076918425800313280, 0, 7734560882969510305920, 0, 71400934911864370043190, 0, 117569436862619909326560, 0, 19106587283902804745100, 0, -73483014282402690631800, 0, -11280284650492368909570, 0, 6584507999619401410200]), (78, [-711442063291547427840, 0, -2312186705697529140480, 0, -7777422837423477290016, 0, -22783748525575302114576, 0, -72246529031109042102102, 0, -118293006065351947870842, 0, 57589911235696880995308, 0, 67967961731858470441104, 0, -37606296374143715881458, 0, 12693848094609586555626, 0, -1975352399885820423060]), (79, [0, 1067163094937321141760, 0, 4616423951739412876992, 0, 10916477016365890624176, 0, 49736518525605117146400, 0, 97220503874253599013564, 0, -7881872682413375264376, 0, -99918875715867073064880, 0, -417052119631961923704, 0, 30623208605964680471172, 0, -6145540799644774649520]), (80, [0, 0, 1600744642405981712640, 0, 3723146642797155890208, 0, 12129911523766487581128, 0, 54589758741657048912480, 0, 56666257374816927502506, 0, -35990825336690446883736, 0, -53728646587349331842676, 0, 10682048008799443045152, 0, 13263090703100748685746, 0, -3072770399822387324760]), (81, [0, 0, 0, -452600749212862546368, 0, -995088162665198101536, 0, 2215141511284264879008, 0, 9788159018234788447779, 0, 13285499209571849352957, 0, 5040960206214810392136, 0, -5201163913785937971354, 0, -4359121086462806261817, 0, -42740682554749167171, 0, 329225399980970070510]), (82, [0, 0, 0, 0, 2715604495277175278208, 0, 5970528975991188609216, 0, -13290849067705589274048, 0, -58728954109408730686674, 0, -79712995257431096117742, 0, -30245761237288862352816, 0, 31206983482715627828124, 0, 26154726518776837570902, 0, 256444095328495003026, 0, -1975352399885820423060])]
  | 14 => [(20, [0, 240, 0, 210]), (22, [936, 0, -210]), (53, [192, 0, 240, 0, -57, 0, -105]), (62, [0, 0, -156, 0, -121, 0, 35]), (72, [-936, 0, -858, 0, -420])]
  | 15 => [(2, [32, 0, 32]), (20, [0, -20, 0, 1, 0, 1]), (22, [12, 0, 3, 0, -5]), (52, [8, 0, 7, 0, -1]), (54, [0, -12, 0, -11, 0, 1]), (72, [-60, 0, -7, 0, 1])]
  | 16 => [(1, [-32, 0, -32]), (20, [24, 0, 11, 0, -1]), (22, [0, -95, 0, 5]), (72, [0, 19, 0, -1])]
  | 17 => [(5, [0, 6]), (6, [-24]), (9, [0, -6]), (61, [6, 0, -2]), (63, [-3])]
  | 18 => [(0, [-55296, 0, 182016, 0, -199104, 0, 1536, 0, 499728, 0, 371904, 0, 97680, 0, 8736]), (1, [0, -13824, 0, -9792, 0, -6000, 0, -103104, 0, -119004, 0, -45216, 0, -5460]), (2, [0, 0, -18432, 0, 3840, 0, -17280, 0, -113232, 0, -70776, 0, -10920]), (3, [27648, 0, 51840, 0, -5088, 0, 258480, 0, 397464, 0, 205452, 0, 43728, 0, 3276]), (4, [0, -124416, 0, 146880, 0, -274608, 0, -454992, 0, -104508, 0, 39612, 0, 14940, 0, 1092]), (5, [0, 0, 43776, 0, -11136, 0, 49956, 0, 254448, 0, 179499, 0, 40440, 0, 2457]), (6, [0, 0, 0, -12672, 0, 8400, 0, -19488, 0, -63300, 0, -30624, 0, -3276]), (9, [0, 0, 0, 0, -3168, 0, 2100, 0, -4872, 0, -15825, 0, -7656, 0, -819]), (11, [0, 41472, 0, -35136, 0, 79824, 0, 178272, 0, 94260, 0, 18216, 0, 1092]), (12, [0, -69120, 0, 24768, 0, -86832, 0, -385920, 0, -256572, 0, -54648, 0, -3276]), (13, [0, 0, 18432, 0, -3840, 0, 17280, 0, 113232, 0, 70776, 0, 10920]), (14, [27648, 0, 1152, 0, 29664, 0, 168768, 0, 162936, 0, 56880, 0, 6552]), (16, [0, 0, -124416, 0, 105408, 0, -239472, 0, -534816, 0, -282780, 0, -54648, 0, -3276]), (18, [0, -82944, 0, 70272, 0, -159648, 0, -356544, 0, -188520, 0, -36432, 0, -2184]), (21, [0, -1069536, 0, -3814392, 0, -4345344, 0, -1984470, 0, -351888, 0, -18018]), (28, [713024, 0, 2405808, 0, 2414200, 0, 824236, 0, 82650, 0, -4012, 0, -546]), (41, [0, 41472, 0, -35136, 0, 79824, 0, 178272, 0, 94260, 0, 18216, 0, 1092]), (45, [0, 246816, 0, 918216, 0, 1106064, 0, 524826, 0, 95076, 0, 4914]), (60, [0, 1974528, 0, 5631728, 0, 4199724, 0, 1217408, 0, 158631, 0, 10196, 0, 273]), (67, [0, 0, -82272, 0, -306072, 0, -368688, 0, -174942, 0, -31692, 0, -1638]), (69, [0, 0, -493632, 0, -1836432, 0, -2212128, 0, -1049652, 0, -190152, 0, -9828]), (73, [0, -1809984, 0, -5047008, 0, -3564372, 0, -990420, 0, -153561, 0, -17484, 0, -819]), (76, [0, 0, 246816, 0, 794808, 0, 708660, 0, 170496, 0, 9828]), (77, [0, 0, 493632, 0, 1836432, 0, 2212128, 0, 1049652, 0, 190152, 0, 9828])]
  | 19 => [(52, [1]), (55, [-1])]
  | 20 => [(56, [1]), (71, [-3])]
  | _ => []

private def diag_B4aLam (j : Fin 21) : PolyZ :=
  match j.val with
  | 0 => [8537304759498569134080, 0, 17074609518997138268160, 0, 8537304759498569134080]
  | 1 => [32544441503174393856, 0, 65088883006348787712, 0, 32544441503174393856]
  | 2 => [15487164, 0, 30974328, 0, 15487164]
  | 3 => [1393232462337171456, 0, 2786464924674342912, 0, 1393232462337171456]
  | 4 => [5691536506332379422720, 0, 11383073012664758845440, 0, 5691536506332379422720]
  | 5 => [71628, 0, 143256, 0, 71628]
  | 6 => [84864, 0, 169728, 0, 84864]
  | 7 => [1427540115456, 0, 1427540115456]
  | 8 => [6, 0, 12, 0, 6]
  | 9 => [89856, 0, 179712, 0, 89856]
  | 10 => [339456, 0, 678912, 0, 339456]
  | 11 => [8, 0, 8]
  | 12 => [1413439863892761600, 0, 2826879727785523200, 0, 1413439863892761600]
  | 13 => [1422884126583094855680, 0, 2845768253166189711360, 0, 1422884126583094855680]
  | 14 => [768, 0, 768]
  | 15 => [32, 0, 32]
  | 16 => [32, 0, 32]
  | 17 => [60]
  | 18 => [110592]
  | 19 => [6]
  | 20 => [10]
  | _ => []

private def diagC_B4aLam (j : Fin 21) : ℤ :=
  match j.val with
  | 0 => 8537304759498569134080
  | 1 => 32544441503174393856
  | 2 => 15487164
  | 3 => 1393232462337171456
  | 4 => 5691536506332379422720
  | 5 => 71628
  | 6 => 84864
  | 7 => 1427540115456
  | 8 => 6
  | 9 => 89856
  | 10 => 339456
  | 11 => 8
  | 12 => 1413439863892761600
  | 13 => 1422884126583094855680
  | 14 => 768
  | 15 => 32
  | 16 => 32
  | 17 => 60
  | 18 => 110592
  | 19 => 6
  | 20 => 10
  | _ => 0

private def diagPow_B4aLam (j : Fin 21) : ℕ :=
  match j.val with
  | 0 => 2
  | 1 => 2
  | 2 => 2
  | 3 => 2
  | 4 => 2
  | 5 => 2
  | 6 => 2
  | 7 => 1
  | 8 => 2
  | 9 => 2
  | 10 => 2
  | 11 => 1
  | 12 => 2
  | 13 => 2
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | 17 => 0
  | 18 => 0
  | 19 => 0
  | 20 => 0
  | _ => 0

private lemma word_B4aLam_len : ∀ r : Fin 83, (word_B4aLam r).length ≤ 4 := by decide

private def tabCheck_B4aLam (r : Fin 83) : Bool :=
  match par_B4aLam r with
  | none => decide (word_B4aLam r = [] ∧ ∀ c : Fin 21, tab_B4aLam r c = seeRow21P c)
  | some (p, op) => decide (p.val < r.val ∧ word_B4aLam r = op :: word_B4aLam p ∧
      ∀ c : Fin 21, tab_B4aLam r c = pullOp21P B4aLamP (constBlockP TB4aZ) op (tab_B4aLam p) c)

private lemma tabCheck_B4aLam_b0 : ∀ r : Fin 83, 0 ≤ r.val → r.val < 16 → tabCheck_B4aLam r = true := by decide
private lemma tabCheck_B4aLam_b1 : ∀ r : Fin 83, 16 ≤ r.val → r.val < 32 → tabCheck_B4aLam r = true := by decide
private lemma tabCheck_B4aLam_b2 : ∀ r : Fin 83, 32 ≤ r.val → r.val < 48 → tabCheck_B4aLam r = true := by decide
private lemma tabCheck_B4aLam_b3 : ∀ r : Fin 83, 48 ≤ r.val → r.val < 64 → tabCheck_B4aLam r = true := by decide
private lemma tabCheck_B4aLam_b4 : ∀ r : Fin 83, 64 ≤ r.val → r.val < 80 → tabCheck_B4aLam r = true := by decide
private lemma tabCheck_B4aLam_b5 : ∀ r : Fin 83, 80 ≤ r.val → r.val < 83 → tabCheck_B4aLam r = true := by decide
private lemma tabCheck_B4aLam_ok (r : Fin 83) : tabCheck_B4aLam r = true := by
  if h0 : r.val < 16 then exact tabCheck_B4aLam_b0 r (by omega) h0
  else
  if h1 : r.val < 32 then exact tabCheck_B4aLam_b1 r (by omega) h1
  else
  if h2 : r.val < 48 then exact tabCheck_B4aLam_b2 r (by omega) h2
  else
  if h3 : r.val < 64 then exact tabCheck_B4aLam_b3 r (by omega) h3
  else
  if h4 : r.val < 80 then exact tabCheck_B4aLam_b4 r (by omega) h4
  else
  exact tabCheck_B4aLam_b5 r (by omega) r.isLt

private lemma tab_B4aLam_eq : ∀ r c, pullWord21P B4aLamP (constBlockP TB4aZ) (word_B4aLam r) c = tab_B4aLam r c :=
  tab21P_eq_of_dag B4aLamP (constBlockP TB4aZ) word_B4aLam par_B4aLam tab_B4aLam
    (fun r hp => by have h := tabCheck_B4aLam_ok r; unfold tabCheck_B4aLam at h; rw [hp] at h; exact of_decide_eq_true h)
    (fun r p op hp => by have h := tabCheck_B4aLam_ok r; unfold tabCheck_B4aLam at h; rw [hp] at h; exact of_decide_eq_true h)

private lemma diag_B4aLam_fac : ∀ j : Fin 21, diag_B4aLam j = pScaleT (diagC_B4aLam j) (pow1PlusSq (diagPow_B4aLam j)) := by decide
private lemma diagC_B4aLam_ne : ∀ j : Fin 21, diagC_B4aLam j ≠ 0 := by decide

private lemma cert_B4aLam_ok_0 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 0) c = if c = 0 then diag_B4aLam 0 else [] := by decide
private lemma cert_B4aLam_ok_1 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 1) c = if c = 1 then diag_B4aLam 1 else [] := by decide
private lemma cert_B4aLam_ok_2 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 2) c = if c = 2 then diag_B4aLam 2 else [] := by decide
set_option maxRecDepth 2048 in
private lemma cert_B4aLam_ok_3 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 3) c = if c = 3 then diag_B4aLam 3 else [] := by decide
private lemma cert_B4aLam_ok_4 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 4) c = if c = 4 then diag_B4aLam 4 else [] := by decide
private lemma cert_B4aLam_ok_5 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 5) c = if c = 5 then diag_B4aLam 5 else [] := by decide
private lemma cert_B4aLam_ok_6 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 6) c = if c = 6 then diag_B4aLam 6 else [] := by decide
private lemma cert_B4aLam_ok_7 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 7) c = if c = 7 then diag_B4aLam 7 else [] := by decide
private lemma cert_B4aLam_ok_8 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 8) c = if c = 8 then diag_B4aLam 8 else [] := by decide
private lemma cert_B4aLam_ok_9 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 9) c = if c = 9 then diag_B4aLam 9 else [] := by decide
private lemma cert_B4aLam_ok_10 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 10) c = if c = 10 then diag_B4aLam 10 else [] := by decide
private lemma cert_B4aLam_ok_11 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 11) c = if c = 11 then diag_B4aLam 11 else [] := by decide
private lemma cert_B4aLam_ok_12 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 12) c = if c = 12 then diag_B4aLam 12 else [] := by decide
private lemma cert_B4aLam_ok_13 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 13) c = if c = 13 then diag_B4aLam 13 else [] := by decide
private lemma cert_B4aLam_ok_14 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 14) c = if c = 14 then diag_B4aLam 14 else [] := by decide
private lemma cert_B4aLam_ok_15 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 15) c = if c = 15 then diag_B4aLam 15 else [] := by decide
private lemma cert_B4aLam_ok_16 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 16) c = if c = 16 then diag_B4aLam 16 else [] := by decide
private lemma cert_B4aLam_ok_17 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 17) c = if c = 17 then diag_B4aLam 17 else [] := by decide
private lemma cert_B4aLam_ok_18 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 18) c = if c = 18 then diag_B4aLam 18 else [] := by decide
private lemma cert_B4aLam_ok_19 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 19) c = if c = 19 then diag_B4aLam 19 else [] := by decide
private lemma cert_B4aLam_ok_20 : ∀ c : Fin 21, sparseDotP21 tab_B4aLam (cert_B4aLam 20) c = if c = 20 then diag_B4aLam 20 else [] := by decide
private lemma cert_B4aLam_ok (j c : Fin 21) : sparseDotP21 tab_B4aLam (cert_B4aLam j) c = if c = j then diag_B4aLam j else [] := by
  fin_cases j
  · exact cert_B4aLam_ok_0 c
  · exact cert_B4aLam_ok_1 c
  · exact cert_B4aLam_ok_2 c
  · exact cert_B4aLam_ok_3 c
  · exact cert_B4aLam_ok_4 c
  · exact cert_B4aLam_ok_5 c
  · exact cert_B4aLam_ok_6 c
  · exact cert_B4aLam_ok_7 c
  · exact cert_B4aLam_ok_8 c
  · exact cert_B4aLam_ok_9 c
  · exact cert_B4aLam_ok_10 c
  · exact cert_B4aLam_ok_11 c
  · exact cert_B4aLam_ok_12 c
  · exact cert_B4aLam_ok_13 c
  · exact cert_B4aLam_ok_14 c
  · exact cert_B4aLam_ok_15 c
  · exact cert_B4aLam_ok_16 c
  · exact cert_B4aLam_ok_17 c
  · exact cert_B4aLam_ok_18 c
  · exact cert_B4aLam_ok_19 c
  · exact cert_B4aLam_ok_20 c

/-- **Kernel-verified 21-dimensional certificate (`I₃`, `H₀₁`)**:
Over every characteristic-zero field `K`, any `Hidden21L` state for `(I₃, H₀₁)` vanishes identically. -/
theorem hidden21L_I3_H01_zero {K : Type} [Field K] [CharZero K] {v : State21 K}
    (hh : Hidden21L (castBlock I3Z) (castBlock H01Z) v) : v = 0 :=
  zero21_of_dag_cert I3Z H01Z word_I3 tab_I3 cert_I3 diag_I3
    word_I3_len tab_I3_eq cert_I3_ok diag_I3_ne hh

/-- **Kernel-verified 21-dimensional certificate (`B₄ₐ` parabolic, `E₀₂ + E₁₀`)**:
Over every characteristic-zero field `K`, any `Hidden21L` state for `(B4aParZ, TB4aZ)` vanishes. -/
theorem hidden21L_B4a_par_zero {K : Type} [Field K] [CharZero K] {v : State21 K}
    (hh : Hidden21L (castBlock B4aParZ) (castBlock TB4aZ) v) : v = 0 :=
  zero21_of_dag_cert B4aParZ TB4aZ word_B4aPar tab_B4aPar cert_B4aPar diag_B4aPar
    word_B4aPar_len tab_B4aPar_eq cert_B4aPar_ok diag_B4aPar_ne hh

/-- **Kernel-verified 21-dimensional polynomial certificate (`B₄ₐ(λ)`, `E₀₂ + E₁₀`)**:
Over every characteristic-zero field `K` and every `λ : K` with `λ² + 1 ≠ 0`, any `Hidden21L` state
for `(B4aLam λ, TB4aZ)` vanishes identically. -/
theorem hidden21L_B4a_lam_zero {K : Type} [Field K] [CharZero K] {lam : K} {v : State21 K}
    (hlam : lam ^ 2 + 1 ≠ 0)
    (hh : Hidden21L (B4aLam lam) (castBlock TB4aZ) v) : v = 0 := by
  have hdiag (j : Fin 21) : pEval lam (diag_B4aLam j) ≠ 0 := by
    rw [diag_B4aLam_fac j, pEval_scaleT, pEval_pow1PlusSq]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (diagC_B4aLam_ne j)) (pow_ne_zero _ hlam)
  have hh' : Hidden21L (fun i j => pEval lam (B4aLamP i j))
      (fun i j => pEval lam (constBlockP TB4aZ i j)) v := by
    have hB : (fun i j => pEval lam (B4aLamP i j)) = B4aLam lam :=
      funext fun i => funext fun j => pEval_B4aLamP lam i j
    have hT : (fun i j => pEval lam (constBlockP TB4aZ i j)) = castBlock TB4aZ :=
      funext fun i => funext fun j => pEval_constBlockP_TB4a lam i j
    rwa [hB, hT]
  exact zero21_of_poly_dag_cert B4aLamP (constBlockP TB4aZ) word_B4aLam tab_B4aLam
    cert_B4aLam diag_B4aLam word_B4aLam_len tab_B4aLam_eq cert_B4aLam_ok hdiag hh'

end Gromov.CurvedNonlinear.Eleven.Hidden21L
end
