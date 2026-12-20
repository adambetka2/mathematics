module

public import gromov.curved_nonlinear.moving_m2_cert
public import gromov.curved_nonlinear.moving_m1

@[expose] public section

/-! # GL₃ Covariance, Fixed-`B` Pole Descent, and `R3Ex` Witness Symmetry (`B4c`) for M2 (`10 → 56`)

Provides the structural machinery for the stationary-ratio exclusion (M2) at `10 → 56`:
1. **`GL₃` covariance of `Mixed.Hidden`**: for `G ∈ GL₃(K)`, `conjB G B = G B Gᵀ`,
   `conjT G T = cof(G) T Gᵀ`, and `conjState G v = (cof(G) v_f Gᵀ, G v_t Gᵀ)`, we prove
   `Hidden.conj` and `conjState_ne_zero` via the degree-2 identities `cross_G` and
   `sum_pair_cof3_G`.
2. **Fixed-`B` pole valuation descent (`fixedB_pole_limit`)**: when `δ B = 0` and
   `δ T = ∑ m, c m • C_m` (`c ≠ 0`), scaling only the `false` block of `v` (`scaleFalse`)
   and reducing at a pole valuation ring `V` of `δ` preserves `B` (and arbitrary nonzero
   constants in `ker δ`) while projecting `T` onto `∑ m, cbar m • C_m` (`cbar ≠ 0`).
3. **`R3Ex` witness symmetry (`stationary_witness_R3`) & `B4c` elimination**:
   when `test B₀ (axial B₀) = 0`, differentiating `Compatibility.scalar` three times using
   the `D`-invariant ideal `InJ3` proves symmetry of the exact 3rd-order linear functional
   `R3Ex B₀ T₀ h k l z` in `(h, k, l)`, transfers it via `GL₃` covariance (`R3Ex_conj`) to
   `B4c = !![0, 1, 0; 0, 0, 1; 0, 0, 0]`, and proves `T 1 0 = 0 ∧ T 1 2 = 0` via elementary
   elimination (`hidden_B4c_R3_zero`). -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.MovingM2R3

open Gromov.Curved.Conormal
open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets MvPolynomial
open Many Mixed Coupled Polynomial IsLocalRing
open Gromov.Curved.Conormal.Pencil (Red pole red_scale)
open Gromov.CurvedNonlinear.MovingM2Cert
open Gromov.CurvedNonlinear.MovingM1 (hamilton_with_pulse)

/-! ### 1. Explicit `3×3` Algebra and `GL₃` Covariance of `Mixed.Hidden` -/

section GL3

variable {K : Type} [CommRing K]

def matMul3 (A B : Block K) : Block K := fun i j => ∑ k : H, A i k * B k j
def matT3 (A : Block K) : Block K := fun i j => A j i
def matId3 : Block K := fun i j => if i = j then 1 else 0

def det3 (G : Block K) : K :=
  G 0 0 * (G 1 1 * G 2 2 - G 1 2 * G 2 1) -
  G 0 1 * (G 1 0 * G 2 2 - G 1 2 * G 2 0) +
  G 0 2 * (G 1 0 * G 2 1 - G 1 1 * G 2 0)

/-- Signed cofactor matrix `cof3 G`: satisfies `matMul3 (cof3 G) (matT3 G) = det3 G • I`. -/
def cof3 (G : Block K) : Block K :=
  fun i j => G (nxt i) (nxt j) * G (prv i) (prv j) - G (nxt i) (prv j) * G (prv i) (nxt j)

def adj3 (G : Block K) : Block K := matT3 (cof3 G)

def conjB (G B : Block K) : Block K := matMul3 (matMul3 G B) (matT3 G)
def conjT (G T : Block K) : Block K := matMul3 (matMul3 (cof3 G) T) (matT3 G)

def conjState (G : Block K) (v : State K) : State K
  | (false, i, j) => matMul3 (matMul3 (cof3 G) (fun a b => v (false, a, b))) (matT3 G) i j
  | (true, i, j) => matMul3 (matMul3 G (fun a b => v (true, a, b))) (matT3 G) i j

lemma matMul3_assoc (A B C : Block K) :
    matMul3 (matMul3 A B) C = matMul3 A (matMul3 B C) := by
  funext i j
  simp only [matMul3, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma matMul3_add_left (A B C : Block K) :
    matMul3 (A + B) C = matMul3 A C + matMul3 B C := by
  funext i j; simp only [matMul3, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma matMul3_add_right (A B C : Block K) :
    matMul3 A (B + C) = matMul3 A B + matMul3 A C := by
  funext i j; simp only [matMul3, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma matMul3_smul_left (c : K) (A B : Block K) :
    matMul3 (c • A) B = c • matMul3 A B := by
  funext i j; simp only [matMul3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma matMul3_smul_right (c : K) (A B : Block K) :
    matMul3 A (c • B) = c • matMul3 A B := by
  funext i j; simp only [matMul3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

lemma matT3_mul (A B : Block K) : matT3 (matMul3 A B) = matMul3 (matT3 B) (matT3 A) := by
  funext i j; simp only [matT3, matMul3]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma cof3_mul_matT3 (G : Block K) (i j : H) :
    matMul3 (cof3 G) (matT3 G) i j = if i = j then det3 G else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [matMul3, cof3, matT3, det3, Fin.sum_univ_three, nxt, prv] <;> ring

lemma matT3_mul_cof3 (G : Block K) (i j : H) :
    matMul3 (matT3 G) (cof3 G) i j = if i = j then det3 G else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [matMul3, cof3, matT3, det3, Fin.sum_univ_three, nxt, prv] <;> ring

lemma mul_adj3 (G : Block K) (i j : H) :
    matMul3 G (adj3 G) i j = if i = j then det3 G else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [matMul3, adj3, cof3, matT3, det3, Fin.sum_univ_three, nxt, prv] <;> ring

lemma adj3_mul (G : Block K) (i j : H) :
    matMul3 (adj3 G) G i j = if i = j then det3 G else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [matMul3, adj3, cof3, matT3, det3, Fin.sum_univ_three, nxt, prv] <;> ring

lemma det3_mul (A B : Block K) : det3 (matMul3 A B) = det3 A * det3 B := by
  simp only [det3, matMul3, Fin.sum_univ_three]; ring

lemma det3_matT3 (A : Block K) : det3 (matT3 A) = det3 A := by
  simp only [det3, matT3]; ring

lemma det3_conjB (G B : Block K) : det3 (conjB G B) = (det3 G) ^ 2 * det3 B := by
  rw [conjB, det3_mul, det3_mul, det3_matT3]; ring

lemma cof3_mul (A B : Block K) (i j : H) :
    cof3 (matMul3 A B) i j = matMul3 (cof3 A) (cof3 B) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [cof3, matMul3, Fin.sum_univ_three, nxt, prv] <;> ring

lemma cof3_matT3 (A : Block K) (i j : H) : cof3 (matT3 A) i j = matT3 (cof3 A) i j := by
  fin_cases i <;> fin_cases j <;> simp [cof3, matT3, nxt, prv] <;> ring

lemma adj3_mul_eq (A B : Block K) (i j : H) :
    adj3 (matMul3 A B) i j = matMul3 (adj3 B) (adj3 A) i j := by
  simp only [adj3, matT3, cof3_mul, matMul3]
  refine Finset.sum_congr rfl fun k _ => mul_comm _ _

lemma adj3_conjB (G B : Block K) (i j : H) :
    adj3 (conjB G B) i j = matMul3 (matMul3 (cof3 G) (adj3 B)) (adj3 G) i j := by
  have h1 : adj3 (conjB G B) i j =
      ∑ k : H, adj3 (matT3 G) i k * adj3 (matMul3 G B) k j := adj3_mul_eq (matMul3 G B) (matT3 G) i j
  have h2 (k : H) : adj3 (matT3 G) i k = cof3 G i k := by
    simp [adj3, matT3, cof3_matT3]
  have h3 (k : H) : adj3 (matMul3 G B) k j = ∑ l : H, adj3 B k l * adj3 G l j :=
    adj3_mul_eq G B k j
  simp only [h1, h2, h3, matMul3, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- Core contraction identity `(cof3 G)ᵀ * G = det3 G • I`. -/
lemma sum_pair_cof3_G (G : Block K) (u v : H → K) :
    (∑ i : H, (∑ a : H, cof3 G i a * u a) * (∑ b : H, G i b * v b)) =
      det3 G * ∑ a : H, u a * v a := by
  have h1 : (∑ i : H, (∑ a : H, cof3 G i a * u a) * (∑ b : H, G i b * v b)) =
      ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * (u a * v b) := by
    simp only [matMul3, matT3, Fin.sum_univ_three]; ring
  rw [h1]
  simp_rw [matT3_mul_cof3]
  simp [Finset.mul_sum]

/-- Symmetric contraction identity `Gᵀ * cof3 G = det3 G • I`. -/
lemma sum_pair_G_cof3 (G : Block K) (u v : H → K) :
    (∑ i : H, (∑ a : H, G i a * u a) * (∑ b : H, cof3 G i b * v b)) =
      det3 G * ∑ a : H, u a * v a := by
  have h : (∑ i : H, (∑ a : H, G i a * u a) * (∑ b : H, cof3 G i b * v b)) =
      ∑ i : H, (∑ b : H, cof3 G i b * v b) * (∑ a : H, G i a * u a) :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h, sum_pair_cof3_G]
  congr 1
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Fundamental degree-2 cross-product covariance `(G u) × (G v) = cof3 G (u × v)`. -/
lemma cross_G (G : Block K) (u v : H → K) (h : H) :
    (∑ a : H, G (nxt h) a * u a) * (∑ b : H, G (prv h) b * v b) -
    (∑ a : H, G (prv h) a * u a) * (∑ b : H, G (nxt h) b * v b) =
      ∑ r : H, cof3 G h r * (u (nxt r) * v (prv r) - u (prv r) * v (nxt r)) := by
  fin_cases h <;> simp [Fin.sum_univ_three, cof3, nxt, prv] <;> ring

lemma axial_conjB (G B : Block K) (i : H) :
    axial (conjB G B) i = ∑ r : H, cof3 G i r * axial B r := by
  have h1 (a b : H) : conjB G B a b = ∑ p : H, G a p * ∑ q : H, G b q * B p q := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  unfold axial
  rw [h1 (prv i) (nxt i), h1 (nxt i) (prv i)]
  have hlin : (∑ p : H, G (prv i) p * ∑ q : H, G (nxt i) q * B p q) -
      (∑ p : H, G (nxt i) p * ∑ q : H, G (prv i) q * B p q) =
      -(∑ p : H, ∑ q : H, (G (nxt i) p * G (prv i) q - G (prv i) p * G (nxt i) q) * B p q) := by
    simp only [Fin.sum_univ_three]; ring
  rw [hlin]
  fin_cases i <;> simp [Fin.sum_univ_three, cof3, nxt, prv] <;> ring

/-- Relative `GL₃` invariant `tr(Bᵀ adj(B)) = ∑ i j, B i j * adj3 B i j` (weight `(det3 G)²`). -/
def trBtAdj (B : Block K) : K := ∑ i : H, ∑ j : H, B i j * adj3 B i j

lemma trBtAdj_conjB (G B : Block K) : trBtAdj (conjB G B) = (det3 G) ^ 2 * trBtAdj B := by
  have hB (i j : H) : conjB G B i j = ∑ p : H, G i p * ∑ q : H, G j q * B p q := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  have hA (i j : H) : adj3 (conjB G B) i j =
      ∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b * adj3 B a b := by
    rw [adj3_conjB]
    simp only [matMul3, adj3, matT3, Fin.sum_univ_three]; ring
  have hinner (i : H) : ∑ j : H, conjB G B i j * adj3 (conjB G B) i j =
      det3 G * ∑ q : H, (∑ p : H, G i p * B p q) * (∑ a : H, cof3 G i a * adj3 B a q) := by
    have hrewrite (j : H) : conjB G B i j * adj3 (conjB G B) i j =
        (∑ q : H, G j q * ∑ p : H, G i p * B p q) *
          (∑ b : H, cof3 G j b * ∑ a : H, cof3 G i a * adj3 B a b) := by
      rw [hB, hA]
      congr 1
      · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hrewrite]
    exact sum_pair_G_cof3 G (fun q => ∑ p : H, G i p * B p q)
      (fun b => ∑ a : H, cof3 G i a * adj3 B a b)
  unfold trBtAdj
  simp_rw [hinner, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have houter (q : H) : ∑ i : H, (∑ p : H, G i p * B p q) * (∑ a : H, cof3 G i a * adj3 B a q) =
      det3 G * ∑ p : H, B p q * adj3 B p q :=
    sum_pair_G_cof3 G (fun p => B p q) (fun a => adj3 B a q)
  simp_rw [houter, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma test_axial_conjB (G B : Block K) :
    test (conjB G B) (axial (conjB G B)) = (det3 G) ^ 2 * test B (axial B) := by
  have h1 : test (conjB G B) (axial (conjB G B)) =
      ∑ i : H, axial (conjB G B) i * ∑ j : H, conjB G B i j * axial (conjB G B) j := by
    simp only [test, pairing, Fin.sum_univ_three]; ring
  have h2 : test B (axial B) = ∑ p : H, axial B p * ∑ q : H, B p q * axial B q := by
    simp only [test, pairing, Fin.sum_univ_three]; ring
  rw [h1, h2]
  have hinner (i : H) : ∑ j : H, conjB G B i j * axial (conjB G B) j =
      det3 G * ∑ p : H, G i p * ∑ q : H, B p q * axial B q := by
    have hstep (j : H) : conjB G B i j * axial (conjB G B) j =
        (∑ q : H, G j q * ∑ p : H, G i p * B p q) * (∑ s : H, cof3 G j s * axial B s) := by
      rw [axial_conjB]
      congr 1
      simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
    simp_rw [hstep]
    rw [sum_pair_G_cof3]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  simp_rw [hinner, axial_conjB]
  have hpull : (∑ i : H, (∑ r : H, cof3 G i r * axial B r) *
        (det3 G * ∑ p : H, G i p * ∑ q : H, B p q * axial B q)) =
      det3 G * ∑ i : H, (∑ r : H, cof3 G i r * axial B r) *
        (∑ p : H, G i p * ∑ q : H, B p q * axial B q) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hpull, sum_pair_cof3_G]
  ring

lemma conjT_traceless {F : Type} [Field F] (G T : Block F) (ht : traceless T) :
    traceless (conjT G T) := by
  have htr : conjT G T 0 0 + conjT G T 1 1 + conjT G T 2 2 =
      det3 G * (T 0 0 + T 1 1 + T 2 2) := by
    have h2 : ∑ i : H, conjT G T i i = ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * T a b := by
      simp only [conjT, matMul3, matT3, Fin.sum_univ_three]; ring
    have h3 : ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * T a b =
        det3 G * ∑ a : H, T a a := by
      simp_rw [matT3_mul_cof3]
      simp [Finset.mul_sum]
    simpa [Fin.sum_univ_three] using h2.trans h3
  unfold traceless at ht ⊢
  rw [htr, ht, mul_zero]

lemma conjState_see (G : Block K) (v : State K) :
    see (conjState G v) = det3 G * see v := by
  have h2 : ∑ i : H, conjState G v (false, i, i) =
      ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * v (false, a, b) := by
    simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
  have h3 : ∑ a : H, ∑ b : H, matMul3 (matT3 G) (cof3 G) b a * v (false, a, b) =
      det3 G * ∑ a : H, v (false, a, a) := by
    simp_rw [matT3_mul_cof3]
    simp [Finset.mul_sum]
  simpa [see, Fin.sum_univ_three] using h2.trans h3

lemma conjState_sym (G : Block K) (v : State K)
    (hs : ∀ i j, v (true, i, j) = v (true, j, i)) (i j : H) :
    conjState G v (true, i, j) = conjState G v (true, j, i) := by
  simp only [conjState, matMul3, matT3, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hs b a]; ring

lemma conjState_add (G : Block K) (v w : State K) :
    conjState G (v + w) = conjState G v + conjState G w := by
  funext ⟨b, i, j⟩
  cases b <;> simp only [conjState, matMul3, matT3, Pi.add_apply, mul_add, add_mul,
    Finset.sum_add_distrib]

lemma conjState_smul (G : Block K) (c : K) (v : State K) :
    conjState G (c • v) = c • conjState G v := by
  funext ⟨b, i, j⟩
  cases b <;> simp only [conjState, matMul3, matT3, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, Finset.sum_mul] <;>
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma step_add (B T : Block K) (h : H) (v w : State K) :
    Mixed.step B T h (v + w) = Mixed.step B T h v + Mixed.step B T h w := by
  funext ⟨b, i, j⟩
  cases b <;> simp only [Mixed.step, transport, Mixed.change, Pi.add_apply] <;> ring

lemma step_smul (B T : Block K) (h : H) (c : K) (v : State K) :
    Mixed.step B T h (c • v) = c • Mixed.step B T h v := by
  funext ⟨b, i, j⟩
  cases b <;> simp only [Mixed.step, transport, Mixed.change, Pi.smul_apply, smul_eq_mul] <;> ring

lemma step_sum {ι : Type} (B T : Block K) (h : H) (s : Finset ι) (f : ι → State K) :
    Mixed.step B T h (∑ x ∈ s, f x) = ∑ x ∈ s, Mixed.step B T h (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext ⟨b, i, j⟩
    cases b <;> simp [Mixed.step, transport, Mixed.change]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, step_add, ih]

lemma see_add (v w : State K) : see (v + w) = see v + see w := by
  simp only [see, Pi.add_apply]; ring

lemma see_smul (c : K) (v : State K) : see (c • v) = c * see v := by
  simp only [see, Pi.smul_apply, smul_eq_mul]; ring

lemma see_sum {ι : Type} (s : Finset ι) (f : ι → State K) :
    see (∑ x ∈ s, f x) = ∑ x ∈ s, see (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [see]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, see_add, ih]

lemma transport_conjB_vec (G B : Block K) (h i : H) (x : H → K) :
    transport (conjB G B) h i (fun l => ∑ s : H, G l s * x s) =
      ∑ r : H, cof3 G h r * ∑ s : H, G i s * transport B r s x := by
  have h1 (l : H) : conjB G B l i = ∑ a : H, G l a * ∑ s : H, G i s * B a s := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  unfold transport
  rw [h1 (nxt h), h1 (prv h), cross_G G (fun a => ∑ s : H, G i s * B a s) x h]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma change_conjT_vec (G T : Block K) (h i : H) (x : H → K) :
    Mixed.change (conjT G T) h i (fun l => ∑ s : H, G l s * x s) =
      ∑ r : H, cof3 G h r * ∑ s : H, cof3 G i s * Mixed.change T r s x := by
  have h1 (l : H) : conjT G T i l = ∑ a : H, G l a * ∑ s : H, cof3 G i s * T s a := by
    simp only [conjT, matMul3, matT3, Fin.sum_univ_three]; ring
  unfold Mixed.change
  rw [h1 (nxt h), h1 (prv h), cross_G G (fun a => ∑ s : H, cof3 G i s * T s a) x h]
  refine Finset.sum_congr rfl fun r _ => ?_
  congr 1
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ => by ring

/-- Exact `GL₃` covariance of `Mixed.step` (degree-2 expansion via `cross_G`). -/
lemma conjState_step (G B T : Block K) (h : H) (v : State K) :
    Mixed.step (conjB G B) (conjT G T) h (conjState G v) =
      ∑ r : H, cof3 G h r • conjState G (Mixed.step B T r v) := by
  funext ⟨b, i, j⟩
  cases b
  · simp only [Mixed.step, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ht1 : axial (conjB G B) i * conjState G v (false, h, j) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H, cof3 G i a * G j c * (axial B a * v (false, r, c)) := by
      rw [axial_conjB]
      simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
    have ht2 : Mixed.change (conjT G T) h i (fun l => conjState G v (true, l, j)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          cof3 G i a * G j c * Mixed.change T r a (fun l => v (true, l, c)) := by
      have harg : (fun l => conjState G v (true, l, j)) =
          fun l => ∑ s : H, G l s * ∑ c : H, G j c * v (true, s, c) := by
        funext l
        simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, change_conjT_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Mixed.change, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have ht3 : transport (conjB G B) h j (fun l => conjState G v (false, i, l)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          cof3 G i a * G j c * transport B r c (fun l => v (false, a, l)) := by
      have harg : (fun l => conjState G v (false, i, l)) =
          fun l => ∑ s : H, G l s * ∑ a : H, cof3 G i a * v (false, a, s) := by
        funext l
        simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, transport_conjB_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hpull (c : H) : G j c * transport B r c (fun s => ∑ a : H, cof3 G i a * v (false, a, s)) =
          ∑ a : H, cof3 G i a * G j c * transport B r c (fun l => v (false, a, l)) := by
        simp only [transport, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
    rw [ht1, ht2, ht3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add, ← mul_add]
    congr 1
    simp only [conjState, matMul3, matT3, Mixed.step, Fin.sum_univ_three]; ring
  · simp only [Mixed.step, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have ht1 : transport (conjB G B) h i (fun l => conjState G v (true, l, j)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          G i a * G j c * transport B r a (fun l => v (true, l, c)) := by
      have harg : (fun l => conjState G v (true, l, j)) =
          fun l => ∑ s : H, G l s * ∑ c : H, G j c * v (true, s, c) := by
        funext l
        simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, transport_conjB_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [transport, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have ht2 : transport (conjB G B) h j (fun l => conjState G v (true, i, l)) =
        ∑ r : H, cof3 G h r * ∑ a : H, ∑ c : H,
          G i a * G j c * transport B r c (fun l => v (true, a, l)) := by
      have harg : (fun l => conjState G v (true, i, l)) =
          fun l => ∑ s : H, G l s * ∑ a : H, G i a * v (true, a, s) := by
        funext l
        simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
      rw [harg, transport_conjB_vec]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      have hpull (c : H) : G j c * transport B r c (fun s => ∑ a : H, G i a * v (true, a, s)) =
          ∑ a : H, G i a * G j c * transport B r c (fun l => v (true, a, l)) := by
        simp only [transport, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hpull]
      rw [Finset.sum_comm]
    rw [ht1, ht2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← mul_add]
    congr 1
    simp only [conjState, matMul3, matT3, Mixed.step, Fin.sum_univ_three]; ring

/-- `GL₃` covariance of `Mixed.Hidden`: `Hidden B T v → Hidden (G B Gᵀ) (cof(G) T Gᵀ) (conjState G v)`. -/
theorem Hidden_conj (G B T : Block K) {v : State K} (hh : Hidden B T v) :
    Hidden (conjB G B) (conjT G T) (conjState G v) := by
  rcases hh with ⟨hsym, h0, h1, h2, h3⟩
  refine ⟨conjState_sym G v hsym, ?_, ?_, ?_, ?_⟩
  · rw [conjState_see, h0, mul_zero]
  · intro h
    rw [conjState_step, see_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [see_smul, conjState_see, h1 r, mul_zero, mul_zero]
  · intro h k
    rw [conjState_step, step_sum, see_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [step_smul, conjState_step, see_smul, see_sum]
    have hz : ∑ s : H, see (cof3 G h s • conjState G (Mixed.step B T s (Mixed.step B T r v))) = 0 :=
      Finset.sum_eq_zero fun s _ => by rw [see_smul, conjState_see, h2 s r, mul_zero, mul_zero]
    rw [hz, mul_zero]
  · intro h k l
    rw [conjState_step, step_sum, step_sum, see_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [step_smul, conjState_step, step_smul, step_sum, see_smul, see_sum]
    have hz : ∑ s : H, see (Mixed.step (conjB G B) (conjT G T) h
        (cof3 G k s • conjState G (Mixed.step B T s (Mixed.step B T r v)))) = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [step_smul, conjState_step, see_smul, see_sum]
      have hz2 : ∑ t : H, see (cof3 G h t • conjState G
          (Mixed.step B T t (Mixed.step B T s (Mixed.step B T r v)))) = 0 :=
        Finset.sum_eq_zero fun t _ => by rw [see_smul, conjState_see, h3 t s r, mul_zero, mul_zero]
      rw [hz2, mul_zero]
    rw [hz, mul_zero]

lemma conjState_ne_zero {F : Type} [Field F] {G : Block F} (hG : det3 G ≠ 0) {v : State F}
    (hv : v ≠ 0) : conjState G v ≠ 0 := by
  intro h0
  apply hv
  have hmul_left (A B M : Block F) (hAB : ∀ i j, matMul3 A B i j = if i = j then det3 G else 0)
      (i j : H) : matMul3 A (matMul3 B M) i j = det3 G * M i j := by
    rw [← matMul3_assoc]
    change ∑ k : H, matMul3 A B i k * M k j = det3 G * M i j
    simp_rw [hAB]; simp
  have hmul_right (M A B : Block F) (hAB : ∀ i j, matMul3 A B i j = if i = j then det3 G else 0)
      (i j : H) : matMul3 (matMul3 M A) B i j = det3 G * M i j := by
    rw [matMul3_assoc]
    change ∑ k : H, M i k * matMul3 A B k j = det3 G * M i j
    simp_rw [hAB]; simp [mul_comm]
  funext ⟨b, i, j⟩
  cases b
  · let M : Block F := fun a c => v (false, a, c)
    have hM0 : matMul3 (matMul3 (cof3 G) M) (matT3 G) = 0 := by
      funext a c; exact congrFun h0 (false, a, c)
    have h1 := congrFun (congrFun (congrArg (fun X => matMul3 (matMul3 (matT3 G) X) (cof3 G)) hM0) i) j
    have hzero : matMul3 (matMul3 (matT3 G) (0 : Block F)) (cof3 G) i j = 0 := by
      simp [matMul3]
    rw [hzero] at h1
    have h2 : matMul3 (matMul3 (matT3 G) (matMul3 (matMul3 (cof3 G) M) (matT3 G))) (cof3 G) i j =
        (det3 G) ^ 2 * M i j := by
      rw [← matMul3_assoc (matT3 G) (matMul3 (cof3 G) M) (matT3 G)]
      have hl : matMul3 (matT3 G) (matMul3 (cof3 G) M) = det3 G • M := by
        funext a c; exact hmul_left (matT3 G) (cof3 G) M (matT3_mul_cof3 G) a c
      rw [hl, matMul3_smul_left, matMul3_smul_left]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hmul_right M (matT3 G) (cof3 G) (matT3_mul_cof3 G) i j]
      ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hG)
  · let M : Block F := fun a c => v (true, a, c)
    have hM0 : matMul3 (matMul3 G M) (matT3 G) = 0 := by
      funext a c; exact congrFun h0 (true, a, c)
    have h1 := congrFun (congrFun (congrArg (fun X => matMul3 (matMul3 (adj3 G) X) (cof3 G)) hM0) i) j
    have hzero : matMul3 (matMul3 (adj3 G) (0 : Block F)) (cof3 G) i j = 0 := by
      simp [matMul3]
    rw [hzero] at h1
    have h2 : matMul3 (matMul3 (adj3 G) (matMul3 (matMul3 G M) (matT3 G))) (cof3 G) i j =
        (det3 G) ^ 2 * M i j := by
      rw [← matMul3_assoc (adj3 G) (matMul3 G M) (matT3 G)]
      have hl : matMul3 (adj3 G) (matMul3 G M) = det3 G • M := by
        funext a c; exact hmul_left (adj3 G) G M (adj3_mul G) a c
      rw [hl, matMul3_smul_left, matMul3_smul_left]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [hmul_right M (matT3 G) (cof3 G) (matT3_mul_cof3 G) i j]
      ring
    rw [h2] at h1
    exact (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hG)

end GL3

/-! ### 2. `scaleFalse` and Generic Fixed-`B` Pole Valuation Descent -/

section FixedBPole

/-- Scale only the `false` (`a ⊗ g`) block of a `State K` by `σ`, fixing `true` (`g ⊗ g`). -/
def scaleFalse {K : Type} [CommRing K] (σ : K) (v : State K) : State K
  | (false, i, j) => σ * v (false, i, j)
  | (true, i, j) => v (true, i, j)

lemma scaleFalse_step {K : Type} [CommRing K] (B T : Block K) (σ : K) (h : H) (v : State K) :
    Mixed.step B (σ • T) h (scaleFalse σ v) = scaleFalse σ (Mixed.step B T h v) := by
  funext ⟨b, i, j⟩
  cases b
  · simp only [Mixed.step, scaleFalse, transport, Mixed.change, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [Mixed.step, scaleFalse, transport]

lemma scaleFalse_see {K : Type} [CommRing K] (σ : K) (v : State K) :
    see (scaleFalse σ v) = σ * see v := by
  simp only [see, scaleFalse]; ring

lemma Hidden_scaleFalse {K : Type} [CommRing K] {B T : Block K} {v : State K} (σ : K)
    (hh : Hidden B T v) : Hidden B (σ • T) (scaleFalse σ v) := by
  rcases hh with ⟨hsym, h0, h1, h2, h3⟩
  refine ⟨hsym, ?_, ?_, ?_, ?_⟩
  · rw [scaleFalse_see, h0, mul_zero]
  · intro h; rw [scaleFalse_step, scaleFalse_see, h1 h, mul_zero]
  · intro h k; rw [scaleFalse_step, scaleFalse_step, scaleFalse_see, h2 h k, mul_zero]
  · intro h k l; rw [scaleFalse_step, scaleFalse_step, scaleFalse_step, scaleFalse_see, h3 h k l,
      mul_zero]

lemma scaleFalse_ne_zero {K : Type} [Field K] {σ : K} (hσ : σ ≠ 0) {v : State K} (hv : v ≠ 0) :
    scaleFalse σ v ≠ 0 := by
  intro h0
  apply hv
  funext ⟨b, i, j⟩
  have hij := congrFun h0 (b, i, j)
  cases b
  · exact (mul_eq_zero.mp hij).resolve_left hσ
  · exact hij

lemma deriv_eq_zero_of_sq {K : Type} [Field K] [CharZero K] {δ : Derivation ℚ K K} {s a : K}
    (hs : s ^ 2 = a) (ha : δ a = 0) : δ s = 0 := by
  by_cases h0 : s = 0
  · rw [h0, map_zero]
  · have h := congrArg δ hs
    rw [sq, Derivation.leibniz, ha, smul_eq_mul] at h
    have h2 : (2 * s) * δ s = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero h0)

lemma deriv_inv_eq_zero {K : Type} [Field K] [CharZero K] {δ : Derivation ℚ K K} {a : K}
    (ha : δ a = 0) : δ a⁻¹ = 0 := by
  by_cases h0 : a = 0
  · rw [h0, _root_.inv_zero, map_zero]
  · have h := δ.leibniz a a⁻¹
    rw [mul_inv_cancel₀ h0, Derivation.map_one_eq_zero, ha, smul_eq_mul, smul_eq_mul,
      mul_zero, add_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left h0

/-- **Generic Fixed-`B` Pole Valuation Descent**:
If `δ B = 0`, `δ T = ∑ m, c m • Cs m` with `c ≠ 0` and each `c m` realized as an entry
`δ (T (entries m)) = c m`, and `Hidden B T v` (`v ≠ 0`), then in the residue field `L` of a
pole valuation ring `V` of `δ`, `B` descends unscaled (preserving any nonzero constants `extras`
in `ker δ`) while `T` projects onto `∑ m, cbar m • Cs m` with `cbar ≠ 0` and `wbar ≠ 0`. -/
theorem fixedB_pole_limit {K : Type} [Field K] [CharZero K] {k e : ℕ}
    {B T : Block K} {Cs : Fin k → Block ℤ} {v : State K} {δ : Derivation ℚ K K}
    {c : Fin k → K} (entries : Fin k → H × H) (extras : Fin e → K)
    (hB : ∀ i j, δ (B i j) = 0)
    (hT : ∀ i j, δ (T i j) = ∑ m : Fin k, c m * castBlock (Cs m) i j)
    (hent : ∀ m, δ (T (entries m).1 (entries m).2) = c m)
    (hc : ∃ m, c m ≠ 0)
    (hex : ∀ r, δ (extras r) = 0 ∧ extras r ≠ 0)
    (hv : v ≠ 0) (hh : Hidden B T v) :
    ∃ (V : ValuationSubring K) (hV : ∀ a, δ a = 0 → a ∈ V)
      (_ : CharZero (ResidueField V)) (cbar : Fin k → ResidueField V) (wbar : State (ResidueField V)),
      (∃ m, cbar m ≠ 0) ∧ wbar ≠ 0 ∧
      (∀ r, residue V ⟨extras r, hV _ (hex r).1⟩ ≠ 0) ∧
      Hidden (fun i j => residue V ⟨B i j, hV _ (hB i j)⟩)
        (fun i j => ∑ m : Fin k, cbar m * castBlock (Cs m) i j) wbar := by
  let U : Fin k → K := fun m => T (entries m).1 (entries m).2
  obtain ⟨m0, hm0⟩ := hc
  have hUm0 : δ (U m0) ≠ 0 := by rwa [hent m0]
  obtain ⟨V, hV⟩ := pole hUm0
  let ρ := residue V
  have hC : ∀ u : ℚ, algebraMap ℚ K u ∈ V := fun u => hV.1 _ (δ.map_algebraMap _)
  let rQ := (algebraMap ℚ K).codRestrict V.toSubring hC
  have : CharZero (ResidueField V) :=
    (RingHom.charZero_iff (ρ.comp rQ).injective).mp inferInstance
  have hUne : ∃ m, U m ≠ 0 := ⟨m0, fun h0 => hUm0 (by rw [h0, map_zero])⟩
  obtain ⟨u, s, m1, hm1, hu⟩ := normalize V U hUne
  have ha (m : Fin k) : Red V (s * U m) (ρ (u m)) := ⟨u m, hu m, rfl⟩
  have hs0 : Red V s 0 := red_scale hV hUm0 (ha m0)
  have hs_ne : s ≠ 0 := by
    intro h0
    have h1 := hu m1
    rw [hm1, h0, zero_mul] at h1
    exact one_ne_zero (α := K) h1
  let v1 := scaleFalse s v
  have hv1_ne : v1 ≠ 0 := scaleFalse_ne_zero hs_ne hv
  have hh1 : Hidden B (s • T) v1 := Hidden_scaleFalse s hh
  obtain ⟨wV, t, j0, hj0, hw⟩ := normalize V v1 (Function.ne_iff.mp hv1_ne)
  have hh2 : Hidden B (s • T) (t • v1) := by
    have hsc := Coupled.scale (B := B) (T := s • T) (v := v1) 1 t hh1
    simpa only [one_smul] using hsc
  refine ⟨V, hV.1, inferInstance, fun m => ρ (u m), ρ ∘ wV, ?_, ?_, ?_, ?_⟩
  · refine ⟨m1, ?_⟩; dsimp only; rw [hm1, map_one]; exact one_ne_zero
  · intro h0
    have hj := congrFun h0 j0
    simp [hj0] at hj
  · intro r hzero
    have hinv_mem : (extras r)⁻¹ ∈ V := hV.1 _ (deriv_inv_eq_zero (hex r).1)
    have hprod : (⟨extras r, hV.1 _ (hex r).1⟩ : V) * ⟨(extras r)⁻¹, hinv_mem⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ (hex r).2)
    have hres := congrArg ρ hprod
    rw [map_mul, map_one, hzero, zero_mul] at hres
    exact zero_ne_one hres
  · apply Coupled.down hh2
    · intro i j; exact ⟨⟨B i j, hV.1 _ (hB i j)⟩, rfl, rfl⟩
    · intro i j
      change Red V (s * T i j) (∑ m : Fin k, ρ (u m) * castBlock (Cs m) i j)
      have hd_eq : δ (T i j) = δ (∑ m : Fin k, U m * castBlock (Cs m) i j) := by
        rw [hT i j, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hcast : δ (castBlock (Cs m) i j : K) = 0 := by
          simp [castBlock]
        rw [Derivation.leibniz, hcast, hent m, smul_eq_mul, smul_eq_mul]
        ring
      apply Coupled.at_pole hV.1 hs0 hd_eq
      rw [Finset.mul_sum]
      have hterm (m : Fin k) : Red V (s * (U m * castBlock (Cs m) i j))
          (ρ (u m) * castBlock (Cs m) i j) := by
        rw [← mul_assoc]
        have hcm : Red V (castBlock (Cs m) i j : K) (castBlock (Cs m) i j) :=
          ⟨(Cs m i j : V), by simp [castBlock], by simp [castBlock]⟩
        exact (ha m).mul hcm
      have hsum : ∀ (S : Finset (Fin k)),
          Red V (∑ m ∈ S, s * (U m * castBlock (Cs m) i j))
            (∑ m ∈ S, ρ (u m) * castBlock (Cs m) i j) := by
        classical
        intro S
        induction S using Finset.induction_on with
        | empty => exact ⟨0, by simp, by simp⟩
        | insert a S haS ih =>
          rw [Finset.sum_insert haS, Finset.sum_insert haS]
          exact (hterm a).add ih
      exact hsum Finset.univ
    · intro idx; exact ⟨wV idx, hw idx, rfl⟩

end FixedBPole

/-! ### 3. Exact 3rd-Order Linear Functional `R3Ex` and Its `GL₃` Covariance -/

section R3ExDef

variable {K : Type} [CommRing K]

def G0Lin (T : Block K) (z : State K) : K :=
  -∑ i : H, ∑ j : H, T j i * z (false, i, j)

def E1Lin (B T : Block K) (h : H) (z : State K) : K :=
  ∑ i : H, ∑ j : H, (B i j + B j i) *
    (T j (nxt h) * z (false, i, prv h) - T j (prv h) * z (false, i, nxt h))

def R1Lin (B T : Block K) (h : H) (z : State K) : K :=
  G0Lin T (Mixed.step B T h z) - E1Lin B T h z

def aE2Lin (B T : Block K) (h k : H) (z : State K) : K :=
  ∑ i : H, ∑ j : H, (B i j + B j i) * axial B i *
    (T j (nxt k) * z (false, h, prv k) - T j (prv k) * z (false, h, nxt k))

def chF1Lin (B T : Block K) (h k : H) (z : State K) : K :=
  ∑ i : H, (∑ j : H, (B i j + B j i) * axial B j) *
    (T h (nxt k) * z (false, i, prv k) - T h (prv k) * z (false, i, nxt k))

def R2Lin (B T : Block K) (h k : H) (z : State K) : K :=
  R1Lin B T h (Mixed.step B T k z) - axial B h * R1Lin B T k z -
    aE2Lin B T h k z - chF1Lin B T h k z

def R3Ex (B T : Block K) (h k l : H) (z : State K) : K :=
  R2Lin B T h k (Mixed.step B T l z) - axial B h * R2Lin B T l k z - axial B k * R2Lin B T h l z

def R3Symm (B T : Block K) (z : State K) : Prop :=
  ∀ h k l : H, R3Ex B T h k l z = R3Ex B T k h l z ∧ R3Ex B T h k l z = R3Ex B T h l k z

lemma G0Lin_add (T : Block K) (v w : State K) : G0Lin T (v + w) = G0Lin T v + G0Lin T w := by
  simp only [G0Lin, Pi.add_apply, mul_add, Finset.sum_add_distrib, neg_add]

lemma G0Lin_smul (T : Block K) (c : K) (v : State K) : G0Lin T (c • v) = c * G0Lin T v := by
  simp only [G0Lin, Pi.smul_apply, smul_eq_mul, mul_neg, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma G0Lin_sum {ι : Type} (T : Block K) (s : Finset ι) (f : ι → State K) :
    G0Lin T (∑ x ∈ s, f x) = ∑ x ∈ s, G0Lin T (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [G0Lin]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, G0Lin_add, ih]

lemma E1Lin_add (B T : Block K) (h : H) (v w : State K) :
    E1Lin B T h (v + w) = E1Lin B T h v + E1Lin B T h w := by
  simp only [E1Lin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma E1Lin_smul (B T : Block K) (h : H) (c : K) (v : State K) :
    E1Lin B T h (c • v) = c * E1Lin B T h v := by
  simp only [E1Lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma R1Lin_add (B T : Block K) (h : H) (v w : State K) :
    R1Lin B T h (v + w) = R1Lin B T h v + R1Lin B T h w := by
  simp only [R1Lin, step_add, G0Lin_add, E1Lin_add]; ring

lemma R1Lin_smul (B T : Block K) (h : H) (c : K) (v : State K) :
    R1Lin B T h (c • v) = c * R1Lin B T h v := by
  simp only [R1Lin, step_smul, G0Lin_smul, E1Lin_smul]; ring

lemma R1Lin_sum {ι : Type} (B T : Block K) (h : H) (s : Finset ι) (f : ι → State K) :
    R1Lin B T h (∑ x ∈ s, f x) = ∑ x ∈ s, R1Lin B T h (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [R1Lin, G0Lin, E1Lin, Mixed.step, transport, Mixed.change]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, R1Lin_add, ih]

lemma aE2Lin_add (B T : Block K) (h k : H) (v w : State K) :
    aE2Lin B T h k (v + w) = aE2Lin B T h k v + aE2Lin B T h k w := by
  simp only [aE2Lin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma aE2Lin_smul (B T : Block K) (h k : H) (c : K) (v : State K) :
    aE2Lin B T h k (c • v) = c * aE2Lin B T h k v := by
  simp only [aE2Lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma chF1Lin_add (B T : Block K) (h k : H) (v w : State K) :
    chF1Lin B T h k (v + w) = chF1Lin B T h k v + chF1Lin B T h k w := by
  simp only [chF1Lin, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma chF1Lin_smul (B T : Block K) (h k : H) (c : K) (v : State K) :
    chF1Lin B T h k (c • v) = c * chF1Lin B T h k v := by
  simp only [chF1Lin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma R2Lin_add (B T : Block K) (h k : H) (v w : State K) :
    R2Lin B T h k (v + w) = R2Lin B T h k v + R2Lin B T h k w := by
  simp only [R2Lin, step_add, R1Lin_add, aE2Lin_add, chF1Lin_add]; ring

lemma R2Lin_smul (B T : Block K) (h k : H) (c : K) (v : State K) :
    R2Lin B T h k (c • v) = c * R2Lin B T h k v := by
  simp only [R2Lin, step_smul, R1Lin_smul, aE2Lin_smul, chF1Lin_smul]; ring

lemma R2Lin_sum {ι : Type} (B T : Block K) (h k : H) (s : Finset ι) (f : ι → State K) :
    R2Lin B T h k (∑ x ∈ s, f x) = ∑ x ∈ s, R2Lin B T h k (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [R2Lin, R1Lin, G0Lin, E1Lin, aE2Lin, chF1Lin, Mixed.step, transport, Mixed.change]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, R2Lin_add, ih]

lemma G0Lin_conj (G T : Block K) (z : State K) :
    G0Lin (conjT G T) (conjState G z) = (det3 G) ^ 2 * G0Lin T z := by
  unfold G0Lin
  have h1 (i : H) : ∑ j : H, conjT G T j i * conjState G z (false, i, j) =
      det3 G * ∑ q : H, (∑ p : H, G i p * T q p) * (∑ a : H, cof3 G i a * z (false, a, q)) := by
    have hterm (j : H) : conjT G T j i * conjState G z (false, i, j) =
        (∑ q : H, cof3 G j q * ∑ p : H, G i p * T q p) *
          (∑ b : H, G j b * ∑ a : H, cof3 G i a * z (false, a, b)) := by
      congr 1
      · simp only [conjT, matMul3, matT3, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
      · simp only [conjState, matMul3, matT3, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
    simp_rw [hterm]
    exact sum_pair_cof3_G G (fun q => ∑ p : H, G i p * T q p)
      (fun b => ∑ a : H, cof3 G i a * z (false, a, b))
  simp_rw [h1, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 (q : H) : ∑ i : H, (∑ p : H, G i p * T q p) * (∑ a : H, cof3 G i a * z (false, a, q)) =
      det3 G * ∑ p : H, T q p * z (false, p, q) :=
    sum_pair_G_cof3 G (fun p => T q p) (fun a => z (false, a, q))
  simp_rw [h2, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  ring

lemma E1Lin_conj (G B T : Block K) (h : H) (z : State K) :
    E1Lin (conjB G B) (conjT G T) h (conjState G z) =
      (det3 G) ^ 2 * ∑ r : H, cof3 G h r * E1Lin B T r z := by
  have hT_z (i j : H) :
      conjT G T j (nxt h) * conjState G z (false, i, prv h) -
      conjT G T j (prv h) * conjState G z (false, i, nxt h) =
      ∑ r : H, cof3 G h r * ∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
        (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r)) := by
    have hT' (l : H) : conjT G T j l = ∑ q : H, G l q * ∑ b : H, cof3 G j b * T b q := by
      simp only [conjT, matMul3, matT3, Fin.sum_univ_three]; ring
    have hz' (l : H) : conjState G z (false, i, l) =
        ∑ p : H, G l p * ∑ a : H, cof3 G i a * z (false, a, p) := by
      simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
    rw [hT' (nxt h), hT' (prv h), hz' (prv h), hz' (nxt h),
      cross_G G (fun q => ∑ b : H, cof3 G j b * T b q) (fun p => ∑ a : H, cof3 G i a * z (false, a, p)) h]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    simp only [Fin.sum_univ_three]; ring
  have hBsym (i j : H) : conjB G B i j + conjB G B j i =
      ∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p) := by
    simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
  unfold E1Lin
  simp_rw [hBsym, hT_z]
  -- Move `∑ r, cof3 G h r * ...` outside and contract `j` then `i` via `sum_pair_G_cof3`.
  have hpull_r :
      (∑ i : H, ∑ j : H, (∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p)) *
        ∑ r : H, cof3 G h r * ∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
          (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r))) =
      ∑ r : H, cof3 G h r *
        ∑ i : H, ∑ j : H, (∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p)) *
          (∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
            (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r))) := by
    let A (i j : H) := ∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p)
    let C (r i j : H) := ∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
      (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r))
    change (∑ i : H, ∑ j : H, A i j * ∑ r : H, cof3 G h r * C r i j) =
      ∑ r : H, cof3 G h r * ∑ i : H, ∑ j : H, A i j * C r i j
    simp only [Fin.sum_univ_three]; ring
  rw [hpull_r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hcon :
      (∑ i : H, ∑ j : H, (∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p)) *
        (∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
          (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r)))) =
      (det3 G) ^ 2 * ∑ a : H, ∑ b : H, (B a b + B b a) *
        (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r)) := by
    have hj_con (i : H) :
        (∑ j : H, (∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p)) *
          (∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
            (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r)))) =
        det3 G * ∑ q : H, (∑ p : H, G i p * (B p q + B q p)) *
          (∑ a : H, cof3 G i a * (T q (nxt r) * z (false, a, prv r) - T q (prv r) * z (false, a, nxt r))) := by
      have hre (j : H) :
          (∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p)) *
            (∑ a : H, cof3 G i a * ∑ b : H, cof3 G j b *
              (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r))) =
          (∑ q : H, G j q * ∑ p : H, G i p * (B p q + B q p)) *
            (∑ b : H, cof3 G j b * ∑ a : H, cof3 G i a *
              (T b (nxt r) * z (false, a, prv r) - T b (prv r) * z (false, a, nxt r))) := by
        congr 1
        · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
        · simp only [Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
      simp_rw [hre]
      exact sum_pair_G_cof3 G _ _
    simp_rw [hj_con, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hi_con (q : H) :
        (∑ i : H, (∑ p : H, G i p * (B p q + B q p)) *
          (∑ a : H, cof3 G i a * (T q (nxt r) * z (false, a, prv r) - T q (prv r) * z (false, a, nxt r)))) =
        det3 G * ∑ p : H, (B p q + B q p) *
          (T q (nxt r) * z (false, p, prv r) - T q (prv r) * z (false, p, nxt r)) :=
      sum_pair_G_cof3 G _ _
    simp_rw [hi_con, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    ring
  rw [hcon]
  ring

lemma R1Lin_conj (G B T : Block K) (h : H) (z : State K) :
    R1Lin (conjB G B) (conjT G T) h (conjState G z) =
      (det3 G) ^ 2 * ∑ r : H, cof3 G h r * R1Lin B T r z := by
  unfold R1Lin
  rw [conjState_step, G0Lin_sum, E1Lin_conj]
  have h1 : ∑ r : H, G0Lin (conjT G T) (cof3 G h r • conjState G (Mixed.step B T r z)) =
      (det3 G) ^ 2 * ∑ r : H, cof3 G h r * G0Lin T (Mixed.step B T r z) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [G0Lin_smul, G0Lin_conj]; ring
  rw [h1, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by ring

lemma aE2Lin_conj (G B T : Block K) (h k : H) (z : State K) :
    aE2Lin (conjB G B) (conjT G T) h k (conjState G z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * aE2Lin B T r s z := by
  have hBax (j : H) : ∑ i : H, (conjB G B i j + conjB G B j i) * axial (conjB G B) i =
      det3 G * ∑ q : H, G j q * ∑ p : H, (B p q + B q p) * axial B p := by
    have hBsym (i : H) : conjB G B i j + conjB G B j i =
        ∑ p : H, G i p * ∑ q : H, G j q * (B p q + B q p) := by
      simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
    simp_rw [hBsym, axial_conjB]
    rw [sum_pair_G_cof3]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => by ring
  have hTz (j : H) :
      conjT G T j (nxt k) * conjState G z (false, h, prv k) -
      conjT G T j (prv k) * conjState G z (false, h, nxt k) =
      ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * ∑ b : H, cof3 G j b *
        (T b (nxt s) * z (false, r, prv s) - T b (prv s) * z (false, r, nxt s)) := by
    have hT' (l : H) : conjT G T j l = ∑ q : H, G l q * ∑ b : H, cof3 G j b * T b q := by
      simp only [conjT, matMul3, matT3, Fin.sum_univ_three]; ring
    have hz' (l : H) : conjState G z (false, h, l) =
        ∑ p : H, G l p * ∑ r : H, cof3 G h r * z (false, r, p) := by
      simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
    rw [hT' (nxt k), hT' (prv k), hz' (prv k), hz' (nxt k),
      cross_G G (fun q => ∑ b : H, cof3 G j b * T b q) (fun p => ∑ r : H, cof3 G h r * z (false, r, p)) k]
    simp only [Fin.sum_univ_three]; ring
  unfold aE2Lin
  rw [Finset.sum_comm]
  have hpull : (∑ j : H, ∑ i : H, (conjB G B i j + conjB G B j i) * axial (conjB G B) i *
        (conjT G T j (nxt k) * conjState G z (false, h, prv k) -
          conjT G T j (prv k) * conjState G z (false, h, nxt k))) =
      ∑ j : H, (∑ i : H, (conjB G B i j + conjB G B j i) * axial (conjB G B) i) *
        (conjT G T j (nxt k) * conjState G z (false, h, prv k) -
          conjT G T j (prv k) * conjState G z (false, h, nxt k)) :=
    Finset.sum_congr rfl fun j _ => (Finset.sum_mul ..).symm
  rw [hpull]
  simp_rw [hBax, hTz]
  have hre : (∑ j : H, (det3 G * ∑ q : H, G j q * ∑ p : H, (B p q + B q p) * axial B p) *
        ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * ∑ b : H, cof3 G j b *
          (T b (nxt s) * z (false, r, prv s) - T b (prv s) * z (false, r, nxt s))) =
      det3 G * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s *
        ∑ j : H, (∑ q : H, G j q * ∑ p : H, (B p q + B q p) * axial B p) *
          (∑ b : H, cof3 G j b * (T b (nxt s) * z (false, r, prv s) - T b (prv s) * z (false, r, nxt s))) := by
    let A (j : H) := ∑ q : H, G j q * ∑ p : H, (B p q + B q p) * axial B p
    let C (j r s : H) := ∑ b : H, cof3 G j b *
      (T b (nxt s) * z (false, r, prv s) - T b (prv s) * z (false, r, nxt s))
    change (∑ j : H, (det3 G * A j) * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * C j r s) =
      det3 G * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * ∑ j : H, A j * C j r s
    simp only [Fin.sum_univ_three]; ring
  rw [hre]
  simp_rw [sum_pair_G_cof3]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hfin : ∑ q : H, (∑ p : H, (B p q + B q p) * axial B p) *
        (T q (nxt s) * z (false, r, prv s) - T q (prv s) * z (false, r, nxt s)) =
      ∑ p : H, ∑ q : H, (B p q + B q p) * axial B p *
        (T q (nxt s) * z (false, r, prv s) - T q (prv s) * z (false, r, nxt s)) := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  rw [hfin]; ring

lemma chF1Lin_conj (G B T : Block K) (h k : H) (z : State K) :
    chF1Lin (conjB G B) (conjT G T) h k (conjState G z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * chF1Lin B T r s z := by
  have hBax (i : H) : ∑ j : H, (conjB G B i j + conjB G B j i) * axial (conjB G B) j =
      det3 G * ∑ p : H, G i p * ∑ q : H, (B p q + B q p) * axial B q := by
    have hBsym (j : H) : conjB G B i j + conjB G B j i =
        ∑ q : H, G j q * ∑ p : H, G i p * (B p q + B q p) := by
      simp only [conjB, matMul3, matT3, Fin.sum_univ_three]; ring
    simp_rw [hBsym, axial_conjB]
    rw [sum_pair_G_cof3]
    congr 1
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  have hTz (i : H) :
      conjT G T h (nxt k) * conjState G z (false, i, prv k) -
      conjT G T h (prv k) * conjState G z (false, i, nxt k) =
      ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * ∑ a : H, cof3 G i a *
        (T r (nxt s) * z (false, a, prv s) - T r (prv s) * z (false, a, nxt s)) := by
    have hT' (l : H) : conjT G T h l = ∑ q : H, G l q * ∑ r : H, cof3 G h r * T r q := by
      simp only [conjT, matMul3, matT3, Fin.sum_univ_three]; ring
    have hz' (l : H) : conjState G z (false, i, l) =
        ∑ p : H, G l p * ∑ a : H, cof3 G i a * z (false, a, p) := by
      simp only [conjState, matMul3, matT3, Fin.sum_univ_three]; ring
    rw [hT' (nxt k), hT' (prv k), hz' (prv k), hz' (nxt k),
      cross_G G (fun q => ∑ r : H, cof3 G h r * T r q) (fun p => ∑ a : H, cof3 G i a * z (false, a, p)) k]
    simp only [Fin.sum_univ_three]; ring
  unfold chF1Lin
  simp_rw [hBax, hTz]
  have hre : (∑ i : H, (det3 G * ∑ p : H, G i p * ∑ q : H, (B p q + B q p) * axial B q) *
        ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * ∑ a : H, cof3 G i a *
          (T r (nxt s) * z (false, a, prv s) - T r (prv s) * z (false, a, nxt s))) =
      det3 G * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s *
        ∑ i : H, (∑ p : H, G i p * ∑ q : H, (B p q + B q p) * axial B q) *
          (∑ a : H, cof3 G i a * (T r (nxt s) * z (false, a, prv s) - T r (prv s) * z (false, a, nxt s))) := by
    let A (i : H) := ∑ p : H, G i p * ∑ q : H, (B p q + B q p) * axial B q
    let C (i r s : H) := ∑ a : H, cof3 G i a *
      (T r (nxt s) * z (false, a, prv s) - T r (prv s) * z (false, a, nxt s))
    change (∑ i : H, (det3 G * A i) * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * C i r s) =
      det3 G * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * ∑ i : H, A i * C i r s
    simp only [Fin.sum_univ_three]; ring
  rw [hre]
  simp_rw [sum_pair_G_cof3]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => by ring

lemma R2Lin_conj (G B T : Block K) (h k : H) (z : State K) :
    R2Lin (conjB G B) (conjT G T) h k (conjState G z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * R2Lin B T r s z := by
  unfold R2Lin
  rw [conjState_step, R1Lin_sum, axial_conjB, R1Lin_conj, aE2Lin_conj, chF1Lin_conj]
  have h1 : ∑ s : H, R1Lin (conjB G B) (conjT G T) h (cof3 G k s • conjState G (Mixed.step B T s z)) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * R1Lin B T r (Mixed.step B T s z) := by
    have hterm (s : H) : R1Lin (conjB G B) (conjT G T) h (cof3 G k s • conjState G (Mixed.step B T s z)) =
        (det3 G) ^ 2 * ∑ r : H, cof3 G h r * cof3 G k s * R1Lin B T r (Mixed.step B T s z) := by
      rw [R1Lin_smul, R1Lin_conj]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  have h2 : (∑ r : H, cof3 G h r * axial B r) *
        ((det3 G) ^ 2 * ∑ s : H, cof3 G k s * R1Lin B T s z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, cof3 G h r * cof3 G k s * (axial B r * R1Lin B T s z) := by
    simp only [Fin.sum_univ_three]; ring
  rw [h1, h2]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]

/-- Exact `GL₃` covariance of `R3Ex` (weight `(det3 G)²`). -/
theorem R3Ex_conj (G B T : Block K) (h k l : H) (z : State K) :
    R3Ex (conjB G B) (conjT G T) h k l (conjState G z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, ∑ t : H,
        cof3 G h r * cof3 G k s * cof3 G l t * R3Ex B T r s t z := by
  unfold R3Ex
  rw [conjState_step, R2Lin_sum, axial_conjB, axial_conjB, R2Lin_conj, R2Lin_conj]
  have h1 : ∑ t : H, R2Lin (conjB G B) (conjT G T) h k (cof3 G l t • conjState G (Mixed.step B T t z)) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, ∑ t : H,
        cof3 G h r * cof3 G k s * cof3 G l t * R2Lin B T r s (Mixed.step B T t z) := by
    have hterm (t : H) :
        R2Lin (conjB G B) (conjT G T) h k (cof3 G l t • conjState G (Mixed.step B T t z)) =
        (det3 G) ^ 2 * ∑ r : H, ∑ s : H,
          cof3 G h r * cof3 G k s * cof3 G l t * R2Lin B T r s (Mixed.step B T t z) := by
      rw [R2Lin_smul, R2Lin_conj]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by rw [Finset.sum_comm]
  have h2 : (∑ r : H, cof3 G h r * axial B r) *
        ((det3 G) ^ 2 * ∑ t : H, ∑ s : H, cof3 G l t * cof3 G k s * R2Lin B T t s z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, ∑ t : H,
        cof3 G h r * cof3 G k s * cof3 G l t * (axial B r * R2Lin B T t s z) := by
    simp only [Fin.sum_univ_three]; ring
  have h3 : (∑ s : H, cof3 G k s * axial B s) *
        ((det3 G) ^ 2 * ∑ r : H, ∑ t : H, cof3 G h r * cof3 G l t * R2Lin B T r t z) =
      (det3 G) ^ 2 * ∑ r : H, ∑ s : H, ∑ t : H,
        cof3 G h r * cof3 G k s * cof3 G l t * (axial B s * R2Lin B T r t z) := by
    simp only [Fin.sum_univ_three]; ring
  rw [h1, h2, h3]
  simp only [← mul_sub, ← Finset.sum_sub_distrib]

theorem R3Symm_conj (G B T : Block K) {z : State K} (hs : R3Symm B T z) :
    R3Symm (conjB G B) (conjT G T) (conjState G z) := by
  intro h k l
  constructor
  · rw [R3Ex_conj, R3Ex_conj]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun t _ => by rw [(hs s r t).1]; ring
  · rw [R3Ex_conj, R3Ex_conj]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => by
      rw [(hs r t s).2]; ring

end R3ExDef

/-! ### 4. Witness Proof of `R3Symm` via the `D`-Invariant Ideal `InJ3` -/

section WitnessR3

variable {R K L : Type} [CommRing R] [Field K] [Field L] [CharZero L]

/-- Polynomial part of `D_h (eval₂ φ u Q)` coming from differentiating coefficients. -/
def deltaPoly (P : R → R → R) (f g : H → R) (h : H) (Q : R[X]) : R[X] :=
  Q.sum fun d c =>
    (Mixed.pulse P f g (nxt h) c * Polynomial.C (g (prv h)) -
      Mixed.pulse P f g (prv h) c * Polynomial.C (g (nxt h))) * Polynomial.X ^ d

lemma deriv_eval₂_poly {P : R → R → R} {φ : R →+* L} {f g : H → R} {u : L}
    {D : H → Derivation ℚ L L} (h : H)
    (hDu : D h u = eval₂RingHom φ u (axis P f g h))
    (hD : ∀ x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse P f g (prv h) x) * φ (g (nxt h)))
    (Q : R[X]) :
    D h (eval₂RingHom φ u Q) =
      eval₂RingHom φ u (axis P f g h) * eval₂RingHom φ u Q.derivative +
      eval₂RingHom φ u (deltaPoly P f g h Q) := by
  classical
  have hpow (d : ℕ) : D h (u ^ d) = (d : L) * u ^ (d - 1) * D h u := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      cases d with
      | zero => simp
      | succ d =>
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ u d]
        ring
  have hQd : eval₂RingHom φ u Q.derivative = Q.sum fun d c => φ c * ((d : L) * u ^ (d - 1)) := by
    change Polynomial.eval₂ φ u Q.derivative = _
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [Polynomial.derivative_add, Polynomial.eval₂_add, ihp, ihq]
      exact (Polynomial.sum_add_index p q (fun d c => φ c * ((d : L) * u ^ (d - 1)))
        (fun _ => by simp) (fun _ _ _ => by rw [map_add]; ring)).symm
    | monomial n a =>
      rw [Polynomial.derivative_monomial, Polynomial.eval₂_monomial,
        Polynomial.sum_monomial_index a (fun d c => φ c * ((d : L) * u ^ (d - 1))) (by simp)]
      cases n with
      | zero => simp
      | succ n =>
        simp only [Nat.add_sub_cancel, map_mul, map_natCast]
        ring
  have hQ : eval₂RingHom φ u Q = Q.sum fun d c => φ c * u ^ d := Polynomial.eval₂_eq_sum
  rw [hQ, Polynomial.sum, map_sum, hQd, Polynomial.sum, deltaPoly, Polynomial.sum, map_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Derivation.leibniz, hD, hpow, hDu, smul_eq_mul, smul_eq_mul]
  simp only [map_mul, map_sub, map_pow, send_C, send_X]
  ring

lemma axis_derivative {P : R → R → R} (hP : ∀ x y, P x y = -P y x) (f g : H → R) (i : H) :
    (axis P f g i).derivative = axial (crossBlock P f g) i := by
  simp only [axis, Mixed.residual, axial, crossBlock, Mixed.pulse, Polynomial.derivative_sub,
    Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_C, one_mul,
    mul_zero, add_zero, zero_sub]
  rw [hP (f (prv i)) (g (nxt i)), hP (g (prv i)) (g (nxt i))]
  simp only [map_neg]
  ring

/-- Helper: `InIg g X` means `X` lies in the ideal generated by `C ∘ g`. -/
def InIg (g : H → R) (X : R[X]) : Prop :=
  ∃ c : H → R[X], X = ∑ j : H, c j * Polynomial.C (g j)

/-- Helper: `InIag a g X` means `X` lies in the ideal generated by `a` and `C ∘ g`. -/
def InIag (a : H → R[X]) (g : H → R) (X : R[X]) : Prop :=
  ∃ c d : H → R[X], X = (∑ j : H, c j * a j) + ∑ j : H, d j * Polynomial.C (g j)

/-- Helper: `InJ3 a g X` means `X = ∑ idx, c idx * products a (C ∘ g) idx` with every `c idx ∈ InIag`. -/
def InJ3 (a : H → R[X]) (g : H → R) (X : R[X]) : Prop :=
  ∃ c : At → R[X], X = (∑ idx : At, c idx * products a (Polynomial.C ∘ g) idx) ∧
    ∀ idx, InIag a g (c idx)

lemma deltaPoly_mem_Ig (P : R → R → R) (f g : H → R) (h : H) (Q : R[X]) :
    InIg g (deltaPoly P f g h Q) := by
  classical
  let c1 : R[X] := Q.sum fun d c => Mixed.pulse P f g (nxt h) c * Polynomial.X ^ d
  let c2 : R[X] := Q.sum fun d c => -(Mixed.pulse P f g (prv h) c * Polynomial.X ^ d)
  refine ⟨fun j => (if j = prv h then c1 else 0) + (if j = nxt h then c2 else 0), ?_⟩
  have hsum : (∑ j : H, ((if j = prv h then c1 else 0) + (if j = nxt h then c2 else 0)) *
        Polynomial.C (g j)) = c1 * Polynomial.C (g (prv h)) + c2 * Polynomial.C (g (nxt h)) := by
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hsum]
  simp only [deltaPoly, c1, c2, Polynomial.sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => by ring

lemma InIg.mem_Iag {a : H → R[X]} {g : H → R} {X : R[X]} (h : InIg g X) : InIag a g X := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨0, c, by simp⟩

lemma InIag.zero (a : H → R[X]) (g : H → R) : InIag a g 0 :=
  ⟨0, 0, by simp⟩

lemma InIag.add {a : H → R[X]} {g : H → R} {X Y : R[X]}
    (hX : InIag a g X) (hY : InIag a g Y) : InIag a g (X + Y) := by
  obtain ⟨c1, d1, rfl⟩ := hX; obtain ⟨c2, d2, rfl⟩ := hY
  refine ⟨c1 + c2, d1 + d2, ?_⟩
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

lemma InIag.mul_left {a : H → R[X]} {g : H → R} (Q : R[X]) {X : R[X]} (hX : InIag a g X) :
    InIag a g (Q * X) := by
  obtain ⟨c, d, rfl⟩ := hX
  refine ⟨fun j => Q * c j, fun j => Q * d j, ?_⟩
  simp only [mul_add, Finset.mul_sum, mul_assoc]

lemma InIag.of_a (a : H → R[X]) (g : H → R) (i : H) : InIag a g (a i) := by
  refine ⟨fun j => if j = i then 1 else 0, 0, ?_⟩
  simp [ite_mul]

lemma InIag.of_g (a : H → R[X]) (g : H → R) (i : H) : InIag a g (Polynomial.C (g i)) := by
  refine ⟨0, fun j => if j = i then 1 else 0, ?_⟩
  simp [ite_mul]

lemma InJ3.zero (a : H → R[X]) (g : H → R) : InJ3 a g 0 :=
  ⟨0, by simp, fun _ => InIag.zero a g⟩

lemma InJ3.add {a : H → R[X]} {g : H → R} {X Y : R[X]}
    (hX : InJ3 a g X) (hY : InJ3 a g Y) : InJ3 a g (X + Y) := by
  obtain ⟨c1, rfl, h1⟩ := hX; obtain ⟨c2, rfl, h2⟩ := hY
  exact ⟨c1 + c2, by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib],
    fun idx => (h1 idx).add (h2 idx)⟩

lemma InJ3.sub {a : H → R[X]} {g : H → R} {X Y : R[X]}
    (hX : InJ3 a g X) (hY : InJ3 a g Y) : InJ3 a g (X - Y) := by
  obtain ⟨c1, rfl, h1⟩ := hX; obtain ⟨c2, rfl, h2⟩ := hY
  refine ⟨c1 - c2, ?_, fun idx => ?_⟩
  · simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  · rw [Pi.sub_apply, sub_eq_add_neg]
    exact (h1 idx).add (by simpa using (h2 idx).mul_left (-1))

lemma InJ3.mul_left {a : H → R[X]} {g : H → R} (Q : R[X]) {X : R[X]} (hX : InJ3 a g X) :
    InJ3 a g (Q * X) := by
  obtain ⟨c, rfl, h⟩ := hX
  exact ⟨fun idx => Q * c idx, by simp only [Finset.mul_sum, mul_assoc],
    fun idx => (h idx).mul_left Q⟩

lemma InJ3.sum {ι : Type} {a : H → R[X]} {g : H → R} (s : Finset ι) (F : ι → R[X])
    (hF : ∀ i ∈ s, InJ3 a g (F i)) : InJ3 a g (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact InJ3.zero a g
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (hF x (Finset.mem_insert_self x s)).add (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))

lemma InJ3.of_a_mul_v {a : H → R[X]} {g : H → R} (Q : R[X]) (hQ : InIag a g Q) (idx : At) :
    InJ3 a g (Q * products a (Polynomial.C ∘ g) idx) := by
  classical
  refine ⟨fun k => if k = idx then Q else 0, ?_, fun k => ?_⟩
  · simp [ite_mul]
  · dsimp only
    split_ifs
    · exact hQ
    · exact InIag.zero a g

lemma InJ3.of_Iag_Iag_Ig {a : H → R[X]} {g : H → R} {X Y Z : R[X]}
    (hX : InIag a g X) (hY : InIag a g Y) (hZ : InIg g Z) : InJ3 a g (X * Y * Z) := by
  obtain ⟨cy, dy, rfl⟩ := hY
  obtain ⟨cz, rfl⟩ := hZ
  have hexp : X * ((∑ j : H, cy j * a j) + ∑ j : H, dy j * Polynomial.C (g j)) *
      (∑ k : H, cz k * Polynomial.C (g k)) =
      (∑ j : H, ∑ k : H, (X * cy j * cz k) * products a (Polynomial.C ∘ g) (false, j, k)) +
      (∑ j : H, ∑ k : H, (X * dy j * cz k) * products a (Polynomial.C ∘ g) (true, j, k)) := by
    simp only [products, Function.comp_apply, Fin.sum_univ_three]
    ring
  rw [hexp]
  refine (InJ3.sum Finset.univ _ fun j _ => InJ3.sum Finset.univ _ fun k _ => ?_).add
    (InJ3.sum Finset.univ _ fun j _ => InJ3.sum Finset.univ _ fun k _ => ?_)
  · exact InJ3.of_a_mul_v _ (by
      rw [show X * cy j * cz k = (cy j * cz k) * X by ring]; exact hX.mul_left _) (false, j, k)
  · exact InJ3.of_a_mul_v _ (by
      rw [show X * dy j * cz k = (dy j * cz k) * X by ring]; exact hX.mul_left _) (true, j, k)

lemma InJ3.of_deriv {P : R → R → R} {φ : R →+* L} {f g : H → R} {u : L}
    {D : H → Derivation ℚ L L} (h : H)
    (hDu : D h u = eval₂RingHom φ u (axis P f g h))
    (hD : ∀ x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse P f g (prv h) x) * φ (g (nxt h)))
    (hv : ∀ idx, D h (eval₂RingHom φ u (products (axis P f g) (Polynomial.C ∘ g) idx)) =
      eval₂RingHom φ u (Mixed.step (crossBlock P f g) (triple P f g) h
        (products (axis P f g) (Polynomial.C ∘ g)) idx))
    {X : R[X]} (hX : InJ3 (axis P f g) g X) :
    ∃ Y : R[X], D h (eval₂RingHom φ u X) = eval₂RingHom φ u Y ∧ InJ3 (axis P f g) g Y := by
  let a := axis P f g
  let B := crossBlock P f g
  let T := triple P f g
  let v := products a (Polynomial.C ∘ g)
  obtain ⟨c, rfl, hc⟩ := hX
  have hstep_J3 (idx : At) (Q : R[X]) (hQ : InIag a g Q) :
      InJ3 a g (Q * Mixed.step B T h v idx) := by
    rcases idx with ⟨_ | _, i, j⟩
    · simp only [Mixed.step, Mixed.change, transport]
      have h1 : Q * (axial B i * v (false, h, j) +
          (T i (nxt h) * v (true, prv h, j) - T i (prv h) * v (true, nxt h, j)) +
          (B (nxt h) j * v (false, i, prv h) - B (prv h) j * v (false, i, nxt h))) =
          (Q * axial B i) * v (false, h, j) +
          (Q * T i (nxt h)) * v (true, prv h, j) - (Q * T i (prv h)) * v (true, nxt h, j) +
          ((Q * B (nxt h) j) * v (false, i, prv h) - (Q * B (prv h) j) * v (false, i, nxt h)) := by
        ring
      rw [h1]
      refine (((InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _).add
        (InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _)).sub
        (InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _)).add
        ((InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _).sub
        (InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _))
    · simp only [Mixed.step, transport]
      have h1 : Q * ((B (nxt h) i * v (true, prv h, j) - B (prv h) i * v (true, nxt h, j)) +
          (B (nxt h) j * v (true, i, prv h) - B (prv h) j * v (true, i, nxt h))) =
          ((Q * B (nxt h) i) * v (true, prv h, j) - (Q * B (prv h) i) * v (true, nxt h, j)) +
          ((Q * B (nxt h) j) * v (true, i, prv h) - (Q * B (prv h) j) * v (true, i, nxt h)) := by
        ring
      rw [h1]
      refine ((InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _).sub
        (InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _)).add
        ((InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _).sub
        (InJ3.of_a_mul_v _ (by rw [mul_comm]; exact hQ.mul_left _) _))
  refine ⟨∑ idx : At, ((a h * (c idx).derivative + deltaPoly P f g h (c idx)) * v idx +
      c idx * Mixed.step B T h v idx), ?_, ?_⟩
  · rw [map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun idx _ => ?_
    rw [map_mul, Derivation.leibniz, deriv_eval₂_poly h hDu hD (c idx), hv idx,
      smul_eq_mul, smul_eq_mul]
    simp only [map_add, map_mul, a, B, T, v]
    ring
  · refine InJ3.sum Finset.univ _ fun idx _ => ?_
    have h1 : InIag a g (a h * (c idx).derivative) := by
      rw [mul_comm]
      exact (InIag.of_a a g h).mul_left (c idx).derivative
    have hd_mem : InIag a g (a h * (c idx).derivative + deltaPoly P f g h (c idx)) :=
      h1.add (deltaPoly_mem_Ig P f g h (c idx)).mem_Iag
    exact (InJ3.of_a_mul_v _ hd_mem idx).add (hstep_J3 idx (c idx) (hc idx))

/-- **Witness-based proof of `R3Symm` at a stationary point with `test B₀ (axial B₀) = 0`**. -/
theorem stationary_witness_R3 {P : R → R → R} {p : R →+* K} {φ : R →+* L}
    {f g : H → R} {u : L} {t : K} {D : H → Derivation ℚ L L}
    (hP : ∀ x y, P x y = -P y x)
    (hd : Mixed.Direction p φ f g u t)
    (hEv : Evolution P p φ f g u D)
    (hD : ∀ h x, D h (φ x) =
      eval₂RingHom φ u (Mixed.pulse P f g (nxt h) x) * φ (g (prv h)) -
      eval₂RingHom φ u (Mixed.pulse P f g (prv h) x) * φ (g (nxt h)))
    (hg : ∀ i, p (g i) = 0)
    (hz : ∀ i, atAxis p t (axis P f g) i = 0)
    (hax0 : test (atBlock p t (crossBlock P f g)) (axial (atBlock p t (crossBlock P f g))) = 0) :
    ∃ z : State K, z ≠ 0 ∧
      Hidden (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) z ∧
      R3Symm (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) z := by
  classical
  let a := axis P f g
  let w := Polynomial.C ∘ g
  let v := products a w
  let B := crossBlock P f g
  let T := triple P f g
  let e := eval₂RingHom φ u
  let p0 := eval₂RingHom p t
  let B0 := atBlock p t B
  let T0 := atBlock p t T
  have hw_live : ∃ i, e (w i) ≠ 0 := by
    obtain ⟨i, hi⟩ := hd.live
    exact ⟨i, by rwa [show e (w i) = φ (g i) from send_C _ _ _]⟩
  have ha_orth : e (see v) = 0 := by
    simpa only [e, v, a, w, atAxis, see, products, pairing, Function.comp_apply, map_add, map_mul,
      send_C] using hEv.orthogonal
  have hv_step (j : H) (idx : At) : D j (e (v idx)) = e (Mixed.step B T j v idx) := by
    have hmot (k : H) : D j (e (a k)) =
        axial (atBlock φ u B) k * e (a j) + Mixed.change (atBlock φ u T) j k (φ ∘ g) := hEv.motion j k
    rcases idx with ⟨_ | _, i, k⟩ <;>
      simp only [v, w, products, Mixed.step, transport, Mixed.change, axial, Function.comp_apply,
        map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul] <;>
      simp only [e, send_C, hEv.column, show ∀ k, D j (eval₂RingHom φ u (a k)) = _ from hmot,
        transport, Mixed.change, axial, Function.comp_apply, atBlock, B] <;> ring
  have hfixed (h : H) (x : R[X]) : ∃ y : R[X], D h (e x) = e y ∧ p0 y = 0 :=
    (hEv.along h).fixed (hz h) x
  -- Build the witness `z` directly (as in `Mixed.blind`) so we retain `hw : Witness p0 (ker e) v z`!
  obtain ⟨i_w, hi_w⟩ := hw_live
  have hm : multipliers (RingHom.ker e) v ≤ RingHom.ker p0 := by
    intro x hx
    apply hd.passes
    have he' : e (x * (w i_w * w i_w)) = 0 := hx (true, i_w, i_w)
    rw [map_mul, map_mul] at he'
    exact (mul_eq_zero.mp he').resolve_right (mul_ne_zero hi_w hi_w)
  obtain ⟨z, hzne, hw⟩ := witness hm
  have hstab : ∀ {y : State K}, Witness p0 (RingHom.ker e) v y → ∀ j : H,
      Witness p0 (RingHom.ker e) v (Mixed.step B0 T0 j y) :=
    fun hy j => stable (hfixed j) (hv_step j) hy
  have hsee {y : State K} (hy : Witness p0 (RingHom.ker e) v y) : see y = 0 :=
    (((Rep.base (false, 0, 0)).add (Rep.base (false, 1, 1))).add (Rep.base (false, 2, 2))).zero hy ha_orth
  have hhid : Hidden B0 T0 z := by
    refine ⟨?_, hsee hw, fun j => hsee (hstab hw j), fun j k => hsee (hstab (hstab hw k) j),
      fun j k l => hsee (hstab (hstab (hstab hw l) k) j)⟩
    intro j k
    apply (Rep.base (true, j, k)).eq _ hw
    rw [show v (true, j, k) = v (true, k, j) from mul_comm _ _]
    exact Rep.base _

  -- `HasRep x fn` records an explicit `R[X]`-linear combination `∑ idx, C idx * v idx` mapping
  -- to `x` under `e` whose `p0`-evaluation matches `fn`.
  let HasRep (x : L) (fn : State K → K) : Prop :=
    ∃ C : At → R[X], x = e (∑ idx : At, C idx * v idx) ∧
      ∀ y : State K, fn y = ∑ idx : At, p0 (C idx) * y idx
  have hasRep_single (Q : R[X]) (idx : At) :
      HasRep (e (Q * v idx)) (fun y => p0 Q * y idx) := by
    refine ⟨fun j => if j = idx then Q else 0, ?_, fun y => ?_⟩
    · congr 1
      simp [ite_mul]
    · simp only [apply_ite p0, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
  have hasRep_zero : HasRep 0 (fun _ => 0) :=
    ⟨0, by simp, fun _ => by simp⟩
  have hasRep_add {x1 x2 : L} {f1 f2 : State K → K}
      (h1 : HasRep x1 f1) (h2 : HasRep x2 f2) :
      HasRep (x1 + x2) (fun y => f1 y + f2 y) := by
    obtain ⟨C1, hx1, hf1⟩ := h1
    obtain ⟨C2, hx2, hf2⟩ := h2
    refine ⟨C1 + C2, ?_, fun y => ?_⟩
    · rw [hx1, hx2, ← map_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun idx _ => by simp [add_mul]
    · dsimp only
      rw [hf1 y, hf2 y, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun idx _ => by simp [add_mul]
  have hasRep_sub {x1 x2 : L} {f1 f2 : State K → K}
      (h1 : HasRep x1 f1) (h2 : HasRep x2 f2) :
      HasRep (x1 - x2) (fun y => f1 y - f2 y) := by
    obtain ⟨C1, hx1, hf1⟩ := h1
    obtain ⟨C2, hx2, hf2⟩ := h2
    refine ⟨C1 - C2, ?_, fun y => ?_⟩
    · rw [hx1, hx2, ← map_sub, ← Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun idx _ => by simp [sub_mul]
    · dsimp only
      rw [hf1 y, hf2 y, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun idx _ => by simp [sub_mul]
  have hasRep_neg {x : L} {fn : State K → K} (h1 : HasRep x fn) :
      HasRep (-x) (fun y => -fn y) := by
    simpa only [zero_sub] using hasRep_sub hasRep_zero h1
  have hasRep_sum {ι : Type} (s : Finset ι) (x : ι → L) (fn : ι → State K → K)
      (h : ∀ i ∈ s, HasRep (x i) (fn i)) :
      HasRep (∑ i ∈ s, x i) (fun y => ∑ i ∈ s, fn i y) := by
    induction s using Finset.induction_on with
    | empty => simpa using hasRep_zero
    | insert b s hb ih =>
      simp only [Finset.sum_insert hb]
      exact hasRep_add (h b (Finset.mem_insert_self b s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
  have hasRep_smul_poly {x : L} {fn : State K → K} (Q : R[X]) (h1 : HasRep x fn) :
      HasRep (e Q * x) (fun y => p0 Q * fn y) := by
    obtain ⟨C, hx, hf⟩ := h1
    refine ⟨fun idx => Q * C idx, ?_, fun y => ?_⟩
    · rw [hx, ← map_mul, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun idx _ => by ring
    · dsimp only
      rw [hf y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun idx _ => by rw [map_mul, mul_assoc]
  have hasRep_congr {x1 x2 : L} {f1 f2 : State K → K}
      (hx : x1 = x2) (hf : ∀ y, f1 y = f2 y) (h1 : HasRep x1 f1) : HasRep x2 f2 := by
    obtain ⟨C, hC1, hC2⟩ := h1
    exact ⟨C, hx ▸ hC1, fun y => (hf y).symm.trans (hC2 y)⟩
  have hasRep_of_InJ3 {X : R[X]} (hX : InJ3 a g X) : HasRep (e X) (fun _ => 0) := by
    obtain ⟨c, rfl, hc⟩ := hX
    have hp0_Iag (Q : R[X]) (hQ : InIag a g Q) : p0 Q = 0 := by
      obtain ⟨c1, d1, rfl⟩ := hQ
      simp only [map_add, map_sum, map_mul, p0, show ∀ i, eval₂RingHom p t (a i) = 0 from hz,
        send_C, hg, mul_zero, Finset.sum_const_zero, add_zero]
    exact ⟨c, rfl, fun y => (Finset.sum_eq_zero fun idx _ => by rw [hp0_Iag (c idx) (hc idx), zero_mul]).symm⟩
  have hasRep_eq {x : L} {f1 f2 : State K → K}
      (h1 : HasRep x f1) (h2 : HasRep x f2) : f1 z = f2 z := by
    obtain ⟨C1, hx1, hf1⟩ := h1
    obtain ⟨C2, hx2, hf2⟩ := h2
    have hker : e (∑ idx : At, (C1 idx - C2 idx) * v idx) = 0 := by
      have hsub : (∑ idx : At, (C1 idx - C2 idx) * v idx) =
          (∑ idx : At, C1 idx * v idx) - (∑ idx : At, C2 idx * v idx) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun idx _ => sub_mul _ _ _
      rw [hsub, map_sub, ← hx1, ← hx2, sub_self]
    have hrep : Rep p0 v z (∑ idx : At, (C1 idx - C2 idx) * v idx)
        (∑ idx : At, p0 (C1 idx - C2 idx) * z idx) :=
      Rep.sum fun idx => (Rep.base idx).smul (C1 idx - C2 idx)
    have h0 := hrep.zero hw hker
    rw [hf1 z, hf2 z]
    have hdiff : (∑ idx : At, p0 (C1 idx) * z idx) - (∑ idx : At, p0 (C2 idx) * z idx) = 0 := by
      rw [← Finset.sum_sub_distrib]
      convert h0 using 1
      exact Finset.sum_congr rfl fun idx _ => by rw [map_sub, sub_mul]
    exact sub_eq_zero.mp hdiff
  have hasRep_step_base (h : H) (Q : R[X]) (idx : At) :
      HasRep (e (Q * Mixed.step B T h v idx)) (fun y => p0 Q * Mixed.step B0 T0 h y idx) := by
    rcases idx with ⟨_ | _, i, j⟩
    · have h1 := hasRep_single (Q * axial B i) (false, h, j)
      have h2 := hasRep_single (Q * T i (nxt h)) (true, prv h, j)
      have h3 := hasRep_single (Q * T i (prv h)) (true, nxt h, j)
      have h4 := hasRep_single (Q * B (nxt h) j) (false, i, prv h)
      have h5 := hasRep_single (Q * B (prv h) j) (false, i, nxt h)
      refine hasRep_congr ?_ ?_ (hasRep_add (hasRep_add h1 (hasRep_sub h2 h3)) (hasRep_sub h4 h5))
      · simp only [← map_add, ← map_sub, Mixed.step, Mixed.change, transport]; congr 1; ring
      · intro y
        simp only [Mixed.step, Mixed.change, transport, map_mul, B0, T0, atBlock, axial, map_sub, p0]
        ring
    · have h1 := hasRep_single (Q * B (nxt h) i) (true, prv h, j)
      have h2 := hasRep_single (Q * B (prv h) i) (true, nxt h, j)
      have h3 := hasRep_single (Q * B (nxt h) j) (true, i, prv h)
      have h4 := hasRep_single (Q * B (prv h) j) (true, i, nxt h)
      refine hasRep_congr ?_ ?_ (hasRep_add (hasRep_sub h1 h2) (hasRep_sub h3 h4))
      · simp only [← map_add, ← map_sub, Mixed.step, transport]; congr 1; ring
      · intro y
        simp only [Mixed.step, transport, map_mul, B0, atBlock, p0]; ring
  have hasRep_deriv (h : H) {x : L} {fn : State K → K} (h1 : HasRep x fn) :
      HasRep (D h x) (fun y => fn (Mixed.step B0 T0 h y)) := by
    obtain ⟨C, hx, hf⟩ := h1
    have hterm (idx : At) :
        HasRep (D h (e (C idx * v idx))) (fun y => p0 (C idx) * Mixed.step B0 T0 h y idx) := by
      obtain ⟨dC, hdC_eq, hdC_zero⟩ := hfixed h (C idx)
      have hpart1 : HasRep (e (dC * v idx)) (fun _ => 0) :=
        hasRep_congr rfl (fun y => by rw [hdC_zero, zero_mul]) (hasRep_single dC idx)
      have hpart2 := hasRep_step_base h (C idx) idx
      refine hasRep_congr ?_ (fun y => zero_add _) (hasRep_add hpart1 hpart2)
      rw [e.map_mul, e.map_mul, e.map_mul, Derivation.leibniz, hdC_eq, hv_step h idx,
        smul_eq_mul, smul_eq_mul]
      ring
    refine hasRep_congr ?_ (fun y => (hf (Mixed.step B0 T0 h y)).symm)
      (hasRep_sum Finset.univ (fun idx => D h (e (C idx * v idx)))
        (fun idx y => p0 (C idx) * Mixed.step B0 T0 h y idx) fun idx _ => hterm idx)
    rw [hx, map_sum, map_sum]
  -- Useful identities for differentiating `F₀ = test B a`, `F₁`, and `F₂`.
  have hDu (h : H) : D h u = e (a h) := (hEv.along h).2
  have hDa (h i : H) : D h (e (a i)) = e (axial B i * a h + Mixed.change T h i w) := by
    have hm := hEv.motion h i
    simp only [e, a, B, T, w, atAxis, atBlock, axial, Mixed.change, Function.comp_apply,
      map_add, map_sub, map_mul, send_C] at hm ⊢
    exact hm
  have hBsum_deriv (i j : H) : (B i j + B j i).derivative = 0 := by
    have hsum : B i j + B j i = Polynomial.C (P (f i) (g j) + P (f j) (g i)) := by
      simp only [B, crossBlock, Mixed.pulse, map_add]
      rw [hP (g j) (g i)]
      simp only [map_neg]
      ring
    rw [hsum, Polynomial.derivative_C]
  have hB_deriv_skew (i j : H) : (B i j).derivative = -(B j i).derivative := by
    have h0 := hBsum_deriv i j
    rw [Polynomial.derivative_add] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hskew_zero_L : e (∑ i : H, ∑ j : H, (B i j).derivative * a i * a j) = 0 := by
    have hdiag (i j : H) : e (B i j).derivative + e (B j i).derivative = 0 := by
      rw [← map_add, hB_deriv_skew i j, neg_add_cancel, map_zero]
    have h2 : (2 : L) * e (∑ i : H, ∑ j : H, (B i j).derivative * a i * a j) = 0 := by
      simp only [Fin.sum_univ_three, map_add, map_mul]
      linear_combination
        e (a 0) * e (a 0) * hdiag 0 0 +
        e (a 1) * e (a 1) * hdiag 1 1 +
        e (a 2) * e (a 2) * hdiag 2 2 +
        2 * e (a 0) * e (a 1) * hdiag 0 1 +
        2 * e (a 0) * e (a 2) * hdiag 0 2 +
        2 * e (a 1) * e (a 2) * hdiag 1 2
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hF0_test : test B a = ∑ i : H, ∑ j : H, B i j * a i * a j := by
    simp only [test, pairing, Fin.sum_univ_three]
    ring
  -- Step 0: `e (test B a)` has `HasRep` with `G0Lin T0`.
  have hF0 : HasRep (e (test B a)) (G0Lin T0) := by
    have hsc := Mixed.scalar hd.live hEv.orthogonal hEv.column hEv.motion
    have hsc_e : e (test B a) = -∑ i : H, ∑ j : H, e (T j i * v (false, i, j)) := by
      have h1 : e (pairing a (response B T a w)) = 0 := by
        simpa only [e, a, B, T, w, atAxis, atBlock, pairing, response, Function.comp_apply,
          map_add, map_mul, send_C] using hsc
      have h2 : pairing a (response B T a w) = test B a + ∑ i : H, ∑ j : H, T j i * v (false, i, j) := by
        simp only [test, pairing, response, v, products, Fin.sum_univ_three]
        ring
      rw [h2, map_add, map_sum] at h1
      simp only [map_sum] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hsum := hasRep_neg (hasRep_sum Finset.univ
      (fun i : H => ∑ j : H, e (T j i * v (false, i, j)))
      (fun i y => ∑ j : H, p0 (T j i) * y (false, i, j))
      (fun i _ => hasRep_sum Finset.univ
        (fun j : H => e (T j i * v (false, i, j)))
        (fun j y => p0 (T j i) * y (false, i, j))
        (fun j _ => hasRep_single (T j i) (false, i, j))))
    refine hasRep_congr hsc_e.symm (fun y => ?_) hsum
    simp only [G0Lin, T0, atBlock, p0]
  -- Step 1: `F₁ := ∑ i j, (B i j + B j i) * axial B i * a j`, prove `HasRep (e (a h * F₁)) (R1Lin B0 T0 h)`.
  let F1 : R[X] := ∑ i : H, ∑ j : H, (B i j + B j i) * axial B i * a j
  have hF1 (h : H) : HasRep (e (a h * F1)) (R1Lin B0 T0 h) := by
    have hDF0 := hasRep_deriv h hF0
    have hE1_rep : HasRep
        (∑ i : H, ∑ j : H, e ((B i j + B j i) *
          (T j (nxt h) * v (false, i, prv h) - T j (prv h) * v (false, i, nxt h))))
        (E1Lin B0 T0 h) := by
      refine hasRep_sum Finset.univ _ _ fun i _ => hasRep_sum Finset.univ _ _ fun j _ => ?_
      have hs1 := hasRep_single ((B i j + B j i) * T j (nxt h)) (false, i, prv h)
      have hs2 := hasRep_single ((B i j + B j i) * T j (prv h)) (false, i, nxt h)
      refine hasRep_congr ?_ (fun y => ?_) (hasRep_sub hs1 hs2)
      · rw [← map_sub]; congr 1; ring
      · simp only [map_mul, map_add, B0, T0, atBlock, p0]; ring
    let J1 : R[X] := ∑ i : H, ∑ j : H, a i * a j * deltaPoly P f g h (B i j)
    have hJ1 : InJ3 a g J1 :=
      InJ3.sum Finset.univ _ fun i _ => InJ3.sum Finset.univ _ fun j _ =>
        InJ3.of_Iag_Iag_Ig (InIag.of_a a g i) (InIag.of_a a g j) (deltaPoly_mem_Ig P f g h (B i j))
    have hDF0_eq : D h (e (test B a)) =
        e (a h * F1) +
        (∑ i : H, ∑ j : H, e ((B i j + B j i) *
          (T j (nxt h) * v (false, i, prv h) - T j (prv h) * v (false, i, nxt h)))) +
        e J1 := by
      rw [hF0_test, map_sum, map_sum]
      simp only [map_sum]
      have hterm (i j : H) : D h (e (B i j * a i * a j)) =
          e (a h) * e ((B i j).derivative * a i * a j) +
          e (a i * a j * deltaPoly P f g h (B i j)) +
          e (B i j * (axial B i * a h + Mixed.change T h i w) * a j) +
          e (B i j * a i * (axial B j * a h + Mixed.change T h j w)) := by
        rw [e.map_mul, e.map_mul, Derivation.leibniz, Derivation.leibniz,
          deriv_eval₂_poly h (hDu h) (hD h) (B i j), hDa h i, hDa h j]
        simp only [smul_eq_mul, map_add, map_mul]
        ring
      simp_rw [hterm, Finset.sum_add_distrib]
      have hzero : ∑ i : H, ∑ j : H, e (a h) * e ((B i j).derivative * a i * a j) = 0 := by
        simp_rw [← Finset.mul_sum, ← map_sum, hskew_zero_L, mul_zero]
      rw [hzero, zero_add]
      have hcomb : (∑ i : H, ∑ j : H, e (B i j * (axial B i * a h + Mixed.change T h i w) * a j)) +
          (∑ i : H, ∑ j : H, e (B i j * a i * (axial B j * a h + Mixed.change T h j w))) =
          e (a h * F1) + ∑ i : H, ∑ j : H, e ((B i j + B j i) *
            (T j (nxt h) * v (false, i, prv h) - T j (prv h) * v (false, i, nxt h))) := by
        have hs1 : (∑ i : H, ∑ j : H, e (B i j * (axial B i * a h + Mixed.change T h i w) * a j)) =
            ∑ i : H, ∑ j : H, e (B j i * (axial B j * a h + Mixed.change T h j w) * a i) :=
          Finset.sum_comm
        rw [hs1, ← Finset.sum_add_distrib]
        have hmid : (∑ i : H, ((∑ j : H, e (B j i * (axial B j * a h + Mixed.change T h j w) * a i)) +
            ∑ j : H, e (B i j * a i * (axial B j * a h + Mixed.change T h j w)))) =
            ∑ i : H, ∑ j : H, (e (a h * ((B i j + B j i) * axial B j * a i)) +
              e ((B i j + B j i) * (T j (nxt h) * v (false, i, prv h) - T j (prv h) * v (false, i, nxt h)))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [← map_add, Mixed.change, v, products]
          congr 1; ring
        rw [hmid]
        simp_rw [Finset.sum_add_distrib]
        congr 1
        simp only [F1, Finset.mul_sum, map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1; ring
      simp only [J1, map_sum] at hcomb ⊢
      linear_combination hcomb
    refine hasRep_congr ?_ (fun y => ?_) (hasRep_sub (hasRep_sub hDF0 hE1_rep) (hasRep_of_InJ3 hJ1))
    · linear_combination hDF0_eq
    · simp only [R1Lin, sub_zero]
  -- Step 2: `F₂ := ∑ i j, (B i j + B j i) * ((axial B i).derivative * a j + axial B i * axial B j)`.
  let F2 : R[X] := ∑ i : H, ∑ j : H,
    (B i j + B j i) * ((axial B i).derivative * a j + axial B i * axial B j)
  have hF2 (h k : H) : HasRep (e (a h * a k * F2)) (R2Lin B0 T0 h k) := by
    have hDF1 := hasRep_deriv k (hF1 h)
    have hax_R1 : HasRep (e (axial B h) * e (a k * F1)) (fun y => axial B0 h * R1Lin B0 T0 k y) := by
      refine hasRep_congr rfl (fun y => ?_) (hasRep_smul_poly (axial B h) (hF1 k))
      simp only [axial, map_sub]; rfl
    have haE2_rep : HasRep
        (∑ i : H, ∑ j : H, e ((B i j + B j i) * axial B i *
          (T j (nxt k) * v (false, h, prv k) - T j (prv k) * v (false, h, nxt k))))
        (aE2Lin B0 T0 h k) := by
      refine hasRep_sum Finset.univ _ _ fun i _ => hasRep_sum Finset.univ _ _ fun j _ => ?_
      have hs1 := hasRep_single ((B i j + B j i) * axial B i * T j (nxt k)) (false, h, prv k)
      have hs2 := hasRep_single ((B i j + B j i) * axial B i * T j (prv k)) (false, h, nxt k)
      refine hasRep_congr ?_ (fun y => ?_) (hasRep_sub hs1 hs2)
      · rw [← map_sub]; congr 1; ring
      · simp only [map_mul, map_add, axial, map_sub, B0, T0, atBlock, p0]; ring
    have hchF1_rep : HasRep
        (∑ i : H, e ((∑ j : H, (B i j + B j i) * axial B j) *
          (T h (nxt k) * v (false, i, prv k) - T h (prv k) * v (false, i, nxt k))))
        (chF1Lin B0 T0 h k) := by
      refine hasRep_sum Finset.univ _ _ fun i _ => ?_
      have hs1 := hasRep_single ((∑ j : H, (B i j + B j i) * axial B j) * T h (nxt k)) (false, i, prv k)
      have hs2 := hasRep_single ((∑ j : H, (B i j + B j i) * axial B j) * T h (prv k)) (false, i, nxt k)
      refine hasRep_congr ?_ (fun y => ?_) (hasRep_sub hs1 hs2)
      · rw [← map_sub]; congr 1; ring
      · simp only [map_mul, map_sum, map_add, axial, map_sub, B0, T0, atBlock, p0]; ring
    let J2 : R[X] := ∑ i : H, ∑ j : H,
      (axial B i * (a h * a j * deltaPoly P f g k (B i j + B j i)) +
       (B i j + B j i) * (a h * a j * deltaPoly P f g k (axial B i)))
    have hJ2 : InJ3 a g J2 :=
      InJ3.sum Finset.univ _ fun i _ => InJ3.sum Finset.univ _ fun j _ =>
        (InJ3.mul_left _ (InJ3.of_Iag_Iag_Ig (InIag.of_a a g h) (InIag.of_a a g j)
          (deltaPoly_mem_Ig P f g k (B i j + B j i)))).add
        (InJ3.mul_left _ (InJ3.of_Iag_Iag_Ig (InIag.of_a a g h) (InIag.of_a a g j)
          (deltaPoly_mem_Ig P f g k (axial B i))))
    have hDF1_eq : D k (e (a h * F1)) =
        e (a h * a k * F2) +
        e (axial B h) * e (a k * F1) +
        (∑ i : H, ∑ j : H, e ((B i j + B j i) * axial B i *
          (T j (nxt k) * v (false, h, prv k) - T j (prv k) * v (false, h, nxt k)))) +
        (∑ i : H, e ((∑ j : H, (B i j + B j i) * axial B j) *
          (T h (nxt k) * v (false, i, prv k) - T h (prv k) * v (false, i, nxt k)))) +
        e J2 := by
      rw [e.map_mul, Derivation.leibniz, hDa k h, smul_eq_mul, smul_eq_mul]
      have hch_eq : e (Mixed.change T k h w) * e F1 =
          ∑ i : H, e ((∑ j : H, (B i j + B j i) * axial B j) *
            (T h (nxt k) * v (false, i, prv k) - T h (prv k) * v (false, i, nxt k))) := by
        have hF1_swap : F1 = ∑ i : H, (∑ j : H, (B i j + B j i) * axial B j) * a i := by
          simp only [F1, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hF1_swap, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← map_mul]; congr 1
        simp only [Mixed.change, v, products]; ring
      have hD_F1 : e (a h) * D k (e F1) =
          e (a h * a k * F2) +
          (∑ i : H, ∑ j : H, e ((B i j + B j i) * axial B i *
            (T j (nxt k) * v (false, h, prv k) - T j (prv k) * v (false, h, nxt k)))) +
          e J2 := by
        simp only [F1, map_sum, Finset.mul_sum]
        have hterm (i j : H) : e (a h) * D k (e ((B i j + B j i) * axial B i * a j)) =
            e (a h * a k * ((B i j + B j i) * ((axial B i).derivative * a j + axial B i * axial B j))) +
            e ((B i j + B j i) * axial B i *
              (T j (nxt k) * v (false, h, prv k) - T j (prv k) * v (false, h, nxt k))) +
            e (axial B i * (a h * a j * deltaPoly P f g k (B i j + B j i)) +
              (B i j + B j i) * (a h * a j * deltaPoly P f g k (axial B i))) := by
          rw [e.map_mul, e.map_mul, Derivation.leibniz, Derivation.leibniz,
            deriv_eval₂_poly k (hDu k) (hD k) (B i j + B j i), hBsum_deriv i j,
            deriv_eval₂_poly k (hDu k) (hD k) (axial B i), hDa k j]
          simp only [smul_eq_mul, map_zero, mul_zero, zero_add, map_add, map_sub, map_mul,
            Mixed.change, v, products]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [F2, J2, Finset.mul_sum, map_sum]
      simp only [map_add, map_mul] at hch_eq hD_F1 ⊢
      linear_combination hch_eq + hD_F1
    refine hasRep_congr ?_ (fun y => ?_)
      (hasRep_sub (hasRep_sub (hasRep_sub (hasRep_sub hDF1 hax_R1) haE2_rep) hchF1_rep) (hasRep_of_InJ3 hJ2))
    · linear_combination hDF1_eq
    · simp only [R2Lin, sub_zero]
  -- Step 3: `p0 F2 = 0` (from `hz` and `hax0`), differentiate once more to get `R3Ex`!
  have hp0_F2 : p0 F2 = 0 := by
    simp only [F2, map_sum, map_mul, map_add]
    have hterm (i j : H) : (p0 (B i j) + p0 (B j i)) * (p0 (axial B i).derivative * p0 (a j) +
        p0 (axial B i) * p0 (axial B j)) =
        (B0 i j + B0 j i) * axial B0 i * axial B0 j := by
      have haj : p0 (a j) = 0 := hz j
      have hax (m : H) : p0 (axial B m) = axial B0 m := by
        simp only [axial, map_sub]; rfl
      simp only [haj, mul_zero, zero_add, hax, B0, atBlock, p0]
      ring
    simp_rw [hterm]
    have h2test : (∑ i : H, ∑ j : H, (B0 i j + B0 j i) * axial B0 i * axial B0 j) =
        2 * test B0 (axial B0) := by
      simp only [test, pairing, Fin.sum_univ_three]; ring
    rw [h2test, hax0, mul_zero]
  have hF3 (h k l : H) : HasRep (e (a h * a k * a l * F2.derivative)) (R3Ex B0 T0 h k l) := by
    have hDF2 := hasRep_deriv l (hF2 h k)
    have hax_h : HasRep (e (axial B h) * e (a l * a k * F2))
        (fun y => axial B0 h * R2Lin B0 T0 l k y) := by
      refine hasRep_congr rfl (fun y => ?_) (hasRep_smul_poly (axial B h) (hF2 l k))
      simp only [axial, map_sub]; rfl
    have hax_k : HasRep (e (axial B k) * e (a h * a l * F2))
        (fun y => axial B0 k * R2Lin B0 T0 h l y) := by
      refine hasRep_congr rfl (fun y => ?_) (hasRep_smul_poly (axial B k) (hF2 h l))
      simp only [axial, map_sub]; rfl
    have hF2_ch (m r : H) : HasRep (e (Mixed.change T l m w * a r * F2)) (fun _ => 0) := by
      have hs1 := hasRep_single (F2 * T m (nxt l)) (false, r, prv l)
      have hs2 := hasRep_single (F2 * T m (prv l)) (false, r, nxt l)
      refine hasRep_congr ?_ (fun y => ?_) (hasRep_sub hs1 hs2)
      · rw [← map_sub]; congr 1; simp only [Mixed.change, v, products]; ring
      · simp only [map_mul, hp0_F2, zero_mul, sub_self]
    have hJ3 : InJ3 a g (a h * a k * deltaPoly P f g l F2) :=
      InJ3.of_Iag_Iag_Ig (InIag.of_a a g h) (InIag.of_a a g k) (deltaPoly_mem_Ig P f g l F2)
    have hDF2_eq : D l (e (a h * a k * F2)) =
        e (a h * a k * a l * F2.derivative) +
        e (axial B h) * e (a l * a k * F2) +
        e (axial B k) * e (a h * a l * F2) +
        e (Mixed.change T l h w * a k * F2) +
        e (Mixed.change T l k w * a h * F2) +
        e (a h * a k * deltaPoly P f g l F2) := by
      rw [e.map_mul, e.map_mul, Derivation.leibniz, Derivation.leibniz,
        hDa l h, hDa l k, deriv_eval₂_poly l (hDu l) (hD l) F2]
      simp only [smul_eq_mul, map_add, map_mul]
      ring
    refine hasRep_congr ?_ (fun y => ?_)
      (hasRep_sub (hasRep_sub (hasRep_sub (hasRep_sub (hasRep_sub hDF2 hax_h) hax_k)
        (hF2_ch h k)) (hF2_ch k h)) (hasRep_of_InJ3 hJ3))
    · linear_combination hDF2_eq
    · simp only [R3Ex, sub_zero]
  refine ⟨z, hzne, hhid, fun h k l => ⟨?_, ?_⟩⟩
  · have h1 := hF3 h k l
    have h2 : HasRep (e (a h * a k * a l * F2.derivative)) (R3Ex B0 T0 k h l) :=
      hasRep_congr (by congr 1; ring) (fun _ => rfl) (hF3 k h l)
    exact hasRep_eq h1 h2
  · have h1 := hF3 h k l
    have h2 : HasRep (e (a h * a k * a l * F2.derivative)) (R3Ex B0 T0 h l k) :=
      hasRep_congr (by congr 1; ring) (fun _ => rfl) (hF3 h l k)
    exact hasRep_eq h1 h2

end WitnessR3

/-! ### 5. Exact Elementary Elimination for `B4c` (`T 1 0 = 0 ∧ T 1 2 = 0`) -/

section B4cElim

def B4c {K : Type} [CommRing K] : Block K := fun i j =>
  match i.val, j.val with
  | 0, 1 => 1 | 1, 2 => 1 | _, _ => 0

private lemma nxt_0 : nxt 0 = 1 := rfl
private lemma nxt_1 : nxt 1 = 2 := rfl
private lemma nxt_2 : nxt 2 = 0 := rfl
private lemma prv_0 : prv 0 = 2 := rfl
private lemma prv_1 : prv 1 = 0 := rfl
private lemma prv_2 : prv 2 = 1 := rfl

private lemma B4c_00 {K : Type} [CommRing K] : B4c (K := K) 0 0 = 0 := rfl
private lemma B4c_01 {K : Type} [CommRing K] : B4c (K := K) 0 1 = 1 := rfl
private lemma B4c_02 {K : Type} [CommRing K] : B4c (K := K) 0 2 = 0 := rfl
private lemma B4c_10 {K : Type} [CommRing K] : B4c (K := K) 1 0 = 0 := rfl
private lemma B4c_11 {K : Type} [CommRing K] : B4c (K := K) 1 1 = 0 := rfl
private lemma B4c_12 {K : Type} [CommRing K] : B4c (K := K) 1 2 = 1 := rfl
private lemma B4c_20 {K : Type} [CommRing K] : B4c (K := K) 2 0 = 0 := rfl
private lemma B4c_21 {K : Type} [CommRing K] : B4c (K := K) 2 1 = 0 := rfl
private lemma B4c_22 {K : Type} [CommRing K] : B4c (K := K) 2 2 = 0 := rfl

lemma test_axial_B4c {K : Type} [CommRing K] : test (B4c (K := K)) (axial (B4c (K := K))) = 0 := by
  simp only [test, pairing, axial, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
    B4c_00, B4c_01, B4c_02, B4c_10, B4c_11, B4c_12, B4c_20, B4c_21, B4c_22]
  ring

/-- If `z : State K` satisfies both `Hidden B4c T z` and `R3Symm B4c T z` with `T 1 0 ≠ 0 ∨ T 1 2 ≠ 0`,
then `z = 0`. -/
theorem hidden_B4c_R3_zero {K : Type} [Field K] [CharZero K] {T : Block K} {z : State K}
    (hT : T 1 0 ≠ 0 ∨ T 1 2 ≠ 0) (hh : Hidden B4c T z) (hr : R3Symm B4c T z) : z = 0 := by
  rcases hh with ⟨hsym, h0, h1, h2, h3⟩
  have h0' := h0
  have h1_0 := h1 0; have h1_2 := h1 2
  have h2_01 := h2 0 1; have h2_02 := h2 0 2; have h2_10 := h2 1 0; have h2_11 := h2 1 1
  have h3_010 := h3 0 1 0; have h3_012 := h3 0 1 2; have h3_020 := h3 0 2 0; have h3_022 := h3 0 2 2
  have h3_101 := h3 1 0 1; have h3_110 := h3 1 1 0; have h3_112 := h3 1 1 2
  have h3_120 := h3 1 2 0; have h3_121 := h3 1 2 1; have h3_122 := h3 1 2 2
  have h3_222 := h3 2 2 2
  have hr_200_002 : R3Ex B4c T 2 0 0 z - R3Ex B4c T 0 0 2 z = 0 :=
    sub_eq_zero.mpr ((hr 2 0 0).1.trans (hr 0 2 0).2)
  have hr_022_202 : R3Ex B4c T 0 2 2 z - R3Ex B4c T 2 0 2 z = 0 :=
    sub_eq_zero.mpr (hr 0 2 2).1
  have hr_220_202 : R3Ex B4c T 2 2 0 z - R3Ex B4c T 2 0 2 z = 0 :=
    sub_eq_zero.mpr (hr 2 2 0).2
  have hs10 : z (true, 1, 0) = z (true, 0, 1) := hsym 1 0
  have hs20 : z (true, 2, 0) = z (true, 0, 2) := hsym 2 0
  have hs21 : z (true, 2, 1) = z (true, 1, 2) := hsym 2 1
  simp only [see, Mixed.step, Mixed.change, transport, axial,
    nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
    B4c_00, B4c_01, B4c_02, B4c_10, B4c_11, B4c_12, B4c_20, B4c_21, B4c_22,
    hs10, hs20, hs21, zero_mul, mul_zero, one_mul, add_zero, zero_add,
    sub_zero, zero_sub] at h0' h1_0 h1_2 h2_01 h2_02 h2_10 h2_11 h3_010 h3_012 h3_020 h3_022 h3_101 h3_110 h3_112 h3_120 h3_121 h3_122 h3_222
  -- Step 1: `t02 = t22 = t00 = 0`.
  have ht02 : z (true, 0, 2) = 0 := by
    by_contra hne
    have hA : (3 * T 1 0 + 5 * T 1 2) * z (true, 0, 2) = 0 := by
      linear_combination 3 * h3_110 - 2 * h3_121 - 4 * h2_11
    have hB : 2 * T 1 2 * (3 * T 1 0 + 7 * T 1 2) * z (true, 0, 2) = 0 := by
      linear_combination -9 * T 1 0 * h3_101 + (3 * T 1 0 - 2 * T 1 2) * (h3_121 + 2 * h2_11)
    have hA' : 3 * T 1 0 + 5 * T 1 2 = 0 := (mul_eq_zero.mp hA).resolve_right hne
    have hB' : 2 * T 1 2 * (3 * T 1 0 + 7 * T 1 2) = 0 := (mul_eq_zero.mp hB).resolve_right hne
    have hT12 : T 1 2 = 0 := by
      have hsq : 4 * (T 1 2) ^ 2 = 0 := by linear_combination hB' - 2 * T 1 2 * hA'
      have hsq' : (T 1 2) ^ 2 = 0 := (mul_eq_zero.mp hsq).resolve_left (by norm_num)
      exact sq_eq_zero_iff.mp hsq'
    have hT10 : T 1 0 = 0 := by
      have h30 : 3 * T 1 0 = 0 := by linear_combination hA' - 5 * hT12
      exact (mul_eq_zero.mp h30).resolve_left (by norm_num)
    exact hT.elim (fun h => h hT10) (fun h => h hT12)
  have ht22 : z (true, 2, 2) = 0 := by
    by_contra hne
    have h1 : 6 * T 1 0 * z (true, 2, 2) = 0 := by linear_combination h3_110 - (T 1 0 - 3 * T 1 2) * ht02
    have h2 : (3 * T 1 0 - 2 * T 1 2) * z (true, 2, 2) = 0 := by linear_combination h3_101 + 3 * T 1 2 * ht02
    have hT10 : T 1 0 = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)).resolve_left (by norm_num)
    have hT12 : T 1 2 = 0 := by
      have hc : 3 * T 1 0 - 2 * T 1 2 = 0 := (mul_eq_zero.mp h2).resolve_right hne
      have h20 : (-2 : K) * T 1 2 = 0 := by linear_combination hc - 3 * hT10
      exact (mul_eq_zero.mp h20).resolve_left (by norm_num)
    exact hT.elim (fun h => h hT10) (fun h => h hT12)
  have ht00 : z (true, 0, 0) = 0 := by
    by_contra hne
    have h1 : (-T 1 2) * z (true, 0, 0) = 0 := by
      linear_combination h2_11 - (T 1 0 - 3 * T 1 2) * ht02 - 3 * T 1 0 * ht22
    have h2 : (-T 1 0 + 3 * T 1 2) * z (true, 0, 0) = 0 := by
      linear_combination h3_112 + 6 * T 1 0 * ht02
    have hT12 : T 1 2 = 0 := neg_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hne)
    have hT10 : T 1 0 = 0 := by
      have hc : -T 1 0 + 3 * T 1 2 = 0 := (mul_eq_zero.mp h2).resolve_right hne
      linear_combination -hc + 3 * hT12
    exact hT.elim (fun h => h hT10) (fun h => h hT12)
  simp only [ht02, ht22, ht00] at h1_0 h1_2 h2_01 h2_02 h2_10 h3_010 h3_012 h3_020 h3_022 h3_120 h3_122 h3_222
  -- Step 2: `t01 = t12 = 0`.
  have ht01 : z (true, 0, 1) = 0 := by
    by_contra hne
    have h1 : (5 * T 1 0 + 3 * T 1 2) * z (true, 0, 1) = 0 := by
      linear_combination h3_122 - h3_120
    have h2 : (T 1 0 - T 1 2) * z (true, 0, 1) = 0 := by
      linear_combination h3_012 - h3_010
    have hc1 : 5 * T 1 0 + 3 * T 1 2 = 0 := (mul_eq_zero.mp h1).resolve_right hne
    have hc2 : T 1 0 - T 1 2 = 0 := (mul_eq_zero.mp h2).resolve_right hne
    have hT10 : T 1 0 = 0 := by
      have h8 : (8 : K) * T 1 0 = 0 := by linear_combination hc1 + 3 * hc2
      exact (mul_eq_zero.mp h8).resolve_left (by norm_num)
    have hT12 : T 1 2 = 0 := by linear_combination -hc2 + hT10
    exact hT.elim (fun h => h hT10) (fun h => h hT12)
  have ht12 : z (true, 1, 2) = 0 := by
    by_contra hne
    have h1 : (-3 * T 1 0) * z (true, 1, 2) = 0 := by
      linear_combination h3_120 + 2 * T 1 2 * ht01
    have h2 : (2 * T 1 2) * z (true, 1, 2) = 0 := by
      linear_combination h3_010 + T 1 2 * ht01
    have hT10 : T 1 0 = 0 := by
      have hc : -3 * T 1 0 = 0 := (mul_eq_zero.mp h1).resolve_right hne
      exact (mul_eq_zero.mp hc).resolve_left (by norm_num)
    have hT12 : T 1 2 = 0 := by
      have hc : 2 * T 1 2 = 0 := (mul_eq_zero.mp h2).resolve_right hne
      exact (mul_eq_zero.mp hc).resolve_left (by norm_num)
    exact hT.elim (fun h => h hT10) (fun h => h hT12)
  simp only [ht01, ht12] at h1_0 h1_2 h2_01 h2_02 h2_10 h3_020 h3_022 h3_222
  -- Step 3: `f00 = f20 = t11 = 0`.
  have hf00 : z (false, 0, 0) = 0 := by
    linear_combination -h3_020
  have hT12_t11 : T 1 2 * z (true, 1, 1) = 0 := by
    have h2t : (-2 : K) * (T 1 2 * z (true, 1, 1)) = 0 := by
      linear_combination h2_02 - hf00
    exact (mul_eq_zero.mp h2t).resolve_left (by norm_num)
  have hf20 : z (false, 2, 0) = 0 := by
    linear_combination -h3_022 - 4 * hT12_t11
  have hT10_t11 : T 1 0 * z (true, 1, 1) = 0 := by
    have h6t : (6 : K) * (T 1 0 * z (true, 1, 1)) = 0 := by
      linear_combination h3_222 - h1_2 + 2 * hf20
    exact (mul_eq_zero.mp h6t).resolve_left (by norm_num)
  have ht11 : z (true, 1, 1) = 0 := by
    rcases hT with h10 | h12
    · exact (mul_eq_zero.mp hT10_t11).resolve_left h10
    · exact (mul_eq_zero.mp hT12_t11).resolve_left h12
  simp only [hf00, hf20, ht11] at h1_0 h1_2 h2_01 h2_10
  -- Step 4: `f10 = f12 = f11 = f22 = f02 = 0`.
  have hf10 : z (false, 1, 0) = 0 := by linear_combination h2_01
  have hf12 : z (false, 1, 2) = 0 := by
    have h2f : (-2 : K) * z (false, 1, 2) = 0 := by linear_combination h2_10
    exact (mul_eq_zero.mp h2f).resolve_left (by norm_num)
  have hf11 : z (false, 1, 1) = 0 := by
    have h2f : (2 : K) * z (false, 1, 1) = 0 := by linear_combination h0' + h1_2 - hf00
    exact (mul_eq_zero.mp h2f).resolve_left (by norm_num)
  have hf22 : z (false, 2, 2) = 0 := by linear_combination h0' - hf00 - hf11
  have hf02 : z (false, 0, 2) = 0 := by linear_combination -h1_0 + hf22
  -- Step 5: `f01 = f21 = 0` from `R3Symm`!
  simp only [R3Ex, R2Lin, R1Lin, G0Lin, E1Lin, aE2Lin, chF1Lin, Mixed.step, Mixed.change, transport,
    axial, nxt_0, nxt_1, nxt_2, prv_0, prv_1, prv_2,
    B4c_00, B4c_01, B4c_02, B4c_10, B4c_11, B4c_12, B4c_20, B4c_21, B4c_22,
    Fin.sum_univ_three, hs10, hs20, hs21, ht00, ht01, ht02, ht11, ht12, ht22,
    hf00, hf02, hf10, hf11, hf12, hf20, hf22, zero_mul, mul_zero, one_mul,
    add_zero, zero_add, sub_zero, zero_sub, neg_zero] at hr_200_002 hr_022_202 hr_220_202
  have hf01 : z (false, 0, 1) = 0 := by
    by_cases h10 : T 1 0 = 0
    · have h12 : T 1 2 ≠ 0 := hT.resolve_left (not_not.mpr h10)
      have h3f : (-3 * T 1 2) * z (false, 0, 1) = 0 := by
        linear_combination hr_200_002 + (4 * z (false, 0, 1) - z (false, 2, 1)) * h10
      exact (mul_eq_zero.mp h3f).resolve_left (mul_ne_zero (by norm_num) h12)
    · have hdiff : z (false, 0, 1) - z (false, 2, 1) = 0 := by
        have h2d : (2 * T 1 0) * (z (false, 0, 1) - z (false, 2, 1)) = 0 := by
          linear_combination hr_220_202
        exact (mul_eq_zero.mp h2d).resolve_left (mul_ne_zero (by norm_num) h10)
      have h6f : (-6 * T 1 0) * z (false, 0, 1) = 0 := by
        linear_combination 3 * hr_022_202 - hr_200_002 + (2 * T 1 0 - 3 * T 1 2) * hdiff
      exact (mul_eq_zero.mp h6f).resolve_left (mul_ne_zero (by norm_num) h10)
  have hf21 : z (false, 2, 1) = 0 := by
    by_cases h10 : T 1 0 = 0
    · have h12 : T 1 2 ≠ 0 := hT.resolve_left (not_not.mpr h10)
      have h1f : (-T 1 2) * z (false, 2, 1) = 0 := by
        linear_combination hr_022_202 + (4 * z (false, 0, 1) - z (false, 2, 1)) * h10
      exact (mul_eq_zero.mp h1f).resolve_left (neg_ne_zero.mpr h12)
    · have h2f : (-2 * T 1 0) * z (false, 2, 1) = 0 := by
        linear_combination hr_220_202 - 2 * T 1 0 * hf01
      exact (mul_eq_zero.mp h2f).resolve_left (mul_ne_zero (by norm_num) h10)
  funext ⟨b, i, j⟩
  cases b <;> fin_cases i <;> fin_cases j <;>
    first
    | exact hf00 | exact hf01 | exact hf02 | exact hf10 | exact hf11 | exact hf12
    | exact hf20 | exact hf21 | exact hf22
    | exact ht00 | exact ht01 | exact ht02 | exact ht11 | exact ht12 | exact ht22
    | exact hs10.trans ht01 | exact hs20.trans ht02 | exact hs21.trans ht12

/-- Complete Subcase 4c corollary: if `G ∈ GL₃(K)` conjugates `B₀` to `B4c` and there exists a
nonzero `z` with `Hidden B₀ T₀ z ∧ R3Symm B₀ T₀ z`, then `conjT G T₀ 1 0 = 0 ∧ conjT G T₀ 1 2 = 0`. -/
theorem B4c_covariant_zero {K : Type} [Field K] [CharZero K] {G B0 T0 : Block K} {z : State K}
    (hG : det3 G ≠ 0) (hB : conjB G B0 = B4c) (hz : z ≠ 0)
    (hh : Hidden B0 T0 z) (hr : R3Symm B0 T0 z) :
    conjT G T0 1 0 = 0 ∧ conjT G T0 1 2 = 0 := by
  by_contra hnot
  push Not at hnot
  have hT : conjT G T0 1 0 ≠ 0 ∨ conjT G T0 1 2 ≠ 0 := by
    by_cases h10 : conjT G T0 1 0 = 0
    · exact Or.inr (hnot h10)
    · exact Or.inl h10
  have hh' : Hidden B4c (conjT G T0) (conjState G z) := by
    rw [← hB]; exact Hidden_conj G B0 T0 hh
  have hr' : R3Symm B4c (conjT G T0) (conjState G z) := by
    rw [← hB]; exact R3Symm_conj G B0 T0 hr
  exact conjState_ne_zero hG hz (hidden_B4c_R3_zero hT hh' hr')

end B4cElim

end Gromov.CurvedNonlinear.MovingM2R3
end
