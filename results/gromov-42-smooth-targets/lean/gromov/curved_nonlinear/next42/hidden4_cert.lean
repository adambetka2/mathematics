module

public import gromov.curved_nonlinear.next42.statement
public import gromov.curved.mixed.alternative
public import gromov.curved.coupled.reduction

@[expose] public section

/-! # Depth-4 Packed-State Kernel Certificate for `(B1b, Cs5)`

Self-contained kernel-verified (`decide`, zero `native_decide`) elimination of `Hidden4`
for the normal form `B1b = [[1, 1, 0], [-1, 0, 0], [0, 0, 1]]` and the 5-dimensional
traceless subspace `Cs5 = [H02, H12, E01, E02, E20] ⊂ sl₃` (complementary to the
3-dimensional gauge subspace at `B1b`).

Also provides the depth-4 extensions of `Mixed.blind`, `Mixed.stationary_witness`,
scaling (`Hidden4.scale`, `Hidden4.scaleFalse`), and valuation-ring descent (`Hidden4.down`). -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Next42.Hidden4Cert

open Gromov.Curved.Conormal
open Mixed Coupled
open Gromov.Curved.Conormal.Pencil (Red)
open IsLocalRing

/-! ### 1. Depth-4 Witness, Scaling, and Valuation Descent -/

section Depth4Basic

variable {R K L : Type} [CommRing R] [Field K] [Field L]
    {p : R →+* K} {φ : R →+* L} {t : K} {u : L}
    {f g : H → R} {P : R → R → R} {B T : Block R}

lemma blind4 [CharZero L] {D : H → Derivation ℚ L L} {a w : H → R}
    (hl : RingHom.ker φ ≤ RingHom.ker p)
    (hw : ∃ i, φ (w i) ≠ 0) (ha : φ (see (products a w)) = 0)
    (hd : ∀ h x, ∃ y, D h (φ x) = φ y ∧ p y = 0)
    (hv : ∀ h i, D h (φ (products a w i)) = φ (step B T h (products a w) i)) :
    ∃ z, z ≠ 0 ∧ Hidden4 (push p B) (push p T) z := by
  obtain ⟨i, hi⟩ := hw
  have hm : multipliers (RingHom.ker φ) (products a w) ≤ RingHom.ker p := by
    intro x hx
    apply hl
    have he : φ (x * (w i * w i)) = 0 := hx (true, i, i)
    rw [map_mul, map_mul] at he
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hi hi)
  obtain ⟨z, hz, h⟩ := witness hm
  have H := fun {y : State K} (hy : Witness p (RingHom.ker φ) (products a w) y)
    (j : H) => stable (hd j) (hv j) hy
  have ht {y : State K} (hy : Witness p (RingHom.ker φ) (products a w) y) : see y = 0 :=
    (((Rep.base (false, 0, 0)).add (Rep.base (false, 1, 1))).add (Rep.base (false, 2, 2))).zero hy ha
  refine ⟨z, hz, ⟨?_, ht h, fun j => ht (H h j), fun j k => ht (H (H h k) j),
    fun j k l => ht (H (H (H h l) k) j)⟩,
    fun j k l m => ht (H (H (H (H h m) l) k) j)⟩
  intro j k
  apply (Rep.base (true, j, k)).eq _ h
  rw [show products a w (true, j, k) = products a w (true, k, j) from mul_comm _ _]
  exact Rep.base _

theorem stationary_witness4 [CharZero K] [CharZero L] {D : H → Derivation ℚ L L}
    (hd : Direction p φ f g u t) (h : Evolution P p φ f g u D)
    (hz : ∀ i, atAxis p t (axis P f g) i = 0) :
    ∃ z, z ≠ 0 ∧
      Hidden4 (atBlock p t (crossBlock P f g)) (atBlock p t (triple P f g)) z := by
  let a := axis P f g
  let w := Polynomial.C ∘ g
  let v := products a w
  let B := crossBlock P f g
  let T := triple P f g
  let e := Polynomial.eval₂RingHom φ u
  have hw : ∃ i, e (w i) ≠ 0 := by
    obtain ⟨i, hi⟩ := hd.live
    exact ⟨i, by rwa [show e (w i) = φ (g i) from send_C _ _ _]⟩
  have ha : e (see v) = 0 := by
    simpa only [e, v, a, w, atAxis, see, products, pairing, Function.comp_apply, map_add, map_mul,
      send_C] using h.orthogonal
  have he (j) (i : At) : D j (e (v i)) = e (step B T j v i) := by
    have H (k) : D j (e (a k)) =
        axial (atBlock φ u B) k * e (a j) + change (atBlock φ u T) j k (φ ∘ g) := h.motion j k
    rcases i with ⟨_ | _, i, k⟩ <;>
      simp only [v, w, products, step, transport, change, axial, Function.comp_apply,
        map_sub, map_mul, map_add, Derivation.leibniz, smul_eq_mul] <;>
      simp only [e, send_C, h.column, show ∀ k, D j (Polynomial.eval₂RingHom φ u (a k)) = _ from H,
        transport, change, axial, Function.comp_apply, atBlock, B] <;> ring
  exact blind4 hd.passes hw ha (fun i => (h.along i).fixed (hz i)) he

def scaleFalse (s : K) (v : State K) : State K
  | (false, i, j) => s * v (false, i, j)
  | (true, i, j) => v (true, i, j)

lemma scaleFalse_ne_zero {s : K} {v : State K} (hs : s ≠ 0) (hv : v ≠ 0) :
    scaleFalse s v ≠ 0 := by
  intro h0
  apply hv
  funext ⟨b, i, j⟩
  have hij := congrFun h0 (b, i, j)
  cases b
  · exact (mul_eq_zero.mp hij).resolve_left hs
  · exact hij

lemma step_scaleFalse (B T : Block K) (s : K) (h : H) (v : State K) :
    step B (s • T) h (scaleFalse s v) = scaleFalse s (step B T h v) := by
  funext ⟨b, i, j⟩
  cases b
  · simp only [step, scaleFalse, transport, change, axial, Pi.smul_apply, smul_eq_mul]; ring
  · rfl

lemma see_scaleFalse (s : K) (v : State K) : see (scaleFalse s v) = s * see v := by
  simp only [see, scaleFalse]; ring

lemma hidden4_scaleFalse {B T : Block K} {v : State K} (s : K) (hh : Hidden4 B T v) :
    Hidden4 B (s • T) (scaleFalse s v) := by
  obtain ⟨⟨hsym, h0, h1, h2, h3⟩, h4⟩ := hh
  refine ⟨⟨hsym, by rw [see_scaleFalse, h0, mul_zero], ?_, ?_, ?_⟩, ?_⟩
  · intro h; rw [step_scaleFalse, see_scaleFalse, h1 h, mul_zero]
  · intro h k; rw [step_scaleFalse, step_scaleFalse, see_scaleFalse, h2 h k, mul_zero]
  · intro h k l
    rw [step_scaleFalse, step_scaleFalse, step_scaleFalse, see_scaleFalse, h3 h k l, mul_zero]
  · intro h k l m
    rw [step_scaleFalse, step_scaleFalse, step_scaleFalse, step_scaleFalse, see_scaleFalse,
      h4 h k l m, mul_zero]

lemma hidden4_scale {B T : Block K} {v : State K} (s t : K) (hh : Hidden4 B T v) :
    Hidden4 (s • B) (s • T) (t • v) := by
  refine ⟨Coupled.scale s t hh.1, fun h k l m => ?_⟩
  rw [scale_step, scale_step, scale_step, scale_step]
  exact scale_see _ (hh.2 h k l m)

theorem hidden4_down {V : ValuationSubring K} {B T : Block K} {v : State K}
    {D U : Block (ResidueField V)} {w : State (ResidueField V)}
    (hh : Hidden4 B T v)
    (hb : ∀ i j, Red V (B i j) (D i j))
    (ht : ∀ i j, Red V (T i j) (U i j))
    (hv : ∀ j, Red V (v j) (w j)) :
    Hidden4 D U w := by
  refine ⟨Coupled.down hh.1 hb ht hv, fun h k l m => ?_⟩
  exact down_see (step_red hb ht (step_red hb ht (step_red hb ht (step_red hb ht hv m) l) k) h)
    (hh.2 h k l m)

end Depth4Basic

/-! ### 2. Generic Packed-State Dual Step Framework (`9 + 6 * k` coordinates) -/

def tPair : Fin 6 → H × H
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (0, 2)
  | 3 => (1, 1)
  | 4 => (1, 2)
  | 5 => (2, 2)

def tIdx (i j : H) : Fin 6 :=
  match i.val, j.val with
  | 0, 0 => 0
  | 0, 1 => 1 | 1, 0 => 1
  | 0, 2 => 2 | 2, 0 => 2
  | 1, 1 => 3
  | 1, 2 => 4 | 2, 1 => 4
  | _, _ => 5

def packState {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K) :
    Fin (9 + 6 * k) → K := fun idx =>
  if h : idx.val < 9 then
    v (false, ⟨idx.val / 3, by omega⟩, ⟨idx.val % 3, by omega⟩)
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    c m * v (true, (tPair s).1, (tPair s).2)

def getF {R : Type} {k : ℕ} (w : Fin (9 + 6 * k) → R) (i j : H) : R :=
  w ⟨3 * i.val + j.val, by omega⟩

def getCT {R : Type} {k : ℕ} (w : Fin (9 + 6 * k) → R) (m : Fin k) (i j : H) : R :=
  w ⟨9 + 6 * m.val + (tIdx i j).val, by have := m.isLt; have := (tIdx i j).isLt; omega⟩

def stepPacked {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (w : Fin (9 + 6 * k) → R) : Fin (9 + 6 * k) → R := fun idx =>
  if hlt : idx.val < 9 then
    let i : H := ⟨idx.val / 3, by omega⟩
    let j : H := ⟨idx.val % 3, by omega⟩
    axial B i * getF w h j +
      (B (nxt h) j * getF w i (prv h) - B (prv h) j * getF w i (nxt h)) +
      ∑ m : Fin k, (Cs m i (nxt h) * getCT w m (prv h) j - Cs m i (prv h) * getCT w m (nxt h) j)
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    let i := (tPair s).1
    let j := (tPair s).2
    (B (nxt h) i * getCT w m (prv h) j - B (prv h) i * getCT w m (nxt h) j) +
    (B (nxt h) j * getCT w m i (prv h) - B (prv h) j * getCT w m i (nxt h))

lemma getF_pack {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K) (i j : H) :
    getF (packState c v) i j = v (false, i, j) := by
  have hlt : 3 * i.val + j.val < 9 := by omega
  have hi : (⟨(3 * i.val + j.val) / 3, by omega⟩ : H) = i := by ext; dsimp; omega
  have hj : (⟨(3 * i.val + j.val) % 3, by omega⟩ : H) = j := by ext; dsimp; omega
  simp only [getF, packState, hlt, ↓reduceDIte, hi, hj]

lemma getCT_pack {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K)
    (hsym : ∀ i j, v (true, i, j) = v (true, j, i)) (m : Fin k) (i j : H) :
    getCT (packState c v) m i j = c m * v (true, i, j) := by
  have hge : ¬ (9 + 6 * m.val + (tIdx i j).val < 9) := by omega
  simp only [getCT, packState, hge, ↓reduceDIte]
  have hm : (⟨(9 + 6 * m.val + (tIdx i j).val - 9) / 6,
      by have := m.isLt; have := (tIdx i j).isLt; omega⟩ : Fin k) = m := by
    ext; dsimp; have := (tIdx i j).isLt; omega
  have hs : (⟨(9 + 6 * m.val + (tIdx i j).val - 9) % 6, by omega⟩ : Fin 6) = tIdx i j := by
    ext; dsimp; have := (tIdx i j).isLt; omega
  rw [hm, hs]
  fin_cases i <;> fin_cases j <;> simp [tIdx, tPair]
  · rw [hsym 0 1]
  · rw [hsym 0 2]
  · rw [hsym 1 2]

lemma stepPacked_pack {K : Type} [CommRing K] {k : ℕ} (B : Block K) (Cs : Fin k → Block K)
    (c : Fin k → K) (h : H) (v : State K) (hsym : ∀ i j, v (true, i, j) = v (true, j, i)) :
    stepPacked B Cs h (packState c v) =
      packState c (Mixed.step B (fun i j => ∑ m : Fin k, c m * Cs m i j) h v) := by
  funext idx
  dsimp only [stepPacked, packState]
  split_ifs with hlt
  · simp only [Mixed.step, change, transport, getF_pack, getCT_pack c v hsym]
    have hsum : (∑ m : Fin k, c m * Cs m ⟨idx.val / 3, by omega⟩ (nxt h)) *
          v (true, prv h, ⟨idx.val % 3, by omega⟩) -
        (∑ m : Fin k, c m * Cs m ⟨idx.val / 3, by omega⟩ (prv h)) *
          v (true, nxt h, ⟨idx.val % 3, by omega⟩) =
        ∑ m : Fin k, (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * (c m * v (true, prv h, ⟨idx.val % 3, by omega⟩)) -
          Cs m ⟨idx.val / 3, by omega⟩ (prv h) * (c m * v (true, nxt h, ⟨idx.val % 3, by omega⟩))) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsum]; ring
  · simp only [Mixed.step, transport, getCT_pack c v hsym]; ring

lemma stepPacked_add {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (w₁ w₂ : Fin (9 + 6 * k) → R) :
    stepPacked B Cs h (w₁ + w₂) = stepPacked B Cs h w₁ + stepPacked B Cs h w₂ := by
  have hF : ∀ i j, getF (w₁ + w₂) i j = getF w₁ i j + getF w₂ i j := fun _ _ => rfl
  have hCT : ∀ m i j, getCT (w₁ + w₂) m i j = getCT w₁ m i j + getCT w₂ m i j := fun _ _ _ => rfl
  funext idx
  dsimp only [stepPacked, Pi.add_apply]
  split_ifs
  · simp only [hF, hCT]
    have hsum : (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) *
              (getCT w₁ m (prv h) ⟨idx.val % 3, by omega⟩ + getCT w₂ m (prv h) ⟨idx.val % 3, by omega⟩) -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) *
              (getCT w₁ m (nxt h) ⟨idx.val % 3, by omega⟩ + getCT w₂ m (nxt h) ⟨idx.val % 3, by omega⟩))) =
        (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * getCT w₁ m (prv h) ⟨idx.val % 3, by omega⟩ -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * getCT w₁ m (nxt h) ⟨idx.val % 3, by omega⟩)) +
        (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * getCT w₂ m (prv h) ⟨idx.val % 3, by omega⟩ -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * getCT w₂ m (nxt h) ⟨idx.val % 3, by omega⟩)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; ring
  · simp only [hCT]; ring

lemma stepPacked_smul {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (a : R) (w : Fin (9 + 6 * k) → R) :
    stepPacked B Cs h (a • w) = a • stepPacked B Cs h w := by
  have hF : ∀ i j, getF (a • w) i j = a * getF w i j := fun _ _ => rfl
  have hCT : ∀ m i j, getCT (a • w) m i j = a * getCT w m i j := fun _ _ _ => rfl
  funext idx
  dsimp only [stepPacked, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · simp only [hF, hCT]
    have hsum : (∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * (a * getCT w m (prv h) ⟨idx.val % 3, by omega⟩) -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * (a * getCT w m (nxt h) ⟨idx.val % 3, by omega⟩))) =
        a * ∑ m : Fin k,
          (Cs m ⟨idx.val / 3, by omega⟩ (nxt h) * getCT w m (prv h) ⟨idx.val % 3, by omega⟩ -
            Cs m ⟨idx.val / 3, by omega⟩ (prv h) * getCT w m (nxt h) ⟨idx.val % 3, by omega⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum]; ring
  · simp only [hCT]; ring

lemma stepPacked_sum {R : Type} [CommRing R] {k : ℕ} {ι : Type} (B : Block R) (Cs : Fin k → Block R)
    (h : H) (s : Finset ι) (f : ι → Fin (9 + 6 * k) → R) :
    stepPacked B Cs h (∑ i ∈ s, f i) = ∑ i ∈ s, stepPacked B Cs h (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext idx
    dsimp only [stepPacked, Finset.sum_empty, Pi.zero_apply, getF, getCT]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, stepPacked_add, ih]

def basisPacked {R : Type} [CommRing R] {k : ℕ} (c : Fin (9 + 6 * k)) : Fin (9 + 6 * k) → R :=
  fun r => if r = c then 1 else 0

def pullStep {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (ρ : Fin (9 + 6 * k) → R) : Fin (9 + 6 * k) → R :=
  fun c => ∑ r : Fin (9 + 6 * k), ρ r * stepPacked B Cs h (basisPacked c) r

lemma dot_pullStep {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) (h : H)
    (ρ w : Fin (9 + 6 * k) → R) :
    (∑ c : Fin (9 + 6 * k), pullStep B Cs h ρ c * w c) =
      ∑ r : Fin (9 + 6 * k), ρ r * stepPacked B Cs h w r := by
  have hw : w = ∑ c : Fin (9 + 6 * k), w c • basisPacked c := by
    funext r
    simp [basisPacked, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [hw, stepPacked_sum]
  simp_rw [stepPacked_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [pullStep, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => by ring

def seeRow {R : Type} [CommRing R] {k : ℕ} : Fin (9 + 6 * k) → R :=
  fun c => if c.val = 0 ∨ c.val = 4 ∨ c.val = 8 then 1 else 0

lemma dot_seeRow {K : Type} [CommRing K] {k : ℕ} (c : Fin k → K) (v : State K) :
    (∑ j : Fin (9 + 6 * k), seeRow j * packState c v j) = see v := by
  have hsplit : ∑ j : Fin (9 + 6 * k), seeRow j * packState c v j =
      packState c v ⟨0, by omega⟩ + packState c v ⟨4, by omega⟩ + packState c v ⟨8, by omega⟩ := by
    let S : Finset (Fin (9 + 6 * k)) := {⟨0, by omega⟩, ⟨4, by omega⟩, ⟨8, by omega⟩}
    have hsub : ∑ j : Fin (9 + 6 * k), seeRow j * packState c v j =
        ∑ j ∈ S, seeRow j * packState c v j := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro j _ hj
      have hne : ¬ (j.val = 0 ∨ j.val = 4 ∨ j.val = 8) := by
        rintro (h | h | h) <;> apply hj <;> simp only [S, Finset.mem_insert, Finset.mem_singleton]
        · left; exact Fin.ext h
        · right; left; exact Fin.ext h
        · right; right; exact Fin.ext h
      dsimp only [seeRow]
      simp only [hne, ↓reduceIte, zero_mul]
    rw [hsub]
    have h04 : (⟨0, by omega⟩ : Fin (9 + 6 * k)) ∉ ({⟨4, by omega⟩, ⟨8, by omega⟩} : Finset (Fin (9 + 6 * k))) := by
      simp [Fin.ext_iff]
    have h48 : (⟨4, by omega⟩ : Fin (9 + 6 * k)) ∉ ({⟨8, by omega⟩} : Finset (Fin (9 + 6 * k))) := by
      simp [Fin.ext_iff]
    rw [Finset.sum_insert h04, Finset.sum_insert h48, Finset.sum_singleton]
    simp [seeRow, add_assoc]
  rw [hsplit]
  have h0 := getF_pack c v 0 0
  have h1 := getF_pack c v 1 1
  have h2 := getF_pack c v 2 2
  simp only [getF] at h0 h1 h2
  rw [show (⟨0, by omega⟩ : Fin (9 + 6 * k)) = ⟨3 * (0 : H).val + (0 : H).val, by omega⟩ from rfl,
    show (⟨4, by omega⟩ : Fin (9 + 6 * k)) = ⟨3 * (1 : H).val + (1 : H).val, by omega⟩ from rfl,
    show (⟨8, by omega⟩ : Fin (9 + 6 * k)) = ⟨3 * (2 : H).val + (2 : H).val, by omega⟩ from rfl,
    h0, h1, h2]
  rfl

def pullWord {R : Type} [CommRing R] {k : ℕ} (B : Block R) (Cs : Fin k → Block R) :
    List H → Fin (9 + 6 * k) → R
  | [] => seeRow
  | h :: hs => pullStep B Cs h (pullWord B Cs hs)

lemma step_sym {K : Type} [CommRing K] (B T : Block K) (h : H) (v : State K)
    (hsym : ∀ i j, v (true, i, j) = v (true, j, i)) (i j : H) :
    Mixed.step B T h v (true, i, j) = Mixed.step B T h v (true, j, i) := by
  simp only [Mixed.step, transport, hsym]; ring

lemma dot_pullWord_zero {K : Type} [CommRing K] {k : ℕ} (B : Block K) (Cs : Fin k → Block K)
    (c : Fin k → K) (v : State K)
    (hh : Hidden4 B (fun i j => ∑ m : Fin k, c m * Cs m i j) v)
    (w : List H) (hw : w.length ≤ 4) :
    ∑ j : Fin (9 + 6 * k), pullWord B Cs w j * packState c v j = 0 := by
  rcases hh with ⟨⟨hsym, h0, h1, h2, h3⟩, h4⟩
  let T : Block K := fun i j => ∑ m : Fin k, c m * Cs m i j
  have hst (h : H) (u : State K) (hu : ∀ i j, u (true, i, j) = u (true, j, i)) :
      stepPacked B Cs h (packState c u) = packState c (Mixed.step B T h u) :=
    stepPacked_pack B Cs c h u hu
  match w with
  | [] =>
    simpa only [pullWord] using (dot_seeRow c v).trans h0
  | [a] =>
    simp only [pullWord]
    rw [dot_pullStep, hst a v hsym, dot_seeRow, h1 a]
  | [a, b] =>
    simp only [pullWord]
    rw [dot_pullStep, hst a v hsym, dot_pullStep, hst b _ (step_sym B T a v hsym),
      dot_seeRow, h2 b a]
  | [a, b, d] =>
    simp only [pullWord]
    rw [dot_pullStep, hst a v hsym, dot_pullStep, hst b _ (step_sym B T a v hsym),
      dot_pullStep, hst d _ (step_sym B T b _ (step_sym B T a v hsym)),
      dot_seeRow, h3 d b a]
  | [a, b, d, e] =>
    simp only [pullWord]
    rw [dot_pullStep, hst a v hsym, dot_pullStep, hst b _ (step_sym B T a v hsym),
      dot_pullStep, hst d _ (step_sym B T b _ (step_sym B T a v hsym)),
      dot_pullStep, hst e _ (step_sym B T d _ (step_sym B T b _ (step_sym B T a v hsym))),
      dot_seeRow, h4 e d b a]
  | _ :: _ :: _ :: _ :: _ :: _ =>
    exact absurd hw (by simp)

lemma map_stepPacked {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (h : H) (w : Fin (9 + 6 * k) → R) (idx : Fin (9 + 6 * k)) :
    φ (stepPacked B Cs h w idx) =
      stepPacked (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) h (fun j => φ (w j)) idx := by
  dsimp only [stepPacked, getF, getCT, axial]
  split_ifs <;> simp only [map_add, map_sub, map_mul, map_sum]

lemma map_pullStep {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (h : H) (ρ : Fin (9 + 6 * k) → R) (c : Fin (9 + 6 * k)) :
    φ (pullStep B Cs h ρ c) =
      pullStep (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) h (fun r => φ (ρ r)) c := by
  simp only [pullStep, map_sum, map_mul, map_stepPacked]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hb : (fun j => φ (basisPacked (k := k) c j)) = basisPacked c := by
    funext j; dsimp only [basisPacked]; split_ifs <;> simp
  rw [hb]

lemma map_seeRow {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ} (c : Fin (9 + 6 * k)) :
    φ (seeRow (k := k) c) = seeRow (k := k) c := by
  dsimp only [seeRow]; split_ifs <;> simp

lemma map_pullWord {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) {k : ℕ}
    (B : Block R) (Cs : Fin k → Block R) (w : List H) (c : Fin (9 + 6 * k)) :
    φ (pullWord B Cs w c) =
      pullWord (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) w c := by
  induction w generalizing c with
  | nil => exact map_seeRow φ c
  | cons h hs ih =>
    simp only [pullWord]
    rw [map_pullStep]
    have hfun : (fun r => φ (pullWord B Cs hs r)) =
        pullWord (fun i j => φ (B i j)) (fun m i j => φ (Cs m i j)) hs := funext ih
    rw [hfun]

def stepPackedZ {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (w : Fin (9 + 6 * k) → ℤ) : Fin (9 + 6 * k) → ℤ := fun idx =>
  if hlt : idx.val < 9 then
    let i : H := ⟨idx.val / 3, by omega⟩
    let j : H := ⟨idx.val % 3, by omega⟩
    let base := axial B i * getF w h j +
      (B (nxt h) j * getF w i (prv h) - B (prv h) j * getF w i (nxt h))
    (List.finRange k).foldl
      (fun acc m => acc + (Cs m i (nxt h) * getCT w m (prv h) j - Cs m i (prv h) * getCT w m (nxt h) j))
      base
  else
    let rem := idx.val - 9
    let m : Fin k := ⟨rem / 6, by omega⟩
    let s : Fin 6 := ⟨rem % 6, by omega⟩
    let i := (tPair s).1
    let j := (tPair s).2
    (B (nxt h) i * getCT w m (prv h) j - B (prv h) i * getCT w m (nxt h) j) +
    (B (nxt h) j * getCT w m i (prv h) - B (prv h) j * getCT w m i (nxt h))

lemma foldl_add_int {α : Type} (l : List α) (f : α → ℤ) :
    ∀ init : ℤ, l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l with
  | nil => intro init; simp
  | cons a rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    ring

lemma stepPackedZ_eq {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (w : Fin (9 + 6 * k) → ℤ) (idx : Fin (9 + 6 * k)) :
    stepPackedZ B Cs h w idx = stepPacked B Cs h w idx := by
  dsimp only [stepPackedZ, stepPacked]
  split_ifs
  · rw [foldl_add_int, ← Fin.sum_univ_def]
  · rfl

def pullStepZ {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (ρ : Fin (9 + 6 * k) → ℤ) : Fin (9 + 6 * k) → ℤ :=
  fun c => (List.finRange (9 + 6 * k)).foldl
    (fun acc r => let v := ρ r; if v = 0 then acc else acc + v * stepPackedZ B Cs h (basisPacked c) r) 0

lemma pullStepZ_eq {k : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ) (h : H)
    (ρ : Fin (9 + 6 * k) → ℤ) (c : Fin (9 + 6 * k)) :
    pullStepZ B Cs h ρ c = pullStep B Cs h ρ c := by
  have hstep : ∀ (acc : ℤ) (r : Fin (9 + 6 * k)),
      (let v := ρ r; if v = 0 then acc else acc + v * stepPackedZ B Cs h (basisPacked c) r) =
      acc + ρ r * stepPacked B Cs h (basisPacked c) r := by
    intro acc r
    dsimp only
    rw [stepPackedZ_eq]
    split_ifs with hv
    · simp [hv]
    · rfl
  simp only [pullStepZ, hstep, foldl_add_int, zero_add, pullStep, ← Fin.sum_univ_def]

lemma state_eq_zero_of_pack_zero {K : Type} [Field K] {k : ℕ} {c : Fin k → K} {v : State K}
    (hsym : ∀ i j, v (true, i, j) = v (true, j, i))
    (hc : ∃ m, c m ≠ 0) (hp : ∀ j, packState c v j = 0) : v = 0 := by
  funext ⟨b, i, j⟩
  cases b
  · have h := getF_pack c v i j
    rw [← h]; exact hp _
  · obtain ⟨m, hm⟩ := hc
    have h := getCT_pack c v hsym m i j
    have hz : getCT (packState c v) m i j = 0 := hp _
    rw [h] at hz
    exact (mul_eq_zero.mp hz).resolve_left hm

def sparseDotZ {M N : ℕ} (tab : Fin M → Fin N → ℤ) (cert : List (Fin M × ℤ)) (c : Fin N) : ℤ :=
  cert.foldl (fun acc rc => acc + rc.2 * tab rc.1 c) 0

lemma sparseDotZ_eval {K : Type} [CommRing K] {M N : ℕ} (tab : Fin M → Fin N → ℤ)
    (cert : List (Fin M × ℤ)) (c : Fin N) :
    (sparseDotZ tab cert c : K) = (cert.map fun rc => (rc.2 : K) * (tab rc.1 c : K)).sum := by
  suffices ∀ init : ℤ,
      ((cert.foldl (fun acc rc => acc + rc.2 * tab rc.1 c) init : ℤ) : K) =
        (init : K) + (cert.map fun rc => (rc.2 : K) * (tab rc.1 c : K)).sum by
    simpa [sparseDotZ] using this 0
  induction cert with
  | nil => intro init; simp
  | cons rc rest ih =>
    intro init
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Int.cast_add, Int.cast_mul]
    ring

def castBlock {K : Type} [CommRing K] (M : Block ℤ) : Block K := fun i j => (M i j : K)

lemma tab_eq_of_dag {k M : ℕ} (B : Block ℤ) (Cs : Fin k → Block ℤ)
    (word : Fin M → List H)
    (par : Fin M → Option (Fin M × H))
    (tab : Fin M → Fin (9 + 6 * k) → ℤ)
    (hnone : ∀ r : Fin M, par r = none → word r = [] ∧ ∀ c, tab r c = seeRow c)
    (hsome : ∀ (r p : Fin M) (h : H), par r = some (p, h) →
      p.val < r.val ∧ word r = h :: word p ∧ ∀ c, tab r c = pullStepZ B Cs h (tab p) c) :
    ∀ r c, pullWord B Cs (word r) c = tab r c := by
  have hmain : ∀ m : ℕ, ∀ (hm : m < M) (c : Fin (9 + 6 * k)),
      pullWord B Cs (word ⟨m, hm⟩) c = tab ⟨m, hm⟩ c := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro hm c
      cases hp : par ⟨m, hm⟩ with
      | none =>
        have hs := hnone ⟨m, hm⟩ hp
        rw [hs.1, hs.2 c]; rfl
      | some ph =>
        rcases ph with ⟨p, h⟩
        rcases hsome ⟨m, hm⟩ p h hp with ⟨hlt, hw, htab⟩
        rw [hw, pullWord, htab c, pullStepZ_eq]
        have hprev : pullWord B Cs (word p) = tab p := funext (ih p.val hlt p.isLt)
        rw [hprev]
  intro r c
  exact hmain r.val r.isLt c

lemma zero_of_dag_cert4 {K : Type} [Field K] [CharZero K] {k M : ℕ}
    (BZ : Block ℤ) (CsZ : Fin k → Block ℤ)
    (word : Fin M → List H)
    (tab : Fin M → Fin (9 + 6 * k) → ℤ)
    (cert : Fin (9 + 6 * k) → List (Fin M × ℤ))
    (diag : Fin (9 + 6 * k) → ℤ)
    (hlen : ∀ r : Fin M, (word r).length ≤ 4)
    (htab : ∀ r c, pullWord BZ CsZ (word r) c = tab r c)
    (hcert : ∀ j c, sparseDotZ tab (cert j) c = if c = j then diag j else 0)
    (hdiag : ∀ j, diag j ≠ 0)
    {c : Fin k → K} {v : State K} (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (castBlock BZ) (fun i j => ∑ m : Fin k, c m * castBlock (CsZ m) i j) v) :
    v = 0 := by
  have hrow_zero (r : Fin M) : ∑ x : Fin (9 + 6 * k), (tab r x : K) * packState c v x = 0 := by
    have h0 := dot_pullWord_zero (castBlock BZ) (fun m => castBlock (CsZ m)) c v hh (word r) (hlen r)
    convert h0 using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← htab r x]
    have hm := map_pullWord (Int.castRingHom K) BZ CsZ (word r) x
    exact congrArg (· * packState c v x) hm
  apply state_eq_zero_of_pack_zero hh.1.1 hc
  intro j
  have hsum_zero : ((cert j).map fun rc =>
      (rc.2 : K) * ∑ x : Fin (9 + 6 * k), (tab rc.1 x : K) * packState c v x).sum = 0 := by
    have hmap : ((cert j).map fun rc =>
        (rc.2 : K) * ∑ x : Fin (9 + 6 * k), (tab rc.1 x : K) * packState c v x) =
        (cert j).map fun _ => (0 : K) :=
      List.map_congr_left fun rc _ => by rw [hrow_zero rc.1, mul_zero]
    rw [hmap]
    induction cert j with
    | nil => rfl
    | cons _ rest ih => simp only [List.map_cons, List.sum_cons, zero_add, ih]
  have hswap : ∀ l : List (Fin M × ℤ),
      (l.map fun rc => (rc.2 : K) * ∑ x : Fin (9 + 6 * k), (tab rc.1 x : K) * packState c v x).sum =
      ∑ x : Fin (9 + 6 * k), ((l.map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum) * packState c v x := by
    intro l
    induction l with
    | nil => simp
    | cons rc rest ih =>
      simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
  rw [hswap] at hsum_zero
  have heval : ∑ x : Fin (9 + 6 * k),
      ((cert j).map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum * packState c v x =
      (diag j : K) * packState c v j := by
    have hterm (x : Fin (9 + 6 * k)) :
        ((cert j).map fun rc => (rc.2 : K) * (tab rc.1 x : K)).sum * packState c v x =
        if x = j then (diag j : K) * packState c v j else 0 := by
      rw [← sparseDotZ_eval, hcert j x]
      split_ifs with hx
      · subst hx; rfl
      · simp
    simp_rw [hterm]
    simp
  rw [heval] at hsum_zero
  have hdK : (diag j : K) ≠ 0 := Int.cast_ne_zero.mpr (hdiag j)
  exact (mul_eq_zero.mp hsum_zero).resolve_left hdK

/-! ### 3. Concrete Normal Form `B1bZ` and 5-Dimensional Traceless Subspace `Cs5` -/

def B1bZ : Block ℤ := fun i j =>
  match i.val, j.val with
  | 0, 0 => 1 | 0, 1 => 1 | 1, 0 => -1 | 2, 2 => 1 | _, _ => 0

def H02Z : Block ℤ := fun i j => if i = 0 ∧ j = 0 then 1 else if i = 2 ∧ j = 2 then -1 else 0
def H12Z : Block ℤ := fun i j => if i = 1 ∧ j = 1 then 1 else if i = 2 ∧ j = 2 then -1 else 0
def E01Z : Block ℤ := fun i j => if i = 0 ∧ j = 1 then 1 else 0
def E02Z : Block ℤ := fun i j => if i = 0 ∧ j = 2 then 1 else 0
def E20Z : Block ℤ := fun i j => if i = 2 ∧ j = 0 then 1 else 0

def Cs5 : Fin 5 → Block ℤ
  | 0 => H02Z
  | 1 => H12Z
  | 2 => E01Z
  | 3 => E02Z
  | 4 => E20Z

def Cs5Entries : Fin 5 → H × H
  | 0 => (0, 0)
  | 1 => (1, 1)
  | 2 => (0, 1)
  | 3 => (0, 2)
  | 4 => (2, 0)

lemma Cs5_traceless {K : Type} [Field K] (m : Fin 5) :
    traceless (castBlock (K := K) (Cs5 m)) := by
  fin_cases m <;> simp [traceless, castBlock, Cs5, H02Z, H12Z, E01Z, E02Z, E20Z]

lemma Cs5_entry_eq : ∀ m n : Fin 5,
    Cs5 m (Cs5Entries n).1 (Cs5Entries n).2 = if m = n then 1 else 0 := by
  decide

/-! ### 4. Sparse 47-Row Ancestor-Closed Table and Exact 39×39 Integer Certificate -/

def word47 (r : Fin 47) : List H :=
  match r.val with
  | 0 => []
  | 1 => [0]
  | 2 => [1]
  | 3 => [2]
  | 4 => [0, 0]
  | 5 => [1, 0]
  | 6 => [2, 0]
  | 7 => [0, 1]
  | 8 => [1, 1]
  | 9 => [2, 1]
  | 10 => [0, 2]
  | 11 => [1, 2]
  | 12 => [2, 2]
  | 13 => [0, 0, 0]
  | 14 => [1, 0, 0]
  | 15 => [0, 1, 0]
  | 16 => [0, 2, 0]
  | 17 => [1, 2, 0]
  | 18 => [0, 0, 1]
  | 19 => [1, 0, 1]
  | 20 => [2, 0, 1]
  | 21 => [0, 1, 1]
  | 22 => [1, 1, 1]
  | 23 => [2, 1, 1]
  | 24 => [0, 2, 1]
  | 25 => [1, 2, 1]
  | 26 => [0, 0, 2]
  | 27 => [2, 0, 2]
  | 28 => [2, 1, 2]
  | 29 => [0, 0, 0, 0]
  | 30 => [0, 1, 0, 0]
  | 31 => [1, 0, 1, 0]
  | 32 => [0, 0, 2, 0]
  | 33 => [1, 0, 2, 0]
  | 34 => [2, 0, 0, 1]
  | 35 => [1, 1, 0, 1]
  | 36 => [0, 2, 0, 1]
  | 37 => [1, 1, 1, 1]
  | 38 => [1, 0, 2, 1]
  | 39 => [0, 1, 2, 1]
  | 40 => [1, 1, 2, 1]
  | 41 => [2, 1, 2, 1]
  | 42 => [0, 0, 0, 2]
  | 43 => [2, 0, 0, 2]
  | 44 => [0, 2, 0, 2]
  | 45 => [1, 2, 0, 2]
  | 46 => [2, 2, 0, 2]
  | _ => []

def par47 (r : Fin 47) : Option (Fin 47 × H) :=
  match r.val with
  | 0 => none
  | 1 => some (0, 0)
  | 2 => some (0, 1)
  | 3 => some (0, 2)
  | 4 => some (1, 0)
  | 5 => some (1, 1)
  | 6 => some (1, 2)
  | 7 => some (2, 0)
  | 8 => some (2, 1)
  | 9 => some (2, 2)
  | 10 => some (3, 0)
  | 11 => some (3, 1)
  | 12 => some (3, 2)
  | 13 => some (4, 0)
  | 14 => some (4, 1)
  | 15 => some (5, 0)
  | 16 => some (6, 0)
  | 17 => some (6, 1)
  | 18 => some (7, 0)
  | 19 => some (7, 1)
  | 20 => some (7, 2)
  | 21 => some (8, 0)
  | 22 => some (8, 1)
  | 23 => some (8, 2)
  | 24 => some (9, 0)
  | 25 => some (9, 1)
  | 26 => some (10, 0)
  | 27 => some (10, 2)
  | 28 => some (11, 2)
  | 29 => some (13, 0)
  | 30 => some (14, 0)
  | 31 => some (15, 1)
  | 32 => some (16, 0)
  | 33 => some (16, 1)
  | 34 => some (18, 2)
  | 35 => some (19, 1)
  | 36 => some (20, 0)
  | 37 => some (22, 1)
  | 38 => some (24, 1)
  | 39 => some (25, 0)
  | 40 => some (25, 1)
  | 41 => some (25, 2)
  | 42 => some (26, 0)
  | 43 => some (26, 2)
  | 44 => some (27, 0)
  | 45 => some (27, 1)
  | 46 => some (27, 2)
  | _ => none

def tab47 (r : Fin 47) (c : Fin 39) : ℤ :=
  match r.val with
  | 0 => match c.val with | 0 => 1 | 4 => 1 | 8 => 1 | _ => 0
  | 1 => match c.val with | 2 => -3 | 7 => -1 | 13 => 1 | 19 => 2 | 23 => 1 | 28 => -1 | _ => 0
  | 2 => match c.val with | 2 => -1 | 5 => -3 | 6 => 1 | 11 => -2 | 17 => -1 | 27 => 1 | 38 => -1 | _ => 0
  | 3 => match c.val with | 0 => 1 | 1 => 1 | 4 => 1 | 8 => -2 | 10 => 1 | 16 => -1 | 21 => -1 | 37 => 1 | _ => 0
  | 4 => match c.val with | 1 => 5 | 12 => -2 | 18 => -3 | 22 => -1 | 26 => -4 | 31 => 4 | _ => 0
  | 5 => match c.val with | 0 => -3 | 4 => 2 | 8 => 1 | 10 => 2 | 14 => 2 | 16 => 3 | 20 => -2 | 21 => 1 | 26 => -1 | 29 => -2 | 31 => 1 | 37 => 1 | _ => 0
  | 6 => match c.val with | 7 => 1 | 13 => -2 | 19 => 2 | 23 => 4 | 25 => 1 | 28 => -2 | 30 => -1 | 36 => -1 | _ => 0
  | 7 => match c.val with | 0 => -2 | 1 => 1 | 4 => 3 | 8 => -1 | 10 => 3 | 14 => 2 | 16 => 2 | 20 => -2 | 26 => -1 | 29 => -2 | 31 => 1 | 37 => 2 | _ => 0
  | 8 => match c.val with | 0 => -1 | 3 => -5 | 8 => -1 | 9 => -3 | 14 => 3 | 15 => -2 | 20 => 1 | 29 => -3 | 35 => -3 | _ => 0
  | 9 => match c.val with | 6 => -1 | 7 => 1 | 11 => -2 | 13 => -3 | 17 => 2 | 19 => -1 | 23 => 1 | 27 => 2 | 28 => 2 | 34 => 1 | _ => 0
  | 10 => match c.val with | 2 => 3 | 7 => 2 | 13 => -3 | 23 => 3 | 25 => 1 | 28 => -1 | 30 => -1 | 36 => -1 | _ => 0
  | 11 => match c.val with | 2 => -2 | 5 => 3 | 6 => -2 | 13 => -2 | 17 => 3 | 19 => 1 | 23 => 2 | 27 => 1 | 28 => 1 | 34 => 1 | 38 => 1 | _ => 0
  | 12 => match c.val with | 0 => 1 | 1 => 2 | 4 => 1 | 8 => 4 | 10 => 3 | 12 => 2 | 16 => -3 | 18 => -1 | 21 => -3 | 22 => -3 | 37 => -1 | _ => 0
  | 13 => match c.val with | 25 => 14 | 30 => -9 | _ => 0
  | 14 => match c.val with | 2 => -5 | 13 => -1 | 19 => 6 | 23 => -7 | 25 => 1 | 28 => 9 | 32 => -4 | _ => 0
  | 15 => match c.val with | 2 => 1 | 7 => -1 | 13 => -5 | 19 => 4 | 23 => -5 | 25 => 2 | 28 => 5 | 30 => -1 | 32 => 2 | 36 => -1 | _ => 0
  | 16 => match c.val with | 1 => -2 | 12 => 3 | 18 => -1 | 22 => -4 | 24 => -1 | 26 => -4 | 31 => 2 | _ => 0
  | 17 => match c.val with | 4 => -2 | 8 => -1 | 10 => -3 | 14 => 2 | 16 => 1 | 20 => -2 | 21 => 4 | 22 => 1 | 26 => -5 | 29 => 2 | 31 => 4 | 37 => 1 | _ => 0
  | 18 => match c.val with | 2 => 4 | 7 => 1 | 13 => -8 | 19 => 4 | 23 => -2 | 25 => 3 | 28 => 4 | 30 => -2 | 32 => 2 | 36 => -2 | _ => 0
  | 19 => match c.val with | 2 => 1 | 5 => -1 | 6 => -1 | 11 => 4 | 13 => -4 | 17 => -5 | 19 => -2 | 23 => -2 | 27 => -4 | 28 => 2 | 32 => 1 | 34 => 2 | 38 => -1 | _ => 0
  | 20 => match c.val with | 0 => -2 | 1 => -1 | 4 => 3 | 8 => 2 | 10 => 4 | 12 => 4 | 16 => 1 | 18 => 2 | 21 => 2 | 22 => -1 | 29 => -2 | 31 => -1 | 37 => 1 | _ => 0
  | 21 => match c.val with | 2 => 3 | 5 => 5 | 7 => 1 | 11 => 6 | 13 => -7 | 17 => -1 | 19 => -3 | 23 => -1 | 28 => 4 | 32 => 3 | 34 => 3 | 38 => 3 | _ => 0
  | 22 => match c.val with | 2 => 1 | 5 => 7 | 6 => -1 | 11 => 14 | 17 => 7 | 27 => -4 | 32 => 3 | 33 => -3 | 38 => 4 | _ => 0
  | 23 => match c.val with | 0 => -1 | 1 => -1 | 3 => -5 | 4 => -5 | 8 => 2 | 9 => -6 | 10 => -7 | 15 => 1 | 16 => -4 | 21 => 1 | 29 => -3 | 31 => -3 | 35 => -3 | 37 => -4 | _ => 0
  | 24 => match c.val with | 0 => 2 | 1 => -2 | 8 => 1 | 10 => 1 | 12 => 4 | 14 => 2 | 16 => -3 | 18 => 2 | 20 => -2 | 22 => -1 | 26 => -1 | 29 => -4 | 31 => -2 | 37 => -1 | _ => 0
  | 25 => match c.val with | 3 => 2 | 4 => -2 | 9 => -1 | 10 => -4 | 14 => 5 | 15 => 3 | 16 => -2 | 20 => -1 | 21 => 1 | 26 => -1 | 29 => -6 | 31 => -2 | 37 => -2 | _ => 0
  | 26 => match c.val with | 1 => -7 | 12 => 5 | 18 => 2 | 22 => -3 | 24 => -1 | 31 => -2 | _ => 0
  | 27 => match c.val with | 7 => -2 | 25 => 4 | 28 => -2 | 30 => -3 | _ => 0
  | 28 => match c.val with | 6 => 2 | 7 => -2 | 13 => -4 | 19 => 4 | 23 => 4 | 25 => 2 | 27 => 2 | 28 => 4 | 30 => 1 | 36 => 1 | _ => 0
  | 29 => match c.val with | 24 => -14 | _ => 0
  | 30 => match c.val with | 1 => 5 | 12 => 1 | 18 => -6 | 22 => 7 | 24 => -1 | 26 => 2 | 31 => 4 | _ => 0
  | 31 => match c.val with | 0 => 1 | 4 => 2 | 8 => 1 | 10 => -4 | 14 => 4 | 16 => 5 | 20 => -4 | 21 => -5 | 22 => 2 | 26 => 3 | 31 => -3 | 37 => 3 | _ => 0
  | 32 => match c.val with | 25 => 10 | _ => 0
  | 33 => match c.val with | 2 => 2 | 13 => -4 | 19 => 2 | 23 => -4 | 25 => 6 | 32 => -2 | _ => 0
  | 34 => match c.val with | 7 => -1 | 13 => -4 | 19 => 4 | 23 => -6 | 25 => 1 | 28 => 8 | 36 => -3 | _ => 0
  | 35 => match c.val with | 0 => 1 | 3 => 1 | 8 => 1 | 9 => 5 | 10 => -4 | 14 => -1 | 15 => -4 | 16 => -2 | 20 => 7 | 21 => -2 | 26 => 2 | 29 => 9 | 31 => -2 | 35 => -3 | 37 => -2 | _ => 0
  | 36 => match c.val with | 2 => -2 | 7 => -2 | 13 => -2 | 19 => 4 | 23 => -6 | 28 => 4 | 30 => 2 | 32 => 2 | 36 => -1 | _ => 0
  | 37 => match c.val with | 0 => 1 | 3 => 9 | 8 => 1 | 9 => 15 | 14 => -15 | 15 => 8 | 20 => -7 | 29 => 15 | 35 => 15 | _ => 0
  | 38 => match c.val with | 5 => -2 | 6 => 1 | 13 => -7 | 17 => -2 | 19 => -1 | 23 => -1 | 25 => 1 | 27 => -2 | 28 => -4 | 32 => 6 | 34 => -1 | _ => 0
  | 39 => match c.val with | 5 => -2 | 11 => 2 | 13 => -6 | 17 => -4 | 19 => 2 | 23 => -2 | 25 => 2 | 28 => 6 | 30 => 2 | 32 => 6 | 36 => 2 | _ => 0
  | 40 => match c.val with | 11 => 16 | 13 => 4 | 17 => -6 | 19 => 2 | 23 => -4 | 27 => -6 | 28 => -2 | 32 => 8 | 34 => -2 | 38 => 2 | _ => 0
  | 41 => match c.val with | 3 => 2 | 9 => -2 | 10 => -10 | 12 => -4 | 15 => 4 | 16 => 4 | 18 => -2 | 21 => 2 | 22 => 2 | 29 => -6 | 31 => -8 | 37 => -2 | _ => 0
  | 42 => match c.val with | 25 => -4 | 30 => 9 | _ => 0
  | 43 => match c.val with | 1 => -7 | 12 => 3 | 18 => 4 | 22 => 1 | 24 => -5 | 31 => -2 | _ => 0
  | 44 => match c.val with | 1 => 4 | 12 => -2 | 18 => -2 | 24 => -4 | 31 => 2 | _ => 0
  | 45 => match c.val with | 4 => 4 | 8 => 2 | 10 => 2 | 16 => 2 | 22 => 4 | 26 => -4 | 29 => 2 | 31 => 8 | 37 => 2 | _ => 0
  | 46 => match c.val with | 7 => 2 | 25 => 4 | 28 => -4 | 30 => -8 | 36 => -2 | _ => 0
  | _ => 0

def cert47 (j : Fin 39) : List (Fin 47 × ℤ) :=
  match j.val with
  | 0 => [(0, 9506), (3, 9408), (29, -37552), (44, 68572), (16, 1358), (4, 224), (5, 2695), (43, 49364), (8, 4557), (12, 14896), (30, 3262), (20, 441), (17, 9506), (24, -6909), (45, -11368), (25, -3675), (31, -1617), (23, -3969), (35, -588), (41, 5439)]
  | 1 => [(0, 13916), (3, 5096), (29, -16465), (44, 26943), (16, -175), (4, 7112), (5, 2499), (43, 24150), (12, 2793), (30, 2163), (20, 2205), (17, 2009), (24, -5096), (45, -7497), (31, 294)]
  | 2 => [(1, -1440), (32, -37), (2, 360), (27, 335), (42, -390), (6, 1115), (9, -315), (46, -575), (33, -25), (36, 695), (28, -270), (34, -340), (38, -225), (19, -90), (39, -45), (21, 90)]
  | 3 => [(0, 41258), (3, 2450), (29, 10669), (44, -32186), (16, -1491), (4, 24493), (5, 6909), (43, -4305), (8, -18669), (12, -19698), (30, 2394), (20, 3675), (17, -11074), (24, -4655), (45, -7056), (25, 6027), (31, 3381), (23, 7497), (35, 882), (41, -10731), (37, -2058)]
  | 4 => [(0, 41258), (3, 7742), (29, -10391), (44, 9142), (16, -231), (4, 18445), (5, 6909), (43, 21147), (8, -4557), (12, -7350), (30, 3402), (20, 3675), (17, -4018), (24, -8183), (45, -10584), (25, 3675), (31, 1617), (23, 3969), (35, 588), (41, -5439)]
  | 5 => [(1, 90), (32, -28), (2, -510), (27, -10), (42, 390), (6, -490), (9, -60), (46, 550), (33, -100), (36, -70), (28, 270), (34, -10), (19, 90), (39, 120), (21, -90), (40, -75)]
  | 6 => [(1, -162), (32, 121), (2, 198), (27, -353), (42, -156), (6, -62), (9, -162), (46, -10), (33, -38), (36, 223), (28, 189), (34, -128), (38, 90), (19, 18), (39, -216), (21, 72)]
  | 7 => [(32, 106), (27, -560), (42, -90), (6, 10), (46, 125), (33, 70), (36, 70), (34, -110)]
  | 8 => [(0, -6076), (3, -2450), (29, 6849), (44, -11102), (16, -161), (4, -2667), (5, -1372), (43, -10073), (12, -1078), (30, -952), (20, -588), (17, -784), (24, 2156), (45, 3136)]
  | 9 => [(0, -514010), (3, -80360), (29, 160529), (44, -149464), (16, 13713), (4, -261499), (5, -66297), (43, -322875), (8, 63063), (12, 74382), (30, -48888), (20, -53655), (17, 37240), (24, 124901), (45, 156114), (25, -43953), (31, -24255), (23, -44835), (35, 2352), (41, 69825), (37, 4116)]
  | 10 => [(0, 6370), (3, 10192), (29, -36577), (44, 65744), (16, 483), (4, 455), (5, 4557), (43, 49035), (8, 4557), (12, 16170), (30, 3444), (20, 147), (17, 9604), (24, -7693), (45, -11466), (25, -3675), (31, -2205), (23, -3969), (35, -588), (41, 5439)]
  | 11 => [(1, 60), (32, -37), (2, -90), (27, 10), (42, 160), (6, -260), (9, 210), (46, 200), (33, 25), (36, -80), (28, 180), (34, 10), (19, 60), (39, -45), (21, -60), (40, 75)]
  | 12 => [(0, 27832), (3, 10192), (29, -33259), (44, 53984), (16, 1071), (4, 13097), (5, 4998), (43, 48741), (12, 5586), (30, 4914), (20, 4410), (17, 4018), (24, -10192), (45, -14994), (31, 588)]
  | 13 => [(1, -540), (32, 194), (2, 360), (27, -25), (42, -330), (6, 575), (9, -315), (46, -350), (33, -205), (36, 515), (28, -270), (34, -250), (38, -225), (19, -90), (39, -45), (21, 90)]
  | 14 => [(0, 4802), (3, 980), (29, -2612), (44, 3472), (16, -126), (4, 2212), (5, 735), (43, 4452), (8, -147), (30, 546), (20, 441), (17, 98), (24, -1421), (45, -1764), (25, 441), (31, 147), (23, 147), (41, -441)]
  | 15 => [(0, -57918), (3, 40670), (29, -155144), (44, 307846), (16, 9618), (4, -48440), (5, 7399), (43, 184758), (8, 32683), (12, 89964), (30, 7224), (20, -4851), (17, 53116), (24, -18963), (45, -26166), (25, -22197), (31, -12887), (23, -23863), (35, -1960), (41, 39053), (37, 1372)]
  | 16 => [(0, 13818), (3, 6762), (29, -25468), (44, 43694), (16, 630), (4, 5600), (5, 3479), (43, 35658), (8, 1519), (12, 7056), (30, 2856), (20, 1617), (17, 4508), (24, -6615), (45, -9702), (25, -1225), (31, -343), (23, -1323), (35, -196), (41, 1813)]
  | 17 => [(1, -4320), (32, 1829), (2, 1980), (27, -3745), (42, -5370), (6, 3245), (9, 4005), (46, -4775), (33, 125), (36, 5435), (28, 540), (34, -2620), (38, 1125), (19, 180), (39, -4635), (21, -180), (40, 1350)]
  | 18 => [(0, 27832), (3, 10192), (29, -35737), (44, 59276), (16, -399), (4, 13979), (5, 4998), (43, 51975), (12, 5586), (30, 3738), (20, 4410), (17, 4018), (24, -10192), (45, -14994), (31, 588)]
  | 19 => [(1, -540), (32, -13), (2, 360), (27, -205), (42, -600), (6, 1205), (9, -315), (46, -575), (33, 155), (36, 875), (28, -270), (34, -430), (38, -225), (19, -90), (39, -45), (21, 90)]
  | 20 => [(0, -490), (3, -1078), (29, 3046), (44, -5726), (16, -168), (4, 238), (5, -735), (43, -3864), (8, -147), (12, -1176), (30, -252), (20, 147), (17, -784), (24, 343), (45, 882), (25, 441), (31, 147), (23, 147), (41, -441)]
  | 21 => [(0, -1568), (3, -980), (29, 3473), (44, -5383), (16, -21), (4, -1918), (5, -441), (43, -5334), (12, -735), (30, -399), (20, -147), (17, 49), (24, 980), (45, 1323), (31, -294)]
  | 22 => [(29, 31), (44, -126), (16, -63), (4, 77), (43, 21), (30, 28)]
  | 23 => [(32, 9), (27, 10), (42, -10), (6, 40), (46, -25), (33, -20), (36, -20), (34, 10)]
  | 24 => [(29, -1)]
  | 25 => [(32, 1)]
  | 26 => [(29, -15), (44, 42), (16, 7), (4, -21), (43, 7)]
  | 27 => [(1, 162), (32, -166), (2, -198), (27, 308), (42, 561), (6, -523), (9, 162), (46, 595), (33, -7), (36, -268), (28, 216), (34, 83), (38, -90), (19, -18), (39, 216), (21, -72)]
  | 28 => [(32, 74), (27, -115), (42, -135), (6, -10), (46, -125), (33, -70), (36, -70), (34, 110)]
  | 29 => [(0, 3136), (3, 1176), (29, -3323), (44, 5306), (16, 7), (4, 1309), (5, 686), (43, 4963), (12, 686), (30, 476), (20, 294), (17, 490), (24, -1176), (45, -1568)]
  | 30 => [(32, 2), (42, 5)]
  | 31 => [(29, -22), (44, 49), (16, 7), (4, -7), (43, 21)]
  | 32 => [(1, -30), (32, 7), (42, -5), (6, 15), (33, -15), (36, 30), (34, -15)]
  | 33 => [(1, -7290), (32, 6883), (2, -3690), (27, -15965), (42, -19065), (6, 6340), (9, 18360), (46, -17050), (33, 1900), (36, 14095), (28, 5130), (34, -6965), (38, 5625), (19, 585), (39, -19845), (21, 1665), (22, -6750), (40, 9450)]
  | 34 => [(1, -270), (32, 82), (2, 330), (27, -75), (42, -290), (6, 450), (9, -45), (46, -300), (33, -15), (36, 420), (28, -135), (34, -225), (38, -75), (19, 30), (39, -135), (21, 120)]
  | 35 => [(0, 104860), (3, -16268), (29, 72293), (44, -167356), (16, -8169), (4, 65093), (5, 294), (43, -67347), (8, -22638), (12, -62622), (30, 2226), (20, 11760), (17, -36848), (24, -8428), (45, -4998), (25, 22638), (31, 11172), (23, 18522), (41, -32928)]
  | 36 => [(32, -2), (27, -55), (42, -70), (6, 5), (46, -50), (33, 35), (36, 35), (34, -55)]
  | 37 => [(0, -9408), (3, -3234), (29, 10277), (44, -16604), (16, -119), (4, -4123), (5, -2058), (43, -15183), (12, -1764), (30, -1428), (20, -882), (17, -1176), (24, 3234), (45, 4704)]
  | 38 => [(1, 30), (32, 3), (2, 90), (27, 10), (42, -85), (6, 115), (9, -45), (46, -130), (33, 25), (36, -20), (28, -90), (34, 25), (19, -45), (21, 45)]
  | _ => []

def diag47 (j : Fin 39) : ℤ :=
  match j.val with
  | 0 => 8232
  | 1 => 4116
  | 2 => 2700
  | 3 => 28812
  | 4 => 8232
  | 5 => 750
  | 6 => 810
  | 7 => 1350
  | 8 => 1176
  | 9 => 57624
  | 10 => 8232
  | 11 => 750
  | 12 => 8232
  | 13 => 2700
  | 14 => 1176
  | 15 => 19208
  | 16 => 2744
  | 17 => 13500
  | 18 => 8232
  | 19 => 2700
  | 20 => 1176
  | 21 => 4116
  | 22 => 392
  | 23 => 300
  | 24 => 14
  | 25 => 10
  | 26 => 56
  | 27 => 810
  | 28 => 1350
  | 29 => 588
  | 30 => 45
  | 31 => 42
  | 32 => 90
  | 33 => 20250
  | 34 => 450
  | 35 => 12348
  | 36 => 225
  | 37 => 588
  | 38 => 90
  | _ => 0

private lemma word47_len : ∀ r : Fin 47, (word47 r).length ≤ 4 := by decide

private def tab47Check (r : Fin 47) : Bool :=
  match par47 r with
  | none => decide (word47 r = [] ∧ ∀ c : Fin (9 + 6 * 5), tab47 r c = seeRow c)
  | some (p, h) => decide (p.val < r.val ∧ word47 r = h :: word47 p ∧
      ∀ c : Fin (9 + 6 * 5), tab47 r c = pullStepZ B1bZ Cs5 h (tab47 p) c)

private lemma tab47Check_ok : ∀ r : Fin 47, tab47Check r = true := by decide

private lemma tab47_eq : ∀ r c, pullWord B1bZ Cs5 (word47 r) c = tab47 r c :=
  tab_eq_of_dag B1bZ Cs5 word47 par47 tab47
    (fun r hp => by
      have h := tab47Check_ok r
      unfold tab47Check at h
      rw [hp] at h
      exact of_decide_eq_true h)
    (fun r p h_step hp => by
      have h := tab47Check_ok r
      unfold tab47Check at h
      rw [hp] at h
      exact of_decide_eq_true h)

private lemma cert47_ok : ∀ j c : Fin (9 + 6 * 5),
    sparseDotZ tab47 (cert47 j) c = if c = j then diag47 j else 0 := by
  decide

private lemma diag47_ne : ∀ j : Fin (9 + 6 * 5), diag47 j ≠ 0 := by decide

/-- **Depth-4 Packed-State Kernel Certificate (`B1bZ` with 5-dim `Cs5`)**:
Over every characteristic-zero field `K`, any `Hidden4` state for `B1b` and any nonzero
linear combination of `Cs5 = [H02, H12, E01, E02, E20]` must vanish identically. -/
theorem hidden4_B1b_Cs5_zero {K : Type} [Field K] [CharZero K]
    {c : Fin 5 → K} {v : State K}
    (hc : ∃ m, c m ≠ 0)
    (hh : Hidden4 (castBlock B1bZ) (fun i j => ∑ m : Fin 5, c m * castBlock (Cs5 m) i j) v) :
    v = 0 :=
  zero_of_dag_cert4 B1bZ Cs5 word47 tab47 cert47 diag47
    word47_len tab47_eq cert47_ok diag47_ne hc hh

end Gromov.CurvedNonlinear.Next42.Hidden4Cert
end
