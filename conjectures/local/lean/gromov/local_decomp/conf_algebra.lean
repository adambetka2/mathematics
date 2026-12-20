module

public import gromov.local_decomp.conf_seed
public import gromov.local_result

@[expose] public section

/-!
Uniform conformal algebraic certificate for all `n ≥ 2, q = s_n`:
1. `so(q)` (`rot`) + `gl(n)` (`domShear`) stability of `confIdeal n q`, proving
   order-1 inactivity `conf_first_inactive` at every point with `p (detPhi n q) ≠ 0`.
2. Conformal two-jet `twoJetConf : Pair K n →ₗ[K] Vec K (s_n + 1)` and constrained
   differential relations `confRelations`, reusing `TwoJet.conormal_gap` and
   `TwoJet.along_derivation` verbatim to get `conf_good_direction` and `conf_gradient_injective`.
3. Conformal stacked minor `conf_determinant_witness` + `conf_singular` (invoking
   `Gromov.minor_power` directly on `confEquations`), yielding `conf_no_free_extension`,
   `conf_growth`, `conf_large`, saturated `conf_eliminate`, `conf_finite_cover`,
   and the single real denominator `conf_algebraic_certificate`.
4. Explicit `(r + 1) × (r + 1)`-minor cover `non_immersion_cover` of `{p (detPhi n q) = 0}`
   for all `1 ≤ n, 2 * n ≤ q`, giving full `Covered` (hence `GoodSet`) when `n ≥ 3`.
-/

set_option autoImplicit false
noncomputable section

open Gromov Gromov.Jets Gromov.TwoJet Gromov.Universal Gromov.Conormal
  Gromov.LocalDecomp.Conf Gromov.LocalDecomp.ConfSeed MvPolynomial Matrix
  LinearMap Module

namespace Gromov.LocalDecomp.ConfAlg

-- ============================================================================
-- Section 1: `so(q)` (`rot`) and `gl(n)` (`domShear`) Stability & Order-1 Inactivity
-- ============================================================================

section Symmetries

variable {n q k : ℕ}

/-- Infinitesimal target rotation `rot n r s = shear n r s - shear n s r ∈ so(q)`. -/
def rot (n : ℕ) (r s : Fin q) : Derivation ℝ (RingX n q) (RingX n q) :=
  shear n r s - shear n s r

lemma rot_closed (r s : Fin q) {f : RingX n q} (hf : f ∈ coeffs n q k) :
    rot n r s f ∈ coeffs n q k :=
  sub_mem (shear_closed r s hf) (shear_closed s r hf)

def rotAction (n : ℕ) (r s : Fin q) : Row n q →+ Row n q :=
  action n r s - action n s r

lemma rotAction_product (r s : Fin q) (f : RingX n q) (w : Row n q) :
    rotAction n r s (f • w) = rot n r s f • w + f • rotAction n r s w := by
  change action n r s (f • w) - action n s r (f • w) =
    (shear n r s f - shear n s r f) • w + f • (action n r s w - action n s r w)
  rw [action_product, action_product, sub_smul, smul_sub]
  abel

lemma rotAction_next (r s : Fin q) (i : Fin n) (w : Row n q) :
    rotAction n r s (next q i w) = next q i (rotAction n r s w) := by
  change action n r s (next q i w) - action n s r (next q i w) =
    next q i (action n r s w - action n s r w)
  rw [action_next, action_next, map_sub]

lemma rotAction_word (r s : Fin q) (w : Row n q) (l : List (Fin n)) :
    rotAction n r s (wordD q l w) = wordD q l (rotAction n r s w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change rotAction n r s (wordD q l (next q i w)) = wordD q l (next q i (rotAction n r s w))
    rw [ih, rotAction_next]

lemma rotAction_F (r s v : Fin q) :
    rotAction n r s (F n q v) = (if v = r then F n q s else 0) - (if v = s then F n q r else 0) := by
  change action n r s (F n q v) - action n s r (F n q v) = _
  rw [action_F, action_F]

lemma rot_gram (r s : Fin q) (i j : Fin n) :
    rot n r s (∑ v : Fin q, U v i * U v j) = 0 := by
  have hsh (a b : Fin q) :
      shear n a b (∑ v : Fin q, U v i * U v j) = U b i * U a j + U a i * U b j := by
    rw [map_sum]
    rw [Finset.sum_eq_single a]
    · simp only [Derivation.leibniz, smul_eq_mul, U, shear_X, ↓reduceIte]; ring
    · intro v _ hva
      simp only [Derivation.leibniz, smul_eq_mul, U, shear_X, ite_eq_right hva, mul_zero, add_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  change shear n r s _ - shear n s r _ = 0
  rw [hsh r s, hsh s r]
  ring

lemma rotAction_weighted (r s : Fin q) (p : SymSlot n) :
    rotAction n r s (weighted q p) = 0 := by
  have hv (t : SymSlot n) : rotAction n r s (valueRow q t) = 0 := by
    change action n r s (Finsupp.single (t, 0) 1) - action n s r (Finsupp.single (t, 0) 1) = 0
    simp [action_single]
  unfold weighted
  split_ifs
  · rw [map_add, hv, add_zero]
  · exact hv p

lemma rotAction_confG (r s : Fin q) : rotAction n r s (confG n q) = 0 := by
  unfold confG
  rw [map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [rotAction_product, rot_gram, zero_smul, zero_add, rotAction_weighted, smul_zero]

lemma rotAction_confEquations (r s : Fin q) (w : Row n q) (hw : w ∈ confEquations n q) :
    rotAction n r s w ∈ confEquations n q := by
  unfold confEquations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨v, l, rfl⟩ | ⟨l, rfl⟩
    · rw [rotAction_word, rotAction_F]
      have hsub : wordD q l ((if v = r then F n q s else 0) - (if v = s then F n q r else 0)) =
          wordD q l (if v = r then F n q s else 0) - wordD q l (if v = s then F n q r else 0) := by
        have hlin : ∀ (l' : List (Fin n)) (u₁ u₂ : Row n q),
            wordD q l' (u₁ - u₂) = wordD q l' u₁ - wordD q l' u₂ := by
          intro l'
          induction l' with
          | nil => intro _ _; rfl
          | cons i l' ih =>
            intro u₁ u₂
            change wordD q l' (next q i (u₁ - u₂)) = _
            rw [map_sub, ih]; rfl
        exact hlin l _ _
      rw [hsub]
      refine (confEquations n q).sub_mem ?_ ?_
      · split_ifs
        · exact confWord_F_mem n q s l
        · have hz : ∀ l' : List (Fin n), wordD q l' (0 : Row n q) = 0 := by
            intro l'; induction l' with | nil => rfl | cons i l' ih => simp [wordD, ih]
          rw [hz]; exact zero_mem _
      · split_ifs
        · exact confWord_F_mem n q r l
        · have hz : ∀ l' : List (Fin n), wordD q l' (0 : Row n q) = 0 := by
            intro l'; induction l' with | nil => rfl | cons i l' ih => simp [wordD, ih]
          rw [hz]; exact zero_mem _
    · rw [rotAction_word, rotAction_confG]
      have hz : ∀ l' : List (Fin n), wordD q l' (0 : Row n q) = 0 := by
        intro l'; induction l' with | nil => rfl | cons i l' ih => simp [wordD, ih]
      rw [hz]; exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (confEquations n q).add_mem hx hy
  | smul a x hx ih =>
    rw [rotAction_product]
    exact (confEquations n q).add_mem ((confEquations n q).smul_mem _ hx)
      ((confEquations n q).smul_mem _ ih)

theorem rot_confIdeal (r s : Fin q) (f : RingX n q) (hf : f ∈ confIdeal n q) :
    rot n r s f ∈ confIdeal n q := by
  intro d
  have he := rotAction_confEquations r s _ (hf d)
  have hv : rotAction n r s (valueRow q d) = 0 := by
    change action n r s (Finsupp.single (d, 0) 1) - action n s r (Finsupp.single (d, 0) 1) = 0
    simp [action_single]
  rw [rotAction_product, hv, smul_zero, add_zero] at he
  exact he

lemma rot_first (r s : Fin q) {f : RingX n q} (hf : f ∈ coeffs n q 1) :
    rot n r s f = (∑ i, U s i * pderiv (r, unitMI i) f) - ∑ i, U r i * pderiv (s, unitMI i) f := by
  change shear n r s f - shear n s r f = _
  rw [shear_first r s hf, shear_first s r hf]

/-- Multi-index shift `c ↦ c - e_b + e_a` (valid whenever `c b ≠ 0`). -/
def shiftMI (a b : Fin n) (c : MI n) : MI n :=
  fun j => if j = a then (if j = b then c j else c j + 1) else if j = b then c j - 1 else c j

lemma shiftMI_self (a : Fin n) (c : MI n) : shiftMI a a c = c := by
  funext j; unfold shiftMI; by_cases h : j = a <;> simp [h]

lemma shiftMI_unitMI (a b : Fin n) : shiftMI a b (unitMI b) = unitMI a := by
  funext j; unfold shiftMI unitMI
  by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all

lemma shiftMI_ne_zero (a b : Fin n) {c : MI n} (hc : c b ≠ 0) : shiftMI a b c ≠ 0 := by
  intro h0
  have ha := congrFun h0 a
  unfold shiftMI at ha
  by_cases hab : a = b
  · subst hab; simp [hc] at ha
  · simp [hab] at ha

lemma deg_shiftMI (a b : Fin n) {c : MI n} (hc : c b ≠ 0) : deg (shiftMI a b c) = deg c := by
  by_cases hab : a = b
  · subst hab; rw [shiftMI_self]
  · unfold deg
    rw [← Finset.add_sum_erase Finset.univ (shiftMI a b c) (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) (shiftMI a b c)
        (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
      ← Finset.add_sum_erase Finset.univ c (Finset.mem_univ a),
      ← Finset.add_sum_erase (Finset.univ.erase a) c
        (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase a).erase b, shiftMI a b c x =
        ∑ x ∈ (Finset.univ.erase a).erase b, c x := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxb : x ≠ b := Finset.ne_of_mem_erase hx
      have hxa : x ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx)
      simp [shiftMI, hxa, hxb]
    rw [hrest]
    have ha : shiftMI a b c a = c a + 1 := by simp [shiftMI, hab]
    have hb : shiftMI a b c b = c b - 1 := by simp [shiftMI, Ne.symm hab]
    rw [ha, hb]; omega

lemma shiftMI_add_unit_eq (a b : Fin n) (c : MI n) :
    shiftMI a b (c + unitMI b) = c + unitMI a := by
  funext j; unfold shiftMI unitMI
  by_cases hja : j = a <;> by_cases hjb : j = b <;> simp_all

lemma shiftMI_add_unit_ne (a b i : Fin n) (hi : i ≠ b) {c : MI n} (_hc : c b ≠ 0) :
    shiftMI a b (c + unitMI i) = shiftMI a b c + unitMI i := by
  funext j; unfold shiftMI unitMI
  by_cases hja : j = a <;> by_cases hjb : j = b <;> by_cases hji : j = i
  all_goals simp_all

/-- Infinitesimal domain linear transformation `domShear q a b ∈ gl(n)` acting on jet
coordinates by `X (r, c) ↦ c_b * X (r, shiftMI a b c)`. -/
def domShear (q : ℕ) (a b : Fin n) : Derivation ℝ (RingX n q) (RingX n q) :=
  MvPolynomial.mkDerivation ℝ fun t =>
    if t.2 b = 0 then 0 else C (t.2 b : ℝ) * X (t.1, shiftMI a b t.2)

lemma domShear_X (a b : Fin n) (r : Fin q) (c : MI n) :
    domShear q a b (X (r, c)) = if c b = 0 then 0 else C (c b : ℝ) * X (r, shiftMI a b c) :=
  MvPolynomial.mkDerivation_X _ _ _

lemma domShear_U (a b : Fin n) (r : Fin q) (j : Fin n) :
    domShear q a b (U r j) = if j = b then U r a else 0 := by
  unfold U
  rw [domShear_X]
  by_cases hjb : j = b
  · subst hjb; simp [unitMI, shiftMI_unitMI]
  · simp [unitMI, Ne.symm hjb, hjb]

lemma domShear_closed (a b : Fin n) {f : RingX n q} (hf : f ∈ coeffs n q k) :
    domShear q a b f ∈ coeffs n q k := by
  unfold Universal.coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r, c⟩, ⟨_, hdeg⟩, rfl⟩ := hz
    rw [domShear_X]
    split_ifs with hc
    · exact zero_mem _
    · refine mul_mem ((coeffs n q k).algebraMap_mem _) (coeff_X r ⟨shiftMI_ne_zero a b hc, ?_⟩)
      rw [deg_shiftMI a b hc]; exact hdeg
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

lemma domShear_total (a b i : Fin n) (f : RingX n q) :
    domShear q a b (total q i f) - total q i (domShear q a b f) =
      if i = b then total q a f else 0 := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add x y hx hy =>
    simp only [map_add]
    calc (domShear q a b (total q i x) + domShear q a b (total q i y)) -
          (total q i (domShear q a b x) + total q i (domShear q a b y))
        = (domShear q a b (total q i x) - total q i (domShear q a b x)) +
          (domShear q a b (total q i y) - total q i (domShear q a b y)) := by ring
      _ = (if i = b then total q a x else 0) + (if i = b then total q a y else 0) := by rw [hx, hy]
      _ = if i = b then total q a x + total q a y else 0 := by split_ifs <;> ring
  | mul_X f t hf =>
    obtain ⟨r, c⟩ := t
    have hX : domShear q a b (total q i (X (r, c))) - total q i (domShear q a b (X (r, c))) =
        if i = b then total q a (X (r, c)) else 0 := by
      rw [total_X, domShear_X, domShear_X]
      by_cases hib : i = b
      · subst hib
        rw [ite_eq_left rfl, total_X]
        have hpos : (c + unitMI i) i ≠ 0 := by simp [unitMI]
        rw [ite_eq_right hpos, shiftMI_add_unit_eq]
        by_cases hc0 : c i = 0
        · rw [ite_eq_left hc0, map_zero, sub_zero]
          have h1 : (c + unitMI i) i = 1 := by simp [unitMI, hc0]
          rw [h1]; simp
        · rw [ite_eq_right hc0, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            show total q i (C (c i : ℝ)) = 0 from Derivation.map_algebraMap _ _,
            mul_zero, add_zero, total_X]
          have hadd : shiftMI a i c + unitMI i = c + unitMI a := by
            funext j; unfold shiftMI unitMI
            by_cases hja : j = a <;> by_cases hji : j = i <;> simp_all
            omega
          have hci : ((c + unitMI i) i : ℝ) = (c i : ℝ) + 1 := by simp [unitMI]
          rw [hadd, hci, map_add, map_one]
          ring
      · rw [ite_eq_right hib]
        have hcb : (c + unitMI i) b = c b := by simp [unitMI, Ne.symm hib]
        rw [hcb]
        by_cases hc0 : c b = 0
        · simp [hc0]
        · rw [ite_eq_right hc0, ite_eq_right hc0, shiftMI_add_unit_ne a b i hib hc0,
            Derivation.leibniz, smul_eq_mul, smul_eq_mul,
            show total q i (C (c b : ℝ)) = 0 from Derivation.map_algebraMap _ _,
            mul_zero, add_zero, total_X, sub_self]
    have hcomm : domShear q a b (total q i (f * X (r, c))) - total q i (domShear q a b (f * X (r, c))) =
        f * (domShear q a b (total q i (X (r, c))) - total q i (domShear q a b (X (r, c)))) +
        X (r, c) * (domShear q a b (total q i f) - total q i (domShear q a b f)) := by
      simp only [Derivation.leibniz, smul_eq_mul, map_add]; ring
    rw [hcomm, hX, hf]
    split_ifs
    · simp only [Derivation.leibniz, smul_eq_mul]
    · ring

lemma domShear_first (a b : Fin n) {f : RingX n q} (hf : f ∈ coeffs n q 1) :
    domShear q a b f = ∑ r : Fin q, U r a * pderiv (r, unitMI b) f := by
  unfold Universal.coeffs at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨v, c⟩, h, rfl⟩ := hz
    obtain ⟨j, rfl⟩ := first_index c h
    change domShear q a b (U v j) = _
    rw [domShear_U]
    rw [Finset.sum_eq_single v]
    · by_cases hjb : j = b
      · subst hjb; simp [U, pderiv_X]
      · simp [U, pderiv_X, Universal.unit_inj, hjb]
    · intro r _ hrv; simp [U, pderiv_X, hrv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | algebraMap r => simp
  | add x y _ _ hx hy => simp [hx, hy, mul_add, Finset.sum_add_distrib]
  | mul x y _ _ hx hy =>
    simp only [Derivation.leibniz, smul_eq_mul, hx, hy, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib]
    apply congrArg₂ (· + ·)
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    · exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Weighted single slot basis element at `(s, c)`. -/
def wSlot (q : ℕ) (s : SymSlot n) (c : MI n) : Row n q :=
  if s.out.1 = s.out.2 then Finsupp.single (s, c) 1 + Finsupp.single (s, c) 1
  else Finsupp.single (s, c) 1

lemma wSlot_zero (s : SymSlot n) : wSlot q s 0 = weighted q s := rfl

lemma wSlot_mk (i j : Fin n) (c : MI n) :
    wSlot q (Sym2.mk i j) c =
      if i = j then Finsupp.single (Sym2.mk i j, c) 1 + Finsupp.single (Sym2.mk i j, c) 1
      else Finsupp.single (Sym2.mk i j, c) 1 := by
  unfold wSlot
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨e, d⟩ | ⟨e, d⟩
  · rw [e, d]
  · simp only [e, d, eq_comm (a := j) (b := i)]

lemma next_wSlot (i : Fin n) (s : SymSlot n) (c : MI n) :
    next q i (wSlot q s c) = wSlot q s (c + unitMI i) := by
  unfold wSlot
  split_ifs
  · simp [next_single, inc]
  · simp [next_single, inc]

def symShift (q : ℕ) (a b i j : Fin n) (c : MI n) : Row n q :=
  -(if i = a then wSlot q (Sym2.mk b j) c else 0) -
  (if j = a then wSlot q (Sym2.mk i b) c else 0)

lemma symShift_swap (a b i j : Fin n) (c : MI n) :
    symShift q a b j i c = symShift q a b i j c := by
  unfold symShift
  rw [Sym2.eq_swap (a := b) (b := i), Sym2.eq_swap (a := j) (b := b)]
  abel

def sShift (q : ℕ) (a b : Fin n) (s : SymSlot n) (c : MI n) : Row n q :=
  (if s.out.1 = s.out.2 then (C (1 / 2 : ℝ) : RingX n q) else 1) • symShift q a b s.out.1 s.out.2 c

lemma sShift_weighted_mk (a b i j : Fin n) (c : MI n) :
    (if i = j then sShift q a b (Sym2.mk i j) c + sShift q a b (Sym2.mk i j) c
     else sShift q a b (Sym2.mk i j) c) = symShift q a b i j c := by
  unfold sShift
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨e, d⟩ | ⟨e, d⟩
  · rw [e, d]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ← add_smul, ← map_add,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one, one_smul]
    · rw [ite_eq_right hij, ite_eq_right hij, one_smul]
  · rw [e, d, symShift_swap]
    by_cases hij : i = j
    · subst hij
      rw [ite_eq_left rfl, ite_eq_left rfl, ← add_smul, ← map_add,
        show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, map_one, one_smul]
    · rw [ite_eq_right hij, ite_eq_right (Ne.symm hij), one_smul]

lemma next_sShift (k a b : Fin n) (s : SymSlot n) (c : MI n) :
    next q k (sShift q a b s c) = sShift q a b s (c + unitMI k) := by
  have hsym : next q k (symShift q a b s.out.1 s.out.2 c) =
      symShift q a b s.out.1 s.out.2 (c + unitMI k) := by
    unfold symShift
    rw [map_sub, map_neg]
    congr 1
    · congr 1; split_ifs <;> simp [next_wSlot]
    · split_ifs <;> simp [next_wSlot]
  unfold sShift
  rw [next_product, hsym]
  have hconst : rationalTotal q k (if s.out.1 = s.out.2 then (C (1 / 2 : ℝ) : RingX n q) else 1) = 0 := by
    split_ifs
    · change total q k (C (1 / 2 : ℝ)) = 0
      exact (total q k).map_algebraMap (1 / 2 : ℝ)
    · exact (rationalTotal q k).map_one_eq_zero
  rw [hconst, zero_smul, zero_add]

/-- Infinitesimal `gl(n)` action on `Row n q`: `domShear` on coefficients + multi-index shift
+ contravariant symmetric-tensor shift `sShift`. -/
def domAction (q : ℕ) (a b : Fin n) : Row n q →+ Row n q :=
  Finsupp.liftAddHom fun t : Slot n =>
    { toFun := fun f =>
        Finsupp.single t (domShear q a b f) +
        (if t.2 b = 0 then 0 else Finsupp.single (t.1, shiftMI a b t.2) (C (t.2 b : ℝ) * f)) +
        f • sShift q a b t.1 t.2
      map_zero' := by simp
      map_add' := fun f g => by
        simp only [map_add, mul_add, add_smul, Finsupp.single_add]
        split_ifs <;> abel }

lemma domAction_single (a b : Fin n) (s : SymSlot n) (c : MI n) (f : RingX n q) :
    domAction q a b (Finsupp.single (s, c) f) =
      Finsupp.single (s, c) (domShear q a b f) +
      (if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * f)) +
      f • sShift q a b s c := by
  simp [domAction]

lemma domAction_product (a b : Fin n) (g : RingX n q) (w : Row n q) :
    domAction q a b (g • w) = domShear q a b g • w + g • domAction q a b w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv =>
    simp only [smul_add, map_add, ihu, ihv]; abel
  | single t f =>
    obtain ⟨s, c⟩ := t
    rw [Finsupp.smul_single, domAction_single, domAction_single, smul_eq_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, Finsupp.single_add,
      Finsupp.smul_single, smul_eq_mul, smul_add, smul_add, mul_smul,
      mul_comm (domShear q a b g) f]
    split_ifs <;> simp only [smul_zero, Finsupp.smul_single, smul_eq_mul, mul_left_comm] <;> abel

lemma domAction_next (a b i : Fin n) (w : Row n q) :
    domAction q a b (next q i w) - next q i (domAction q a b w) =
      if i = b then next q a w else 0 := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v ihu ihv =>
    simp only [map_add]
    calc (domAction q a b (next q i u) + domAction q a b (next q i v)) -
          (next q i (domAction q a b u) + next q i (domAction q a b v))
        = (domAction q a b (next q i u) - next q i (domAction q a b u)) +
          (domAction q a b (next q i v) - next q i (domAction q a b v)) := by abel
      _ = (if i = b then next q a u else 0) + (if i = b then next q a v else 0) := by rw [ihu, ihv]
      _ = if i = b then next q a u + next q a v else 0 := by split_ifs <;> abel
  | single t f =>
    obtain ⟨s, c⟩ := t
    rw [next_single, inc, map_add, domAction_single, domAction_single, domAction_single,
      map_add, map_add, next_single, inc, next_product, next_sShift]
    have hD := domShear_total a b i f
    have hD' : domShear q a b (total q i f) = total q i (domShear q a b f) +
        (if i = b then total q a f else 0) := eq_add_of_sub_eq' hD
    have hconst_total (m : ℕ) : total q i (C (m : ℝ) * f) = C (m : ℝ) * total q i f := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        show total q i (C (m : ℝ)) = 0 from Derivation.map_algebraMap _ _,
        mul_zero, add_zero]
    have hA2 : (if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * total q i f)) +
        (if (c + unitMI i) b = 0 then 0 else Finsupp.single (s, shiftMI a b (c + unitMI i)) (C ((c + unitMI i) b : ℝ) * f)) -
        next q i (if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * f)) =
        if i = b then Finsupp.single (s, c + unitMI a) f else 0 := by
      by_cases hib : i = b
      · subst hib
        rw [ite_eq_left rfl]
        have hpos : (c + unitMI i) i ≠ 0 := by simp [unitMI]
        rw [ite_eq_right hpos, shiftMI_add_unit_eq]
        by_cases hc0 : c i = 0
        · rw [ite_eq_left hc0, ite_eq_left hc0, map_zero, zero_add, sub_zero]
          have h1 : (c + unitMI i) i = 1 := by simp [unitMI, hc0]
          rw [h1]; simp
        · rw [ite_eq_right hc0, ite_eq_right hc0, next_single, hconst_total, inc]
          have hadd : shiftMI a i c + unitMI i = c + unitMI a := by
            funext j; unfold shiftMI unitMI
            by_cases hja : j = a <;> by_cases hji : j = i <;> simp_all; omega
          have hci : ((c + unitMI i) i : ℝ) = (c i : ℝ) + 1 := by simp [unitMI]
          rw [hadd, hci, map_add, map_one, add_mul, one_mul, Finsupp.single_add]
          abel
      · rw [ite_eq_right hib]
        have hcb : (c + unitMI i) b = c b := by simp [unitMI, Ne.symm hib]
        rw [hcb]
        by_cases hc0 : c b = 0
        · simp [hc0]
        · rw [ite_eq_right hc0, ite_eq_right hc0, ite_eq_right hc0, next_single, hconst_total,
            inc, shiftMI_add_unit_ne a b i hib hc0]
          abel
    have hA1 : Finsupp.single (s, c) (domShear q a b (total q i f)) +
        Finsupp.single (s, c + unitMI i) (domShear q a b f) -
        (Finsupp.single (s, c) (total q i (domShear q a b f)) +
          Finsupp.single (s, c + unitMI i) (domShear q a b f)) =
        if i = b then Finsupp.single (s, c) (total q a f) else 0 := by
      rw [hD', Finsupp.single_add]
      split_ifs <;> simp
    have hA3 : (total q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i)) -
        (rationalTotal q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i)) = 0 := by
      change (total q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i)) -
        (total q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i)) = 0
      abel
    have hcomb : (Finsupp.single (s, c) (domShear q a b (total q i f)) +
          (if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * total q i f)) +
          total q i f • sShift q a b s c +
          (Finsupp.single (s, c + unitMI i) (domShear q a b f) +
          (if (c + unitMI i) b = 0 then 0 else Finsupp.single (s, shiftMI a b (c + unitMI i)) (C ((c + unitMI i) b : ℝ) * f)) +
          f • sShift q a b s (c + unitMI i))) -
        (Finsupp.single (s, c) (total q i (domShear q a b f)) +
          Finsupp.single (s, c + unitMI i) (domShear q a b f) +
          next q i (if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * f)) +
          (rationalTotal q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i))) =
        (Finsupp.single (s, c) (domShear q a b (total q i f)) +
          Finsupp.single (s, c + unitMI i) (domShear q a b f) -
          (Finsupp.single (s, c) (total q i (domShear q a b f)) +
            Finsupp.single (s, c + unitMI i) (domShear q a b f))) +
        ((if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * total q i f)) +
          (if (c + unitMI i) b = 0 then 0 else Finsupp.single (s, shiftMI a b (c + unitMI i)) (C ((c + unitMI i) b : ℝ) * f)) -
          next q i (if c b = 0 then 0 else Finsupp.single (s, shiftMI a b c) (C (c b : ℝ) * f))) +
        ((total q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i)) -
          (rationalTotal q i f • sShift q a b s c + f • sShift q a b s (c + unitMI i))) := by
      abel
    rw [hcomb, hA1, hA2, hA3, add_zero]
    split_ifs <;> simp [next_single, inc]

lemma domAction_weighted_mk (a b i j : Fin n) :
    domAction q a b (weighted q (Sym2.mk i j)) = symShift q a b i j 0 := by
  rw [weighted_mk]
  have hv : domAction q a b (valueRow q (Sym2.mk i j)) = sShift q a b (Sym2.mk i j) 0 := by
    unfold valueRow
    rw [domAction_single]
    simp
  by_cases hij : i = j
  · rw [ite_eq_left hij, map_add, hv, ← sShift_weighted_mk a b i j 0, ite_eq_left hij]
  · rw [ite_eq_right hij, hv, ← sShift_weighted_mk a b i j 0, ite_eq_right hij]

lemma domAction_F (a b : Fin n) (r : Fin q) : domAction q a b (F n q r) = 0 := by
  rw [F_div]
  simp only [div, flux]
  rw [map_sum]
  have hstep (i : Fin n) :
      domAction q a b (next q i (∑ j : Fin n, U r j • weighted q (Sym2.mk i j))) =
      next q i (domAction q a b (∑ j : Fin n, U r j • weighted q (Sym2.mk i j))) +
      (if i = b then next q a (∑ j : Fin n, U r j • weighted q (Sym2.mk i j)) else 0) :=
    eq_add_of_sub_eq' (domAction_next a b i _)
  rw [Finset.sum_congr rfl fun i _ => hstep i, Finset.sum_add_distrib]
  have h2 : (∑ i : Fin n, if i = b then next q a (∑ j : Fin n, U r j • weighted q (Sym2.mk i j)) else 0) =
      next q a (∑ j : Fin n, U r j • weighted q (Sym2.mk b j)) := by
    simp
  have h1 (i : Fin n) :
      domAction q a b (∑ j : Fin n, U r j • weighted q (Sym2.mk i j)) =
      -(if i = a then ∑ j : Fin n, U r j • weighted q (Sym2.mk b j) else 0) := by
    simp only [map_sum, domAction_product, domShear_U, domAction_weighted_mk, symShift,
      wSlot_zero, smul_sub, smul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    have hjb : (∑ j : Fin n, U r j • if j = a then weighted q (Sym2.mk i b) else 0) =
        U r a • weighted q (Sym2.mk i b) := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro j _ hja'; simp [hja']
      · intro h; exact (h (Finset.mem_univ _)).elim
    have h1' : (∑ j : Fin n, (if j = b then U r a else 0) • weighted q (Sym2.mk i j)) =
        U r a • weighted q (Sym2.mk i b) := by
      rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb'; simp [hjb']
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [h1', hjb]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  simp_rw [h1, h2]
  rw [Finset.sum_eq_single a]
  · simp [map_neg]
  · intro i _ hia; simp [hia]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma domAction_confG (a b : Fin n) : domAction q a b (confG n q) = 0 := by
  unfold confG
  simp only [map_sum, domAction_product, domAction_weighted_mk, symShift, wSlot_zero]
  have hdG (i j : Fin n) :
      (∑ r : Fin q, domShear q a b (U r i * U r j)) =
      (if i = b then ∑ r : Fin q, U r a * U r j else 0) +
      (if j = b then ∑ r : Fin q, U r i * U r a else 0) := by
    simp only [Derivation.leibniz, smul_eq_mul, domShear_U, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    · by_cases hi : i = b <;> simp [hi, mul_comm]
    · by_cases hj : j = b <;> simp [hj]
  simp_rw [hdG, add_smul, smul_sub, smul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  have hA : (∑ i : Fin n, ∑ j : Fin n,
      (if i = b then ∑ r : Fin q, U r a * U r j else 0) • weighted q (Sym2.mk i j)) =
      ∑ j : Fin n, (∑ r : Fin q, U r a * U r j) • weighted q (Sym2.mk b j) := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro i _ hib; simp [hib]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hB : (∑ i : Fin n, ∑ j : Fin n,
      (if j = b then ∑ r : Fin q, U r i * U r a else 0) • weighted q (Sym2.mk i j)) =
      ∑ i : Fin n, (∑ r : Fin q, U r i * U r a) • weighted q (Sym2.mk i b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro j _ hjb; simp [hjb]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hC : (∑ i : Fin n, ∑ j : Fin n,
      (∑ r : Fin q, U r i * U r j) • if i = a then weighted q (Sym2.mk b j) else 0) =
      ∑ j : Fin n, (∑ r : Fin q, U r a * U r j) • weighted q (Sym2.mk b j) := by
    rw [Finset.sum_eq_single a]
    · simp
    · intro i _ hia; simp [hia]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hD : (∑ i : Fin n, ∑ j : Fin n,
      (∑ r : Fin q, U r i * U r j) • if j = a then weighted q (Sym2.mk i b) else 0) =
      ∑ i : Fin n, (∑ r : Fin q, U r i * U r a) • weighted q (Sym2.mk i b) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro j _ hja; simp [hja]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hA, hB, hC, hD]
  abel

lemma domAction_word_mem (a b : Fin n) (w : Row n q) (hw : w ∈ confEquations n q)
    (hdw : domAction q a b w ∈ confEquations n q) (l : List (Fin n)) :
    domAction q a b (wordD q l w) ∈ confEquations n q := by
  induction l generalizing w with
  | nil => exact hdw
  | cons i l ih =>
    apply ih (next q i w) (confEquations_closed n q i w hw)
    have h := eq_add_of_sub_eq' (domAction_next a b i w)
    rw [h]
    refine (confEquations n q).add_mem (confEquations_closed n q i _ hdw) ?_
    split_ifs
    · exact confEquations_closed n q a w hw
    · exact zero_mem _

lemma domAction_confEquations (a b : Fin n) (w : Row n q) (hw : w ∈ confEquations n q) :
    domAction q a b w ∈ confEquations n q := by
  unfold confEquations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    rcases hw with ⟨r, l, rfl⟩ | ⟨l, rfl⟩
    · exact domAction_word_mem a b (F n q r) (confWord_F_mem n q r [])
        (by rw [domAction_F]; exact zero_mem _) l
    · exact domAction_word_mem a b (confG n q) (confWord_G_mem n q [])
        (by rw [domAction_confG]; exact zero_mem _) l
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact (confEquations n q).add_mem hx hy
  | smul c x hx ih =>
    rw [domAction_product]
    exact (confEquations n q).add_mem ((confEquations n q).smul_mem _ hx)
      ((confEquations n q).smul_mem _ ih)

theorem domShear_confIdeal (a b : Fin n) (f : RingX n q) (hf : f ∈ confIdeal n q) :
    domShear q a b f ∈ confIdeal n q := by
  intro d
  have he := domAction_confEquations a b _ (hf d)
  rw [domAction_product] at he
  have hs_mem : f • domAction q a b (valueRow q d) ∈ confEquations n q := by
    have hval : domAction q a b (valueRow q d) = sShift q a b d 0 := by
      unfold valueRow; rw [domAction_single]; simp
    rw [hval]
    unfold sShift symShift
    have hw_mem (s : SymSlot n) : f • wSlot q s 0 ∈ confEquations n q := by
      rw [wSlot_zero]
      exact (confWeight_ideal n q ▸ hf) s
    rw [smul_comm]
    refine (confEquations n q).smul_mem _ ?_
    rw [smul_sub, smul_neg]
    refine (confEquations n q).sub_mem ((confEquations n q).neg_mem ?_) ?_
    · split_ifs
      · exact hw_mem _
      · simp
    · split_ifs
      · exact hw_mem _
      · simp
  exact (confEquations n q).add_mem_iff_left hs_mem |>.mp he

/-- Generic derivation stability of minimal primes of `confContracted n q k`. -/
theorem deriv_confMinimal {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    (D : Derivation ℝ (RingX n q) (RingX n q))
    (hD_closed : ∀ g, g ∈ coeffs n q k → D g ∈ coeffs n q k)
    (hD_ideal : ∀ g, g ∈ confIdeal n q → D g ∈ confIdeal n q)
    (p : Point n q K)
    (generic : component k p.toRingHom ∈ (confContracted n q k).minimalPrimes)
    (f : RingX n q) (hf : f ∈ coeffs n q k) (hz : p f = 0) : p (D f) = 0 := by
  by_contra hn
  have induction_step (m : ℕ) (g : RingX n q) (hg : g ∈ coeffs n q k)
      (hm : f ^ m * g ∈ confIdeal n q) : p g = 0 := by
    induction m generalizing g with
    | zero =>
      have h : (⟨g, hg⟩ : coeffs n q k) ∈ confContracted n q k := by
        change g ∈ confIdeal n q; simpa using hm
      exact generic.1.2 h
    | succ m ih =>
      let y := f * D g + (m + 1 : RingX n q) * g * D f
      have hy : y ∈ coeffs n q k :=
        add_mem (mul_mem hf (hD_closed g hg))
          (mul_mem (mul_mem (add_mem (natCast_mem _ _) (one_mem _)) hg) (hD_closed f hf))
      have he : f ^ m * y = D (f ^ (m + 1) * g) := by
        unfold y
        rw [Derivation.leibniz, Derivation.leibniz_pow, Nat.add_sub_cancel, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one, pow_succ]
        simp only [smul_eq_mul]; ring
      have h := ih y hy (he.symm ▸ hD_ideal _ hm)
      simp only [y, map_add, map_mul, hz, zero_mul, zero_add, map_natCast, map_one] at h
      have hm' : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hn)).resolve_left hm'
  have hfp : (⟨f, hf⟩ : coeffs n q k) ∈ component k p.toRingHom := hz
  obtain ⟨d, hd, m, hm⟩ := separate_component generic hfp
  have he : (f * d.val) ^ m ∈ confIdeal n q := hm
  rw [mul_pow] at he
  have hd0 : p d.val ≠ 0 := hd
  exact (pow_ne_zero m hd0) ((map_pow p d.val m).symm.trans
    (induction_step m _ (pow_mem d.property m) he))

/-- **Order-1 Inactivity for `confIdeal`**: at any minimal prime of `confContracted n q k`
with `p (detPhi n q) ≠ 0`, no order-1 equation can be active. -/
theorem conf_first_inactive {K : Type*} [Field K] [CharZero K] [Algebra ℝ K]
    (p : Point n q K)
    (generic : component k p.toRingHom ∈ (confContracted n q k).minimalPrimes)
    (hdet : p (detPhi n q) ≠ 0) (hk : 1 ≤ k)
    {f : RingX n q} (hf : f ∈ coeffs n q 1) (hz : p f = 0)
    (u : Index n q) (hu : u ∈ level n q 1) : p (pderiv u f) = 0 := by
  obtain ⟨r, c⟩ := u
  obtain ⟨i, rfl⟩ := first_index c (mem_level.mp hu)
  let A : Matrix (Fin q) (Fin n) K := Matrix.of fun s j => p (U s j)
  let P : Matrix (Fin q) (Fin n) K := Matrix.of fun s j => p (pderiv (s, unitMI j) f)
  have hG : (Aᵀ * A).det ≠ 0 := by
    have hmat : p.toRingHom.mapMatrix (Matrix.of fun a b : Fin n => ∑ s : Fin q, U s a * U s b) =
        Aᵀ * A := by
      ext a b; simp [A, Matrix.mul_apply, map_sum, map_mul]
    have hd : p (detPhi n q) = (Aᵀ * A).det := by
      change p.toRingHom _ = _
      rw [detPhi, RingHom.map_det, hmat]
    rwa [← hd]
  have hATP : Aᵀ * P = 0 := by
    ext a b
    have h := deriv_confMinimal (domShear q a b) (fun _ hg => domShear_closed a b hg)
      (domShear_confIdeal a b) p generic f (coeff_mono hk hf) hz
    rw [domShear_first a b hf, map_sum] at h
    simpa [A, P, Matrix.mul_apply] using h
  have hPAT : P * Aᵀ = A * Pᵀ := by
    ext s₁ s₂
    have h := deriv_confMinimal (rot n s₁ s₂) (fun _ hg => rot_closed s₁ s₂ hg)
      (rot_confIdeal s₁ s₂) p generic f (coeff_mono hk hf) hz
    rw [rot_first s₁ s₂ hf, map_sub, map_sum, map_sum] at h
    have heq := sub_eq_zero.mp h
    simpa [A, P, Matrix.mul_apply, mul_comm] using heq
  have hPAA : P * (Aᵀ * A) = 0 := by
    calc P * (Aᵀ * A) = (P * Aᵀ) * A := (Matrix.mul_assoc _ _ _).symm
      _ = (A * Pᵀ) * A := by rw [hPAT]
      _ = A * (Pᵀ * A) := Matrix.mul_assoc _ _ _
      _ = A * (Aᵀ * P)ᵀ := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = 0 := by rw [hATP, Matrix.transpose_zero, Matrix.mul_zero]
  have hP0 : P = 0 := by
    have h1 := congrArg (· * (Aᵀ * A).adjugate) hPAA
    rw [Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
      Matrix.zero_mul] at h1
    exact (smul_eq_zero.mp h1).resolve_left hG
  exact congrFun (congrFun hP0 r) i

end Symmetries

-- ============================================================================
-- Section 2: Conformal Two-Jet, `confRelations`, `conf_good_direction`, `conf_gradient_injective`
-- ============================================================================

section TwoJetConf

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a d : ℕ}

/-- Nonvanishing of `p (detPhi n q)` over ANY field `K` implies injectivity of `first (twoJet p)`. -/
lemma first_injective_of_detPhi (p : Point n q K) (hdet : p (detPhi n q) ≠ 0) :
    Function.Injective (first (twoJet p)) := by
  let A : Matrix (Fin q) (Fin n) K := Matrix.of fun r i => p (U r i)
  have hG : (Aᵀ * A).det ≠ 0 := by
    have hmat : p.toRingHom.mapMatrix (Matrix.of fun a b : Fin n => ∑ s : Fin q, U s a * U s b) =
        Aᵀ * A := by
      ext a b; simp [A, Matrix.mul_apply, map_sum, map_mul]
    have hd : p (detPhi n q) = (Aᵀ * A).det := by
      change p.toRingHom _ = _
      rw [detPhi, RingHom.map_det, hmat]
    rwa [← hd]
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hAv : A *ᵥ v = 0 := by
    funext r
    have hr := congrFun hv r
    simpa [first_apply, twoJet, A, Matrix.mulVec, dotProduct] using hr
  have hGv : (Aᵀ * A) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hAv, Matrix.mulVec_zero]
  have h1 := congrArg (fun w => (Aᵀ * A).adjugate *ᵥ w) hGv
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at h1
  exact (smul_eq_zero.mp h1).resolve_left hG

/-- Conformal two-jet `Pair K n →ₗ[K] Vec K (q + 1)` appending the conformal trace `G_p(e)`
as the last component `Fin.last q`. -/
def twoJetConf (p : Point n q K) : Pair K n →ₗ[K] Vec K (q + 1) where
  toFun := fun u =>
    Fin.lastCases
      (∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin q, p (U r i) * p (U r j)) * u.1 (Sym2.mk i j))
      (twoJet p u)
  map_add' := fun u v => by
    ext t
    refine Fin.lastCases ?_ (fun r => ?_) t
    · simp [mul_add, Finset.sum_add_distrib]
    · simp
  map_smul' := fun c u => by
    ext t
    refine Fin.lastCases ?_ (fun r => ?_) t
    · simp [Finset.mul_sum, mul_left_comm]
    · simp

lemma twoJetConf_castSucc (p : Point n q K) (u : Pair K n) (r : Fin q) :
    twoJetConf p u r.castSucc = twoJet p u r := by
  simp [twoJetConf]

lemma twoJetConf_last (p : Point n q K) (u : Pair K n) :
    twoJetConf p u (Fin.last q) =
      ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin q, p (U r i) * p (U r j)) * u.1 (Sym2.mk i j) := by
  simp [twoJetConf]

lemma first_twoJetConf_inj (p : Point n q K) (hdet : p (detPhi n q) ≠ 0) :
    Function.Injective (fun y : Vec K n => twoJetConf p (0, y)) := by
  intro y₁ y₂ h
  apply first_injective_of_detPhi p hdet
  ext r
  have hr := congrFun h r.castSucc
  simpa [twoJetConf_castSucc, first_apply] using hr

/-- Constrained conformal differential relations:
`t ∈ relations ℝ (twoJetConf p)` with `range t ≤ ker (twoJetConf p)`. -/
def confRelations (p : Point n q K) : Submodule K (Vec K (q + 1) →ₗ[K] Pair K n) where
  carrier := {t | t ∈ relations ℝ (twoJetConf p) ∧ LinearMap.range t ≤ LinearMap.ker (twoJetConf p)}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun {t₁ t₂} h₁ h₂ =>
    ⟨add_mem h₁.1 h₂.1, by
      rintro _ ⟨v, rfl⟩
      change twoJetConf p (t₁ v + t₂ v) = 0
      rw [map_add, h₁.2 ⟨v, rfl⟩, h₂.2 ⟨v, rfl⟩, add_zero]⟩
  smul_mem' := fun c {t} ht =>
    ⟨Submodule.smul_mem _ c ht.1, by
      rintro _ ⟨v, rfl⟩
      change twoJetConf p (c • t v) = 0
      rw [map_smul, ht.2 ⟨v, rfl⟩, smul_zero]⟩

lemma confRelations_contains (p : Point n q K) :
    ContainsNormals (twoJetConf p) (symbol ℝ K n) (confRelations p) where
  plain := fun u hz c hc =>
    ⟨(TwoJet.contains ℝ (twoJetConf p)).plain u hz c hc, by
      rintro _ ⟨v, rfl⟩
      change twoJetConf p (c v • u) = 0
      rw [map_smul, hz, smul_zero]⟩
  stacked := fun x hx u hz he b c hc =>
    ⟨(TwoJet.contains ℝ (twoJetConf p)).stacked x hx u hz he b c hc, by
      rintro _ ⟨v, rfl⟩
      change twoJetConf p (c v • u) = 0
      rw [map_smul, hz, smul_zero]⟩

/-- Linear functional measuring `traceForm (vary (twoJetConf p) δ) t` on jet variations `z`. -/
def measureConf (p : Point n q K) (t : Tangent n (q + 1) K) (z : Index n q → K) : K :=
  (∑ r : Fin q,
    ((∑ i : Fin n, ∑ j : Fin n, z (r, unitMI j + unitMI i) *
      (t (Pi.single r.castSucc 1)).1 (Sym2.mk i j)) +
     ∑ j : Fin n, z (r, unitMI j) * (t (Pi.single r.castSucc 1)).2 j)) +
  2 * ∑ r : Fin q, ∑ j : Fin n, z (r, unitMI j) *
    (∑ i : Fin n, p (U r i) * (t (Pi.single (Fin.last q) 1)).1 (Sym2.mk i j))

def formConf (p : Point n q K) : Tangent n (q + 1) K →ₗ[K] Dual K (Index n q → K) :=
  LinearMap.mk₂ K (measureConf p)
    (by
      intro t₁ t₂ z
      simp only [measureConf, LinearMap.add_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        mul_add, Finset.sum_add_distrib]
      ring)
    (by
      intro c t z
      simp only [measureConf, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_add, mul_left_comm])
    (by
      intro t z₁ z₂
      simp only [measureConf, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      ring)
    (by
      intro t c z
      simp only [measureConf, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_add]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring)
          (Finset.sum_congr rfl fun j _ => by ring)
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun i _ => by ring)

lemma formConf_congr (p : Point n q K) (t : Tangent n (q + 1) K) {z w : Index n q → K}
    (h : ∀ u ∈ level n q 2, z u = w u) : formConf p t z = formConf p t w := by
  have hh (r : Fin q) (i j : Fin n) : z (r, unitMI j + unitMI i) = w (r, unitMI j + unitMI i) :=
    h _ (mem_level.mpr ⟨fun e => by
      have hh : deg (unitMI j + unitMI i) = deg (0 : MI n) := congrArg deg e
      rw [deg_step] at hh; simp [deg, unitMI] at hh,
      by rw [deg_step]; simp [deg, unitMI]⟩)
  have hu (r : Fin q) (i : Fin n) : z (r, unitMI i) = w (r, unitMI i) :=
    h _ (mem_level.mpr ⟨fun e => (unitMI_pos i).ne (congrArg toLex e.symm), by simp [deg, unitMI]⟩)
  change measureConf p t z = measureConf p t w
  simp only [measureConf, hh, hu]

lemma vary_twoJetConf_last (p : Point n q K) (δ : Derivation ℝ K K) (u : Pair K n) :
    vary (twoJetConf p) δ u (Fin.last q) =
      2 * ∑ r : Fin q, ∑ j : Fin n, δ (p (U r j)) * (∑ i : Fin n, p (U r i) * u.1 (Sym2.mk i j)) := by
  change δ (twoJetConf p u (Fin.last q)) - twoJetConf p (dPair δ u) (Fin.last q) = _
  simp only [twoJetConf_last, dPair, map_sum, Derivation.leibniz, smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_sub_cancel_left]
  have h1 : (∑ i : Fin n, ∑ j : Fin n,
      u.1 (Sym2.mk i j) * (∑ r : Fin q, p (U r i) * δ (p (U r j)) +
        ∑ r : Fin q, p (U r j) * δ (p (U r i)))) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
        u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j)) + p (U r j) * δ (p (U r i))) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [h1]
  have hswap : (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q, u.1 (Sym2.mk i j) * (p (U r j) * δ (p (U r i)))) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q, u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun r _ => by rw [Sym2.eq_swap]
  have h2 : (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q,
        u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j)) + p (U r j) * δ (p (U r i)))) =
      2 * ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q, u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j))) := by
    simp_rw [mul_add, Finset.sum_add_distrib, hswap]; ring
  rw [h2]; congr 1
  calc (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin q, u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j))))
      = ∑ i : Fin n, ∑ r : Fin q, ∑ j : Fin n, u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j))) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ r : Fin q, ∑ i : Fin n, ∑ j : Fin n, u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j))) :=
          Finset.sum_comm
    _ = ∑ r : Fin q, ∑ j : Fin n, ∑ i : Fin n, u.1 (Sym2.mk i j) * (p (U r i) * δ (p (U r j))) :=
          Finset.sum_congr rfl fun r _ => Finset.sum_comm
    _ = ∑ r : Fin q, ∑ j : Fin n, δ (p (U r j)) * ∑ i : Fin n, p (U r i) * u.1 (Sym2.mk i j) := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring

lemma trace_vary_conf (p : Point n q K) (δ : Derivation ℝ K K) (t : Tangent n (q + 1) K) :
    traceForm (vary (twoJetConf p) δ) t = formConf p t (fun j => δ (p (X j))) := by
  change (∑ idx : Fin (q + 1), vary (twoJetConf p) δ (t (Pi.single idx 1)) idx) = _
  rw [Fin.sum_univ_castSucc]
  change (∑ r : Fin q, vary (twoJetConf p) δ (t (Pi.single r.castSucc 1)) r.castSucc) +
      vary (twoJetConf p) δ (t (Pi.single (Fin.last q) 1)) (Fin.last q) = _
  have hcast (r : Fin q) :
      vary (twoJetConf p) δ (t (Pi.single r.castSucc 1)) r.castSucc =
      vary (twoJet p) δ (t (Pi.single r.castSucc 1)) r := by
    simp [vary, twoJetConf_castSucc]
  simp_rw [hcast, vary_at, vary_twoJetConf_last]
  rfl

lemma trace_separates_conf [CharZero K] (p : Point n q K) (hdet : p (detPhi n q) ≠ 0)
    (t : Tangent n (q + 1) K) (hker : LinearMap.range t ≤ LinearMap.ker (twoJetConf p))
    (h : ∀ z, formConf p t z = 0) : t = 0 := by
  classical
  have hfull := first_injective_of_detPhi p hdet
  have hcast1 (r : Fin q) : (t (Pi.single r.castSucc 1)).1 = 0 := by
    ext s
    let F := (Finset.univ : Finset (Fin n × Fin n)).filter fun b => Sym2.mk b.1 b.2 = s
    have hp : F.Nonempty := ⟨s.out, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Sym2.mk_fst_out_snd_out s⟩⟩
    have he := h (Pi.single (r, pairIndex s) (1 : K))
    change measureConf p t _ = 0 at he
    have hv (r' : Fin q) (l : Fin n) : (r', unitMI l) ≠ (r, pairIndex s) :=
      fun heq => unit_ne_pair _ _ l (congrArg Prod.snd heq)
    have hlast0 : (∑ r' : Fin q, ∑ j : Fin n,
        (Pi.single (r, pairIndex s) (1 : K) : Index n q → K) (r', unitMI j) *
          (∑ i : Fin n, p (U r' i) * (t (Pi.single (Fin.last q) 1)).1 (Sym2.mk i j))) = 0 :=
      Finset.sum_eq_zero fun r' _ => Finset.sum_eq_zero fun j _ => by
        rw [Pi.single_eq_of_ne (hv r' j), zero_mul]
    rw [measureConf, hlast0, mul_zero, add_zero, Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at he
    · have hv2 (l : Fin n) : unitMI l ≠ pairIndex s := unit_ne_pair _ _ l
      simp only [Pi.single_apply, Prod.mk.injEq, hv2, and_false, ↓reduceIte, zero_mul,
        Finset.sum_const_zero, add_zero, true_and, double_slot, ite_mul, one_mul] at he
      have hsum : ∑ b ∈ F, (t (Pi.single r.castSucc 1)).1 s = 0 := by
        unfold F
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        convert he using 1
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases h' : Sym2.mk i j = s <;> simp [h']
      rw [Finset.sum_const, nsmul_eq_mul] at hsum
      exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Finset.card_pos.mpr hp |>.ne')
    · intro r' _ hr'
      simp [hr']
  have hcast (r : Fin q) : t (Pi.single r.castSucc 1) = 0 := by
    have h0 : twoJetConf p (t (Pi.single r.castSucc 1)) = 0 := hker ⟨Pi.single r.castSucc 1, rfl⟩
    have h2 : (t (Pi.single r.castSucc 1)).2 = 0 := by
      apply hfull
      rw [map_zero]
      ext s
      have hs := congrFun h0 s.castSucc
      rw [twoJetConf_castSucc] at hs
      have h1 : t (Pi.single r.castSucc 1) = (0, (t (Pi.single r.castSucc 1)).2) :=
        Prod.ext (hcast1 r) rfl
      rw [h1] at hs
      exact hs
    exact Prod.ext (hcast1 r) h2
  have hlast1 : (t (Pi.single (Fin.last q) 1)).1 = 0 := by
    have hcol (j : Fin n) : (fun i : Fin n => (t (Pi.single (Fin.last q) 1)).1 (Sym2.mk i j)) = 0 := by
      apply hfull
      rw [map_zero]
      ext r
      have he := h (Pi.single (r, unitMI j) (1 : K))
      change measureConf p t _ = 0 at he
      simp only [measureConf, hcast, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add] at he
      rw [Finset.sum_eq_single r] at he
      · rw [Finset.sum_eq_single j] at he
        · simp only [Pi.single_apply, ↓reduceIte, one_mul] at he
          have h2ne : (2 : K) ≠ 0 := by norm_num
          have hsum := (mul_eq_zero.mp he).resolve_left h2ne
          simpa [first_eval] using hsum
        · intro j' _ hj'; simp [Universal.unit_inj, hj']
        · intro h'; exact (h' (Finset.mem_univ _)).elim
      · intro r' _ hr'
        refine Finset.sum_eq_zero fun j' _ => by simp [hr']
      · intro h'; exact (h' (Finset.mem_univ _)).elim
    ext s
    have h1 := congrFun (hcol s.out.2) s.out.1
    simpa [Sym2.mk_fst_out_snd_out] using h1
  have hlast : t (Pi.single (Fin.last q) 1) = 0 := by
    have h0 : twoJetConf p (t (Pi.single (Fin.last q) 1)) = 0 := hker ⟨Pi.single (Fin.last q) 1, rfl⟩
    have h2 : (t (Pi.single (Fin.last q) 1)).2 = 0 := by
      apply hfull
      rw [map_zero]
      ext s
      have hs := congrFun h0 s.castSucc
      rw [twoJetConf_castSucc] at hs
      have h1 : t (Pi.single (Fin.last q) 1) = (0, (t (Pi.single (Fin.last q) 1)).2) :=
        Prod.ext hlast1 rfl
      rw [h1] at hs
      exact hs
    exact Prod.ext hlast1 h2
  apply LinearMap.ext
  intro y
  have hy : y = ∑ idx : Fin (q + 1), y idx • (Pi.single idx 1 : Vec K (q + 1)) := by
    ext i; simp [Pi.single_apply, Finset.sum_apply]
  rw [hy, map_sum, Fin.sum_univ_castSucc]
  simp [hcast, hlast]

theorem conf_low_of_small [CharZero K] (p : Point n q K) (hdet : p (detPhi n q) ≠ 0)
    (hk : 2 ≤ k) (h : Small p k d) : finrank K (confRelations p) ≤ d := by
  obtain ⟨S, hs, hi, hb⟩ := h
  let B := level n q k \ S
  let T := confRelations p
  let L : T →ₗ[K] Dual K (B → K) :=
    { toFun := fun t => (formConf p t.val).comp (extendZero B)
      map_add' := by intros; apply LinearMap.ext; intro z; simp
      map_smul' := by intros; apply LinearMap.ext; intro z; simp }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    apply Subtype.ext
    apply trace_separates_conf p hdet t.val t.property.2
    intro z
    obtain ⟨δ, hδ⟩ := prescribe p hi z
    let w (i : Index n q) := δ (p (X i))
    have hw : formConf p t.val w = 0 := by
      rw [show w = (fun i => δ (p (X i))) from rfl, ← trace_vary_conf]
      have ht' : t.val ∈ relations ℝ (twoJetConf p) := t.property.1
      simp only [relations, Submodule.mem_iInf, LinearMap.mem_ker] at ht'
      exact ht' δ
    let y : B → K := fun i => z i - w i
    have e : formConf p t.val (extendZero B y) = 0 := LinearMap.congr_fun ht y
    have hz : formConf p t.val z = formConf p t.val (extendZero B y + w) := by
      apply formConf_congr
      intro i h'
      obtain ⟨hi', hdeg⟩ := mem_level.mp h'
      by_cases his : i ∈ S
      · have hnot : i ∉ B := fun h'' => (Finset.mem_sdiff.mp h'').2 his
        simp [extendZero, hnot, w, hδ i his]
      · have hin : i ∈ B := Finset.mem_sdiff.mpr ⟨mem_level.mpr ⟨hi', hdeg.trans hk⟩, his⟩
        simp [extendZero, hin, y]
    rw [hz, map_add, e, hw, add_zero]
  have bd := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq, Module.finrank_pi, Fintype.card_coe] at bd
  exact bd.trans hb

theorem conf_good_direction (hn : 0 < n) (p : Point n (slots n) K)
    (hdet : p (detPhi n (slots n)) ≠ 0)
    (low : finrank K (confRelations p) ≤ n) :
    ∃ x : Vec ℝ n, x ≠ 0 ∧
      ∀ u, twoJetConf p u = 0 → symbol ℝ K n u x = 0 → u = 0 := by
  by_contra! h
  have hlt : slots n < slots n + 1 := Nat.lt_succ_self _
  have hgap := TwoJet.conormal_gap (k := ℝ) hn hlt (twoJetConf p) (first_twoJetConf_inj p hdet)
    (confRelations p) (confRelations_contains p) (fun x hx => by
      obtain ⟨u, hz, he, hu⟩ := h x hx; exact ⟨u, hu, hz, he⟩)
  exact Nat.not_lt_of_ge low hgap

lemma fixed_twoJetConf (p : Point n q K) (ha : 2 ≤ a) (δ : Derivation ℝ K K)
    (hd : fixes p a δ) : vary (twoJetConf p) δ = 0 := by
  have hU (r : Fin q) (i : Fin n) : δ (p (U r i)) = 0 :=
    fixed_coeff p δ hd (coeff_mono (Nat.le_trans (by decide : 1 ≤ 2) ha) (first_mem (k := 0) r i))
  have htwo := fixed_twoJet p ha δ hd
  apply LinearMap.ext
  intro u
  ext t
  refine Fin.lastCases ?_ (fun r => ?_) t
  · rw [vary_twoJetConf_last]; simp [hU]
  · change vary (twoJetConf p) δ u r.castSucc = 0
    have h1 : vary (twoJetConf p) δ u r.castSucc = vary (twoJet p) δ u r := by
      simp [vary, twoJetConf_castSucc]
    rw [h1, htwo]; rfl

theorem conf_gradient_injective [CharZero K] (hn : 0 < n) (p : Point n (slots n) K)
    (hdet : p (detPhi n (slots n)) ≠ 0) (low : finrank K (confRelations p) ≤ n)
    (ha : 2 ≤ a) (free : freeLayer p a)
    {f : RingX n (slots n)} (hf : f ∈ coeffs n (slots n) a) (u : Index n (slots n))
    (hu : u ∈ level n (slots n) a) (he : deg u.2 = a) (hw : p (pderiv u f) ≠ 0)
    (v : Pair K n) (hz : twoJetConf p v = 0) (hg : symbol K K n v (gradient p f) = 0) :
    v = 0 := by
  obtain ⟨x, _, good⟩ := conf_good_direction hn p hdet low
  obtain ⟨δ, hd, hδ⟩ := motion p free hf u hu he hw (embed K x)
  exact along_derivation (twoJetConf p) δ (fixed_twoJetConf p ha δ hd)
    (gradient p f) x hδ good v hz hg

end TwoJetConf

-- ============================================================================
-- Section 3: Conformal Stacked Minor (`conf_singular` & `conf_no_free_extension`)
-- ============================================================================

section StackedConf

variable {K : Type*} [Field K] [Algebra ℝ K] {n q k a : ℕ}

/-- Coefficient vector of `confG n q` in the `weighted q` basis. -/
def confGVec (n q : ℕ) : SymVec n (RingX n q) :=
  ∑ i : Fin n, ∑ j : Fin n, (∑ r : Fin q, U r i * U r j) • unitRows (RingX n q) (Sym2.mk i j)

lemma confGVec_mem (n q : ℕ) (s : SymSlot n) : confGVec n q s ∈ coeffs n q 1 := by
  simp only [confGVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact (coeffs n q 1).sum_mem fun i _ => (coeffs n q 1).sum_mem fun j _ =>
    mul_mem ((coeffs n q 1).sum_mem fun r _ => mul_mem (first_mem (k := 0) r i) (first_mem (k := 0) r j))
      (unit_mem _ _)

lemma eval_confGVec (n q : ℕ) :
    Fintype.linearCombination (RingX n q) (weighted q) (confGVec n q) = confG n q := by
  simp only [confGVec, confG, map_sum, map_smul, eval_unit]

lemma pairing_confGVec (p : Point n q K) (e : SymVec n K) :
    pairing p e (confGVec n q) = twoJetConf p (e, 0) (Fin.last q) := by
  simp only [confGVec, twoJetConf_last, map_sum, pairing_scale, pairing_unit, map_mul]

/-- Normal + conformal-trace matrix `normalMatrix c + γ • confGVec`. -/
def confNormalMatrix (c : SymSlot n → Weights n q) (γ : SymSlot n → RingX n q) :
    Matrix (SymSlot n) (SymSlot n) (RingX n q) :=
  normalMatrix (rationalTotal q) U Sym2.mk c + Matrix.of fun s => γ s • confGVec n q

lemma scale_confNormalMatrix (c : SymSlot n → Weights n q) (γ : SymSlot n → RingX n q) (h : RingX n q) :
    confNormalMatrix (h • c) (h • γ) = h • confNormalMatrix c γ := by
  ext s t
  simp only [confNormalMatrix, scale_normal, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul, mul_add, mul_assoc]

omit [Algebra ℝ K] in
/-- Conformal stacked minor obstruction invoking `Gromov.minor_power` directly on `confEquations n q`. -/
theorem conf_singular (hk : 1 ≤ k)
    (c d : SymSlot n → Weights n q) (γ : SymSlot n → RingX n q)
    (hc : ∀ s r, c s r ∈ coeffs n q (k + 1))
    (hd : ∀ s r, d s r ∈ coeffs n q (k + 1))
    (hγ : ∀ s, γ s ∈ coeffs n q (k + 1))
    (hn : ∀ s i, (∑ r, c s r * U r i) = 0)
    (p : RingX n q →+* K)
    (generic : component k p ∈ (confContracted n q k).minimalPrimes)
    (bad : confContracted n q (k + 1) ≤ component (k + 1) p)
    (f : coeffs n q k) (hf : p ↑f = 0) :
    p (stackMatrix (rationalTotal q) (confNormalMatrix c γ)
      (gradientMatrix U Sym2.mk d) ↑f).det = 0 := by
  have eqs (r : Fin q) :
      div (next q) (flux U Sym2.mk (weighted q) r) ∈ confEquations n q := by
    rw [← F_div]; exact confWord_F_mem n q r []
  have hU (r : Fin q) (i : Fin n) : U r i ∈ coeffs n q k :=
    coeff_mono hk (first_mem (k := 0) r i)
  have hfk : f ∈ component k p := hf
  obtain ⟨h, hh, m, hm⟩ := separate_component generic hfk
  have hn' (s : SymSlot n) (j : Fin n) : (∑ r, ((h : RingX n q) • c) s r * U r j) = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hn, mul_zero]
  let N := confNormalMatrix c γ
  let B := gradientMatrix U Sym2.mk d
  let A := stackMatrix (rationalTotal q) ((h : RingX n q) • N) B ((f : RingX n q) * h)
  have st : Stacked (confEquations n q) (rationalTotal q) U Sym2.mk (weighted q)
      ((f : RingX n q) * h) A := by
    have st0 := stacked_divergence (confEquations n q) (rationalTotal q) (next q) (next_product q)
      U Sym2.mk (weighted q) eqs ((h : RingX n q) • c) d hn' ((f : RingX n q) * h)
    rw [scale_normal] at st0
    intro s
    obtain ⟨ds, hds⟩ := st0 s
    refine ⟨ds, ?_⟩
    have hrow : rows A (weighted q) s =
        rows (stackMatrix (rationalTotal q) ((h : RingX n q) • normalMatrix (rationalTotal q) U Sym2.mk c)
          B ((f : RingX n q) * h)) (weighted q) s +
        ((h : RingX n q) * γ s) • confG n q := by
      have hA_eq : A s =
          stackMatrix (rationalTotal q) ((h : RingX n q) • normalMatrix (rationalTotal q) U Sym2.mk c)
            B ((f : RingX n q) * h) s +
          ((h : RingX n q) * γ s) • confGVec n q := by
        funext t
        change stackMatrix (rationalTotal q) ((h : RingX n q) • N) B ((f : RingX n q) * h) s t =
          stackMatrix (rationalTotal q) ((h : RingX n q) • normalMatrix (rationalTotal q) U Sym2.mk c)
            B ((f : RingX n q) * h) s t + ((h : RingX n q) * γ s) * confGVec n q t
        simp only [N, confNormalMatrix, stack_entry, Matrix.smul_apply, Matrix.add_apply,
          Matrix.of_apply, Pi.smul_apply, smul_eq_mul]
        ring
      change Fintype.linearCombination (RingX n q) (weighted q) (A s) = _
      rw [hA_eq, map_add, map_smul, eval_confGVec]
      rfl
    rw [hrow, add_sub_right_comm]
    exact (confEquations n q).add_mem hds ((confEquations n q).smul_mem _ (confWord_G_mem n q []))
  have hm' : ((f : RingX n q) * h) ^ m ∈ multipliers (confEquations n q) (weighted q) := by
    rw [confWeight_ideal]
    change ((f * h) ^ m : coeffs n q k).val ∈ confIdeal n q at hm
    simpa [map_pow, map_mul] using hm
  have hp := minor_power (confEquations n q) (rationalTotal q) (next q) (next_product q)
    (confEquations_closed n q) U Sym2.mk (weighted q) eqs _ A st m hm'
  rw [confWeight_ideal] at hp
  have hN_mem (r s : SymSlot n) : N r s ∈ coeffs n q (k + 1) := by
    simp only [N, confNormalMatrix, Matrix.add_apply, normalMatrix, Matrix.of_apply, hessian,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine add_mem ?_ (mul_mem (hγ r) (coeff_mono (Nat.le_succ_of_le hk) (confGVec_mem n q s)))
    exact (coeffs n q (k + 1)).sum_mem fun a _ => mul_mem (hc r a)
      ((coeffs n q (k + 1)).sum_mem fun i _ =>
        (coeffs n q (k + 1)).sum_mem fun j _ =>
          mul_mem (deriv_raises i (hU a j)) (unit_mem _ _))
  have hB_mem (i : Fin n) (r s : SymSlot n) : B i r s ∈ coeffs n q (k + 1) := by
    simp only [B, gradientMatrix, Matrix.of_apply, flux, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (coeffs n q (k + 1)).sum_mem fun a _ => mul_mem (hd r a)
      ((coeffs n q (k + 1)).sum_mem fun j _ => mul_mem (first_mem a j) (unit_mem _ _))
  have ha : A.det ∈ coeffs n q (k + 1) := by
    apply determinant_mem (coeffs n q (k + 1)).toSubring
    intro r s
    rw [show A = stackMatrix (rationalTotal q) ((h : RingX n q) • N) B ((f : RingX n q) * h) from rfl,
      stack_entry]
    exact (coeffs n q (k + 1)).add_mem
      (mul_mem (coeff_mono (Nat.le_succ k) h.property) (hN_mem r s))
      ((coeffs n q (k + 1)).sum_mem fun i _ =>
        mul_mem (deriv_raises i (mul_mem f.property h.property)) (hB_mem i r s))
  have hz : p (A.det ^ (2 * m)) = 0 :=
    bad (x := (⟨A.det ^ (2 * m), pow_mem ha (2 * m)⟩ : coeffs n q (k + 1))) hp
  rw [map_pow] at hz
  have zero : p A.det = 0 := by
    by_contra he; exact (pow_ne_zero _ he) hz
  have hph : p ↑h ≠ 0 := hh
  have ev := stack_specialize (rationalTotal q) N B (f : RingX n q) h p hf
  exact (mul_eq_zero.mp (ev.symm.trans zero)).resolve_left (pow_ne_zero _ hph)

/-- Conformal determinant witness selecting `s_n` independent rows from normal rows,
gradient rows, and the conformal trace row `confGVec`. -/
theorem conf_determinant_witness (p : Point n q K) (f : RingX n q)
    (full : Function.Injective (first (twoJet p)))
    (hi : ∀ v, twoJetConf p v = 0 → symbol K K n v (gradient p f) = 0 → v = 0) :
    ∃ (c d : SymSlot n → Weights n q) (γ : SymSlot n → RingX n q),
      (∀ s r, c s r ∈ coeffs n q 1) ∧
      (∀ s r, d s r ∈ coeffs n q 1) ∧
      (∀ s, γ s ∈ coeffs n q 1) ∧
      (∀ s i, (∑ r, c s r * U r i) = 0) ∧
      p (stackMatrix (rationalTotal q) (confNormalMatrix c γ)
        (gradientMatrix U Sym2.mk d) f).det ≠ 0 := by
  have hf : Function.Injective ((U₁ n q).map (project p)).mulVec := by
    intro x y he
    rw [matrix_first, matrix_first] at he
    exact full he
  obtain ⟨P, hP, hv⟩ := annihilator (project p) (U₁ n q) hf
  let ConfRows := Fin q ⊕ Fin q ⊕ Unit
  let leftC : ConfRows → Weights n q
    | .inl r => fun j => P r j
    | .inr _ => 0
  let rightC : ConfRows → Weights n q
    | .inr (.inl r) => Pi.single r 1
    | _ => 0
  let traceC : ConfRows → RingX n q
    | .inr (.inr ()) => 1
    | _ => 0
  let rowVec : ConfRows → SymVec n (RingX n q) := fun t =>
    testRow f (leftC t) (rightC t) + traceC t • confGVec n q
  let M : Matrix ConfRows (SymSlot n) (RingX n q) := Matrix.of rowVec
  have hinj : Function.Injective (M.map p).mulVec := by
    change Function.Injective (M.map p).mulVecLin
    apply (injective_iff_map_eq_zero _).mpr
    intro e h
    have he (t : ConfRows) : pairing p e (rowVec t) = 0 := congrFun h t
    have hn : P.map (project p) *ᵥ twoJet p (e, 0) = 0 := by
      ext r
      have hh := he (.inl r)
      simp only [rowVec, leftC, rightC, traceC, zero_smul, add_zero] at hh
      rw [normal_eval] at hh
      exact hh
    have hg : symbol K K n (e, 0) (gradient p f) = 0 := by
      apply full
      rw [map_zero]
      ext r
      have hh := he (.inr (.inl r))
      simp only [rowVec, leftC, rightC, traceC, zero_smul, add_zero] at hh
      rw [grad_eval] at hh
      exact hh
    have htr : twoJetConf p (e, 0) (Fin.last q) = 0 := by
      have hh := he (.inr (.inr ()))
      simp only [rowVec, leftC, rightC, traceC, one_smul, testRow, Pi.zero_apply, zero_smul,
        Finset.sum_const_zero, smul_zero, add_zero, zero_add] at hh
      rwa [pairing_confGVec] at hh
    obtain ⟨y, hy⟩ := hv _ hn
    rw [matrix_first, first_apply] at hy
    have hz : twoJetConf p (e, -y) = 0 := by
      ext idx
      refine Fin.lastCases ?_ (fun r => ?_) idx
      · simpa [twoJetConf_last] using htr
      · rw [twoJetConf_castSucc]
        have hsub : twoJet p (e, -y) = 0 := by
          rw [show (e, -y) = (e, (0 : Vec K n)) - ((0 : SymVec n K), y) by simp,
            map_sub, hy, sub_self]
        exact congrFun hsub r
    exact congrArg Prod.fst (hi (e, -y) hz hg)
  obtain ⟨sel, hsel⟩ := select_rows _ hinj
  refine ⟨leftC ∘ sel, rightC ∘ sel, traceC ∘ sel, ?_, ?_, ?_, ?_, ?_⟩
  · intro s j
    dsimp only [Function.comp_apply]
    rcases sel s with t | u
    · simp [leftC]
    · simp [leftC]
  · intro s j
    dsimp only [Function.comp_apply]
    rcases sel s with t | (t | u)
    · simp [rightC]
    · by_cases e : t = j
      · subst e; simp [rightC]
      · simp [rightC, Ne.symm e]
    · simp [rightC]
  · intro s
    dsimp only [Function.comp_apply]
    rcases sel s with t | (t | u)
    · simp [traceC]
    · simp [traceC]
    · simp [traceC]
  · intro s i
    dsimp only [Function.comp_apply]
    rcases sel s with t | u
    · have he := congrArg (fun X => X t i) hP
      have hh := congrArg (coeffs n q 1).toSubring.subtype he
      simp only [Matrix.mul_apply, Matrix.zero_apply, map_sum, map_mul, map_zero] at hh
      change ∑ x, (P t x : RingX n q) * U x i = 0 at hh
      simpa [leftC] using hh
    · simp [leftC]
  · let c := leftC ∘ sel
    let d := rightC ∘ sel
    let γ := traceC ∘ sel
    let A := stackMatrix (rationalTotal q) (confNormalMatrix c γ)
      (gradientMatrix U Sym2.mk d) f
    have hmat : p.toRingHom.mapMatrix A = (M.map p).submatrix sel _root_.id := by
      ext s j
      change p (A s j) = p (rowVec (sel s) j)
      have hrow : A s = rowVec (sel s) := by
        funext l
        change stackMatrix (rationalTotal q) (confNormalMatrix c γ) (gradientMatrix U Sym2.mk d) f s l =
          testRow f (c s) (d s) l + γ s * confGVec n q l
        rw [testRow_stack f c d s]
        simp only [confNormalMatrix, stack_entry, Matrix.add_apply, Matrix.of_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      rw [hrow]
    change p.toRingHom A.det ≠ 0
    rw [RingHom.map_det, hmat]
    exact hsel

theorem conf_no_free_extension [CharZero K] (hn : 0 < n) (p : Point n (slots n) K)
    (hdet : p (detPhi n (slots n)) ≠ 0)
    (generic : component k p.toRingHom ∈ (confContracted n (slots n) k).minimalPrimes)
    (bad : confContracted n (slots n) (k + 1) ≤ component (k + 1) p.toRingHom)
    (low : finrank K (confRelations p) ≤ n)
    (ha : 2 ≤ a) (hak : a ≤ k)
    {f : RingX n (slots n)} (hf : f ∈ coeffs n (slots n) a) (hz : p f = 0)
    (u : Index n (slots n)) (hu : u ∈ level n (slots n) a) (he : deg u.2 = a)
    (hw : p (pderiv u f) ≠ 0) : ¬ freeLayer p a := by
  intro free
  have full := first_injective_of_detPhi p hdet
  obtain ⟨c, d, γ, hc, hd, hγ, hN, hne⟩ := conf_determinant_witness p f full
    (conf_gradient_injective hn p hdet low ha free hf u hu he hw)
  have incl := coeff_mono (n := n) (q := slots n) (show 1 ≤ k + 1 by omega)
  exact hne (conf_singular (by omega : 1 ≤ k) c d γ
    (fun s r => incl (hc s r)) (fun s r => incl (hd s r)) (fun s => incl (hγ s))
    hN p.toRingHom generic bad ⟨f, coeff_mono hak hf⟩ hz)

theorem conf_component_layers [CharZero K] (hn : 2 ≤ n) (p : Point n (slots n) K)
    (hdet : p (detPhi n (slots n)) ≠ 0) (hk : confStart n ≤ k)
    (generic : component k p.toRingHom ∈ (confContracted n (slots n) k).minimalPrimes)
    (bad : confContracted n (slots n) (k + 1) ≤ component (k + 1) p.toRingHom)
    (low : finrank K (confRelations p) ≤ n) :
    (∃ a, 2 ≤ a ∧ a ≤ k ∧ Active p a) ∧
    (∀ a, 2 ≤ a → a ≤ k → Active p a → ¬ freeLayer p a) := by
  obtain ⟨g, hg, hi, hne⟩ := conf_first_multiplier hn
  have dep : Dependent p k := by
    have hg' := coeff_mono (q := slots n) hk hg
    have hi' : (⟨g, hg'⟩ : coeffs n (slots n) k) ∈ confContracted n (slots n) k := hi
    exact ⟨g, hg', generic.1.2 hi', hne⟩
  obtain ⟨a, hp, ha, hA⟩ := active_exists p dep
  constructor
  · refine ⟨a, ?_, ha, hA⟩
    by_contra! he
    have : a = 1 := by omega
    subst a
    obtain ⟨f, hf, hz, t, ht, _, hw⟩ := hA
    exact hw (conf_first_inactive p generic hdet ha hf hz t ht)
  · rintro b hb hbk ⟨f, hf, hz, t, ht, he, hw⟩
    exact conf_no_free_extension (by omega) p hdet generic bad low hb hbk hf hz t ht he hw

theorem conf_top_constraint [CharZero K] (hn : 2 ≤ n) (p : Point n (slots n) K)
    (hdet : p (detPhi n (slots n)) ≠ 0) (hk : confStart n ≤ k)
    (generic : component k p.toRingHom ∈ (confContracted n (slots n) k).minimalPrimes)
    (bad : confContracted n (slots n) (k + 1) ≤ component (k + 1) p.toRingHom)
    (low : finrank K (confRelations p) ≤ n) : ¬ freeLayer p k := by
  obtain ⟨⟨a, ha, hak, hA⟩, step⟩ := conf_component_layers hn p hdet hk generic bad low
  suffices ∀ b, a ≤ b → b ≤ k → Active p b from
    step k (by omega) le_rfl (this k hak le_rfl)
  intro b hb
  induction b, hb using Nat.le_induction with
  | base => exact fun _ => hA
  | succ b hb ih =>
    intro hbk
    by_contra he
    exact step b (by omega) (by omega) (ih (by omega)) (free_of_inactive p he)

end StackedConf

-- ============================================================================
-- Section 4: Growth, Saturated Elimination, Finite Cover & Real Denominator
-- ============================================================================

section Cover

variable {K : Type*} [Field K] [Algebra ℝ K] {n k d : ℕ}

def ConfBad (p : Point n (slots n) K) (k : ℕ) : Prop :=
  confContracted n (slots n) k ≤ component k p.toRingHom

lemma confBad_iff (p : Point n (slots n) K) :
    ConfBad p k ↔ ∀ f ∈ coeffs n (slots n) k, f ∈ confIdeal n (slots n) → p f = 0 := by
  constructor
  · intro h f hf hi; exact h (x := (⟨f, hf⟩ : coeffs n (slots n) k)) hi
  · intro h f hi; exact h _ f.property hi

lemma confBad_down (p : Point n (slots n) K) (h : ConfBad p (k + 1)) : ConfBad p k :=
  (confBad_iff p).mpr fun f hf => (confBad_iff p).mp h f (coeff_mono (Nat.le_succ k) hf)

/-- Uniform avoidance defect bound on `{p (detPhi) ≠ 0} ∩ ConfBad`. -/
def ConfLarge (n k d : ℕ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra ℝ L] (p : Point n (slots n) L),
    p (detPhi n (slots n)) ≠ 0 → ConfBad p k → ¬ Small p k d

theorem conf_initial_large (hn : 2 ≤ n) : ConfLarge n (confStart n) 0 := by
  rintro L _ _ p _ hp ⟨S, hS, hi, hb⟩
  have he : level n (slots n) (confStart n) = S := by
    have := Finset.card_sdiff_of_subset hS
    exact (Finset.eq_of_subset_of_card_le hS (by omega)).symm
  obtain ⟨f, hf, hg, hne⟩ := conf_first_multiplier hn
  have hm : f ∈ subringOf S := by rw [← he, subring_level]; exact hf
  exact hne (hi _ hm ((confBad_iff p).mp hp f hf hg))

lemma conf_minimal_if_tight {L : Type} [Field L] [Algebra ℝ L] (hk : 1 ≤ k)
    (h : ConfLarge n k d) (p : Point n (slots n) L)
    (hdet : p (detPhi n (slots n)) ≠ 0) (hp : ConfBad p k)
    (S : Finset (Index n (slots n))) (hs : S ⊆ level n (slots n) k) (hi : Independent p S)
    (hc : (level n (slots n) k \ S).card ≤ d + 1) :
    component k p.toRingHom ∈ (confContracted n (slots n) k).minimalPrimes := by
  refine ⟨⟨RingHom.ker_isPrime _, hp⟩, ?_⟩
  intro Q hQ le
  by_contra hn
  obtain ⟨M, _, _, y, hy⟩ := realize_prime Q hQ.1
  have hybad : ConfBad y k := by unfold ConfBad; rw [hy]; exact hQ.2
  rw [← hy] at le hn
  have incl (f : RingX n (slots n)) (hf : f ∈ coeffs n (slots n) k) (hz : y f = 0) : p f = 0 :=
    le (x := (⟨f, hf⟩ : coeffs n (slots n) k)) hz
  have hydet : y (detPhi n (slots n)) ≠ 0 :=
    fun hz => hdet (incl _ (detPhi_mem_of_pos n (slots n) hk) hz)
  have proper : ∃ f ∈ coeffs n (slots n) k, p f = 0 ∧ y f ≠ 0 := by
    by_contra! h'
    exact hn fun f hf => h' f.val f.property hf
  obtain ⟨t, ht, ht'⟩ := enlarge p y incl proper S hs hi
  exact h M y hydet hybad (insert_small y hs hc ht ht')

theorem conf_growth (hn : 2 ≤ n) (hk : confStart n ≤ k) (hd : d + 1 ≤ n)
    (h : ConfLarge n k d) : ConfLarge n (k + 1) (d + 1) := by
  intro L _ _ p hdet hp small
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap ℝ L).injective
  have hprev := confBad_down p hp
  have hk1 : 1 ≤ k := by have := confStart_ge_four hn; omega
  have hk2 : 2 ≤ k + 1 := by omega
  have low := (conf_low_of_small p hdet hk2 small).trans hd
  obtain ⟨S, hS, hi, hc⟩ := small
  let T := level n (slots n) k ∩ S
  have ht : T ⊆ level n (slots n) k := Finset.inter_subset_left
  have hT : Independent p T := independent_mono p hi Finset.inter_subset_right
  have incl : level n (slots n) k \ T ⊆ level n (slots n) (k + 1) \ S := by
    intro t h'
    obtain ⟨ht', hn'⟩ := Finset.mem_sdiff.mp h'
    exact Finset.mem_sdiff.mpr ⟨level_mono (Nat.le_succ _) ht',
      fun hs => hn' (Finset.mem_inter.mpr ⟨ht', hs⟩)⟩
  have htcard := (Finset.card_le_card incl).trans hc
  have generic := conf_minimal_if_tight hk1 h p hdet hprev T ht hT htcard
  have equal : level n (slots n) k \ T = level n (slots n) (k + 1) \ S := by
    apply Finset.eq_of_subset_of_card_le incl
    have hlt : ¬ (level n (slots n) k \ T).card ≤ d := fun he => h L p hdet hprev ⟨T, ht, hT, he⟩
    omega
  apply conf_top_constraint hn p hdet hk generic hp low
  intro j hj he
  obtain ⟨δ, hδ⟩ := prescribe p hi (fun u => if u = j then 1 else 0)
  have old (t : Index n (slots n)) (hv : t ∈ T) : δ (p (X t)) = 0 := by
    obtain ⟨hu, hs⟩ := Finset.mem_inter.mp hv
    have ne : t ≠ j := by
      intro e; have := (mem_level.mp hu).2; rw [e, he] at this; omega
    simpa [ne] using hδ t hs
  refine ⟨δ, ?_⟩
  intro t hv
  by_cases hs : t ∈ S
  · exact hδ t hs
  have hmiss : t ∈ level n (slots n) k \ T := equal.symm ▸ Finset.mem_sdiff.mpr ⟨hv, hs⟩
  have ne : t ≠ j := by
    intro e; have := (mem_level.mp (Finset.mem_sdiff.mp hmiss).1).2; rw [e, he] at this; omega
  have dep : ¬ Independent p (insert t T) :=
    fun hind => h L p hdet hprev (insert_small p ht htcard hmiss hind)
  simpa [ne] using fixed_of_dependent p hT t dep δ old

/-- Order of the conformal algebraic certificate (`confStart n + n`). -/
def confLimit (n : ℕ) : ℕ := confStart n + n

theorem conf_large (hn : 2 ≤ n) : ConfLarge n (confLimit n) n := by
  suffices ∀ d ≤ n, ConfLarge n (confStart n + d) d from this n le_rfl
  intro d
  induction d with
  | zero => intro _; exact conf_initial_large hn
  | succ d ih => intro h; exact conf_growth hn (Nat.le_add_right _ _) h (ih (by omega))

/-- Saturated elimination at `detPhi`: produces a nonzero polynomial `g ∈ subringOf S`
whose product with a power of `detPhi` belongs to `confIdeal n (slots n)`. -/
theorem conf_eliminate (hk : 1 ≤ k) (large : ConfLarge n k d)
    (S : Finset (Index n (slots n))) (hs : S ⊆ level n (slots n) k)
    (hc : (level n (slots n) k \ S).card ≤ d) :
    ∃ (m : ℕ) (g : RingX n (slots n)),
      g ∈ subringOf S ∧ g ≠ 0 ∧ (detPhi n (slots n)) ^ m * g ∈ confIdeal n (slots n) := by
  let T : Submonoid (coeffs n (slots n) k) :=
    { carrier := {u | ∃ (m : ℕ) (g : RingX n (slots n)),
        g ∈ subringOf S ∧ g ≠ 0 ∧ u.val = (detPhi n (slots n)) ^ m * g}
      one_mem' := ⟨0, 1, one_mem _, one_ne_zero, by simp⟩
      mul_mem' := by
        rintro u v ⟨m₁, g₁, hg₁, hne₁, hu⟩ ⟨m₂, g₂, hg₂, hne₂, hv⟩
        refine ⟨m₁ + m₂, g₁ * g₂, mul_mem hg₁ hg₂, mul_ne_zero hne₁ hne₂, ?_⟩
        change u.val * v.val = _
        rw [hu, hv, pow_add]; ring }
  have nd : ¬ Disjoint (confContracted n (slots n) k : Set (coeffs n (slots n) k)) T := by
    intro dis
    obtain ⟨Q, hQ, hcQ, hdis⟩ := Ideal.exists_le_prime_disjoint (confContracted n (slots n) k) T dis
    obtain ⟨L, _, _, p, hp⟩ := realize_prime Q hQ
    have hbad : ConfBad p k := by unfold ConfBad; rw [hp]; exact hcQ
    have hdet : p (detPhi n (slots n)) ≠ 0 := by
      intro hz
      have hmem : (⟨detPhi n (slots n), detPhi_mem_of_pos n (slots n) hk⟩ : coeffs n (slots n) k) ∈ Q := by
        rw [← hp]; exact hz
      exact Set.disjoint_left.mp hdis hmem ⟨1, 1, one_mem _, one_ne_zero, by simp⟩
    apply large L p hdet hbad
    refine ⟨S, hs, ?_, hc⟩
    intro f hf hz
    by_contra hne
    have hfk : f ∈ coeffs n (slots n) k := by rw [← subring_level]; exact subring_mono hs hf
    have hm : (⟨f, hfk⟩ : coeffs n (slots n) k) ∈ Q := by rw [← hp]; exact hz
    exact Set.disjoint_left.mp hdis hm ⟨0, f, hf, hne, by simp⟩
  obtain ⟨u, hu, m, g, hg, hne, heq⟩ := Set.not_disjoint_iff.mp nd
  exact ⟨m, g, hg, hne, heq ▸ hu⟩

theorem conf_avoids (hn : 2 ≤ n) (B : Finset (Index n (slots n))) (hb : B.card ≤ n) :
    ∃ (m : ℕ) (g : RingX n (slots n)),
      g ∈ subringOf (level n (slots n) (confLimit n) \ B) ∧ g ≠ 0 ∧
      (detPhi n (slots n)) ^ m * g ∈ confIdeal n (slots n) := by
  have hk : 1 ≤ confLimit n := by have := confStart_ge_four hn; unfold confLimit; omega
  apply conf_eliminate hk (conf_large hn) _ Finset.sdiff_subset
  refine le_trans (Finset.card_le_card ?_) hb
  intro t ht
  obtain ⟨hm, he⟩ := Finset.mem_sdiff.mp ht
  by_contra h
  exact he (Finset.mem_sdiff.mpr ⟨hm, h⟩)

theorem conf_pool (hn : 2 ≤ n) :
    ∃ G : Finset (RingX n (slots n)), ∀ (L : Type) [Field L] [Algebra ℝ L]
      (p : Point n (slots n) L), p (detPhi n (slots n)) ≠ 0 → ConfBad p (confLimit n) →
      ∀ B ⊆ level n (slots n) (confLimit n), B.card ≤ n →
      ∃ g ∈ G, g ∈ subringOf (level n (slots n) (confLimit n) \ B) ∧ p g = 0 ∧
        ∃ t ∈ level n (slots n) (confLimit n) \ B, p (pderiv t g) ≠ 0 := by
  classical
  let J := level n (slots n) (confLimit n)
  let P := J.powerset.filter fun B => B.card ≤ n
  choose m f hf hne hi using fun B : P => conf_avoids hn B.val (Finset.mem_filter.mp B.property).2
  let G := Finset.univ.biUnion fun B : P => tree (J \ B.val) (f B) (f B).totalDegree
  have hk : 1 ≤ confLimit n := by have := confStart_ge_four hn; unfold confLimit; omega
  refine ⟨G, ?_⟩
  intro L _ _ p hdet hp B hb hc
  let b : P := ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hb, hc⟩⟩
  have hfm : f b ∈ coeffs n (slots n) (confLimit n) := by
    rw [← subring_level]; exact subring_mono Finset.sdiff_subset (hf b)
  have hprod_mem : (detPhi n (slots n)) ^ m b * f b ∈ coeffs n (slots n) (confLimit n) :=
    mul_mem (pow_mem (detPhi_mem_of_pos n (slots n) hk) _) hfm
  have hprod_zero : p ((detPhi n (slots n)) ^ m b * f b) = 0 :=
    (confBad_iff p).mp hp _ hprod_mem (hi b)
  rw [map_mul, map_pow] at hprod_zero
  have hz : p (f b) = 0 := (mul_eq_zero.mp hprod_zero).resolve_left (pow_ne_zero _ hdet)
  obtain ⟨g, hg, h'⟩ := smooth_child p _ (hf b) (hne b) hz le_rfl
  exact ⟨g, Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ _, hg⟩, h'⟩

theorem conf_finite_cover (hn : 2 ≤ n) :
    ∃ G : Finset (RingX n (slots n)), ∀ (L : Type) [Field L] [Algebra ℝ L]
      (p : Point n (slots n) L), p (detPhi n (slots n)) ≠ 0 → ConfBad p (confLimit n) →
      ∃ (g : Fin (n + 1) → RingX n (slots n)) (u : Fin (n + 1) → Index n (slots n)),
        (∀ i, g i ∈ G ∧ g i ∈ coeffs n (slots n) (confLimit n) ∧
          p (g i) = 0 ∧ u i ∈ level n (slots n) (confLimit n)) ∧ (jac p g u).det ≠ 0 := by
  obtain ⟨G, hG⟩ := conf_pool hn
  refine ⟨G, ?_⟩
  intro L _ _ p hdet hp
  obtain ⟨g, u, hg, hne, htri⟩ := triangular p G (hG L p hdet hp) _ le_rfl
  refine ⟨g, u, hg, ?_⟩
  rw [Matrix.det_of_isLowerTriangular _ htri]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hne i

/-- Single real polynomial denominator for `confIdeal n (slots n)` at order `k`. -/
theorem conf_denominator (n k : ℕ) :
    ∃ b ∈ coeffs n (slots n) k, b ∈ confIdeal n (slots n) ∧ ∀ p : Point n (slots n) ℝ,
      0 ≤ p b ∧ (p b = 0 ↔ ConfBad p k) := by
  obtain ⟨S, hS⟩ := (isNoetherianRing_iff_ideal_fg _).mp (noetherian n (slots n) k)
    (confContracted n (slots n) k)
  have gen : Ideal.span (S : Set (coeffs n (slots n) k)) = confContracted n (slots n) k := hS
  have mem (f : coeffs n (slots n) k) (hf : f ∈ S) : f.val ∈ confIdeal n (slots n) := by
    have hmem : f ∈ confContracted n (slots n) k := gen ▸ Ideal.subset_span (show f ∈ (S : Set _) from hf)
    exact hmem
  let b := ∑ f ∈ S, f.val ^ 2
  have hb : b ∈ coeffs n (slots n) k := (coeffs n (slots n) k).sum_mem fun f _ => pow_mem f.property _
  have hi : b ∈ confIdeal n (slots n) :=
    (confIdeal n (slots n)).sum_mem fun f hf => by
      rw [pow_two]; exact Ideal.mul_mem_left _ _ (mem f hf)
  refine ⟨b, hb, hi, ?_⟩
  intro p
  have he : p b = ∑ f ∈ S, p f.val ^ 2 := by simp [b]
  refine ⟨by rw [he]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_, ?_⟩
  · intro hz
    rw [he, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)] at hz
    unfold ConfBad
    rw [← gen, Ideal.span_le]
    intro f hf
    exact sq_eq_zero_iff.mp (hz f hf)
  · exact fun h => (confBad_iff p).mp h _ hb hi

/-- **Conformal Algebraic Certificate (`n ≥ 2, q = s_n`)**:
a single real polynomial denominator `b ∈ coeffs n (slots n) (confLimit n) ∩ confIdeal n (slots n)`,
a compiled conformal right-inverse plan `A : ConfPlan.System n (slots n)` inverting `b`, and a finite
cover of `{p b = 0 ∧ p (detPhi) ≠ 0}` by `(n + 1)`-equation regular polynomial systems! -/
theorem conf_algebraic_certificate (hn : 2 ≤ n) :
    ∃ b ∈ coeffs n (slots n) (confLimit n),
    ∃ A : ConfPlan.System n (slots n),
      ConfPlan.Inverts A b ∧
      ∃ G : Finset (RingX n (slots n)), ∀ p : Point n (slots n) ℝ,
        p b = 0 → p (detPhi n (slots n)) ≠ 0 →
        ∃ (g : Fin (n + 1) → RingX n (slots n)) (u : Fin (n + 1) → Index n (slots n)),
          (∀ i, g i ∈ G ∧ g i ∈ coeffs n (slots n) (confLimit n) ∧
            p (g i) = 0 ∧ u i ∈ level n (slots n) (confLimit n)) ∧ (jac p g u).det ≠ 0 := by
  obtain ⟨b, hb, hi, he⟩ := conf_denominator n (confLimit n)
  obtain ⟨A, hA⟩ := ConfPlan.of_multiplier hi
  obtain ⟨G, hG⟩ := conf_finite_cover hn
  exact ⟨b, hb, A, hA, G, fun p hpb hdet => hG ℝ p hdet ((he p).2.mp hpb)⟩

end Cover

-- ============================================================================
-- Section 5: Explicit Minor Cover of Non-Immersions `{p (detPhi) = 0}` (`2 * n ≤ q`)
-- ============================================================================

section NonImmersionCover

/-- Bordered `(r + 1) × (r + 1)` minor of `U` given `r` row/col embeddings and one extra `(a, b)`. -/
def minorPoly {n q r : ℕ} (rows : Fin r → Fin q) (cols : Fin r → Fin n)
    (a : Fin q) (b : Fin n) : RingX n q :=
  (Matrix.of fun (i j : Fin (r + 1)) =>
    U (Fin.lastCases a rows i) (Fin.lastCases b cols j)).det

lemma minorPoly_mem {n q r : ℕ} (rows : Fin r → Fin q) (cols : Fin r → Fin n)
    (a : Fin q) (b : Fin n) : minorPoly rows cols a b ∈ coeffs n q 1 := by
  apply determinant_mem (coeffs n q 1).toSubring
  intro i j; exact first_mem (k := 0) _ _

lemma pderiv_minorPoly {n q r : ℕ} (rows : Fin r → Fin q) (cols : Fin r → Fin n)
    (a a' : Fin q) (b b' : Fin n)
    (_ha_not : ∀ i : Fin r, rows i ≠ a) (_hb_not : ∀ j : Fin r, cols j ≠ b)
    (ha'_not : ∀ i : Fin r, rows i ≠ a') (hb'_not : ∀ j : Fin r, cols j ≠ b') :
    pderiv (a', unitMI b') (minorPoly rows cols a b) =
      if a' = a ∧ b' = b then
        (Matrix.of fun (i j : Fin r) => U (rows i) (cols j)).det
      else 0 := by
  let M : Matrix (Fin (r + 1)) (Fin (r + 1)) (RingX n q) :=
    Matrix.of fun i j => U (Fin.lastCases a rows i) (Fin.lastCases b cols j)
  have hM_deriv (i j : Fin (r + 1)) :
      pderiv (a', unitMI b') (M i j) =
        if Fin.lastCases a rows i = a' ∧ Fin.lastCases b cols j = b' then 1 else 0 := by
    change pderiv (a', unitMI b') (X (Fin.lastCases a rows i, unitMI (Fin.lastCases b cols j))) = _
    simp only [pderiv_X, Pi.single_apply, Prod.mk.injEq, Universal.unit_inj]
  have hnot_last (i j : Fin (r + 1)) (h : i ≠ Fin.last r ∨ j ≠ Fin.last r) :
      pderiv (a', unitMI b') (M i j) = 0 := by
    rw [hM_deriv]
    refine ite_eq_right ?_
    rintro ⟨h1, h2⟩
    rcases h with hi | hj
    · revert h1
      refine Fin.lastCases (fun h' _ => (h' rfl).elim) (fun i' _ h1 => ?_) i hi
      simp only [Fin.lastCases_castSucc] at h1
      exact ha'_not i' h1
    · revert h2
      refine Fin.lastCases (fun h' _ => (h' rfl).elim) (fun j' _ h2 => ?_) j hj
      simp only [Fin.lastCases_castSucc] at h2
      exact hb'_not j' h2
  -- Expand `M.det` along the last row `Fin.last r`:
  have hexp : M.det =
      M (Fin.last r) (Fin.last r) * (Matrix.of fun (i j : Fin r) => U (rows i) (cols j)).det +
      ∑ j ∈ Finset.univ.erase (Fin.last r),
        (-1 : RingX n q) ^ ((Fin.last r : Fin (r + 1)).val + j.val) *
          M (Fin.last r) j * (M.submatrix (Fin.last r).succAbove j.succAbove).det := by
    rw [Matrix.det_succ_row M (Fin.last r), ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Fin.last r))]
    congr 1
    have hsign : (-1 : RingX n q) ^ ((Fin.last r : Fin (r + 1)).val + (Fin.last r : Fin (r + 1)).val) = 1 := by
      rw [← two_mul, pow_mul]; norm_num
    have hsub : M.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
        Matrix.of fun (i j : Fin r) => U (rows i) (cols j) := by
      ext i j; simp [M, Fin.succAbove_last]
    rw [hsign, one_mul, hsub]
  have hp_det_zero : ∀ {m : ℕ} (A : Matrix (Fin m) (Fin m) (RingX n q)),
      (∀ i j, pderiv (a', unitMI b') (A i j) = 0) → pderiv (a', unitMI b') A.det = 0 := by
    intro m A hA
    rw [Matrix.det_apply, map_sum]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [Units.smul_def, map_zsmul]
    have hprod : pderiv (a', unitMI b') (∏ i : Fin m, A (σ i) i) = 0 := by
      have hind : ∀ s : Finset (Fin m), pderiv (a', unitMI b') (∏ i ∈ s, A (σ i) i) = 0 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | @insert x s hx ih =>
          rw [Finset.prod_insert hx, Derivation.leibniz, hA, ih]; simp
      exact hind Finset.univ
    rw [hprod, smul_zero]
  change pderiv (a', unitMI b') M.det = _
  rw [hexp, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have hsub0 : pderiv (a', unitMI b') (Matrix.of fun (i j : Fin r) => U (rows i) (cols j)).det = 0 := by
    apply hp_det_zero
    intro i j
    have hM_eq : (Matrix.of fun (i j : Fin r) => U (rows i) (cols j)) i j = M i.castSucc j.castSucc := by
      simp [M]
    rw [hM_eq]
    exact hnot_last i.castSucc j.castSucc (Or.inl (Fin.castSucc_ne_last i))
  have hrest0 : pderiv (a', unitMI b') (∑ j ∈ Finset.univ.erase (Fin.last r),
      (-1 : RingX n q) ^ ((Fin.last r : Fin (r + 1)).val + j.val) *
        M (Fin.last r) j * (M.submatrix (Fin.last r).succAbove j.succAbove).det) = 0 := by
    rw [map_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjne : j ≠ Fin.last r := Finset.ne_of_mem_erase hj
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have hc0 : pderiv (a', unitMI b') ((-1 : RingX n q) ^ ((Fin.last r : Fin (r + 1)).val + j.val)) = 0 := by
      rw [show (-1 : RingX n q) = C (-1 : ℝ) by simp, ← map_pow, pderiv_C]
    have hMj0 : pderiv (a', unitMI b') (M (Fin.last r) j) = 0 := hnot_last (Fin.last r) j (Or.inr hjne)
    have hsub_j0 : pderiv (a', unitMI b') (M.submatrix (Fin.last r).succAbove j.succAbove).det = 0 := by
      apply hp_det_zero
      intro i' j'
      exact hnot_last ((Fin.last r).succAbove i') (j.succAbove j') (Or.inl (Fin.succAbove_ne (Fin.last r) i'))
    rw [hc0, hMj0, hsub_j0]; ring
  rw [hsub0, hrest0, mul_zero, zero_add, add_zero, hM_deriv]
  simp only [Fin.lastCases_last, eq_comm (a := a), eq_comm (a := b)]
  split_ifs <;> ring

/-- **Explicit `(r + 1) × (r + 1)`-minor cover of `{p (detPhi n q) = 0}`** for all `1 ≤ n, 2 * n ≤ q`.
Since rank `< n` in `M_{q × n}` has codimension `q - n + 1 ≥ n + 1`, the non-immersion locus
is covered by finitely many `(n + 1)`-equation regular polynomial systems in `coeffs n q 1`. -/
theorem non_immersion_cover {n q : ℕ} (hn : 1 ≤ n) (hq : 2 * n ≤ q) :
    Gromov.Jets.RealChart.Covered (n := n) (q := q) 1 (detPhi n q) := by
  classical
  -- Finite pool `G`: all bordered `(r + 1) × (r + 1)` minors of `U` for `r < n`:
  let G : Finset (RingX n q) :=
    (Finset.range n).biUnion fun r =>
      Finset.univ.biUnion fun rows : Fin r → Fin q =>
        Finset.univ.biUnion fun cols : Fin r → Fin n =>
          Finset.univ.biUnion fun a : Fin q =>
            Finset.univ.image fun b : Fin n => minorPoly rows cols a b
  refine ⟨G, ?_⟩
  intro p hp
  let A : Matrix (Fin q) (Fin n) ℝ := Matrix.of fun a b => p (U a b)
  have hninj : ¬ Function.Injective (first (twoJet p)) := (detPhi_real_zero p).mp hp
  have hsub_inj : ∀ (rows' : Fin n → Fin q) (cols' : Fin n → Fin n),
      (A.submatrix rows' cols').det ≠ 0 → Function.Injective (first (twoJet p)) := by
    intro rows' cols' hdet_n
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hAv : A *ᵥ v = 0 := by
      funext a
      have ha := congrFun hv a
      simpa [first_apply, twoJet, A, Matrix.mulVec, dotProduct] using ha
    have hcols_inj : Function.Injective cols' := by
      intro j₁ j₂ h
      by_contra hne
      apply hdet_n
      exact Matrix.det_zero_of_column_eq hne fun i => by simp [h]
    let eC : Fin n ≃ Fin n := Equiv.ofBijective cols' (Finite.injective_iff_bijective.mp hcols_inj)
    let w : Fin n → ℝ := v ∘ eC
    have hMw : (A.submatrix rows' cols') *ᵥ w = 0 := by
      ext i
      have h1 := congrFun hAv (rows' i)
      simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, w, Function.comp_apply] at h1 ⊢
      have h2 := Equiv.sum_comp eC (fun j => A (rows' i) j * v j)
      simpa [eC] using h2.trans h1
    have hw0 : w = 0 := by
      have h1 := congrArg (fun u => (A.submatrix rows' cols').adjugate *ᵥ u) hMw
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.mulVec_zero] at h1
      exact (smul_eq_zero.mp h1).resolve_left hdet_n
    funext j
    have h1 := congrFun hw0 (eC.symm j)
    simpa [w] using h1
  -- Pick maximal `r` for which `A` has an invertible `r × r` submatrix:
  let S_r : Finset ℕ := (Finset.range (n + 1)).filter fun r =>
    ∃ (rows : Fin r → Fin q) (cols : Fin r → Fin n), (A.submatrix rows cols).det ≠ 0
  have hS_ne : S_r.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos n),
    Fin.elim0, Fin.elim0, by simp⟩⟩
  let r := S_r.max' hS_ne
  have hr_mem : r ∈ S_r := Finset.max'_mem S_r hS_ne
  obtain ⟨hr_le, rows, cols, hdet_r⟩ := Finset.mem_filter.mp hr_mem
  have hr_lt : r < n := by
    have hr_le' : r ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr_le)
    by_contra hge
    have hrn : r = n := by omega
    apply hninj
    let e := finCongr hrn.symm
    apply hsub_inj (rows ∘ e) (cols ∘ e)
    have hdet_eq : (A.submatrix (rows ∘ e) (cols ∘ e)).det = (A.submatrix rows cols).det := by
      rw [show A.submatrix (rows ∘ e) (cols ∘ e) = (A.submatrix rows cols).reindex e.symm e.symm by
        ext i j; simp]
      exact Matrix.det_reindex_self e.symm (A.submatrix rows cols)
    rwa [hdet_eq]
  -- Maximality of `r`: every `(r + 1) × (r + 1)` minor vanishes!
  have hmax_zero (a : Fin q) (b : Fin n) : p (minorPoly rows cols a b) = 0 := by
    by_contra hne
    have hmem : r + 1 ∈ S_r := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        Fin.lastCases a rows, Fin.lastCases b cols, ?_⟩
      have hmat : p.toRingHom.mapMatrix
          (Matrix.of fun (i j : Fin (r + 1)) => U (Fin.lastCases a rows i) (Fin.lastCases b cols j)) =
          A.submatrix (Fin.lastCases a rows) (Fin.lastCases b cols) := by
        ext i j; rfl
      have hdet_eq : p (minorPoly rows cols a b) =
          (A.submatrix (Fin.lastCases a rows) (Fin.lastCases b cols)).det := by
        change p.toRingHom _ = _
        rw [minorPoly, RingHom.map_det, hmat]
      rwa [← hdet_eq]
    have hle := Finset.le_max' S_r (r + 1) hmem
    omega
  -- Choose `n + 1` distinct pairs `(a, b) ∈ (Fin q \ range rows) × (Fin n \ range cols)`:
  let R_rem : Finset (Fin q) := Finset.univ \ Finset.univ.image rows
  let C_rem : Finset (Fin n) := Finset.univ \ Finset.univ.image cols
  have hR_card : q - r ≤ R_rem.card := by
    have h1 : (Finset.univ.image rows).card ≤ r := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := rows))
    have h2 : R_rem.card + (Finset.univ.image rows).card = q := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin q)) (Finset.univ.image rows)
      simpa [R_rem] using h
    omega
  have hC_card : 1 ≤ C_rem.card := by
    have h1 : (Finset.univ.image cols).card ≤ r := by
      simpa using (Finset.card_image_le (s := Finset.univ) (f := cols))
    have h2 : C_rem.card + (Finset.univ.image cols).card = n := by
      have h := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin n)) (Finset.univ.image cols)
      simpa [C_rem] using h
    omega
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < C_rem.card)
  have hR_ge : n + 1 ≤ R_rem.card := by omega
  let eR : Fin R_rem.card ≃ ↥R_rem := (Fintype.equivFinOfCardEq (Fintype.card_coe R_rem)).symm
  let a_pick : Fin (n + 1) → Fin q := fun i => (eR ⟨i.val, lt_of_lt_of_le i.isLt hR_ge⟩).val
  have ha_inj : Function.Injective a_pick := by
    intro i₁ i₂ h
    have h1 := eR.injective (Subtype.ext h)
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  have ha_not (i : Fin (n + 1)) (k : Fin r) : rows k ≠ a_pick i := by
    intro h
    have hmem := (eR ⟨i.val, lt_of_lt_of_le i.isLt hR_ge⟩).property
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩)
  have hb₀_not (k : Fin r) : cols k ≠ b₀ := by
    intro h
    exact (Finset.mem_sdiff.mp hb₀).2 (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, h⟩)
  refine ⟨fun i => minorPoly rows cols (a_pick i) b₀, fun i => (a_pick i, unitMI b₀), ?_, ?_⟩
  · intro i
    refine ⟨?_, minorPoly_mem rows cols (a_pick i) b₀, hmax_zero (a_pick i) b₀, ?_⟩
    · refine Finset.mem_biUnion.mpr ⟨r, Finset.mem_range.mpr hr_lt,
        Finset.mem_biUnion.mpr ⟨rows, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨cols, Finset.mem_univ _,
        Finset.mem_biUnion.mpr ⟨a_pick i, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨b₀, Finset.mem_univ _, rfl⟩⟩⟩⟩⟩
    · exact mem_level.mpr ⟨fun h => by have := congrFun h b₀; simp [unitMI] at this,
        by simp [deg, unitMI]⟩
  · have hjac_diag : jac p (fun i => minorPoly rows cols (a_pick i) b₀)
        (fun i => (a_pick i, unitMI b₀)) =
        (A.submatrix rows cols).det • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
      ext i j
      simp only [jac, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      rw [pderiv_minorPoly rows cols (a_pick i) (a_pick j) b₀ b₀
        (ha_not i) hb₀_not (ha_not j) hb₀_not]
      have hiff : a_pick j = a_pick i ∧ b₀ = b₀ ↔ i = j := by
        rw [ha_inj.eq_iff, eq_comm]; simp
      by_cases hij : i = j
      · rw [ite_eq_left (hiff.mpr hij), ite_eq_left hij, mul_one]
        have hmat : p.toRingHom.mapMatrix (Matrix.of fun (a' b' : Fin r) => U (rows a') (cols b')) =
            A.submatrix rows cols := by ext a' b'; rfl
        change p.toRingHom _ = _
        rw [RingHom.map_det, hmat]
      · rw [ite_eq_right (mt hiff.mp hij), ite_eq_right hij, mul_zero, map_zero]
    rw [hjac_diag, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hdet_r

/-- For `n ≥ 3` (`2 * n ≤ slots n`), the product `b * detPhi` is globally `Covered` at order
`confLimit n` (combining `conf_algebraic_certificate` with `non_immersion_cover`). -/
theorem conf_covered_ge_three {n : ℕ} (hn : 3 ≤ n) :
    ∃ b ∈ coeffs n (slots n) (confLimit n),
    ∃ A : ConfPlan.System n (slots n),
      ConfPlan.Inverts A b ∧
      Gromov.Jets.RealChart.Covered (confLimit n) (b * detPhi n (slots n)) := by
  have hn2 : 2 ≤ n := by omega
  have h2n : 2 * n ≤ slots n := by
    unfold slots
    have h : 4 * n ≤ n * (n + 1) := by nlinarith
    omega
  have hk : 1 ≤ confLimit n := by have := confStart_ge_four hn2; unfold confLimit; omega
  obtain ⟨b, hb, A, hA, G₁, hG₁⟩ := conf_algebraic_certificate hn2
  obtain ⟨G₂, hG₂⟩ := non_immersion_cover (n := n) (q := slots n) (by omega) h2n
  refine ⟨b, hb, A, hA, G₁ ∪ G₂, ?_⟩
  intro p hp
  rw [map_mul] at hp
  by_cases hdet : p (detPhi n (slots n)) = 0
  · obtain ⟨g, u, hg, hjac⟩ := hG₂ p hdet
    exact ⟨g, u, fun i => ⟨Finset.mem_union_right G₁ (hg i).1, coeff_mono hk (hg i).2.1,
      (hg i).2.2.1, level_mono hk (hg i).2.2.2⟩, hjac⟩
  · have hpb : p b = 0 := (mul_eq_zero.mp hp).resolve_right hdet
    obtain ⟨g, u, hg, hjac⟩ := hG₁ p hpb hdet
    exact ⟨g, u, fun i => ⟨Finset.mem_union_left G₂ (hg i).1, (hg i).2⟩, hjac⟩

end NonImmersionCover

end Gromov.LocalDecomp.ConfAlg
end
