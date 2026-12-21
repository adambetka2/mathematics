module

public import gromov.curved.quadratic.bracket
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.RingTheory.OreLocalization.OreSet
public import Mathlib.Order.Zorn
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-! # Noetherian Gabber's Theorem & Minimal-Prime Involutivity

Self-contained, completely elementary formalization of:
1. **Minimal-Prime Involutivity (`minimal_prime_involutive`)** (ZERO Noetherianity):
   if a radical ideal `I` in `MvPolynomial (Fin n) R` is closed under the Poisson bracket
   `Quadratic.poisson D`, then EVERY minimal prime `P ∈ I.minimalPrimes` is Poisson-closed.
2. **Cohen Coefficient Field for Artinian Local `ℚ`-Algebras (`cohen_coefficient_field`)**:
   elementary Zorn's Lemma + Newton's method proof that every local `ℚ`-algebra `A` with
   nilpotent maximal ideal `𝔪^d = ⊥` admits a subfield `E ⊆ A` mapping isomorphically onto
   the residue field `A ⧸ 𝔪`.
3. **First-Order Star-Product Deformation (`DualDeform`) & Mod-`T²` Ore Localization**:
   for any commutative `ℚ`-algebra `A` with derivations `dX, dR : Fin n → Derivation ℚ A A`,
   the noncommutative ring `DualDeform S = A × A` with multiplication
     `(a₀, a₁) * (b₀, b₁) = (a₀ * b₀, a₀ * b₁ + a₁ * b₀ + ∑ i, dX i a₀ * dR i b₀)`
   admits an explicit left Ore localization at `{(s, a) | s ∉ P}` isomorphic to
   `DualDeform (locStarData S P)`.
4. **Noetherian Gabber's Theorem (`noetherian_gabber`, `noetherian_gabber_radical`)**:
   for any Noetherian commutative `ℚ`-algebra `A`, any finitely generated `A`-module `M`
   admitting a first-order deformation `FirstOrderDeform S M`, every minimal prime `P` of
   `Module.annihilator A M` is closed under the Poisson bracket `S.bracket f g = star1 f g - star1 g f`,
   proved via a `k`-basis adapted to the finite `𝔪`-adic flag `M_P = V₀ ⊇ V₁ ⊇ ... ⊇ V_d = 0`
   (which kills every non-commutator derivation and `star1` term individually on the diagonal,
   reducing to `(N : k) * res(bracket f g) = tr_k([F₀, B] + [A, G₀]) = 0`). -/

set_option autoImplicit false
noncomputable section

open MvPolynomial LinearMap Module IsLocalRing
open Gromov.Curved.Conormal Gromov.Curved.Conormal.Quadratic

namespace Gromov.CurvedNonlinear.Frontier

/-! ### 1. Minimal-Prime Involutivity (Zero Noetherianity) -/

section MinimalPrimeInvolutive

variable {n : ℕ} {R : Type} [CommRing R] [Algebra ℚ R]

/-- **Minimal-Prime Involutivity Lemma (ZERO Noetherianity)**:
If `I : Ideal (MvPolynomial (Fin n) R)` is radical (`I.radical = I`) and closed under
`Quadratic.poisson D`, then EVERY minimal prime `P ∈ I.minimalPrimes` is closed under
`Quadratic.poisson D`. -/
theorem minimal_prime_involutive (D : Fin n → Derivation ℚ R R)
    {I : Ideal (MvPolynomial (Fin n) R)} (hrad : I.radical = I)
    (hcl : Quadratic.Closed D I) {P : Ideal (MvPolynomial (Fin n) R)}
    (hP : P ∈ I.minimalPrimes) :
    Quadratic.Closed D P := by
  have hP_prime : P.IsPrime := hP.1.1
  have hIP : I ≤ P := hP.1.2
  have hex : ∀ g ∈ P, ∃ b ∉ P, b * g ∈ I := by
    intro g hg
    have hle : P.map (algebraMap _ (Localization.AtPrime P)) ≤
        (I.map (algebraMap _ (Localization.AtPrime P))).radical := by
      rw [Ideal.radical_eq_sInf, le_sInf_iff]
      rintro q ⟨hq', hq⟩
      obtain ⟨h₁, h₂⟩ := ((IsLocalization.AtPrime.orderIsoOfPrime _ P) ⟨q, hq⟩).property
      rw [Ideal.map_le_iff_le_comap] at hq' ⊢
      exact hP.2 ⟨h₁, hq'⟩ h₂
    obtain ⟨m, hm⟩ := hle (Ideal.mem_map_of_mem _ hg)
    rw [IsLocalization.mem_map_algebraMap_iff (M := P.primeCompl)] at hm
    obtain ⟨⟨a, b⟩, hm⟩ := hm
    rw [← map_pow, ← map_mul, IsLocalization.eq_iff_exists P.primeCompl] at hm
    obtain ⟨t, ht⟩ := hm
    refine ⟨t.val * b.val, fun hmem => (t * b).property hmem, ?_⟩
    rw [← hrad]
    refine ⟨m + 1, ?_⟩
    have hpow : (t.val * b.val * g) ^ (m + 1) =
        (t.val ^ m * b.val ^ m * g * t.val) * a.val := by
      have ht' : t.val * (b.val * g ^ m) = t.val * a.val := by
        rw [mul_comm b.val]; exact ht
      calc (t.val * b.val * g) ^ (m + 1)
          = (t.val ^ m * b.val ^ m * g) * (t.val * (b.val * g ^ m)) := by ring
        _ = (t.val ^ m * b.val ^ m * g) * (t.val * a.val) := by rw [ht']
        _ = (t.val ^ m * b.val ^ m * g * t.val) * a.val := by ring
    rw [hpow]
    exact I.mul_mem_left _ a.property
  have hstep1 : ∀ a ∈ I, ∀ g ∈ P, poisson D a g ∈ P := by
    intro a ha g hg
    obtain ⟨b, hb, hbg⟩ := hex g hg
    have h1 : poisson D a (b * g) ∈ P := hIP (hcl a ha (b * g) hbg)
    have hleib : poisson D a (b * g) = b * poisson D a g + g * poisson D a b := by
      rw [Quadratic.p_right]; ring
    rw [hleib] at h1
    have h2 : b * poisson D a g ∈ P := by
      have hsub := P.sub_mem h1 (P.mul_mem_right (poisson D a b) hg)
      simpa only [add_sub_cancel_right] using hsub
    exact (hP_prime.mem_or_mem h2).resolve_left hb
  intro f hf g hg
  obtain ⟨b, hb, hbf⟩ := hex f hf
  have h1 : poisson D (b * f) g ∈ P := hstep1 (b * f) hbf g hg
  have hleib : poisson D (b * f) g = b * poisson D f g + f * poisson D b g := by
    rw [Quadratic.p_left]; ring
  rw [hleib] at h1
  have h2 : b * poisson D f g ∈ P := by
    have hsub := P.sub_mem h1 (P.mul_mem_right (poisson D b g) hf)
    simpa only [add_sub_cancel_right] using hsub
  exact (hP_prime.mem_or_mem h2).resolve_left hb

end MinimalPrimeInvolutive

/-! ### 2. Cohen Coefficient Field for Artinian Local `ℚ`-Algebras -/

section CohenCoefficientField

private lemma poly_taylor_sq {A : Type*} [CommRing A] (p : Polynomial A) (a h : A) :
    ∃ q : A, p.eval (a + h) = p.eval a + p.derivative.eval a * h + q * h ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨q₁, h₁⟩ := ih₁
    obtain ⟨q₂, h₂⟩ := ih₂
    refine ⟨q₁ + q₂, ?_⟩
    simp only [Polynomial.eval_add, Polynomial.derivative_add, h₁, h₂]
    ring
  | monomial n c =>
    induction n with
    | zero =>
      refine ⟨0, ?_⟩
      simp
    | succ k ih =>
      obtain ⟨q, hq⟩ := ih
      have hexp : (a + h) ^ (k + 1) = (a + h) ^ k * (a + h) := pow_succ (a + h) k
      have hk : c * (a + h) ^ k = c * a ^ k + (c * (k : A) * a ^ (k - 1)) * h + q * h ^ 2 := by
        cases k with
        | zero =>
          simp only [Polynomial.eval_monomial, Polynomial.derivative_monomial, Nat.cast_zero,
            pow_zero, mul_one] at hq
          simpa using hq
        | succ m =>
          simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial,
            Nat.add_sub_cancel, mul_assoc] using hq
      have hmul : c * (a + h) ^ (k + 1) =
          c * a ^ (k + 1) + (c * ((k + 1 : ℕ) : A) * a ^ k) * h +
            (q * a + q * h + c * (k : A) * a ^ (k - 1)) * h ^ 2 := by
        rw [hexp, ← mul_assoc, hk]
        cases k with
        | zero => simp; ring
        | succ m =>
          have hpow : a ^ m * a = a ^ (m + 1) := (pow_succ a m).symm
          push_cast
          calc (c * a ^ (m + 1) + c * ((m : A) + 1) * a ^ m * h + q * h ^ 2) * (a + h)
              = c * a ^ (m + 1) * a + (c * a ^ (m + 1) + c * ((m : A) + 1) * (a ^ m * a)) * h +
                  (q * a + q * h + c * ((m : A) + 1) * a ^ m) * h ^ 2 := by ring
            _ = c * a ^ (m + 1 + 1) + c * ((m : A) + 1 + 1) * a ^ (m + 1) * h +
                  (q * a + q * h + c * ((m : A) + 1) * a ^ m) * h ^ 2 := by
                rw [hpow, pow_succ a (m + 1)]; ring
      refine ⟨q * a + q * h + c * (k : A) * a ^ (k - 1), ?_⟩
      simpa only [Polynomial.eval_monomial, Polynomial.derivative_monomial,
        Nat.add_sub_cancel, mul_assoc] using hmul

/-- Equip a subring of a nontrivial commutative ring in which every nonzero element has an inverse
with a `Field` structure. Defined at top level so typeclass elaboration does not unfold it. -/
@[instance_reducible]
private def subringField {A : Type*} [CommRing A] [Nontrivial A] (E : Subring A)
    (hE_inv : ∀ x ∈ E, x ≠ 0 → ∃ y ∈ E, x * y = 1) : Field E :=
  letI := Classical.decEq E
  { (inferInstance : CommRing E) with
    exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
    inv := fun x =>
      if hx : x = 0 then 0
      else ⟨(hE_inv x.val x.property (fun h0 => hx (Subtype.ext h0))).choose,
            (hE_inv x.val x.property (fun h0 => hx (Subtype.ext h0))).choose_spec.1⟩
    mul_inv_cancel := fun x hx => by
      simp only [hx, ↓reduceDIte]
      exact Subtype.ext (hE_inv x.val x.property (fun h0 => hx (Subtype.ext h0))).choose_spec.2
    inv_zero := by simp
    nnqsmul := _
    nnqsmul_def := fun _ _ => rfl
    qsmul := _
    qsmul_def := fun _ _ => rfl }

/-- **Cohen Coefficient Field (Elementary Zorn + Newton Proof)**:
Every commutative local `ℚ`-algebra `A` whose maximal ideal is nilpotent (`maximalIdeal A ^ d = ⊥`)
contains a subfield `E : Subring A` mapping bijectively onto `ResidueField A`. -/
theorem cohen_coefficient_field {A : Type*} [CommRing A] [Algebra ℚ A] [IsLocalRing A]
    {d : ℕ} (hnil : maximalIdeal A ^ d = ⊥) :
    ∃ (E : Subring A),
      (∀ x ∈ E, x ≠ 0 → ∃ y ∈ E, x * y = 1) ∧
      (∀ y : ResidueField A, ∃ x ∈ E, residue A x = y) := by
  classical
  let IsFieldSub (E : Subring A) : Prop := ∀ x ∈ E, x ≠ 0 → ∃ y ∈ E, x * y = 1
  have hQ_sub : IsFieldSub (algebraMap ℚ A).range := by
    rintro _ ⟨q, rfl⟩ hne
    have hq0 : q ≠ 0 := fun h0 => hne (by rw [h0, map_zero])
    exact ⟨algebraMap ℚ A q⁻¹, ⟨q⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel₀ hq0, map_one]⟩
  have hchain : ∀ c ⊆ {E : Subring A | IsFieldSub E}, IsChain (· ≤ ·) c →
      c.Nonempty → ∃ ub ∈ {E : Subring A | IsFieldSub E}, ∀ s ∈ c, s ≤ ub := by
    intro c hc hch hne
    let ub : Subring A :=
      { carrier := ⋃ E ∈ c, (E : Set A)
        mul_mem' := by
          rintro a b ⟨_, ⟨E₁, rfl⟩, ⟨_, ⟨hE₁, rfl⟩, ha⟩⟩ ⟨_, ⟨E₂, rfl⟩, ⟨_, ⟨hE₂, rfl⟩, hb⟩⟩
          rcases hch.total hE₁ hE₂ with h12 | h21
          · exact Set.mem_biUnion hE₂ (E₂.mul_mem (h12 ha) hb)
          · exact Set.mem_biUnion hE₁ (E₁.mul_mem ha (h21 hb))
        one_mem' := by
          obtain ⟨E₀, hE₀⟩ := hne
          exact Set.mem_biUnion hE₀ E₀.one_mem
        add_mem' := by
          rintro a b ⟨_, ⟨E₁, rfl⟩, ⟨_, ⟨hE₁, rfl⟩, ha⟩⟩ ⟨_, ⟨E₂, rfl⟩, ⟨_, ⟨hE₂, rfl⟩, hb⟩⟩
          rcases hch.total hE₁ hE₂ with h12 | h21
          · exact Set.mem_biUnion hE₂ (E₂.add_mem (h12 ha) hb)
          · exact Set.mem_biUnion hE₁ (E₁.add_mem ha (h21 hb))
        zero_mem' := by
          obtain ⟨E₀, hE₀⟩ := hne
          exact Set.mem_biUnion hE₀ E₀.zero_mem
        neg_mem' := by
          rintro a ⟨_, ⟨E₁, rfl⟩, ⟨_, ⟨hE₁, rfl⟩, ha⟩⟩
          exact Set.mem_biUnion hE₁ (E₁.neg_mem ha) }
    refine ⟨ub, ?_, fun E hE x hx => Set.mem_biUnion hE hx⟩
    rintro x ⟨_, ⟨E₁, rfl⟩, ⟨_, ⟨hE₁, rfl⟩, hx⟩⟩ hne'
    obtain ⟨y, hy, hxy⟩ := hc hE₁ x hx hne'
    exact ⟨y, Set.mem_biUnion hE₁ hy, hxy⟩
  obtain ⟨E, _, hE_field, hE_max⟩ :=
    zorn_le_nonempty₀ {E : Subring A | IsFieldSub E}
      (fun c hc hch x hx => hchain c hc hch ⟨x, hx⟩) (algebraMap ℚ A).range hQ_sub
  refine ⟨E, hE_field, fun y => ?_⟩
  let instFieldE : Field E := subringField E hE_field
  have : CharZero E := by
    refine ⟨fun a b hab => ?_⟩
    have hA : (a : A) = (b : A) := congrArg Subtype.val hab
    have hq : (a : ℚ) = (b : ℚ) := by
      by_contra hne
      have hu : IsUnit (algebraMap ℚ A ((a : ℚ) - (b : ℚ))) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℚ A)
      have hz : algebraMap ℚ A ((a : ℚ) - (b : ℚ)) = 0 := by
        rw [map_sub, map_natCast, map_natCast, hA, sub_self]
      rw [hz] at hu
      exact not_isUnit_zero hu
    exact Nat.cast_injective hq
  let ψ : E →+* ResidueField A := (residue A).comp E.subtype
  by_cases halg : ∃ p : Polynomial E, p ≠ 0 ∧ Polynomial.eval₂ ψ y p = 0
  · let Pset : Set ℕ := {m | ∃ p : Polynomial E, p ≠ 0 ∧ p.natDegree = m ∧ Polynomial.eval₂ ψ y p = 0}
    have hPne : Pset.Nonempty := by
      obtain ⟨p, hp, hpy⟩ := halg
      exact ⟨p.natDegree, p, hp, rfl, hpy⟩
    obtain ⟨p, hp_ne, hp_deg, hp_eval⟩ := Nat.find_spec hPne
    have hmin : ∀ q : Polynomial E, q ≠ 0 → q.natDegree < p.natDegree →
        Polynomial.eval₂ ψ y q ≠ 0 := by
      intro q hq hlt hqy
      exact Nat.find_min hPne (hp_deg ▸ hlt) ⟨q, hq, rfl, hqy⟩
    have hp_deg_pos : 0 < p.natDegree := by
      by_contra h0
      have hd0 : p.natDegree = 0 := by omega
      rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hp_ne hp_eval
      simp only [Polynomial.eval₂_C] at hp_eval
      have hc0 : p.coeff 0 = 0 := ψ.injective (hp_eval.trans (map_zero ψ).symm)
      exact hp_ne (by rw [hc0, Polynomial.C_0])
    have hp_deriv_ne : p.derivative ≠ 0 := by
      intro h0
      have hcoeff := congrArg (fun r => r.coeff (p.natDegree - 1)) h0
      rw [Polynomial.coeff_zero, Polynomial.coeff_derivative,
        Nat.sub_add_cancel hp_deg_pos] at hcoeff
      have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp_ne
      have hn0 : ((p.natDegree : ℕ) : E) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hdeg_cast : ((p.natDegree - 1 : ℕ) : E) + 1 = (p.natDegree : E) := by
        exact_mod_cast Nat.sub_add_cancel hp_deg_pos
      have hcoeff' : p.leadingCoeff * (p.natDegree : E) = 0 := by
        change p.coeff p.natDegree * (p.natDegree : E) = 0
        rw [← hdeg_cast]
        exact hcoeff
      exact mul_ne_zero hlc hn0 hcoeff'
    have hp_deriv_deg : p.derivative.natDegree < p.natDegree :=
      Polynomial.natDegree_derivative_lt (by omega)
    have hp_deriv_y : Polynomial.eval₂ ψ y p.derivative ≠ 0 :=
      hmin p.derivative hp_deriv_ne hp_deriv_deg
    obtain ⟨a₀, ha₀⟩ := residue_surjective y
    let pA : Polynomial A := p.map E.subtype
    have heval_eq (a : A) : pA.eval a = Polynomial.eval₂ E.subtype a p :=
      Polynomial.eval_map E.subtype a
    have hres_eval (a : A) (ha : residue A a = y) (q : Polynomial E) :
        residue A ((q.map E.subtype).eval a) = Polynomial.eval₂ ψ y q := by
      rw [Polynomial.eval_map, Polynomial.hom_eval₂, ha]
    have hnewton : ∀ k : ℕ, ∃ a : A, residue A a = y ∧ pA.eval a ∈ maximalIdeal A ^ (2 ^ k) := by
      intro k
      induction k with
      | zero =>
        refine ⟨a₀, ha₀, ?_⟩
        rw [pow_zero, pow_one, ← IsLocalRing.ker_residue, RingHom.mem_ker, hres_eval a₀ ha₀ p]
        exact hp_eval
      | succ k ih =>
        obtain ⟨a, ha, hpa⟩ := ih
        have hd_ne : residue A (pA.derivative.eval a) ≠ 0 := by
          have hd_map : pA.derivative = p.derivative.map E.subtype := Polynomial.derivative_map p E.subtype
          rw [hd_map, hres_eval a ha p.derivative]
          exact hp_deriv_y
        obtain ⟨u, hu⟩ := (residue_ne_zero_iff_isUnit (pA.derivative.eval a)).mp hd_ne
        let h : A := -(pA.eval a) * (u⁻¹ : Aˣ)
        have hh_mem : h ∈ maximalIdeal A ^ (2 ^ k) :=
          Ideal.mul_mem_right _ _ ((maximalIdeal A ^ (2 ^ k)).neg_mem hpa)
        have hh_m : h ∈ maximalIdeal A :=
          Ideal.pow_le_self (by positivity) hh_mem
        refine ⟨a + h, ?_, ?_⟩
        · have hh0 : residue A h = 0 := by
            rw [← RingHom.mem_ker, IsLocalRing.ker_residue]
            exact hh_m
          rw [map_add, ha, hh0, add_zero]
        · obtain ⟨q, hq⟩ := poly_taylor_sq pA a h
          have hlin : pA.eval a + pA.derivative.eval a * h = 0 := by
            simp only [h, ← hu]
            have hmul : (u : A) * (-(pA.eval a) * (u⁻¹ : Aˣ)) = -pA.eval a := by
              calc (u : A) * (-(pA.eval a) * (u⁻¹ : Aˣ))
                  = -(pA.eval a) * ((u : A) * (u⁻¹ : Aˣ)) := by ring
                _ = -(pA.eval a) * 1 := by rw [Units.mul_inv]
                _ = -pA.eval a := mul_one _
            rw [hmul, add_neg_cancel]
          rw [hq, hlin, zero_add]
          have hsq : h ^ 2 ∈ maximalIdeal A ^ (2 ^ (k + 1)) := by
            rw [pow_succ, pow_mul]
            exact Ideal.pow_mem_pow hh_mem 2
          exact Ideal.mul_mem_left _ q hsq
    obtain ⟨a, ha, hpa⟩ := hnewton d
    have h2d : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
    have hpa0 : pA.eval a = 0 := by
      have hle : maximalIdeal A ^ (2 ^ d) ≤ maximalIdeal A ^ d := Ideal.pow_le_pow_right h2d
      rw [hnil] at hle
      exact Ideal.mem_bot.mp (hle hpa)
    let evA : Polynomial E →+* A := Polynomial.eval₂RingHom E.subtype a
    have hevA_p : evA p = 0 := by
      change Polynomial.eval₂ E.subtype a p = 0
      rwa [← heval_eq]
    have hEa_field : IsFieldSub evA.range := by
      rintro z ⟨q, rfl⟩ hne
      have hdiv : p * (q / p) + q % p = q := EuclideanDomain.div_add_mod q p
      have hrem_ev : evA (q % p) = evA q := by
        have := congrArg evA hdiv
        rw [map_add, map_mul, hevA_p, zero_mul, zero_add] at this
        exact this
      have hrem_ne : q % p ≠ 0 := fun h0 => hne (by rw [← hrem_ev, h0, map_zero])
      have hrem_deg : (q % p).natDegree < p.natDegree := by
        have hlt : (q % p).degree < p.degree := EuclideanDomain.mod_lt q hp_ne
        rw [Polynomial.degree_eq_natDegree hrem_ne, Polynomial.degree_eq_natDegree hp_ne] at hlt
        exact WithBot.coe_lt_coe.mp hlt
      have hp_irred : Irreducible p := by
        refine ⟨fun hu => ?_, fun f g hfg => ?_⟩
        · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hu
          omega
        · have hf0 : f ≠ 0 := fun h0 => hp_ne (by rw [hfg, h0, zero_mul])
          have hg0 : g ≠ 0 := fun h0 => hp_ne (by rw [hfg, h0, mul_zero])
          have hprod0 : Polynomial.eval₂ ψ y f * Polynomial.eval₂ ψ y g = 0 := by
            rw [← Polynomial.eval₂_mul, ← hfg]; exact hp_eval
          have hdeg_add : p.natDegree = f.natDegree + g.natDegree := by
            rw [hfg, Polynomial.natDegree_mul hf0 hg0]
          rcases mul_eq_zero.mp hprod0 with hfy | hgy
          · right
            have hgf : ¬ f.natDegree < p.natDegree := fun hlt => hmin f hf0 hlt hfy
            have hg_deg0 : g.natDegree = 0 := by omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero hg_deg0] at hg0 ⊢
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hg0 (by rw [hc, map_zero])))
          · left
            have hgg : ¬ g.natDegree < p.natDegree := fun hlt => hmin g hg0 hlt hgy
            have hf_deg0 : f.natDegree = 0 := by omega
            rw [Polynomial.eq_C_of_natDegree_eq_zero hf_deg0] at hf0 ⊢
            exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (fun hc => hf0 (by rw [hc, map_zero])))
      have hnot_dvd : ¬ p ∣ (q % p) := by
        rintro ⟨s, hs⟩
        have hle := Polynomial.natDegree_le_of_dvd ⟨s, hs⟩ hrem_ne
        omega
      have hcop : IsCoprime p (q % p) := hp_irred.coprime_iff_not_dvd.mpr hnot_dvd
      obtain ⟨u, v, huv⟩ := hcop
      refine ⟨evA v, ⟨v, rfl⟩, ?_⟩
      have h1 := congrArg evA huv
      rw [map_add, map_mul, map_mul, map_one, hevA_p, mul_zero, zero_add, hrem_ev, mul_comm] at h1
      exact h1
    have hE_le : E ≤ evA.range := fun x hx => ⟨Polynomial.C ⟨x, hx⟩, by simp [evA]⟩
    have hEq : E = evA.range := le_antisymm hE_le (hE_max hEa_field hE_le)
    have ha_mem : a ∈ E := by rw [hEq]; exact ⟨Polynomial.X, by simp [evA]⟩
    exact ⟨a, ha_mem, ha⟩
  · push Not at halg
    obtain ⟨a, ha⟩ := residue_surjective y
    let evA : Polynomial E →+* A := Polynomial.eval₂RingHom E.subtype a
    have hunit : ∀ q : Polynomial E, q ≠ 0 → IsUnit (evA q) := by
      intro q hq
      rw [← residue_ne_zero_iff_isUnit]
      have hres : residue A (evA q) = Polynomial.eval₂ ψ y q := by
        change residue A (Polynomial.eval₂ E.subtype a q) = _
        rw [Polynomial.hom_eval₂, ha]
      rw [hres]
      exact halg q hq
    let Ea : Subring A :=
      { carrier := {z : A | ∃ (p q : Polynomial E), q ≠ 0 ∧ z * evA q = evA p}
        mul_mem' := by
          rintro z₁ z₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
          refine ⟨p₁ * p₂, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          rw [map_mul, map_mul]
          calc z₁ * z₂ * (evA q₁ * evA q₂) = (z₁ * evA q₁) * (z₂ * evA q₂) := by ring
            _ = evA p₁ * evA p₂ := by rw [h₁, h₂]
        one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
        add_mem' := by
          rintro z₁ z₂ ⟨p₁, q₁, hq₁, h₁⟩ ⟨p₂, q₂, hq₂, h₂⟩
          refine ⟨p₁ * q₂ + p₂ * q₁, q₁ * q₂, mul_ne_zero hq₁ hq₂, ?_⟩
          rw [map_add, map_mul, map_mul, map_mul]
          calc (z₁ + z₂) * (evA q₁ * evA q₂)
              = (z₁ * evA q₁) * evA q₂ + (z₂ * evA q₂) * evA q₁ := by ring
            _ = evA p₁ * evA q₂ + evA p₂ * evA q₁ := by rw [h₁, h₂]
        zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
        neg_mem' := by
          rintro z ⟨p, q, hq, h⟩
          exact ⟨-p, q, hq, by rw [map_neg, neg_mul, h]⟩ }
    have hEa_field : IsFieldSub Ea := by
      rintro z ⟨p, q, hq, h⟩ hne
      have hp0 : p ≠ 0 := by
        intro h0
        rw [h0, map_zero] at h
        obtain ⟨u, hu⟩ := hunit q hq
        rw [← hu] at h
        have hz0 : z = 0 := by
          calc z = z * ((u : A) * (u⁻¹ : Aˣ)) := by rw [Units.mul_inv, mul_one]
            _ = (z * (u : A)) * (u⁻¹ : Aˣ) := by ring
            _ = 0 := by rw [h, zero_mul]
        exact hne hz0
      obtain ⟨u, hu⟩ := hunit p hp0
      refine ⟨evA q * (u⁻¹ : Aˣ), ⟨q, p, hp0, ?_⟩, ?_⟩
      · calc evA q * (u⁻¹ : Aˣ) * evA p = evA q * ((u⁻¹ : Aˣ) * (u : A)) := by rw [← hu]; ring
          _ = evA q := by rw [Units.inv_mul, mul_one]
      · calc z * (evA q * (u⁻¹ : Aˣ)) = (z * evA q) * (u⁻¹ : Aˣ) := by ring
          _ = (u : A) * (u⁻¹ : Aˣ) := by rw [h, ← hu]
          _ = 1 := Units.mul_inv u
    have hE_le : E ≤ Ea := fun x hx => ⟨Polynomial.C ⟨x, hx⟩, 1, one_ne_zero, by simp [evA]⟩
    have hEq : E = Ea := le_antisymm hE_le (hE_max hEa_field hE_le)
    have ha_mem : a ∈ E := by rw [hEq]; exact ⟨Polynomial.X, 1, one_ne_zero, by simp [evA]⟩
    exact ⟨a, ha_mem, ha⟩

end CohenCoefficientField

/-! ### 3. First-Order Star-Product Deformation (`DualDeform`) & Mod-`T²` Ore Localization -/

section DualDeformSection

/-- A commutative `ℚ`-algebra `A` equipped with two `Fin n`-families of `ℚ`-derivations
defining a first-order star product `star1 a b = ∑ i, dX i a * dR i b` and Poisson bracket
`bracket a b = star1 a b - star1 b a`. -/
structure StarData (n : ℕ) (A : Type*) [CommRing A] [Algebra ℚ A] where
  dX : Fin n → Derivation ℚ A A
  dR : Fin n → Derivation ℚ A A

namespace StarData

variable {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A] (S : StarData n A)

def star1 (a b : A) : A := ∑ i : Fin n, S.dX i a * S.dR i b

def bracket (a b : A) : A := S.star1 a b - S.star1 b a

lemma star1_zero_left (b : A) : S.star1 0 b = 0 := by simp [star1]
lemma star1_zero_right (a : A) : S.star1 a 0 = 0 := by simp [star1]
lemma star1_one_left (b : A) : S.star1 1 b = 0 := by simp [star1]
lemma star1_one_right (a : A) : S.star1 a 1 = 0 := by simp [star1]

lemma star1_add_left (a₁ a₂ b : A) : S.star1 (a₁ + a₂) b = S.star1 a₁ b + S.star1 a₂ b := by
  simp only [star1, map_add, add_mul, Finset.sum_add_distrib]

lemma star1_add_right (a b₁ b₂ : A) : S.star1 a (b₁ + b₂) = S.star1 a b₁ + S.star1 a b₂ := by
  simp only [star1, map_add, mul_add, Finset.sum_add_distrib]

lemma star1_neg_left (a b : A) : S.star1 (-a) b = -S.star1 a b := by
  simp only [star1, map_neg, neg_mul, Finset.sum_neg_distrib]

lemma star1_neg_right (a b : A) : S.star1 a (-b) = -S.star1 a b := by
  simp only [star1, map_neg, mul_neg, Finset.sum_neg_distrib]

lemma star1_mul_left (a₁ a₂ b : A) :
    S.star1 (a₁ * a₂) b = a₁ * S.star1 a₂ b + a₂ * S.star1 a₁ b := by
  simp only [star1, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma star1_mul_right (a b₁ b₂ : A) :
    S.star1 a (b₁ * b₂) = b₁ * S.star1 a b₂ + b₂ * S.star1 a b₁ := by
  simp only [star1, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

lemma star1_assoc_id (a b c : A) :
    S.star1 a b * c + S.star1 (a * b) c = a * S.star1 b c + S.star1 a (b * c) := by
  rw [star1_mul_left, star1_mul_right]
  ring

lemma bracket_zero_right (a : A) : S.bracket a 0 = 0 := by
  simp [bracket, star1_zero_left, star1_zero_right]

/-- Underlying type of the mod-`T²` star-product ring `A ⊕ T · A`. -/
@[ext]
structure DualDeform (S : StarData n A) where
  fst : A
  snd : A

instance : Zero (DualDeform S) := ⟨⟨0, 0⟩⟩
instance : One (DualDeform S) := ⟨⟨1, 0⟩⟩
instance : Add (DualDeform S) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (DualDeform S) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (DualDeform S) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance : Mul (DualDeform S) :=
  ⟨fun x y => ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + S.star1 x.fst y.fst⟩⟩

@[simp] lemma DualDeform.zero_fst : (0 : DualDeform S).fst = 0 := rfl
@[simp] lemma DualDeform.zero_snd : (0 : DualDeform S).snd = 0 := rfl
@[simp] lemma DualDeform.one_fst : (1 : DualDeform S).fst = 1 := rfl
@[simp] lemma DualDeform.one_snd : (1 : DualDeform S).snd = 0 := rfl
@[simp] lemma DualDeform.add_fst (x y : DualDeform S) : (x + y).fst = x.fst + y.fst := rfl
@[simp] lemma DualDeform.add_snd (x y : DualDeform S) : (x + y).snd = x.snd + y.snd := rfl
@[simp] lemma DualDeform.neg_fst (x : DualDeform S) : (-x).fst = -x.fst := rfl
@[simp] lemma DualDeform.neg_snd (x : DualDeform S) : (-x).snd = -x.snd := rfl
@[simp] lemma DualDeform.sub_fst (x y : DualDeform S) : (x - y).fst = x.fst - y.fst := rfl
@[simp] lemma DualDeform.sub_snd (x y : DualDeform S) : (x - y).snd = x.snd - y.snd := rfl
@[simp] lemma DualDeform.mul_fst (x y : DualDeform S) : (x * y).fst = x.fst * y.fst := rfl
@[simp] lemma DualDeform.mul_snd (x y : DualDeform S) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + S.star1 x.fst y.fst := rfl

instance : Ring (DualDeform S) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by
    ext
    · simp [mul_assoc]
    · simp only [DualDeform.mul_fst, DualDeform.mul_snd]
      have h := S.star1_assoc_id a.fst b.fst c.fst
      linear_combination h
  one_mul a := by ext <;> simp [S.star1_one_left]
  mul_one a := by ext <;> simp [S.star1_one_right]
  zero_mul a := by ext <;> simp [S.star1_zero_left]
  mul_zero a := by ext <;> simp [S.star1_zero_right]
  left_distrib a b c := by
    ext
    · simp [mul_add]
    · simp only [DualDeform.mul_snd, DualDeform.add_fst, DualDeform.add_snd,
        S.star1_add_right]
      ring
  right_distrib a b c := by
    ext
    · simp [add_mul]
    · simp only [DualDeform.mul_snd, DualDeform.add_fst, DualDeform.add_snd,
        S.star1_add_left]
      ring

/-- Central `T = (0, 1)` in `DualDeform S`. -/
def T : DualDeform S := ⟨0, 1⟩

lemma comm_mk (a b : A) :
    (⟨a, 0⟩ : DualDeform S) * ⟨b, 0⟩ - ⟨b, 0⟩ * ⟨a, 0⟩ = ⟨0, S.bracket a b⟩ := by
  ext
  · simp [mul_comm]
  · simp [bracket]

lemma T_mul (a b : A) : S.T * (⟨a, b⟩ : DualDeform S) = ⟨0, a⟩ := by
  ext <;> simp [T, S.star1_zero_left]

lemma mul_T (a b : A) : (⟨a, b⟩ : DualDeform S) * S.T = ⟨0, a⟩ := by
  ext <;> simp [T, S.star1_zero_right]

/-- Underlying function of `locDeriv` on `Localization M`. -/
def locDerivFun {M : Submonoid A} (d : Derivation ℚ A A) (x : Localization M) :
    Localization M := by
  classical
  let j := algebraMap A (Localization M)
  let mkInv (s : M) : Localization M := ↑((IsLocalization.map_units (Localization M) s).unit⁻¹)
  have hinv_mul (s : M) : j s.val * mkInv s = 1 :=
    (IsLocalization.map_units (Localization M) s).unit.mul_inv
  have hmul_inv (s : M) : mkInv s * j s.val = 1 :=
    (IsLocalization.map_units (Localization M) s).unit.inv_mul
  exact Localization.liftOn x
    (fun a s => (j s.val * j (d a) - j a * j (d s.val)) * (mkInv s) ^ 2) <| by
      intro a₁ a₂ s₁ s₂ h
      rw [Localization.r_iff_exists] at h
      obtain ⟨c, hc⟩ := h
      have hderiv : d (c.val * (s₂.val * a₁)) = d (c.val * (s₁.val * a₂)) := congrArg d hc
      simp only [Derivation.leibniz, smul_eq_mul] at hderiv
      have hmap := congrArg j hderiv
      have hc' : j c.val * (j s₂.val * j a₁) = j c.val * (j s₁.val * j a₂) := by
        simpa only [map_mul] using congrArg j hc
      have hcs : j s₂.val * j a₁ = j s₁.val * j a₂ := by
        calc j s₂.val * j a₁ = mkInv c * (j c.val * (j s₂.val * j a₁)) := by
              rw [← mul_assoc, hmul_inv, one_mul]
          _ = mkInv c * (j c.val * (j s₁.val * j a₂)) := by rw [hc']
          _ = j s₁.val * j a₂ := by rw [← mul_assoc, hmul_inv, one_mul]
      simp only [map_add, map_mul] at hmap
      have hdiff : j c.val * (j s₂.val * j (d a₁) + j a₁ * j (d s₂.val) -
          j s₁.val * j (d a₂) - j a₂ * j (d s₁.val)) = 0 := by
        linear_combination hmap - j (d c.val) * hcs
      have h0 : j s₂.val * j (d a₁) + j a₁ * j (d s₂.val) -
          j s₁.val * j (d a₂) - j a₂ * j (d s₁.val) = 0 := by
        calc _ = mkInv c * (j c.val * _) := by rw [← mul_assoc, hmul_inv, one_mul]
          _ = 0 := by rw [hdiff, mul_zero]
      have hs1 : j s₁.val ^ 2 * mkInv s₁ ^ 2 = 1 := by rw [← mul_pow, hinv_mul, one_pow]
      have hs2 : j s₂.val ^ 2 * mkInv s₂ ^ 2 = 1 := by rw [← mul_pow, hinv_mul, one_pow]
      have hmul : (j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * j s₂.val ^ 2 =
          (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * j s₁.val ^ 2 := by
        linear_combination j s₁.val * j s₂.val * h0 -
          (j (d s₁.val) * j s₂.val + j s₁.val * j (d s₂.val)) * hcs
      calc (j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * mkInv s₁ ^ 2
          = ((j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * j s₂.val ^ 2) *
              (mkInv s₁ ^ 2 * mkInv s₂ ^ 2) := by
              calc _ = (j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * mkInv s₁ ^ 2 *
                      (j s₂.val ^ 2 * mkInv s₂ ^ 2) := by rw [hs2, mul_one]
                _ = _ := by ring
        _ = ((j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * j s₁.val ^ 2) *
              (mkInv s₁ ^ 2 * mkInv s₂ ^ 2) := by rw [hmul]
        _ = (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * mkInv s₂ ^ 2 := by
              calc _ = (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * mkInv s₂ ^ 2 *
                      (j s₁.val ^ 2 * mkInv s₁ ^ 2) := by ring
                _ = _ := by rw [hs1, mul_one]

/-- Evaluation of `locDerivFun` on `Localization.mk a s`. -/
lemma locDerivFun_mk {M : Submonoid A} (d : Derivation ℚ A A) (a : A) (s : M) :
    locDerivFun (M := M) d (Localization.mk a s) =
      (algebraMap A (Localization M) s.val * algebraMap A (Localization M) (d a) -
        algebraMap A (Localization M) a * algebraMap A (Localization M) (d s.val)) *
      (((IsLocalization.map_units (Localization M) s).unit⁻¹ : (Localization M)ˣ) : Localization M) ^ 2 := by
  unfold locDerivFun
  exact Localization.liftOn_mk _ _ a s

/-- Extend any `ℚ`-derivation `d : Derivation ℚ A A` to `Localization M` via the quotient rule. -/
def locDeriv {M : Submonoid A} (d : Derivation ℚ A A) :
    Derivation ℚ (Localization M) (Localization M) := by
  classical
  let j := algebraMap A (Localization M)
  let mkInv (s : M) : Localization M := ↑((IsLocalization.map_units (Localization M) s).unit⁻¹)
  have hinv_mul (s : M) : j s.val * mkInv s = 1 :=
    (IsLocalization.map_units (Localization M) s).unit.mul_inv
  have hmul_inv (s : M) : mkInv s * j s.val = 1 :=
    (IsLocalization.map_units (Localization M) s).unit.inv_mul
  have hfun_mk (a : A) (s : M) :
      locDerivFun (M := M) d (Localization.mk a s) =
        (j s.val * j (d a) - j a * j (d s.val)) * (mkInv s) ^ 2 :=
    locDerivFun_mk (M := M) d a s
  have hinv_prod (s₁ s₂ : M) : mkInv (s₁ * s₂) = mkInv s₁ * mkInv s₂ := by
    have h1 : j (s₁ * s₂).val * (mkInv s₁ * mkInv s₂) = 1 := by
      rw [Submonoid.coe_mul, map_mul]
      calc j s₁.val * j s₂.val * (mkInv s₁ * mkInv s₂)
          = (j s₁.val * mkInv s₁) * (j s₂.val * mkInv s₂) := by ring
        _ = 1 := by rw [hinv_mul, hinv_mul, mul_one]
    calc mkInv (s₁ * s₂) = mkInv (s₁ * s₂) * (j (s₁ * s₂).val * (mkInv s₁ * mkInv s₂)) := by
          rw [h1, mul_one]
      _ = (mkInv (s₁ * s₂) * j (s₁ * s₂).val) * (mkInv s₁ * mkInv s₂) := by ring
      _ = mkInv s₁ * mkInv s₂ := by rw [hmul_inv, one_mul]
  have hfun_add (x y : Localization M) :
      locDerivFun (M := M) d (x + y) = locDerivFun (M := M) d x + locDerivFun (M := M) d y := by
    induction x using Localization.induction_on with | H p₁ =>
    induction y using Localization.induction_on with | H p₂ =>
    rcases p₁ with ⟨a₁, s₁⟩; rcases p₂ with ⟨a₂, s₂⟩
    rw [Localization.add_mk, hfun_mk, hfun_mk, hfun_mk, hinv_prod]
    simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    have hs1 : j s₁.val ^ 2 * mkInv s₁ ^ 2 = 1 := by rw [← mul_pow, hinv_mul, one_pow]
    have hs2 : j s₂.val ^ 2 * mkInv s₂ ^ 2 = 1 := by rw [← mul_pow, hinv_mul, one_pow]
    have hclear : (j s₁.val ^ 2 * j s₂.val ^ 2) *
        ((j s₁.val * j s₂.val * (j s₂.val * j (d a₁) + j a₁ * j (d s₂.val) +
          (j s₁.val * j (d a₂) + j a₂ * j (d s₁.val))) -
          (j s₂.val * j a₁ + j s₁.val * j a₂) *
            (j s₁.val * j (d s₂.val) + j s₂.val * j (d s₁.val))) *
          (mkInv s₁ * mkInv s₂) ^ 2) =
        (j s₁.val ^ 2 * j s₂.val ^ 2) *
        ((j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * mkInv s₁ ^ 2 +
          (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * mkInv s₂ ^ 2) := by
      have h12 : (j s₁.val ^ 2 * j s₂.val ^ 2) * (mkInv s₁ * mkInv s₂) ^ 2 = 1 := by
        calc _ = (j s₁.val ^ 2 * mkInv s₁ ^ 2) * (j s₂.val ^ 2 * mkInv s₂ ^ 2) := by ring
          _ = 1 := by rw [hs1, hs2, mul_one]
      linear_combination
        (j s₁.val * j s₂.val * (j s₂.val * j (d a₁) + j a₁ * j (d s₂.val) +
          (j s₁.val * j (d a₂) + j a₂ * j (d s₁.val))) -
          (j s₂.val * j a₁ + j s₁.val * j a₂) *
            (j s₁.val * j (d s₂.val) + j s₂.val * j (d s₁.val))) * h12 -
        j s₂.val ^ 2 * (j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * hs1 -
        j s₁.val ^ 2 * (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * hs2
    have hmul_inv12 : (mkInv s₁ ^ 2 * mkInv s₂ ^ 2) * (j s₁.val ^ 2 * j s₂.val ^ 2) = 1 := by
      calc _ = (j s₁.val ^ 2 * mkInv s₁ ^ 2) * (j s₂.val ^ 2 * mkInv s₂ ^ 2) := by ring
        _ = 1 := by rw [hs1, hs2, mul_one]
    have hfin := congrArg (fun z => (mkInv s₁ ^ 2 * mkInv s₂ ^ 2) * z) hclear
    rw [← mul_assoc, hmul_inv12, one_mul, ← mul_assoc, hmul_inv12, one_mul] at hfin
    rw [← hfin]
    ring
  have hmk_eq (a : A) (s : M) : Localization.mk a s = j a * mkInv s := by
    have h1 : Localization.mk a s * j s.val = j a := by
      rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one_eq_algebraMap]
      rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [mul_comm]⟩
    calc Localization.mk a s = Localization.mk a s * (j s.val * mkInv s) := by rw [hinv_mul, mul_one]
      _ = (Localization.mk a s * j s.val) * mkInv s := by ring
      _ = j a * mkInv s := by rw [h1]
  have hfun_mul (x y : Localization M) :
      locDerivFun (M := M) d (x * y) =
        x * locDerivFun (M := M) d y + y * locDerivFun (M := M) d x := by
    induction x using Localization.induction_on with | H p₁ =>
    induction y using Localization.induction_on with | H p₂ =>
    rcases p₁ with ⟨a₁, s₁⟩; rcases p₂ with ⟨a₂, s₂⟩
    rw [Localization.mk_mul, hfun_mk, hfun_mk, hfun_mk, hmk_eq, hmk_eq, hinv_prod]
    simp only [Submonoid.coe_mul, map_add, map_mul, Derivation.leibniz, smul_eq_mul]
    have hs1 : j s₁.val * mkInv s₁ = 1 := hinv_mul s₁
    have hs2 : j s₂.val * mkInv s₂ = 1 := hinv_mul s₂
    have hs1_sq : j s₁.val ^ 2 * mkInv s₁ ^ 2 = 1 := by rw [← mul_pow, hs1, one_pow]
    have hs2_sq : j s₂.val ^ 2 * mkInv s₂ ^ 2 = 1 := by rw [← mul_pow, hs2, one_pow]
    have h12 : (j s₁.val ^ 2 * j s₂.val ^ 2) * (mkInv s₁ * mkInv s₂) ^ 2 = 1 := by
      calc _ = (j s₁.val ^ 2 * mkInv s₁ ^ 2) * (j s₂.val ^ 2 * mkInv s₂ ^ 2) := by ring
        _ = 1 := by rw [hs1_sq, hs2_sq, mul_one]
    have hclear : (j s₁.val ^ 2 * j s₂.val ^ 2) *
        ((j s₁.val * j s₂.val * (j a₁ * j (d a₂) + j a₂ * j (d a₁)) -
          j a₁ * j a₂ * (j s₁.val * j (d s₂.val) + j s₂.val * j (d s₁.val))) *
          (mkInv s₁ * mkInv s₂) ^ 2) =
        (j s₁.val ^ 2 * j s₂.val ^ 2) *
        (j a₁ * mkInv s₁ * ((j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * mkInv s₂ ^ 2) +
          j a₂ * mkInv s₂ * ((j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * mkInv s₁ ^ 2)) := by
      linear_combination
        (j s₁.val * j s₂.val * (j a₁ * j (d a₂) + j a₂ * j (d a₁)) -
          j a₁ * j a₂ * (j s₁.val * j (d s₂.val) + j s₂.val * j (d s₁.val))) * h12 -
        j s₁.val * j a₁ * (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * (j s₂.val ^ 2 * mkInv s₂ ^ 2) * hs1 -
        j s₁.val * j a₁ * (j s₂.val * j (d a₂) - j a₂ * j (d s₂.val)) * hs2_sq -
        j s₂.val * j a₂ * (j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * (j s₁.val ^ 2 * mkInv s₁ ^ 2) * hs2 -
        j s₂.val * j a₂ * (j s₁.val * j (d a₁) - j a₁ * j (d s₁.val)) * hs1_sq
    have hmul_inv12 : (mkInv s₁ ^ 2 * mkInv s₂ ^ 2) * (j s₁.val ^ 2 * j s₂.val ^ 2) = 1 := by
      calc _ = (j s₁.val ^ 2 * mkInv s₁ ^ 2) * (j s₂.val ^ 2 * mkInv s₂ ^ 2) := by ring
        _ = 1 := by rw [hs1_sq, hs2_sq, mul_one]
    have hfin := congrArg (fun z => (mkInv s₁ ^ 2 * mkInv s₂ ^ 2) * z) hclear
    rw [← mul_assoc, hmul_inv12, one_mul, ← mul_assoc, hmul_inv12, one_mul] at hfin
    exact hfin
  have hfun_one : locDerivFun (M := M) d 1 = 0 := by
    rw [← Localization.mk_one, hfun_mk]; simp
  refine
    { toFun := locDerivFun (M := M) d
      map_add' := hfun_add
      map_smul' := fun q x => by
        have hq : q • x = algebraMap ℚ (Localization M) q * x := Algebra.smul_def q x
        have hq0 : locDerivFun (M := M) d (algebraMap ℚ (Localization M) q) = 0 := by
          have h1 : algebraMap ℚ (Localization M) q = Localization.mk (algebraMap ℚ A q) 1 := by
            rw [Localization.mk_one_eq_algebraMap]; rfl
          rw [h1, hfun_mk]
          simp [Derivation.map_algebraMap]
        rw [hq, hfun_mul, hq0, mul_zero, add_zero, Algebra.smul_def]
        rfl
      map_one_eq_zero' := hfun_one
      leibniz' := fun x y => by
        change locDerivFun (M := M) d (x * y) =
          x • locDerivFun (M := M) d y + y • locDerivFun (M := M) d x
        rw [hfun_mul]; simp [smul_eq_mul, add_comm] }

lemma locDeriv_algebraMap {M : Submonoid A} (d : Derivation ℚ A A) (a : A) :
    locDeriv (M := M) d (algebraMap A (Localization M) a) =
      algebraMap A (Localization M) (d a) := by
  have h1 : algebraMap A (Localization M) a = Localization.mk a 1 :=
    (Localization.mk_one_eq_algebraMap a).symm
  change locDerivFun (M := M) d (algebraMap A (Localization M) a) = _
  rw [h1, locDerivFun_mk]
  simp

/-- Localized `StarData` on `Localization M`. -/
def locStarData (M : Submonoid A) : StarData n (Localization M) where
  dX := fun i => locDeriv (M := M) (S.dX i)
  dR := fun i => locDeriv (M := M) (S.dR i)

lemma locStarData_star1 (M : Submonoid A) (a b : A) :
    (S.locStarData M).star1 (algebraMap A (Localization M) a) (algebraMap A (Localization M) b) =
      algebraMap A (Localization M) (S.star1 a b) := by
  simp only [star1, locStarData, locDeriv_algebraMap, map_sum, map_mul]

lemma locStarData_bracket (M : Submonoid A) (a b : A) :
    (S.locStarData M).bracket (algebraMap A (Localization M) a) (algebraMap A (Localization M) b) =
      algebraMap A (Localization M) (S.bracket a b) := by
  simp only [bracket, locStarData_star1, map_sub]

/-- Ring homomorphism `DualDeform S →+* DualDeform (S.locStarData M)`. -/
def locDualHom (M : Submonoid A) : DualDeform S →+* DualDeform (S.locStarData M) where
  toFun x := ⟨algebraMap A (Localization M) x.fst, algebraMap A (Localization M) x.snd⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp [S.locStarData_star1]
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

/-- The multiplicative submonoid `{(s, a) | s ∈ M}` of `DualDeform S`. -/
def tildeSet (M : Submonoid A) : Submonoid (DualDeform S) where
  carrier := {x | x.fst ∈ M}
  mul_mem' := fun ha hb => M.mul_mem ha hb
  one_mem' := M.one_mem

private lemma deriv_mul_zero {d : Derivation ℚ A A} {a s : A} (h : a * s = 0) :
    s ^ 2 * d a = 0 := by
  have hd := congrArg d h
  rw [Derivation.leibniz, map_zero, smul_eq_mul, smul_eq_mul] at hd
  have h1 : s * (a * d s + s * d a) = 0 := by rw [hd, mul_zero]
  linear_combination h1 - d s * h

/-- `tildeSet M` is a left Ore set in `DualDeform S`. -/
instance oreSet_tildeSet (M : Submonoid A) : OreLocalization.OreSet (S.tildeSet M) where
  ore_right_cancel := by
    intro r₁ r₂ s h
    have h0 : (r₁ - r₂) * s.val = 0 := by rw [sub_mul, h, sub_self]
    have hfst : (r₁.fst - r₂.fst) * s.val.fst = 0 := by
      simpa using congrArg DualDeform.fst h0
    have hsnd : (r₁.fst - r₂.fst) * s.val.snd + (r₁.snd - r₂.snd) * s.val.fst +
        S.star1 (r₁.fst - r₂.fst) s.val.fst = 0 := by
      simpa using congrArg DualDeform.snd h0
    refine ⟨⟨⟨s.val.fst ^ 3, 0⟩, M.pow_mem s.property 3⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    ext
    · simp only [DualDeform.mul_fst, DualDeform.sub_fst, DualDeform.zero_fst]
      linear_combination s.val.fst ^ 2 * hfst
    · simp only [DualDeform.mul_snd, DualDeform.sub_fst, DualDeform.sub_snd, DualDeform.zero_snd,
        zero_mul, add_zero]
      have hstar_s : s.val.fst ^ 2 * S.star1 (r₁.fst - r₂.fst) s.val.fst = 0 := by
        simp only [star1, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        calc s.val.fst ^ 2 * (S.dX i (r₁.fst - r₂.fst) * S.dR i s.val.fst)
            = (s.val.fst ^ 2 * S.dX i (r₁.fst - r₂.fst)) * S.dR i s.val.fst := by ring
          _ = 0 := by rw [deriv_mul_zero hfst, zero_mul]
      have hstar_r : S.star1 (s.val.fst ^ 3) (r₁.fst - r₂.fst) = 0 := by
        have hpow : S.star1 (s.val.fst ^ 3) (r₁.fst - r₂.fst) =
            3 * s.val.fst ^ 2 * S.star1 s.val.fst (r₁.fst - r₂.fst) := by
          rw [show s.val.fst ^ 3 = s.val.fst * (s.val.fst * s.val.fst) by ring,
            S.star1_mul_left, S.star1_mul_left]; ring
        rw [hpow]
        simp only [star1, Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        calc 3 * s.val.fst ^ 2 * (S.dX i s.val.fst * S.dR i (r₁.fst - r₂.fst))
            = 3 * S.dX i s.val.fst * (s.val.fst ^ 2 * S.dR i (r₁.fst - r₂.fst)) := by ring
          _ = 0 := by rw [deriv_mul_zero hfst, mul_zero]
      rw [hstar_r, add_zero]
      linear_combination s.val.fst ^ 2 * hsnd - s.val.fst * s.val.snd * hfst - hstar_s
  oreDenom := fun _ s => ⟨⟨s.val.fst ^ 3, 0⟩, M.pow_mem s.property 3⟩
  oreNum := fun r s =>
    ⟨s.val.fst ^ 2 * r.fst,
     s.val.fst ^ 2 * r.snd + 3 * s.val.fst * S.star1 s.val.fst r.fst -
       s.val.fst * r.fst * s.val.snd - 2 * r.fst * S.star1 s.val.fst s.val.fst -
       s.val.fst * S.star1 r.fst s.val.fst⟩
  ore_eq := fun r s => by
    ext
    · simp only [DualDeform.mul_fst]; ring
    · simp only [DualDeform.mul_snd, zero_mul, add_zero]
      have h1 : S.star1 (s.val.fst ^ 3) r.fst =
          3 * s.val.fst ^ 2 * S.star1 s.val.fst r.fst := by
        rw [show s.val.fst ^ 3 = s.val.fst * (s.val.fst * s.val.fst) by ring,
          S.star1_mul_left, S.star1_mul_left]; ring
      have h2 : S.star1 (s.val.fst ^ 2 * r.fst) s.val.fst =
          2 * s.val.fst * r.fst * S.star1 s.val.fst s.val.fst +
            s.val.fst ^ 2 * S.star1 r.fst s.val.fst := by
        rw [S.star1_mul_left, sq, S.star1_mul_left]; ring
      rw [h1, h2]
      ring

/-- Every element of `S.tildeSet M` maps to a unit in `DualDeform (S.locStarData M)`. -/
def locUnit (M : Submonoid A) (s : S.tildeSet M) : (DualDeform (S.locStarData M))ˣ := by
  let B := Localization M
  let S' := S.locStarData M
  let j := algebraMap A B
  let u : Bˣ := (IsLocalization.map_units B ⟨s.val.fst, s.property⟩).unit
  have hu : (u : B) = j s.val.fst := rfl
  let invVal : DualDeform S' :=
    ⟨(u⁻¹ : Bˣ), -((u⁻¹ : Bˣ) : B) ^ 2 * j s.val.snd -
      ((u⁻¹ : Bˣ) : B) * S'.star1 (u : B) (u⁻¹ : Bˣ)⟩
  have hstar_inv : S'.star1 (u⁻¹ : Bˣ) (u : B) = -((u⁻¹ : Bˣ) : B) ^ 2 * S'.star1 (u : B) (u : B) := by
    have h0 : S'.star1 ((u⁻¹ : Bˣ) * (u : B)) (u : B) = 0 := by
      rw [Units.inv_mul, S'.star1_one_left]
    rw [S'.star1_mul_left] at h0
    calc S'.star1 (u⁻¹ : Bˣ) (u : B)
        = (u⁻¹ : Bˣ) * ((u : B) * S'.star1 (u⁻¹ : Bˣ) (u : B)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : Bˣ) * (-((u⁻¹ : Bˣ) * S'.star1 (u : B) (u : B))) := by
            congr 1; linear_combination h0
      _ = -((u⁻¹ : Bˣ) : B) ^ 2 * S'.star1 (u : B) (u : B) := by ring
  have hstar_inv2 : S'.star1 (u : B) (u⁻¹ : Bˣ) = -((u⁻¹ : Bˣ) : B) ^ 2 * S'.star1 (u : B) (u : B) := by
    have h0 : S'.star1 (u : B) ((u⁻¹ : Bˣ) * (u : B)) = 0 := by
      rw [Units.inv_mul, S'.star1_one_right]
    rw [S'.star1_mul_right] at h0
    calc S'.star1 (u : B) (u⁻¹ : Bˣ)
        = (u⁻¹ : Bˣ) * ((u : B) * S'.star1 (u : B) (u⁻¹ : Bˣ)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : Bˣ) * (-((u⁻¹ : Bˣ) * S'.star1 (u : B) (u : B))) := by
            congr 1; linear_combination h0
      _ = -((u⁻¹ : Bˣ) : B) ^ 2 * S'.star1 (u : B) (u : B) := by ring
  refine ⟨S.locDualHom M s.val, invVal, ?_, ?_⟩
  · ext
    · exact u.mul_inv
    · simp only [DualDeform.mul_snd, DualDeform.one_snd, locDualHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, invVal]
      have hu' : algebraMap A (Localization M) s.val.fst = (u : B) := rfl
      have h1 : (u : B) * (u⁻¹ : Bˣ) = 1 := u.mul_inv
      rw [hu']
      change (u : B) * (-((u⁻¹ : Bˣ) : B) ^ 2 * j s.val.snd -
          ((u⁻¹ : Bˣ) : B) * S'.star1 (u : B) (u⁻¹ : Bˣ)) +
          j s.val.snd * ((u⁻¹ : Bˣ) : B) + S'.star1 (u : B) (u⁻¹ : Bˣ) = 0
      linear_combination -(j s.val.snd * ((u⁻¹ : Bˣ) : B) + S'.star1 (u : B) (u⁻¹ : Bˣ)) * h1
  · ext
    · exact u.inv_mul
    · simp only [DualDeform.mul_snd, DualDeform.one_snd, locDualHom, RingHom.coe_mk, MonoidHom.coe_mk,
        OneHom.coe_mk, invVal]
      have hu' : algebraMap A (Localization M) s.val.fst = (u : B) := rfl
      have h1 : (u : B) * (u⁻¹ : Bˣ) = 1 := u.mul_inv
      rw [hu']
      change ((u⁻¹ : Bˣ) : B) * j s.val.snd +
          (-((u⁻¹ : Bˣ) : B) ^ 2 * j s.val.snd - ((u⁻¹ : Bˣ) : B) * S'.star1 (u : B) (u⁻¹ : Bˣ)) * (u : B) +
          S'.star1 (u⁻¹ : Bˣ) (u : B) = 0
      rw [hstar_inv, hstar_inv2]
      linear_combination (-j s.val.snd * ((u⁻¹ : Bˣ) : B) +
        ((u⁻¹ : Bˣ) : B) ^ 2 * S'.star1 (u : B) (u : B)) * h1

/-- Canonical ring isomorphism `(DualDeform S)[(S.tildeSet M)⁻¹] ≃+* DualDeform (S.locStarData M)`. -/
def locDualEquiv (M : Submonoid A) :
    OreLocalization (S.tildeSet M) (DualDeform S) ≃+* DualDeform (S.locStarData M) := by
  let f := S.locDualHom M
  let fS : S.tildeSet M →* (DualDeform (S.locStarData M))ˣ :=
    { toFun := S.locUnit M
      map_one' := by ext <;> simp [locUnit, locDualHom]
      map_mul' := fun s₁ s₂ => by ext <;> simp [locUnit, locDualHom, S.locStarData_star1] }
  have hfS : ∀ s : S.tildeSet M, f s.val = (fS s : DualDeform (S.locStarData M)) := fun _ => rfl
  let φ := OreLocalization.universalHom f fS hfS
  have hφ (r : DualDeform S) (s : S.tildeSet M) : φ (r /ₒ s) = (fS s)⁻¹ * f r :=
    OreLocalization.universalHom_apply f fS hfS
  have hbij : Function.Bijective φ := by
    constructor
    · intro x₁ x₂ h
      rw [← sub_eq_zero] at h ⊢
      rw [← map_sub] at h
      generalize x₁ - x₂ = z at h ⊢
      induction z using OreLocalization.ind with | _ r s
      rw [hφ] at h
      have hr0 : f r = 0 := by
        have h1 := congrArg (fun z => (fS s : DualDeform (S.locStarData M)) * z) h
        simp only [mul_zero, ← mul_assoc, Units.mul_inv, one_mul] at h1
        exact h1
      have hfst0 : algebraMap A (Localization M) r.fst = 0 := congrArg DualDeform.fst hr0
      have hsnd0 : algebraMap A (Localization M) r.snd = 0 := congrArg DualDeform.snd hr0
      rw [IsLocalization.map_eq_zero_iff M] at hfst0 hsnd0
      obtain ⟨t₁, ht₁⟩ := hfst0
      obtain ⟨t₂, ht₂⟩ := hsnd0
      let t : M := t₁ * t₂
      have htr0 : r.fst * t.val = 0 := by
        calc r.fst * (t₁.val * t₂.val) = (t₁.val * r.fst) * t₂.val := by ring
          _ = 0 := by rw [ht₁, zero_mul]
      have htr1 : r.snd * t.val = 0 := by
        calc r.snd * (t₁.val * t₂.val) = (t₂.val * r.snd) * t₁.val := by ring
          _ = 0 := by rw [ht₂, zero_mul]
      have hzero : (⟨t.val ^ 3, 0⟩ : DualDeform S) * r = 0 := by
        ext
        · simp only [DualDeform.mul_fst, DualDeform.zero_fst]
          linear_combination t.val ^ 2 * htr0
        · simp only [DualDeform.mul_snd, DualDeform.zero_snd, zero_mul, add_zero]
          have hst : S.star1 (t.val ^ 3) r.fst = 0 := by
            have hpow : S.star1 (t.val ^ 3) r.fst = 3 * t.val ^ 2 * S.star1 t.val r.fst := by
              rw [show t.val ^ 3 = t.val * (t.val * t.val) by ring, S.star1_mul_left,
                S.star1_mul_left]; ring
            rw [hpow]; simp only [star1, Finset.mul_sum]
            refine Finset.sum_eq_zero fun i _ => ?_
            calc 3 * t.val ^ 2 * (S.dX i t.val * S.dR i r.fst)
                = 3 * S.dX i t.val * (t.val ^ 2 * S.dR i r.fst) := by ring
              _ = 0 := by rw [deriv_mul_zero htr0, mul_zero]
          rw [hst, add_zero]
          linear_combination t.val ^ 2 * htr1
      rw [OreLocalization.zero_def, OreLocalization.oreDiv_eq_iff]
      refine ⟨⟨⟨t.val ^ 3, 0⟩ * s.val, M.mul_mem (M.pow_mem t.property 3) s.property⟩,
        ⟨t.val ^ 3, 0⟩, ?_, ?_⟩
      · simpa [Submonoid.smul_def, smul_eq_mul] using hzero.symm
      · simp
    · intro ⟨b₀, b₁⟩
      obtain ⟨⟨a₀, s₀⟩, hb₀⟩ := IsLocalization.surj M b₀
      obtain ⟨⟨a₁, s₁⟩, hb₁⟩ := IsLocalization.surj M b₁
      let s : M := s₀ * s₁
      let c₀ : A := a₀ * s₁.val
      let c₁ : A := a₁ * s₀.val
      let B := Localization M
      let S' := S.locStarData M
      let j := algebraMap A B
      have hc₀ : b₀ * j s.val = j c₀ := by
        change b₀ * j (s₀.val * s₁.val) = j (a₀ * s₁.val)
        rw [map_mul, map_mul, ← mul_assoc, hb₀]
      have hc₁ : b₁ * j s.val = j c₁ := by
        change b₁ * j (s₀.val * s₁.val) = j (a₁ * s₀.val)
        rw [map_mul, map_mul, mul_comm (j s₀.val), ← mul_assoc, hb₁]
      let r : DualDeform S :=
        ⟨s.val ^ 2 * c₀,
         s.val ^ 2 * c₁ + 3 * s.val * S.star1 s.val c₀ - 3 * c₀ * S.star1 s.val s.val⟩
      let den : S.tildeSet M := ⟨⟨s.val ^ 3, 0⟩, M.pow_mem s.property 3⟩
      refine ⟨r /ₒ den, ?_⟩
      rw [hφ]
      apply (fS den).isUnit.mul_left_cancel
      rw [← mul_assoc, Units.mul_inv, one_mul]
      ext
      · simp only [fS, MonoidHom.coe_mk, OneHom.coe_mk, locUnit, f, locDualHom,
          DualDeform.mul_fst, RingHom.coe_mk, den, r]
        rw [map_pow, map_mul, map_pow, ← hc₀]; ring
      · simp only [fS, MonoidHom.coe_mk, OneHom.coe_mk, locUnit, f, locDualHom,
          DualDeform.mul_snd, RingHom.coe_mk, den, r, map_zero, zero_mul,
          add_zero, map_sub, map_add, map_mul, map_pow, map_ofNat]
        have hst3 : S'.star1 (j s.val ^ 3) b₀ = 3 * j s.val ^ 2 * S'.star1 (j s.val) b₀ := by
          rw [show j s.val ^ 3 = j s.val * (j s.val * j s.val) by ring,
            S'.star1_mul_left, S'.star1_mul_left]; ring
        have hst_c0 : j s.val * S'.star1 (j s.val) b₀ + b₀ * S'.star1 (j s.val) (j s.val) =
            j (S.star1 s.val c₀) := by
          rw [← S.locStarData_star1 M s.val c₀, ← hc₀, S'.star1_mul_right, add_comm]
        have hst_ss : S'.star1 (j s.val) (j s.val) = j (S.star1 s.val s.val) :=
          S.locStarData_star1 M s.val s.val
        change j s.val ^ 2 * j c₁ + 3 * j s.val * j (S.star1 s.val c₀) -
            3 * j c₀ * j (S.star1 s.val s.val) =
          j s.val ^ 3 * b₁ + S'.star1 (j s.val ^ 3) b₀
        rw [hst3, ← hst_ss]
        linear_combination -j s.val ^ 2 * hc₁ - 3 * j s.val * hst_c0 +
          3 * S'.star1 (j s.val) (j s.val) * hc₀
  exact RingEquiv.ofBijective φ hbij

lemma locDualEquiv_oreDiv (M : Submonoid A) (r : DualDeform S) (s : S.tildeSet M) :
    S.locDualEquiv M (r /ₒ s) = (S.locUnit M s)⁻¹ * S.locDualHom M r := rfl

lemma locDualEquiv_fst (M : Submonoid A) (r : DualDeform S) (s : S.tildeSet M) :
    (S.locDualEquiv M (r /ₒ s)).fst = Localization.mk r.fst ⟨s.val.fst, s.property⟩ := by
  rw [locDualEquiv_oreDiv]
  let u : (Localization M)ˣ := (IsLocalization.map_units (Localization M) ⟨s.val.fst, s.property⟩).unit
  change ((u⁻¹ : (Localization M)ˣ) : Localization M) *
      algebraMap A (Localization M) r.fst = Localization.mk r.fst ⟨s.val.fst, s.property⟩
  have h1 : algebraMap A (Localization M) s.val.fst *
      Localization.mk r.fst ⟨s.val.fst, s.property⟩ = algebraMap A (Localization M) r.fst := by
    rw [← Localization.mk_one_eq_algebraMap, Localization.mk_mul, ← Localization.mk_one_eq_algebraMap,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [mul_comm]⟩
  calc ((u⁻¹ : (Localization M)ˣ) : Localization M) * algebraMap A (Localization M) r.fst
      = ((u⁻¹ : (Localization M)ˣ) : Localization M) *
          (algebraMap A (Localization M) s.val.fst * Localization.mk r.fst ⟨s.val.fst, s.property⟩) := by
            rw [h1]
    _ = Localization.mk r.fst ⟨s.val.fst, s.property⟩ := by
          rw [← mul_assoc]
          have hinv : ((u⁻¹ : (Localization M)ˣ) : Localization M) *
              algebraMap A (Localization M) s.val.fst = 1 := u.inv_mul
          rw [hinv, one_mul]

end StarData

/-! ### 4. First-Order Module Deformations & Localization -/

/-- A first-order deformation of an `A`-module `M` over `DualDeform S`:
a `DualDeform S`-module `Mtilde` sitting in a short exact sequence
`0 → M → Mtilde → M → 0` where `S.T • x = ι (π x)`. -/
structure FirstOrderDeform {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    (S : StarData n A) (M : Type*) [AddCommGroup M] [Module A M] where
  Mtilde : Type*
  [grp : AddCommGroup Mtilde]
  [mod : Module (StarData.DualDeform S) Mtilde]
  ι : M →+ Mtilde
  π : Mtilde →+ M
  ι_inj : Function.Injective ι
  π_surj : Function.Surjective π
  exact : ∀ x, π x = 0 ↔ ∃ m, ι m = x
  π_smul : ∀ (a : StarData.DualDeform S) (x : Mtilde), π (a • x) = a.fst • π x
  smul_ι : ∀ (a : StarData.DualDeform S) (m : M), a • ι m = ι (a.fst • m)
  T_smul : ∀ x : Mtilde, S.T • x = ι (π x)

attribute [instance] FirstOrderDeform.grp FirstOrderDeform.mod

/-- Localization of a `FirstOrderDeform S M` at any submonoid `N : Submonoid A`. -/
def FirstOrderDeform.localize {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A]
    {S : StarData n A} {M : Type*} [AddCommGroup M] [Module A M]
    (D : FirstOrderDeform S M) (N : Submonoid A) :
    FirstOrderDeform (S.locStarData N) (LocalizedModule N M) := by
  let B := Localization N
  let S' := S.locStarData N
  let M_loc := LocalizedModule N M
  let Mt_loc := OreLocalization (S.tildeSet N) D.Mtilde
  letI : Module (StarData.DualDeform S') Mt_loc :=
    Module.compHom Mt_loc (S.locDualEquiv N).symm.toRingHom
  have hstar_mul_helper (u s₁ s₂ : A) :
      (⟨u * s₂ ^ 3, 0⟩ : StarData.DualDeform S) * ⟨s₁, 0⟩ =
        ⟨u * s₁ * s₂ ^ 2,
          s₂ ^ 2 * S.star1 u s₁ + 3 * u * s₂ * S.star1 s₂ s₁ -
          s₂ * S.star1 (u * s₁) s₂ - 2 * u * s₁ * S.star1 s₂ s₂⟩ * ⟨s₂, 0⟩ := by
    ext
    · simp only [StarData.DualDeform.mul_fst]; ring
    · simp only [StarData.DualDeform.mul_snd, mul_zero, zero_mul, add_zero, zero_add]
      have h1 : S.star1 (u * s₂ ^ 3) s₁ =
          s₂ ^ 3 * S.star1 u s₁ + 3 * u * s₂ ^ 2 * S.star1 s₂ s₁ := by
        rw [S.star1_mul_left, show s₂ ^ 3 = s₂ * (s₂ * s₂) by ring,
          S.star1_mul_left, S.star1_mul_left]; ring
      have h2 : S.star1 (u * s₁ * s₂ ^ 2) s₂ =
          s₂ ^ 2 * S.star1 (u * s₁) s₂ + 2 * u * s₁ * s₂ * S.star1 s₂ s₂ := by
        rw [S.star1_mul_left, sq, S.star1_mul_left]; ring
      rw [h1, h2]; ring
  let ι_fun (x : M_loc) : Mt_loc :=
    LocalizedModule.liftOn x (fun (p : M × N) => D.ι p.1 /ₒ ⟨⟨p.2.val, 0⟩, p.2.property⟩) <| by
      rintro ⟨m₁, s₁⟩ ⟨m₂, s₂⟩ ⟨u, hu⟩
      simp only [Submonoid.smul_def] at hu
      rw [OreLocalization.oreDiv_eq_iff]
      refine ⟨⟨⟨u.val * s₁.val ^ 3, 0⟩, N.mul_mem u.property (N.pow_mem s₁.property 3)⟩,
        ⟨u.val * s₂.val * s₁.val ^ 2,
          s₁.val ^ 2 * S.star1 u.val s₂.val + 3 * u.val * s₁.val * S.star1 s₁.val s₂.val -
          s₁.val * S.star1 (u.val * s₂.val) s₁.val - 2 * u.val * s₂.val * S.star1 s₁.val s₁.val⟩,
        ?_, hstar_mul_helper u.val s₂.val s₁.val⟩
      simp only [Submonoid.smul_def, D.smul_ι]
      congr 1
      calc (u.val * s₁.val ^ 3) • m₂ = s₁.val ^ 2 • (u.val • s₁.val • m₂) := by
            rw [smul_smul, smul_smul]; congr 1; ring
        _ = s₁.val ^ 2 • (u.val • s₂.val • m₁) := by rw [← hu]
        _ = (u.val * s₂.val * s₁.val ^ 2) • m₁ := by
            rw [smul_smul, smul_smul]; congr 1; ring
  have hι_mk (m : M) (s : N) :
      ι_fun (LocalizedModule.mk m s) = D.ι m /ₒ ⟨⟨s.val, 0⟩, s.property⟩ := rfl
  let ι_hom : M_loc →+ Mt_loc :=
    { toFun := ι_fun
      map_zero' := by
        rw [← LocalizedModule.zero_mk (1 : N), hι_mk, map_zero, OreLocalization.zero_oreDiv]
      map_add' := fun x y => by
        induction x using LocalizedModule.induction_on with | h m₁ s₁ =>
        induction y using LocalizedModule.induction_on with | h m₂ s₂ =>
        rw [LocalizedModule.mk_add_mk, hι_mk, hι_mk, hι_mk]
        let sa : S.tildeSet N := ⟨⟨s₂.val ^ 3, 0⟩, N.pow_mem s₂.property 3⟩
        let ra : StarData.DualDeform S :=
          ⟨s₁.val * s₂.val ^ 2,
            3 * s₂.val * S.star1 s₂.val s₁.val - s₂.val * S.star1 s₁.val s₂.val -
            2 * s₁.val * S.star1 s₂.val s₂.val⟩
        have hchar : sa.val * ⟨s₁.val, 0⟩ = ra * ⟨s₂.val, 0⟩ := by
          simpa [sa, ra, S.star1_one_left] using hstar_mul_helper 1 s₁.val s₂.val
        have hmem : sa.val * ⟨s₁.val, 0⟩ ∈ S.tildeSet N :=
          (S.tildeSet N).mul_mem sa.property s₁.property
        rw [OreLocalization.oreDiv_add_char' _ _ ra sa hchar hmem]
        rw [OreLocalization.oreDiv_eq_iff]
        let denL : S.tildeSet N := ⟨⟨s₁.val * s₂.val, 0⟩, N.mul_mem s₁.property s₂.property⟩
        let denR : S.tildeSet N := ⟨sa.val * ⟨s₁.val, 0⟩, hmem⟩
        refine ⟨OreLocalization.oreDenom denR.val denL, OreLocalization.oreNum denR.val denL,
          ?_, OreLocalization.ore_eq denR.val denL⟩
        have hnum_fst : (OreLocalization.oreDenom denR.val denL).val.fst = (s₁.val * s₂.val) ^ 3 := rfl
        have hden_fst : (OreLocalization.oreNum denR.val denL).fst =
            (s₁.val * s₂.val) ^ 2 * (s₂.val ^ 3 * s₁.val) := rfl
        simp only [Submonoid.smul_def, smul_add, D.smul_ι, ← map_add]
        congr 1
        simp only [hnum_fst, hden_fst, sa, ra, smul_smul]
        congr 1
        · congr 1; ring
        · congr 1; ring }
  -- Define `π_loc : Mt_loc →+ M_loc` sending `x /ₒ s ↦ mk (D.π x) ⟨s.fst, s.property⟩`
  let π_fun : Mt_loc → M_loc :=
    OreLocalization.liftExpand (fun x s => LocalizedModule.mk (D.π x) ⟨s.val.fst, s.property⟩) <| by
      intro x r s hr
      change LocalizedModule.mk (D.π x) ⟨s.val.fst, s.property⟩ =
        LocalizedModule.mk (D.π (r • x)) ⟨r.fst * s.val.fst, hr⟩
      rw [D.π_smul, LocalizedModule.mk_eq]
      exact ⟨1, by simp only [Submonoid.smul_def, one_smul, smul_smul, mul_comm]⟩
  have hπ_mk (x : D.Mtilde) (s : S.tildeSet N) :
      π_fun (x /ₒ s) = LocalizedModule.mk (D.π x) ⟨s.val.fst, s.property⟩ := rfl
  let π_hom : Mt_loc →+ M_loc :=
    { toFun := π_fun
      map_zero' := by
        rw [OreLocalization.zero_def, hπ_mk, map_zero, LocalizedModule.zero_mk]
      map_add' := fun x y => by
        induction x using OreLocalization.ind with | _ x₁ s₁
        induction y using OreLocalization.ind with | _ x₂ s₂
        rcases OreLocalization.oreDivAddChar' x₁ x₂ s₁ s₂ with ⟨ra, sa, ha, hadd⟩
        rw [hadd, hπ_mk, hπ_mk, hπ_mk, map_add, Submonoid.smul_def, D.π_smul, D.π_smul,
          LocalizedModule.mk_add_mk, LocalizedModule.mk_eq]
        have hfa : sa.val.fst * s₁.val.fst = ra.fst * s₂.val.fst := by
          have := congrArg StarData.DualDeform.fst ha
          simpa using this
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul,
          StarData.DualDeform.mul_fst, smul_add, smul_smul]
        congr 1
        · congr 1; ring
        · congr 1
          calc (s₁.val.fst * s₂.val.fst) * ra.fst = s₁.val.fst * (ra.fst * s₂.val.fst) := by ring
            _ = s₁.val.fst * (sa.val.fst * s₁.val.fst) := by rw [← hfa]
            _ = (sa.val.fst * s₁.val.fst) * s₁.val.fst := by ring }
  -- Helper: `D.ι m /ₒ ⟨(s₀, s₁), hs⟩ = D.ι m /ₒ ⟨(s₀, 0), hs⟩`
  have hι_strip (m : M) (s : S.tildeSet N) :
      D.ι m /ₒ s = D.ι m /ₒ ⟨⟨s.val.fst, 0⟩, s.property⟩ := by
    rw [OreLocalization.oreDiv_eq_iff]
    refine ⟨s, ⟨s.val.fst, 0⟩, ?_, ?_⟩
    · simp [Submonoid.smul_def, D.smul_ι]
    · ext <;> simp [mul_comm]
  have hι_hom_eq (x : M_loc) : ι_hom x = ι_fun x := rfl
  have hπ_hom_eq (z : Mt_loc) : π_hom z = π_fun z := rfl
  have hsmul_loc (b : StarData.DualDeform S') (z : Mt_loc) :
      b • z = ((S.locDualEquiv N).symm b) • z := rfl
  refine
    { Mtilde := Mt_loc
      ι := ι_hom
      π := π_hom
      ι_inj := by
        intro x₁ x₂ h
        induction x₁ using LocalizedModule.induction_on with | h m₁ s₁ =>
        induction x₂ using LocalizedModule.induction_on with | h m₂ s₂ =>
        rw [hι_hom_eq, hι_hom_eq, hι_mk, hι_mk, OreLocalization.oreDiv_eq_iff] at h
        obtain ⟨a, b, hab, hden⟩ := h
        rw [Submonoid.smul_def, D.smul_ι, D.smul_ι] at hab
        have hm : a.val.fst • m₂ = b.fst • m₁ := D.ι_inj hab
        have hf : a.val.fst * s₂.val = b.fst * s₁.val := congrArg StarData.DualDeform.fst hden
        rw [LocalizedModule.mk_eq]
        refine ⟨⟨a.val.fst, a.property⟩, ?_⟩
        simp only [Submonoid.smul_def]
        calc a.val.fst • s₂.val • m₁ = (a.val.fst * s₂.val) • m₁ := by rw [smul_smul]
          _ = (b.fst * s₁.val) • m₁ := by rw [hf]
          _ = s₁.val • (b.fst • m₁) := by rw [mul_comm, mul_smul]
          _ = s₁.val • (a.val.fst • m₂) := by rw [← hm]
          _ = a.val.fst • s₁.val • m₂ := by rw [smul_comm]
      π_surj := by
        intro y
        induction y using LocalizedModule.induction_on with | h m s =>
        obtain ⟨x, hx⟩ := D.π_surj m
        exact ⟨x /ₒ ⟨⟨s.val, 0⟩, s.property⟩, by rw [hπ_hom_eq, hπ_mk, hx]⟩
      exact := by
        intro z
        induction z using OreLocalization.ind with | _ x s
        constructor
        · intro hz
          rw [hπ_hom_eq, hπ_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hz
          obtain ⟨t, ht⟩ := hz
          simp only [Submonoid.smul_def, one_smul, smul_zero] at ht
          have hπ0 : D.π ((⟨t.val, 0⟩ : StarData.DualDeform S) • x) = 0 := by
            rw [D.π_smul]; exact ht
          obtain ⟨m, hm⟩ := (D.exact _).mp hπ0
          have hs_mem : s.val.fst ∈ N := s.property
          let ts : S.tildeSet N := ⟨⟨t.val, 0⟩ * s.val, (S.tildeSet N).mul_mem t.property s.property⟩
          refine ⟨LocalizedModule.mk m ⟨t.val * s.val.fst, N.mul_mem t.property hs_mem⟩, ?_⟩
          rw [hι_hom_eq, hι_mk]
          have hts_eq : (⟨⟨t.val * s.val.fst, 0⟩, N.mul_mem t.property hs_mem⟩ : S.tildeSet N) =
              ⟨⟨ts.val.fst, 0⟩, ts.property⟩ := rfl
          rw [hts_eq, ← hι_strip m ts, hm]
          exact (OreLocalization.expand' x s ⟨⟨t.val, 0⟩, t.property⟩).symm
        · rintro ⟨y, hy⟩
          rw [← hy]
          induction y using LocalizedModule.induction_on with | h m s' =>
          rw [hι_hom_eq, hπ_hom_eq, hι_mk, hπ_mk, (D.exact _).mpr ⟨m, rfl⟩, LocalizedModule.zero_mk]
      π_smul := by
        intro a z
        obtain ⟨q, rfl⟩ := (S.locDualEquiv N).surjective a
        rw [hsmul_loc, RingEquiv.symm_apply_apply]
        induction q using OreLocalization.ind with | _ r t
        induction z using OreLocalization.ind with | _ x s
        rw [S.locDualEquiv_fst]
        rcases OreLocalization.oreDivSMulChar' r x t s with ⟨r', t', hrt, hsmul⟩
        rw [hsmul, hπ_hom_eq, hπ_hom_eq, hπ_mk, hπ_mk, LocalizedModule.mk_smul_mk, D.π_smul,
          LocalizedModule.mk_eq]
        have hfst : t'.val.fst * r.fst = r'.fst * s.val.fst := by
          have := congrArg StarData.DualDeform.fst hrt
          simpa using this
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul,
          StarData.DualDeform.mul_fst, smul_smul]
        congr 1
        calc (t.val.fst * s.val.fst) * r'.fst = t.val.fst * (r'.fst * s.val.fst) := by ring
          _ = t.val.fst * (t'.val.fst * r.fst) := by rw [← hfst]
          _ = (t'.val.fst * t.val.fst) * r.fst := by ring
      smul_ι := by
        intro a y
        obtain ⟨q, rfl⟩ := (S.locDualEquiv N).surjective a
        rw [hsmul_loc, RingEquiv.symm_apply_apply]
        induction q using OreLocalization.ind with | _ r t
        induction y using LocalizedModule.induction_on with | h m s =>
        rw [S.locDualEquiv_fst, LocalizedModule.mk_smul_mk, hι_hom_eq, hι_hom_eq, hι_mk, hι_mk]
        rcases OreLocalization.oreDivSMulChar' r (D.ι m) t ⟨⟨s.val, 0⟩, s.property⟩ with
          ⟨r', t', hrt, hsmul⟩
        rw [hsmul, D.smul_ι, hι_strip]
        have hfst : t'.val.fst * r.fst = r'.fst * s.val := by
          have := congrArg StarData.DualDeform.fst hrt
          simpa using this
        have htt_mem : (t' * t).val.fst ∈ N := (t' * t).property
        have ht_mem : t.val.fst ∈ N := t.property
        have hlhs : D.ι (r'.fst • m) /ₒ ⟨⟨(t' * t).val.fst, 0⟩, (t' * t).property⟩ =
            ι_fun (LocalizedModule.mk (r'.fst • m) ⟨(t' * t).val.fst, htt_mem⟩) := rfl
        have hrhs : D.ι (r.fst • m) /ₒ ⟨⟨(⟨t.val.fst, ht_mem⟩ * s : N).val, 0⟩,
            (⟨t.val.fst, ht_mem⟩ * s : N).property⟩ =
            ι_fun (LocalizedModule.mk (r.fst • m) (⟨t.val.fst, ht_mem⟩ * s)) := rfl
        rw [hlhs, hrhs]
        congr 1
        rw [LocalizedModule.mk_eq]
        refine ⟨1, ?_⟩
        simp only [Submonoid.smul_def, one_smul, Submonoid.coe_mul,
          StarData.DualDeform.mul_fst, smul_smul]
        congr 1
        calc (t.val.fst * s.val) * r'.fst = t.val.fst * (r'.fst * s.val) := by ring
          _ = t.val.fst * (t'.val.fst * r.fst) := by rw [← hfst]
          _ = (t'.val.fst * t.val.fst) * r.fst := by ring
      T_smul := by
        intro z
        have hT_eq : (S.locDualEquiv N).symm S'.T = S.T /ₒ 1 := by
          apply (S.locDualEquiv N).injective
          rw [RingEquiv.apply_symm_apply, S.locDualEquiv_oreDiv]
          ext <;> simp [StarData.T, StarData.locUnit, StarData.locDualHom, S'.star1_zero_right]
        rw [hsmul_loc, hT_eq]
        induction z using OreLocalization.ind with | _ x s
        rcases OreLocalization.oreDivSMulChar' S.T x 1 s with ⟨r', t', hrt, hsmul⟩
        rw [hsmul, hπ_hom_eq, hι_hom_eq, hπ_mk, hι_mk, mul_one]
        have hr'_eq : r' * s.val = ⟨0, t'.val.fst⟩ := by
          rw [← hrt, S.mul_T]
        have hr'_fst : r'.fst * s.val.fst = 0 := by
          simpa using congrArg StarData.DualDeform.fst hr'_eq
        have hr'_snd : r'.fst * s.val.snd + r'.snd * s.val.fst + S.star1 r'.fst s.val.fst =
            t'.val.fst := by
          simpa using congrArg StarData.DualDeform.snd hr'_eq
        -- Multiply on left by `(s.fst^3, 0)` so `s.fst^3 * r' = (0, s.fst^2 * t'.fst)`
        have hs3r : (⟨s.val.fst ^ 3, 0⟩ : StarData.DualDeform S) * r' = ⟨0, s.val.fst ^ 2 * t'.val.fst⟩ := by
          ext
          · simp only [StarData.DualDeform.mul_fst]
            linear_combination s.val.fst ^ 2 * hr'_fst
          · simp only [StarData.DualDeform.mul_snd, zero_mul, add_zero]
            have hst1 : S.star1 (s.val.fst ^ 3) r'.fst = 0 := by
              have hpow : S.star1 (s.val.fst ^ 3) r'.fst = 3 * s.val.fst ^ 2 * S.star1 s.val.fst r'.fst := by
                rw [show s.val.fst ^ 3 = s.val.fst * (s.val.fst * s.val.fst) by ring,
                  S.star1_mul_left, S.star1_mul_left]; ring
              rw [hpow]; simp only [StarData.star1, Finset.mul_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              calc 3 * s.val.fst ^ 2 * (S.dX i s.val.fst * S.dR i r'.fst)
                  = 3 * S.dX i s.val.fst * (s.val.fst ^ 2 * S.dR i r'.fst) := by ring
                _ = 0 := by rw [StarData.deriv_mul_zero hr'_fst, mul_zero]
            have hst2 : s.val.fst ^ 2 * S.star1 r'.fst s.val.fst = 0 := by
              simp only [StarData.star1, Finset.mul_sum]
              refine Finset.sum_eq_zero fun i _ => ?_
              calc s.val.fst ^ 2 * (S.dX i r'.fst * S.dR i s.val.fst)
                  = (s.val.fst ^ 2 * S.dX i r'.fst) * S.dR i s.val.fst := by ring
                _ = 0 := by rw [StarData.deriv_mul_zero hr'_fst, zero_mul]
            rw [hst1, add_zero]
            linear_combination s.val.fst ^ 2 * hr'_snd - s.val.fst * s.val.snd * hr'_fst - hst2
        -- Check `(r' • x) /ₒ t' = D.ι (D.π x) /ₒ ⟨(s.fst, 0), _⟩`!
        rw [OreLocalization.oreDiv_eq_iff]
        let s0 := s.val.fst
        let t0 := t'.val.fst
        have hs0_mem : s0 ∈ N := s.property
        have ht0_mem : t0 ∈ N := t'.property
        refine ⟨⟨⟨s0 ^ 2 * t0,
            s0 ^ 2 * t'.val.snd + 3 * s0 * S.star1 s0 t0 -
              2 * t0 * S.star1 s0 s0 - s0 * S.star1 t0 s0⟩,
            N.mul_mem (N.pow_mem hs0_mem 2) ht0_mem⟩,
          ⟨s0 ^ 3, 0⟩, ?_, ?_⟩
        · rw [Submonoid.smul_def, smul_smul, D.smul_ι, hs3r]
          have hTfac : (⟨0, s0 ^ 2 * t0⟩ : StarData.DualDeform S) = ⟨s0 ^ 2 * t0, 0⟩ * S.T := by
            rw [S.mul_T]
          rw [hTfac, mul_smul (⟨s0 ^ 2 * t0, 0⟩ : StarData.DualDeform S) S.T x,
            D.T_smul, D.smul_ι]
        · ext
          · simp only [StarData.DualDeform.mul_fst, t0, s0]; ring
          · simp only [StarData.DualDeform.mul_snd, mul_zero, zero_mul, add_zero, zero_add]
            change (s0 ^ 2 * t'.val.snd + 3 * s0 * S.star1 s0 t0 -
                2 * t0 * S.star1 s0 s0 - s0 * S.star1 t0 s0) * s0 +
                S.star1 (s0 ^ 2 * t0) s0 =
              s0 ^ 3 * t'.val.snd + S.star1 (s0 ^ 3) t0
            have h1 : S.star1 (s0 ^ 3) t0 = 3 * s0 ^ 2 * S.star1 s0 t0 := by
              rw [show s0 ^ 3 = s0 * (s0 * s0) by ring,
                S.star1_mul_left, S.star1_mul_left]; ring
            have h2 : S.star1 (s0 ^ 2 * t0) s0 =
                2 * s0 * t0 * S.star1 s0 s0 + s0 ^ 2 * S.star1 t0 s0 := by
              rw [S.star1_mul_left, sq, S.star1_mul_left]; ring
            rw [h1, h2]; ring }

/-! ### 5. Noetherian Gabber's Theorem -/

section NoetherianGabber

private lemma deriv_pow_ideal {B : Type*} [CommRing B] [Algebra ℚ B]
    (d : Derivation ℚ B B) (I : Ideal B) (k : ℕ) :
    ∀ a ∈ I ^ (k + 1), d a ∈ I ^ k := by
  induction k with
  | zero => intro a _; simp
  | succ k ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on ha ?_ ?_
    · intro x hx y hy
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [pow_succ']
        exact Ideal.mul_mem_mul hx (ih y hy)
      · have h1 : y ∈ I ^ (k + 1) := hy
        exact Ideal.mul_mem_right (d x) _ h1
    · intro u v hu hv
      rw [map_add]
      exact Ideal.add_mem _ hu hv

private lemma flag_basis {k M : Type*} [Field k] [AddCommGroup M] [Module k M] [Module.Finite k M]
    (d : ℕ) (V : ℕ → Submodule k M)
    (h0 : V 0 = ⊤) (hd : V d = ⊥) (hanti : ∀ r, V (r + 1) ≤ V r) :
    ∃ (N : ℕ) (b : Module.Basis (Fin N) k M) (lvl : Fin N → ℕ),
      (∀ i, lvl i < d) ∧
      (∀ i, b i ∈ V (lvl i)) ∧
      (∀ r : ℕ, ∀ v ∈ V r, ∀ i : Fin N, lvl i < r → b.repr v i = 0) := by
  classical
  -- Inductively build bases for `V (d - m)` for `m = 0, ..., d`
  have hstep : ∀ m ≤ d,
      ∃ (N : ℕ) (b : Module.Basis (Fin N) k (V (d - m))) (lvl : Fin N → ℕ),
        (∀ i, d - m ≤ lvl i ∧ lvl i < d) ∧
        (∀ i, (b i : M) ∈ V (lvl i)) ∧
        (∀ r : ℕ, ∀ v : V (d - m), (v : M) ∈ V r → ∀ i : Fin N, lvl i < r → b.repr v i = 0) := by
    intro m hm
    induction m with
    | zero =>
      have hsub : Subsingleton (V (d - 0)) := by rw [Nat.sub_zero, hd]; infer_instance
      let bEmpty : Module.Basis (Fin 0) k (V (d - 0)) :=
        (Module.Basis.empty (R := k) (M := V (d - 0))).reindex (Equiv.equivOfIsEmpty Empty (Fin 0))
      refine ⟨0, bEmpty, Fin.elim0,
        fun i => i.elim0, fun i => i.elim0, fun _ _ _ i => i.elim0⟩
    | succ m ih =>
      obtain ⟨N₁, b₁, lvl₁, hbd₁, hmem₁, hrep₁⟩ := ih (by omega)
      let r0 := d - (m + 1)
      have hr0 : r0 + 1 = d - m := by omega
      -- Embed `V (r0 + 1)` inside `V r0` as a `k`-submodule `W`
      let W : Submodule k (V r0) := (V (r0 + 1)).comap (V r0).subtype
      obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
      let N₂ := Module.finrank k C
      let bC : Module.Basis (Fin N₂) k C := Module.finBasis k C
      have hW_mem (x : V (d - m)) : (x : M) ∈ V (r0 + 1) := by
        rw [hr0]; exact x.property
      have hW_eq (x : V (d - m)) : (x : M) ∈ V r0 := hanti r0 (hW_mem x)
      let eW : V (d - m) ≃ₗ[k] W :=
        { toFun := fun x => ⟨⟨x.val, hW_eq x⟩, hW_mem x⟩
          invFun := fun y => ⟨y.val.val, by rw [← hr0]; exact y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let bW : Module.Basis (Fin N₁) k W := b₁.map eW
      let eSplit : (W × C) ≃ₗ[k] V r0 := Submodule.prodEquivOfIsCompl W C hC
      let bProd : Module.Basis (Fin N₁ ⊕ Fin N₂) k (V r0) := (bW.prod bC).map eSplit
      let bAll : Module.Basis (Fin (N₁ + N₂)) k (V r0) := bProd.reindex finSumFinEquiv
      let lvlAll : Fin (N₁ + N₂) → ℕ :=
        fun i => Sum.elim lvl₁ (fun _ => r0) (finSumFinEquiv.symm i)
      refine ⟨N₁ + N₂, bAll, lvlAll, ?_, ?_, ?_⟩
      · intro i
        cases h : finSumFinEquiv.symm i with
        | inl j =>
          have := hbd₁ j
          simp only [lvlAll, h, Sum.elim_inl]
          omega
        | inr j =>
          simp only [lvlAll, h, Sum.elim_inr]
          omega
      · intro i
        cases h : finSumFinEquiv.symm i with
        | inl j =>
          simp only [lvlAll, h, Sum.elim_inl, bAll, Module.Basis.reindex_apply, bProd,
            Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, eSplit,
            Submodule.coe_prodEquivOfIsCompl', bW, eW]
          simpa using hmem₁ j
        | inr j =>
          simp only [lvlAll, h, Sum.elim_inr, bAll, Module.Basis.reindex_apply, bProd,
            Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr, eSplit,
            Submodule.coe_prodEquivOfIsCompl', Function.comp_apply, ZeroMemClass.coe_zero, zero_add]
          exact (bC j).val.property
      · intro r v hv i hlt
        by_cases hr : r ≤ r0
        · exfalso
          cases h : finSumFinEquiv.symm i with
          | inl j =>
            have := hbd₁ j; simp only [lvlAll, h, Sum.elim_inl] at hlt; omega
          | inr j =>
            simp only [lvlAll, h, Sum.elim_inr] at hlt; omega
        · have hr1 : r0 + 1 ≤ r := by omega
          have hvW : v ∈ W := by
            change (v : M) ∈ V (r0 + 1)
            have hsub : ∀ a b, a ≤ b → V b ≤ V a := by
              intro a b hab
              induction b, hab using Nat.le_induction with
              | base => exact le_rfl
              | succ t _ ih' => exact (hanti t).trans ih'
            exact hsub (r0 + 1) r hr1 hv
          have hv_split : eSplit.symm v = ((⟨v, hvW⟩ : W), 0) :=
            Submodule.prodEquivOfIsCompl_symm_apply_left W C hC (⟨v, hvW⟩ : W)
          cases h : finSumFinEquiv.symm i with
          | inr j =>
            simp only [bAll, Module.Basis.repr_reindex_apply, bProd, Module.Basis.map_repr,
              LinearEquiv.trans_apply, hv_split, h, Module.Basis.prod_repr_inr, map_zero,
              FunLike.coe_zero, Pi.zero_apply]
          | inl j =>
            simp only [lvlAll, h, Sum.elim_inl] at hlt
            have hrepr : bAll.repr v i = b₁.repr (eW.symm ⟨v, hvW⟩) j := by
              simp only [bAll, Module.Basis.repr_reindex_apply, bProd, Module.Basis.map_repr,
                LinearEquiv.trans_apply, hv_split, h, Module.Basis.prod_repr_inl, bW]
            rw [hrepr]
            exact hrep₁ r (eW.symm ⟨v, hvW⟩) hv j hlt
  obtain ⟨N, b₀, lvl, hbd, hmem, hrep⟩ := hstep d le_rfl
  let eTop : V (d - d) ≃ₗ[k] M :=
    { toFun := Subtype.val
      invFun := fun m => ⟨m, by rw [Nat.sub_self, h0]; exact Submodule.mem_top⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨N, b₀.map eTop, lvl, fun i => (hbd i).2, fun i => hmem i, fun r v hv i hlt => ?_⟩
  simpa only [Module.Basis.map_repr, LinearEquiv.trans_apply] using hrep r (eTop.symm v) hv i hlt

private lemma finsupp_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (f : ι → α →₀ β) (a : α) :
    (∑ x ∈ s, f x) a = ∑ x ∈ s, f x a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, add_apply, ih]

/-- **Flag-Basis Trace Step for Local Gabber**:
Given a coefficient field `E`, section `hat : E → B`, residue `resB : B →+* E`, and finite-dimensional
`E`-vector space `M_P` with the `𝔪`-adic filtration `V_E`, the flag-adapted basis diagonal-cancellation
trace identity gives `(N : E) * resB (S'.bracket fB gB) = 0`, hence `S'.bracket fB gB ∈ maximalIdeal B`. -/
private theorem local_gabber_trace {n : ℕ} {B : Type*} [CommRing B] [Algebra ℚ B] [IsLocalRing B]
    (S' : StarData n B) {M_P : Type*} [AddCommGroup M_P] [Module B M_P] [Nontrivial M_P]
    (D_P : FirstOrderDeform S' M_P) (d : ℕ)
    (hmd2_kill : ∀ z ∈ maximalIdeal B ^ (2 * d + 1), ∀ x : D_P.Mtilde,
      (⟨z, 0⟩ : StarData.DualDeform S') • x = 0)
    {E : Type*} [Field E] [CharZero E] [Module E M_P] [Module.Finite E M_P]
    (hat : E → B) (resB : B →+* E)
    (hhat_zero : hat 0 = 0)
    (hhat_mul : ∀ c₁ c₂ : E, hat c₁ * hat c₂ - hat (c₁ * c₂) ∈ maximalIdeal B ^ (2 * d + 1))
    (hhat_sum : ∀ {ι : Type} (s : Finset ι) (u : ι → E),
      (∑ i ∈ s, hat (u i)) - hat (∑ i ∈ s, u i) ∈ maximalIdeal B ^ (2 * d + 1))
    (hresB_hat : ∀ c : E, resB (hat c) = c)
    (hresB_mem_m : ∀ b : B, b ∈ maximalIdeal B ↔ resB b = 0)
    (hsmulE_eq : ∀ (c : E) (m : M_P), c • m = hat c • m)
    (V_E : ℕ → Submodule E M_P)
    (hVE_eq : ∀ r m, m ∈ V_E r ↔ m ∈ (maximalIdeal B ^ r) • (⊤ : Submodule B M_P))
    (hVE_0 : V_E 0 = ⊤) (hVE_d : V_E d = ⊥) (hVE_anti : ∀ r, V_E (r + 1) ≤ V_E r)
    (fB gB : B) (hfB : fB ∈ maximalIdeal B) (hgB : gB ∈ maximalIdeal B) :
    S'.bracket fB gB ∈ maximalIdeal B := by
  classical
  let 𝔪 := maximalIdeal B
  let D2 : ℕ := 2 * d + 1
  obtain ⟨N, b, lvl, _, hb_mem, hb_rep⟩ := flag_basis d V_E hVE_0 hVE_d hVE_anti
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M_P)
    exact hm₀ (by rw [← b.sum_repr m₀]; simp)
  choose vtilde hvtilde using fun j : Fin N => D_P.π_surj (b j)
  let F₀ : M_P →ₗ[E] M_P :=
    { toFun := fun m => fB • m
      map_add' := smul_add fB
      map_smul' := fun c m => by
        change fB • (c • m) = c • (fB • m)
        rw [hsmulE_eq, hsmulE_eq, smul_comm] }
  let G₀ : M_P →ₗ[E] M_P :=
    { toFun := fun m => gB • m
      map_add' := smul_add gB
      map_smul' := fun c m => by
        change gB • (c • m) = c • (gB • m)
        rw [hsmulE_eq, hsmulE_eq, smul_comm] }
  let Fmat (i l : Fin N) : E := b.repr (F₀ (b l)) i
  let Gmat (i l : Fin N) : E := b.repr (G₀ (b l)) i
  have hF_tri (i l : Fin N) (hne : Fmat i l ≠ 0) : lvl l < lvl i := by
    by_contra hle
    push Not at hle
    have hmem : F₀ (b l) ∈ V_E (lvl l + 1) := by
      rw [hVE_eq]
      change fB • b l ∈ (𝔪 ^ (lvl l + 1)) • (⊤ : Submodule B M_P)
      rw [pow_succ', mul_smul]
      exact Submodule.smul_mem_smul hfB ((hVE_eq _ _).mp (hb_mem l))
    exact hne (hb_rep (lvl l + 1) (F₀ (b l)) hmem i (by omega))
  have hG_tri (i l : Fin N) (hne : Gmat i l ≠ 0) : lvl l < lvl i := by
    by_contra hle
    push Not at hle
    have hmem : G₀ (b l) ∈ V_E (lvl l + 1) := by
      rw [hVE_eq]
      change gB • b l ∈ (𝔪 ^ (lvl l + 1)) • (⊤ : Submodule B M_P)
      rw [pow_succ', mul_smul]
      exact Submodule.smul_mem_smul hgB ((hVE_eq _ _).mp (hb_mem l))
    exact hne (hb_rep (lvl l + 1) (G₀ (b l)) hmem i (by omega))
  let σ (m : M_P) : D_P.Mtilde := ∑ i : Fin N, (⟨hat (b.repr m i), 0⟩ : StarData.DualDeform S') • vtilde i
  have hπσ (m : M_P) : D_P.π (σ m) = m := by
    simp only [σ, map_sum, D_P.π_smul, hvtilde]
    have hsum : ∑ i : Fin N, hat (b.repr m i) • b i = ∑ i : Fin N, b.repr m i • b i :=
      Finset.sum_congr rfl fun i _ => (hsmulE_eq _ _).symm
    rw [hsum]
    exact b.sum_repr m
  have hA_ex (l : Fin N) : ∃ a : M_P, D_P.ι a =
      (⟨fB, 0⟩ : StarData.DualDeform S') • vtilde l - σ (F₀ (b l)) := by
    rw [← D_P.exact, map_sub, D_P.π_smul, hvtilde, hπσ]
    exact sub_self (fB • b l)
  have hB_ex (l : Fin N) : ∃ a : M_P, D_P.ι a =
      (⟨gB, 0⟩ : StarData.DualDeform S') • vtilde l - σ (G₀ (b l)) := by
    rw [← D_P.exact, map_sub, D_P.π_smul, hvtilde, hπσ]
    exact sub_self (gB • b l)
  choose Avec hAvec using hA_ex
  choose Bvec hBvec using hB_ex
  have hf_vt (l : Fin N) :
      (⟨fB, 0⟩ : StarData.DualDeform S') • vtilde l = σ (F₀ (b l)) + D_P.ι (Avec l) :=
    eq_add_of_sub_eq' (hAvec l).symm
  have hg_vt (l : Fin N) :
      (⟨gB, 0⟩ : StarData.DualDeform S') • vtilde l = σ (G₀ (b l)) + D_P.ι (Bvec l) :=
    eq_add_of_sub_eq' (hBvec l).symm
  have hfg_comp (j : Fin N) :
      (⟨fB, 0⟩ : StarData.DualDeform S') • ((⟨gB, 0⟩ : StarData.DualDeform S') • vtilde j) =
        σ (F₀ (G₀ (b j))) + D_P.ι (
          F₀ (Bvec j) + ∑ l : Fin N, Gmat l j • Avec l +
          ∑ l : Fin N, S'.bracket fB (hat (Gmat l j)) • b l +
          ∑ l : Fin N, ∑ i : Fin N, S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i) := by
    rw [hg_vt j, smul_add, D_P.smul_ι]
    have hstep1 : (⟨fB, 0⟩ : StarData.DualDeform S') • σ (G₀ (b j)) =
        ∑ l : Fin N, ((⟨hat (Gmat l j), 0⟩ : StarData.DualDeform S') •
          ((⟨fB, 0⟩ : StarData.DualDeform S') • vtilde l) +
          D_P.ι (S'.bracket fB (hat (Gmat l j)) • b l)) := by
      simp only [σ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_smul, ← mul_smul]
      have hcomm : (⟨fB, 0⟩ : StarData.DualDeform S') * ⟨hat (Gmat l j), 0⟩ =
          ⟨hat (Gmat l j), 0⟩ * ⟨fB, 0⟩ + ⟨S'.bracket fB (hat (Gmat l j)), 0⟩ * S'.T := by
        rw [S'.mul_T]
        exact sub_eq_iff_eq_add'.mp (S'.comm_mk fB (hat (Gmat l j)))
      rw [hcomm, add_smul, mul_smul, mul_smul, D_P.T_smul, D_P.smul_ι, hvtilde]
    rw [hstep1, Finset.sum_add_distrib]
    have hstep2 : ∑ l : Fin N, (⟨hat (Gmat l j), 0⟩ : StarData.DualDeform S') •
        ((⟨fB, 0⟩ : StarData.DualDeform S') • vtilde l) =
        σ (F₀ (G₀ (b j))) +
        D_P.ι (∑ l : Fin N, Gmat l j • Avec l +
          ∑ l : Fin N, ∑ i : Fin N, S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i) := by
      have hinner (l : Fin N) : (⟨hat (Gmat l j), 0⟩ : StarData.DualDeform S') •
          ((⟨fB, 0⟩ : StarData.DualDeform S') • vtilde l) =
          (∑ i : Fin N, (⟨hat (Gmat l j) * hat (Fmat i l), 0⟩ : StarData.DualDeform S') • vtilde i) +
          D_P.ι (Gmat l j • Avec l +
            ∑ i : Fin N, S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i) := by
        rw [hf_vt l, smul_add, D_P.smul_ι, ← hsmulE_eq]
        simp only [σ, Finset.smul_sum]
        have hterm (i : Fin N) : (⟨hat (Gmat l j), 0⟩ : StarData.DualDeform S') •
            ((⟨hat (Fmat i l), 0⟩ : StarData.DualDeform S') • vtilde i) =
            (⟨hat (Gmat l j) * hat (Fmat i l), 0⟩ : StarData.DualDeform S') • vtilde i +
            D_P.ι (S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i) := by
          rw [← mul_smul]
          have hm : (⟨hat (Gmat l j), 0⟩ : StarData.DualDeform S') * ⟨hat (Fmat i l), 0⟩ =
              ⟨hat (Gmat l j) * hat (Fmat i l), 0⟩ +
                ⟨S'.star1 (hat (Gmat l j)) (hat (Fmat i l)), 0⟩ * S'.T := by
            rw [S'.mul_T]; ext <;> simp
          rw [hm, add_smul, mul_smul, D_P.T_smul, D_P.smul_ι, hvtilde]
        have hsum_t : ∑ i : Fin N, (⟨hat (Gmat l j), 0⟩ : StarData.DualDeform S') •
            ((⟨hat (b.repr (F₀ (b l)) i), 0⟩ : StarData.DualDeform S') • vtilde i) =
            ∑ i : Fin N, ((⟨hat (Gmat l j) * hat (Fmat i l), 0⟩ : StarData.DualDeform S') • vtilde i +
              D_P.ι (S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i)) :=
          Finset.sum_congr rfl fun i _ => hterm i
        rw [hsum_t, Finset.sum_add_distrib, map_add, map_sum]
        abel
      simp_rw [hinner, Finset.sum_add_distrib, ← map_sum]
      rw [Finset.sum_comm]
      have hsig_eq : ∑ i : Fin N, ∑ l : Fin N,
          (⟨hat (Gmat l j) * hat (Fmat i l), 0⟩ : StarData.DualDeform S') • vtilde i =
          σ (F₀ (G₀ (b j))) := by
        simp only [σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmat : b.repr (F₀ (G₀ (b j))) i = ∑ l : Fin N, Gmat l j * Fmat i l := by
          have hGexp : G₀ (b j) = ∑ l : Fin N, Gmat l j • b l := (b.sum_repr (G₀ (b j))).symm
          rw [hGexp, map_sum, map_sum, finsupp_sum_apply]
          simp only [map_smul, smul_apply, smul_eq_mul, Fmat]
        rw [hmat, ← Finset.sum_smul]
        have hsum_mk : (∑ l : Fin N, (⟨hat (Gmat l j) * hat (Fmat i l), 0⟩ : StarData.DualDeform S')) =
            ⟨∑ l : Fin N, hat (Gmat l j) * hat (Fmat i l), 0⟩ := by
          clear hmat; induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => ext <;> simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]; ext <;> simp
        rw [hsum_mk, ← sub_eq_zero, ← sub_smul]
        have hsub_mk : (⟨∑ l : Fin N, hat (Gmat l j) * hat (Fmat i l), 0⟩ : StarData.DualDeform S') -
            ⟨hat (∑ l : Fin N, Gmat l j * Fmat i l), 0⟩ =
            ⟨(∑ l : Fin N, hat (Gmat l j) * hat (Fmat i l)) -
              hat (∑ l : Fin N, Gmat l j * Fmat i l), 0⟩ := by ext <;> simp
        rw [hsub_mk]
        apply hmd2_kill
        have h1 : (∑ l : Fin N, hat (Gmat l j) * hat (Fmat i l)) -
            (∑ l : Fin N, hat (Gmat l j * Fmat i l)) ∈ 𝔪 ^ D2 := by
          rw [← Finset.sum_sub_distrib]
          exact Ideal.sum_mem _ fun l _ => hhat_mul (Gmat l j) (Fmat i l)
        have h2 : (∑ l : Fin N, hat (Gmat l j * Fmat i l)) -
            hat (∑ l : Fin N, Gmat l j * Fmat i l) ∈ 𝔪 ^ D2 :=
          hhat_sum Finset.univ (fun l => Gmat l j * Fmat i l)
        simpa using Ideal.add_mem _ h1 h2
      rw [hsig_eq]
      simp only [map_add, map_sum, Finset.sum_add_distrib]
    rw [hstep2]
    simp only [map_add, map_sum]
    abel
  have hgf_comp (j : Fin N) :
      (⟨gB, 0⟩ : StarData.DualDeform S') • ((⟨fB, 0⟩ : StarData.DualDeform S') • vtilde j) =
        σ (G₀ (F₀ (b j))) + D_P.ι (
          G₀ (Avec j) + ∑ l : Fin N, Fmat l j • Bvec l +
          ∑ l : Fin N, S'.bracket gB (hat (Fmat l j)) • b l +
          ∑ l : Fin N, ∑ i : Fin N, S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i) := by
    rw [hf_vt j, smul_add, D_P.smul_ι]
    have hstep1 : (⟨gB, 0⟩ : StarData.DualDeform S') • σ (F₀ (b j)) =
        ∑ l : Fin N, ((⟨hat (Fmat l j), 0⟩ : StarData.DualDeform S') •
          ((⟨gB, 0⟩ : StarData.DualDeform S') • vtilde l) +
          D_P.ι (S'.bracket gB (hat (Fmat l j)) • b l)) := by
      simp only [σ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← mul_smul, ← mul_smul]
      have hcomm : (⟨gB, 0⟩ : StarData.DualDeform S') * ⟨hat (Fmat l j), 0⟩ =
          ⟨hat (Fmat l j), 0⟩ * ⟨gB, 0⟩ + ⟨S'.bracket gB (hat (Fmat l j)), 0⟩ * S'.T := by
        rw [S'.mul_T]
        exact sub_eq_iff_eq_add'.mp (S'.comm_mk gB (hat (Fmat l j)))
      rw [hcomm, add_smul, mul_smul, mul_smul, D_P.T_smul, D_P.smul_ι, hvtilde]
    rw [hstep1, Finset.sum_add_distrib]
    have hstep2 : ∑ l : Fin N, (⟨hat (Fmat l j), 0⟩ : StarData.DualDeform S') •
        ((⟨gB, 0⟩ : StarData.DualDeform S') • vtilde l) =
        σ (G₀ (F₀ (b j))) +
        D_P.ι (∑ l : Fin N, Fmat l j • Bvec l +
          ∑ l : Fin N, ∑ i : Fin N, S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i) := by
      have hinner (l : Fin N) : (⟨hat (Fmat l j), 0⟩ : StarData.DualDeform S') •
          ((⟨gB, 0⟩ : StarData.DualDeform S') • vtilde l) =
          (∑ i : Fin N, (⟨hat (Fmat l j) * hat (Gmat i l), 0⟩ : StarData.DualDeform S') • vtilde i) +
          D_P.ι (Fmat l j • Bvec l +
            ∑ i : Fin N, S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i) := by
        rw [hg_vt l, smul_add, D_P.smul_ι, ← hsmulE_eq]
        simp only [σ, Finset.smul_sum]
        have hterm (i : Fin N) : (⟨hat (Fmat l j), 0⟩ : StarData.DualDeform S') •
            ((⟨hat (Gmat i l), 0⟩ : StarData.DualDeform S') • vtilde i) =
            (⟨hat (Fmat l j) * hat (Gmat i l), 0⟩ : StarData.DualDeform S') • vtilde i +
            D_P.ι (S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i) := by
          rw [← mul_smul]
          have hm : (⟨hat (Fmat l j), 0⟩ : StarData.DualDeform S') * ⟨hat (Gmat i l), 0⟩ =
              ⟨hat (Fmat l j) * hat (Gmat i l), 0⟩ +
                ⟨S'.star1 (hat (Fmat l j)) (hat (Gmat i l)), 0⟩ * S'.T := by
            rw [S'.mul_T]; ext <;> simp
          rw [hm, add_smul, mul_smul, D_P.T_smul, D_P.smul_ι, hvtilde]
        have hsum_t : ∑ i : Fin N, (⟨hat (Fmat l j), 0⟩ : StarData.DualDeform S') •
            ((⟨hat (b.repr (G₀ (b l)) i), 0⟩ : StarData.DualDeform S') • vtilde i) =
            ∑ i : Fin N, ((⟨hat (Fmat l j) * hat (Gmat i l), 0⟩ : StarData.DualDeform S') • vtilde i +
              D_P.ι (S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i)) :=
          Finset.sum_congr rfl fun i _ => hterm i
        rw [hsum_t, Finset.sum_add_distrib, map_add, map_sum]
        abel
      simp_rw [hinner, Finset.sum_add_distrib, ← map_sum]
      rw [Finset.sum_comm]
      have hsig_eq : ∑ i : Fin N, ∑ l : Fin N,
          (⟨hat (Fmat l j) * hat (Gmat i l), 0⟩ : StarData.DualDeform S') • vtilde i =
          σ (G₀ (F₀ (b j))) := by
        simp only [σ]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmat : b.repr (G₀ (F₀ (b j))) i = ∑ l : Fin N, Fmat l j * Gmat i l := by
          have hFexp : F₀ (b j) = ∑ l : Fin N, Fmat l j • b l := (b.sum_repr (F₀ (b j))).symm
          rw [hFexp, map_sum, map_sum, finsupp_sum_apply]
          simp only [map_smul, smul_apply, smul_eq_mul, Gmat]
        rw [hmat, ← Finset.sum_smul]
        have hsum_mk : (∑ l : Fin N, (⟨hat (Fmat l j) * hat (Gmat i l), 0⟩ : StarData.DualDeform S')) =
            ⟨∑ l : Fin N, hat (Fmat l j) * hat (Gmat i l), 0⟩ := by
          clear hmat; induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => ext <;> simp
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]; ext <;> simp
        rw [hsum_mk, ← sub_eq_zero, ← sub_smul]
        have hsub_mk : (⟨∑ l : Fin N, hat (Fmat l j) * hat (Gmat i l), 0⟩ : StarData.DualDeform S') -
            ⟨hat (∑ l : Fin N, Fmat l j * Gmat i l), 0⟩ =
            ⟨(∑ l : Fin N, hat (Fmat l j) * hat (Gmat i l)) -
              hat (∑ l : Fin N, Fmat l j * Gmat i l), 0⟩ := by ext <;> simp
        rw [hsub_mk]
        apply hmd2_kill
        have h1 : (∑ l : Fin N, hat (Fmat l j) * hat (Gmat i l)) -
            (∑ l : Fin N, hat (Fmat l j * Gmat i l)) ∈ 𝔪 ^ D2 := by
          rw [← Finset.sum_sub_distrib]
          exact Ideal.sum_mem _ fun l _ => hhat_mul (Fmat l j) (Gmat i l)
        have h2 : (∑ l : Fin N, hat (Fmat l j * Gmat i l)) -
            hat (∑ l : Fin N, Fmat l j * Gmat i l) ∈ 𝔪 ^ D2 :=
          hhat_sum Finset.univ (fun l => Fmat l j * Gmat i l)
        simpa using Ideal.add_mem _ h1 h2
      rw [hsig_eq]
      simp only [map_add, map_sum, Finset.sum_add_distrib]
    rw [hstep2]
    simp only [map_add, map_sum]
    abel
  have hcomm_M (j : Fin N) :
      S'.bracket fB gB • b j =
        (F₀ (Bvec j) - ∑ l : Fin N, Fmat l j • Bvec l) +
        ((∑ l : Fin N, Gmat l j • Avec l) - G₀ (Avec j)) +
        ∑ l : Fin N, S'.bracket fB (hat (Gmat l j)) • b l -
        ∑ l : Fin N, S'.bracket gB (hat (Fmat l j)) • b l +
        ∑ l : Fin N, ∑ i : Fin N, S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i -
        ∑ l : Fin N, ∑ i : Fin N, S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i := by
    apply D_P.ι_inj
    have hFG : F₀ (G₀ (b j)) = G₀ (F₀ (b j)) := by
      change fB • (gB • b j) = gB • (fB • b j); rw [smul_comm]
    have hL : D_P.ι (S'.bracket fB gB • b j) =
        (⟨fB, 0⟩ : StarData.DualDeform S') • ((⟨gB, 0⟩ : StarData.DualDeform S') • vtilde j) -
        (⟨gB, 0⟩ : StarData.DualDeform S') • ((⟨fB, 0⟩ : StarData.DualDeform S') • vtilde j) := by
      rw [← mul_smul, ← mul_smul, ← sub_smul, S'.comm_mk]
      have hT : (⟨0, S'.bracket fB gB⟩ : StarData.DualDeform S') = ⟨S'.bracket fB gB, 0⟩ * S'.T := by
        rw [S'.mul_T]
      rw [hT, mul_smul, D_P.T_smul, D_P.smul_ι, hvtilde]
    rw [hL, hfg_comp j, hgf_comp j, hFG]
    simp only [map_add, map_sub, map_sum]
    abel
  have hdiag_B (x : B) (j : Fin N) : b.repr (x • b j) j = resB x := by
    have hrem : x - hat (resB x) ∈ 𝔪 := by
      rw [hresB_mem_m, map_sub, hresB_hat, sub_self]
    have hdec : x • b j = (resB x : E) • b j + (x - hat (resB x)) • b j := by
      rw [hsmulE_eq, sub_smul, add_sub_cancel]
    have hhi : (x - hat (resB x)) • b j ∈ V_E (lvl j + 1) := by
      rw [hVE_eq]
      change (x - hat (resB x)) • b j ∈ (𝔪 ^ (lvl j + 1)) • (⊤ : Submodule B M_P)
      rw [pow_succ', mul_smul]
      exact Submodule.smul_mem_smul hrem ((hVE_eq _ _).mp (hb_mem j))
    rw [hdec, map_add, map_smul, add_apply, smul_apply, Module.Basis.repr_self,
      Finsupp.single_eq_same, smul_eq_mul, mul_one, hb_rep (lvl j + 1) _ hhi j (Nat.lt_succ_self _),
      add_zero]
  have hdiag_higher (x : B) (i j : Fin N) (hlt : lvl j < lvl i) : b.repr (x • b i) j = 0 := by
    have hmem : x • b i ∈ V_E (lvl i) := by
      rw [hVE_eq]
      exact ((𝔪 ^ lvl i) • (⊤ : Submodule B M_P)).smul_mem x ((hVE_eq _ _).mp (hb_mem i))
    exact hb_rep (lvl i) (x • b i) hmem j hlt
  have hdiag_eq (j : Fin N) :
      resB (S'.bracket fB gB) =
        (∑ l : Fin N, Fmat j l * b.repr (Bvec j) l - ∑ l : Fin N, Fmat l j * b.repr (Bvec l) j) +
        (∑ l : Fin N, Gmat l j * b.repr (Avec l) j - ∑ l : Fin N, Gmat j l * b.repr (Avec j) l) := by
    have h := congrArg (fun m => b.repr m j) (hcomm_M j)
    rw [hdiag_B] at h
    have h1 : b.repr (F₀ (Bvec j)) j = ∑ l : Fin N, Fmat j l * b.repr (Bvec j) l := by
      conv_lhs => rw [← b.sum_repr (Bvec j)]
      rw [map_sum, map_sum, finsupp_sum_apply]
      simp only [map_smul, smul_apply, smul_eq_mul, Fmat]
      refine Finset.sum_congr rfl fun l _ => mul_comm _ _
    have h2 : b.repr (G₀ (Avec j)) j = ∑ l : Fin N, Gmat j l * b.repr (Avec j) l := by
      conv_lhs => rw [← b.sum_repr (Avec j)]
      rw [map_sum, map_sum, finsupp_sum_apply]
      simp only [map_smul, smul_apply, smul_eq_mul, Gmat]
      refine Finset.sum_congr rfl fun l _ => mul_comm _ _
    have h3 : ∑ l : Fin N, b.repr (S'.bracket fB (hat (Gmat l j)) • b l) j = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hz : Gmat l j = 0
      · simp [hz, hhat_zero, S'.bracket_zero_right]
      · exact hdiag_higher _ l j (hG_tri l j hz)
    have h4 : ∑ l : Fin N, b.repr (S'.bracket gB (hat (Fmat l j)) • b l) j = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hz : Fmat l j = 0
      · simp [hz, hhat_zero, S'.bracket_zero_right]
      · exact hdiag_higher _ l j (hF_tri l j hz)
    have h5 : ∑ l : Fin N, ∑ i : Fin N,
        b.repr (S'.star1 (hat (Gmat l j)) (hat (Fmat i l)) • b i) j = 0 := by
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hzG : Gmat l j = 0
      · simp [hzG, hhat_zero, S'.star1_zero_left]
      · by_cases hzF : Fmat i l = 0
        · simp [hzF, hhat_zero, S'.star1_zero_right]
        · exact hdiag_higher _ i j ((hG_tri l j hzG).trans (hF_tri i l hzF))
    have h6 : ∑ l : Fin N, ∑ i : Fin N,
        b.repr (S'.star1 (hat (Fmat l j)) (hat (Gmat i l)) • b i) j = 0 := by
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hzF : Fmat l j = 0
      · simp [hzF, hhat_zero, S'.star1_zero_left]
      · by_cases hzG : Gmat i l = 0
        · simp [hzG, hhat_zero, S'.star1_zero_right]
        · exact hdiag_higher _ i j ((hF_tri l j hzF).trans (hG_tri i l hzG))
    simp only [map_sub, map_add, map_sum, map_smul, sub_apply, add_apply,
      finsupp_sum_apply, smul_apply, smul_eq_mul] at h
    rw [h1, h2, h3, h4, h5, h6] at h
    simp only [add_zero, sub_zero] at h
    exact h
  have htrace : (N : E) * resB (S'.bracket fB gB) = 0 := by
    have hsum : ∑ _j : Fin N, resB (S'.bracket fB gB) = 0 := by
      rw [Finset.sum_congr rfl fun j _ => hdiag_eq j]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      have htr1 : ∑ j : Fin N, ∑ l : Fin N, Fmat j l * b.repr (Bvec j) l =
          ∑ j : Fin N, ∑ l : Fin N, Fmat l j * b.repr (Bvec l) j := by
        rw [Finset.sum_comm]
      have htr2 : ∑ j : Fin N, ∑ l : Fin N, Gmat l j * b.repr (Avec l) j =
          ∑ j : Fin N, ∑ l : Fin N, Gmat j l * b.repr (Avec j) l := by
        rw [Finset.sum_comm]
      rw [htr1, htr2, sub_self, sub_self, add_zero]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum
  have hres0 : resB (S'.bracket fB gB) = 0 :=
    (mul_eq_zero.mp htrace).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  exact (hresB_mem_m _).mpr hres0

/-- `E`-vector space structure on `M_P` induced by a section `hat : E → B` that is a ring hom
modulo an ideal power annihilating `M_P`. Defined at top level so typeclass elaboration does not
unfold it. -/
@[instance_reducible]
private def sectionModule {B E M_P : Type*} [CommRing B] [Field E] [AddCommGroup M_P] [Module B M_P]
    (I : Ideal B) (hat : E → B)
    (hhat_zero : hat 0 = 0) (hhat_one : hat 1 = 1)
    (hhat_add : ∀ c₁ c₂ : E, hat c₁ + hat c₂ - hat (c₁ + c₂) ∈ I)
    (hhat_mul : ∀ c₁ c₂ : E, hat c₁ * hat c₂ - hat (c₁ * c₂) ∈ I)
    (hI_ann : ∀ x ∈ I, ∀ m : M_P, x • m = 0) : Module E M_P where
  smul := fun c m => hat c • m
  one_smul := fun m => by change hat 1 • m = m; rw [hhat_one, one_smul]
  mul_smul := fun c₁ c₂ m => by
    change hat (c₁ * c₂) • m = hat c₁ • hat c₂ • m
    rw [smul_smul, ← sub_eq_zero, ← sub_smul]
    exact hI_ann _ (by simpa [neg_sub] using I.neg_mem (hhat_mul c₁ c₂)) m
  smul_zero := fun c => smul_zero (hat c)
  smul_add := fun c m₁ m₂ => smul_add (hat c) m₁ m₂
  add_smul := fun c₁ c₂ m => by
    change hat (c₁ + c₂) • m = hat c₁ • m + hat c₂ • m
    rw [← add_smul, ← sub_eq_zero, ← sub_smul]
    exact hI_ann _ (by simpa [neg_sub] using I.neg_mem (hhat_add c₁ c₂)) m
  zero_smul := fun m => by change hat 0 • m = 0; rw [hhat_zero, zero_smul]

/-- Finiteness of an Artinian `B`-module over a coefficient field `E` via its `𝔪`-adic filtration. -/
private lemma artinian_finite_over_field {B E M_P : Type*} [CommRing B] [IsLocalRing B]
    [IsNoetherianRing B] [Field E] [AddCommGroup M_P] [Module B M_P] [Module.Finite B M_P]
    [Module E M_P] (hat : E → B) (resB : B →+* E)
    (hresB_hat : ∀ c : E, resB (hat c) = c)
    (hresB_mem_m : ∀ b : B, b ∈ maximalIdeal B ↔ resB b = 0)
    (hsmulE_eq : ∀ (c : E) (m : M_P), c • m = hat c • m)
    (d : ℕ) (V_E : ℕ → Submodule E M_P)
    (hVE_eq : ∀ r m, m ∈ V_E r ↔ m ∈ (maximalIdeal B ^ r) • (⊤ : Submodule B M_P))
    (hVE_0 : V_E 0 = ⊤) (hVE_d : V_E d = ⊥) :
    Module.Finite E M_P := by
  let 𝔪 := maximalIdeal B
  let V_B (r : ℕ) : Submodule B M_P := (𝔪 ^ r) • (⊤ : Submodule B M_P)
  have hfin : ∀ k ≤ d, Module.Finite E (V_E (d - k)) := by
    intro k hk
    induction k with
    | zero =>
      rw [Nat.sub_zero, hVE_d]
      infer_instance
    | succ k ih =>
      have : Module.Finite E (V_E (d - k)) := ih (by omega)
      let r0 := d - (k + 1)
      have hr0 : r0 + 1 = d - k := by omega
      have : IsNoetherian B M_P := isNoetherian_of_isNoetherianRing_of_finite B M_P
      have hfgB : (V_B r0).FG := IsNoetherian.noetherian (V_B r0)
      obtain ⟨s, hs⟩ := hfgB
      have hspan : (V_E r0 : Submodule E M_P) ≤ Submodule.span E (s : Set M_P) ⊔ V_E (r0 + 1) := by
        intro m hm
        have hmB : m ∈ Submodule.span B (s : Set M_P) := hs.symm ▸ (hVE_eq r0 m).mp hm
        clear hm
        induction hmB using Submodule.span_induction with
        | mem u hu =>
          exact Submodule.mem_sup_left (Submodule.subset_span hu)
        | zero => exact Submodule.zero_mem _
        | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
        | smul b u hu_mem ihu =>
          have huV : u ∈ V_B r0 := hs ▸ hu_mem
          have hrem : b - hat (resB b) ∈ 𝔪 := by
            rw [hresB_mem_m, map_sub, hresB_hat, sub_self]
          have hdecomp : b • u = (resB b : E) • u + (b - hat (resB b)) • u := by
            rw [hsmulE_eq, sub_smul, add_sub_cancel]
          rw [hdecomp]
          refine Submodule.add_mem _ (Submodule.smul_mem _ (resB b) ihu) ?_
          refine Submodule.mem_sup_right ?_
          rw [hVE_eq]
          change (b - hat (resB b)) • u ∈ (𝔪 ^ (r0 + 1)) • (⊤ : Submodule B M_P)
          rw [pow_succ', mul_smul]
          exact Submodule.smul_mem_smul hrem huV
      have : Module.Finite E (Submodule.span E (s : Set M_P)) :=
        Module.Finite.span_of_finite E s.finite_toSet
      have : Module.Finite E (V_E (r0 + 1)) := by rw [hr0]; infer_instance
      have : Module.Finite E (Submodule.span E (s : Set M_P) ⊔ V_E (r0 + 1) : Submodule E M_P) :=
        Module.Finite.of_surjective
          (LinearMap.coprod (Submodule.inclusion le_sup_left) (Submodule.inclusion le_sup_right))
          (by
            rintro ⟨x, hx⟩
            obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
            exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩)
      exact Module.Finite.of_injective (Submodule.inclusion hspan) (Submodule.inclusion_injective hspan)
  have : Module.Finite E (V_E 0) := Nat.sub_self d ▸ hfin d le_rfl
  exact Module.Finite.of_surjective (V_E 0).subtype (fun m => ⟨⟨m, hVE_0 ▸ Submodule.mem_top⟩, rfl⟩)

/-- Quotient of a local ring `B` by a nonzero power `𝔪 ^ D2` (`0 < D2`, nontrivial) is local
with `maximalIdeal (B ⧸ 𝔪 ^ D2) ^ D2 = ⊥`. -/
private lemma quotient_local_nilpotent {B : Type*} [CommRing B] [IsLocalRing B]
    {D2 : ℕ} (hD2 : 0 < D2) (hnt : Nontrivial (B ⧸ maximalIdeal B ^ D2)) :
    IsLocalRing (B ⧸ maximalIdeal B ^ D2) ∧
      ∀ (_ : IsLocalRing (B ⧸ maximalIdeal B ^ D2)),
        maximalIdeal (B ⧸ maximalIdeal B ^ D2) ^ D2 = ⊥ := by
  let 𝔪 := maximalIdeal B
  let Q := B ⧸ 𝔪 ^ D2
  let mkQ : B →+* Q := Ideal.Quotient.mk (𝔪 ^ D2)
  have hloc : IsLocalRing Q := by
    refine IsLocalRing.of_nonunits_add ?_
    intro x y hx hy hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hna : ¬ IsUnit a := fun hu => hx (hu.map mkQ)
    have hnb : ¬ IsUnit b := fun hu => hy (hu.map mkQ)
    have hab : a + b ∈ 𝔪 := Ideal.add_mem _ hna hnb
    obtain ⟨u, hu⟩ := hxy
    obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : Qˣ) : Q)
    have hc' : mkQ c = ((u⁻¹ : Qˣ) : Q) := hc
    have hu' : (u : Q) = mkQ (a + b) := by rw [map_add]; exact hu
    have hmul : mkQ ((a + b) * c) = 1 := by
      rw [map_mul, hc', ← hu', Units.mul_inv]
    have hdiff : 1 - (a + b) * c ∈ 𝔪 ^ D2 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hmul, sub_self]
    have h1m : (1 : B) ∈ 𝔪 := by
      have h1 : 1 - (a + b) * c ∈ 𝔪 := Ideal.pow_le_self (by omega) hdiff
      have h2 : (a + b) * c ∈ 𝔪 := Ideal.mul_mem_right c _ hab
      simpa using Ideal.add_mem _ h1 h2
    exact (IsLocalRing.mem_maximalIdeal (1 : B)).mp h1m isUnit_one
  refine ⟨hloc, fun _ => ?_⟩
  have hle : maximalIdeal Q ≤ 𝔪.map mkQ := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hna : ¬ IsUnit a := fun hu => hx (hu.map mkQ)
    exact Ideal.mem_map_of_mem mkQ hna
  have hpow_all : ∀ k : ℕ, maximalIdeal Q ^ k ≤ (𝔪.map mkQ) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ (maximalIdeal Q) k, pow_succ (𝔪.map mkQ) k]
      exact Ideal.mul_mono ih hle
  have hpow := hpow_all D2
  rw [← Ideal.map_pow] at hpow
  have hbot : (𝔪 ^ D2).map mkQ = ⊥ := by
    rw [eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact ha
  exact eq_bot_iff.mpr (hpow.trans (le_of_eq hbot))

/-- Given an abstract coefficient field `E`, section `hat : E → B`, and residue `resB : B →+* E`
modulo `maximalIdeal B ^ (2 * d + 1)`, conclude `S'.bracket fB gB ∈ maximalIdeal B`. -/
private theorem local_gabber_of_section {n : ℕ} {B : Type*} [CommRing B] [Algebra ℚ B]
    [IsLocalRing B] [IsNoetherianRing B]
    (S' : StarData n B) {M_P : Type*} [AddCommGroup M_P] [Module B M_P]
    [Module.Finite B M_P] [Nontrivial M_P]
    (D_P : FirstOrderDeform S' M_P) {d : ℕ}
    (hmd_ann : ∀ x ∈ maximalIdeal B ^ d, ∀ m : M_P, x • m = 0)
    (hmd2_kill : ∀ z ∈ maximalIdeal B ^ (2 * d + 1), ∀ x : D_P.Mtilde,
      (⟨z, 0⟩ : StarData.DualDeform S') • x = 0)
    {E : Type*} [Field E] [CharZero E] [Module E M_P]
    (hat : E → B) (resB : B →+* E)
    (hhat_zero : hat 0 = 0)
    (hhat_mul : ∀ c₁ c₂ : E, hat c₁ * hat c₂ - hat (c₁ * c₂) ∈ maximalIdeal B ^ (2 * d + 1))
    (hhat_sum : ∀ {ι : Type} (s : Finset ι) (u : ι → E),
      (∑ i ∈ s, hat (u i)) - hat (∑ i ∈ s, u i) ∈ maximalIdeal B ^ (2 * d + 1))
    (hresB_hat : ∀ c : E, resB (hat c) = c)
    (hresB_mem_m : ∀ b : B, b ∈ maximalIdeal B ↔ resB b = 0)
    (hsmulE_eq : ∀ (c : E) (m : M_P), c • m = hat c • m) :
    ∀ fB ∈ maximalIdeal B, ∀ gB ∈ maximalIdeal B, S'.bracket fB gB ∈ maximalIdeal B := by
  let 𝔪 := maximalIdeal B
  let V_B (r : ℕ) : Submodule B M_P := (𝔪 ^ r) • (⊤ : Submodule B M_P)
  let V_E (r : ℕ) : Submodule E M_P :=
    { carrier := (V_B r : Set M_P)
      add_mem' := fun ha hb => (V_B r).add_mem ha hb
      zero_mem' := (V_B r).zero_mem
      smul_mem' := fun c _ hx => by rw [hsmulE_eq]; exact (V_B r).smul_mem (hat c) hx }
  have hVE_eq (r : ℕ) (m : M_P) : m ∈ V_E r ↔ m ∈ (𝔪 ^ r) • (⊤ : Submodule B M_P) := Iff.rfl
  have hVE_0 : V_E 0 = ⊤ := by
    ext m
    change m ∈ V_B 0 ↔ m ∈ (⊤ : Submodule E M_P)
    simp [V_B]
  have hVE_d : V_E d = ⊥ := by
    ext m
    change m ∈ V_B d ↔ m = 0
    constructor
    · intro hm
      refine Submodule.smul_induction_on hm (fun x hx u _ => hmd_ann x hx u)
        (fun _ _ h₁ h₂ => by rw [h₁, h₂, add_zero])
    · rintro rfl; exact (V_B d).zero_mem
  have hVE_anti (r : ℕ) : V_E (r + 1) ≤ V_E r := fun _ hm =>
    Submodule.smul_mono_left (Ideal.pow_le_pow_right (Nat.le_succ r)) hm
  have : Module.Finite E M_P :=
    artinian_finite_over_field hat resB hresB_hat hresB_mem_m hsmulE_eq d V_E hVE_eq hVE_0 hVE_d
  exact fun fB hfB gB hgB => local_gabber_trace S' D_P d hmd2_kill hat resB hhat_zero hhat_mul
    hhat_sum hresB_hat hresB_mem_m hsmulE_eq V_E hVE_eq hVE_0 hVE_d hVE_anti fB gB hfB hgB

/-- **Local Artinian Gabber**:
For a Noetherian local `ℚ`-algebra `B` and a nontrivial finitely generated `B`-module `M_P`
annihilated by `maximalIdeal B ^ d` (`d > 0`) admitting a `FirstOrderDeform S' M_P`,
`maximalIdeal B` is closed under `S'.bracket`. -/
private theorem local_gabber_artinian {n : ℕ} {B : Type*} [CommRing B] [Algebra ℚ B]
    [IsLocalRing B] [IsNoetherianRing B]
    (S' : StarData n B) {M_P : Type*} [AddCommGroup M_P] [Module B M_P]
    [Module.Finite B M_P] [Nontrivial M_P]
    (D_P : FirstOrderDeform S' M_P) {d : ℕ} (hd_pos : 0 < d)
    (hmd_ann : ∀ x ∈ maximalIdeal B ^ d, ∀ m : M_P, x • m = 0) :
    ∀ fB ∈ maximalIdeal B, ∀ gB ∈ maximalIdeal B, S'.bracket fB gB ∈ maximalIdeal B := by
  classical
  let 𝔪 := maximalIdeal B
  let D2 : ℕ := 2 * d + 1
  have hmd2_kill : ∀ z ∈ 𝔪 ^ D2, ∀ x : D_P.Mtilde, (⟨z, 0⟩ : StarData.DualDeform S') • x = 0 := by
    intro z hz x
    have hpow : 𝔪 ^ D2 = 𝔪 ^ (d + 1) * 𝔪 ^ d := by
      rw [← pow_add]; congr 1; omega
    rw [hpow] at hz
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      have hdecomp : (⟨a * b, 0⟩ : StarData.DualDeform S') =
          ⟨a, 0⟩ * ⟨b, 0⟩ - ⟨S'.star1 a b, 0⟩ * S'.T := by
        rw [S'.mul_T]
        ext <;> simp
      rw [hdecomp, sub_smul, mul_smul, mul_smul, D_P.T_smul, D_P.smul_ι]
      have hbx0 : D_P.π ((⟨b, 0⟩ : StarData.DualDeform S') • x) = 0 := by
        rw [D_P.π_smul]; exact hmd_ann b hb _
      obtain ⟨m', hm'⟩ := (D_P.exact _).mp hbx0
      rw [← hm', D_P.smul_ι]
      have ha' : a ∈ 𝔪 ^ d := Ideal.pow_le_pow_right (Nat.le_succ d) ha
      have hstar_mem : S'.star1 a b ∈ 𝔪 ^ d := by
        refine Ideal.sum_mem _ fun i _ => ?_
        exact Ideal.mul_mem_right _ _ (deriv_pow_ideal (S'.dX i) 𝔪 d a ha)
      rw [hmd_ann a ha' m', hmd_ann (S'.star1 a b) hstar_mem (D_P.π x), map_zero, sub_self]
    · intro u v hu hv
      have hadd : (⟨u + v, 0⟩ : StarData.DualDeform S') = ⟨u, 0⟩ + ⟨v, 0⟩ := by ext <;> simp
      rw [hadd, add_smul, hu, hv, add_zero]
  let Q := B ⧸ 𝔪 ^ D2
  let mkQ : B →+* Q := Ideal.Quotient.mk (𝔪 ^ D2)
  have hQ_nt : Nontrivial Q := by
    refine Ideal.Quotient.nontrivial_iff.mpr ?_
    intro htop
    have h1 : (1 : B) ∈ 𝔪 ^ d :=
      Ideal.pow_le_pow_right (by omega : d ≤ D2) (htop ▸ Submodule.mem_top)
    obtain ⟨m₀, hm₀⟩ := exists_ne (0 : M_P)
    exact hm₀ (by simpa using hmd_ann 1 h1 m₀)
  have ⟨hQ_loc, hQ_nil_fn⟩ := quotient_local_nilpotent (B := B) (D2 := D2) (by omega) hQ_nt
  have hQ_nil : maximalIdeal Q ^ D2 = ⊥ := hQ_nil_fn hQ_loc
  obtain ⟨E, hE_inv, hE_surj⟩ := cohen_coefficient_field hQ_nil
  let instFieldE : Field E := subringField E hE_inv
  have : CharZero E := by
    refine ⟨fun a b hab => ?_⟩
    have hQ : (a : Q) = (b : Q) := congrArg Subtype.val hab
    have hq : (a : ℚ) = (b : ℚ) := by
      by_contra hne
      have hu : IsUnit (algebraMap ℚ Q ((a : ℚ) - (b : ℚ))) :=
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)).map (algebraMap ℚ Q)
      have hz : algebraMap ℚ Q ((a : ℚ) - (b : ℚ)) = 0 := by
        rw [map_sub, map_natCast, map_natCast, hQ, sub_self]
      rw [hz] at hu
      exact not_isUnit_zero hu
    exact Nat.cast_injective hq
  have hlift_ex (c : E) : ∃ b : B, mkQ b = c.val := Ideal.Quotient.mk_surjective c.val
  let hat : E → B := fun c => if c = 0 then 0 else if c = 1 then 1 else (hlift_ex c).choose
  have hhat_mkQ (c : E) : mkQ (hat c) = c.val := by
    by_cases h0 : c = 0
    · simp [hat, h0]
    · by_cases h1 : c = 1
      · simp [hat, h1]
      · simp [hat, h0, h1, (hlift_ex c).choose_spec]
  have hhat_zero : hat 0 = 0 := by simp [hat]
  have hhat_one : hat 1 = 1 := by simp [hat]
  have hhat_add (c₁ c₂ : E) : hat c₁ + hat c₂ - hat (c₁ + c₂) ∈ 𝔪 ^ D2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hhat_mkQ, hhat_mkQ, hhat_mkQ]
    simp
  have hhat_mul (c₁ c₂ : E) : hat c₁ * hat c₂ - hat (c₁ * c₂) ∈ 𝔪 ^ D2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hhat_mkQ, hhat_mkQ, hhat_mkQ]
    simp
  have hhat_sum {ι : Type} (s : Finset ι) (u : ι → E) :
      (∑ i ∈ s, hat (u i)) - hat (∑ i ∈ s, u i) ∈ 𝔪 ^ D2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change mkQ ((∑ i ∈ s, hat (u i)) - hat (∑ i ∈ s, u i)) = 0
    rw [map_sub, map_sum, hhat_mkQ]
    simp [hhat_mkQ]
  have hresQ_bij : Function.Bijective ((residue Q).comp E.subtype) := by
    constructor
    · exact ((residue Q).comp E.subtype).injective
    · intro y; obtain ⟨x, hx, hxy⟩ := hE_surj y; exact ⟨⟨x, hx⟩, hxy⟩
  let eResQ : E ≃+* ResidueField Q := RingEquiv.ofBijective _ hresQ_bij
  let resB : B →+* E := eResQ.symm.toRingHom.comp ((residue Q).comp mkQ)
  have hresB_hat (c : E) : resB (hat c) = c := by
    apply eResQ.injective
    change eResQ (eResQ.symm (residue Q (mkQ (hat c)))) = eResQ c
    rw [eResQ.apply_symm_apply, hhat_mkQ]
    rfl
  have hresB_mem_m (b : B) : b ∈ 𝔪 ↔ resB b = 0 := by
    have h1 : resB b = 0 ↔ residue Q (mkQ b) = 0 := by
      change eResQ.symm (residue Q (mkQ b)) = 0 ↔ residue Q (mkQ b) = 0
      exact eResQ.symm.map_eq_zero_iff
    rw [h1, ← RingHom.mem_ker, IsLocalRing.ker_residue]
    constructor
    · intro hb hu
      obtain ⟨u, hu⟩ := hu
      obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective ((u⁻¹ : Qˣ) : Q)
      have hc' : mkQ c = ((u⁻¹ : Qˣ) : Q) := hc
      have hmul : mkQ (b * c) = 1 := by rw [map_mul, hc', ← hu, Units.mul_inv]
      have hdiff : 1 - b * c ∈ 𝔪 ^ D2 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one, hmul, sub_self]
      have h1m : (1 : B) ∈ 𝔪 := by
        simpa using Ideal.add_mem _ (Ideal.pow_le_self (by omega) hdiff) (Ideal.mul_mem_right c _ hb)
      exact (IsLocalRing.mem_maximalIdeal (1 : B)).mp h1m isUnit_one
    · intro hnu hu
      exact hnu (hu.map mkQ)
  let modE : Module E M_P := sectionModule (𝔪 ^ D2) hat hhat_zero hhat_one hhat_add hhat_mul
    (fun z hz m => hmd_ann z (Ideal.pow_le_pow_right (by omega : d ≤ D2) hz) m)
  exact @local_gabber_of_section n B _ _ _ _ S' M_P _ _ _ _ D_P d hmd_ann hmd2_kill E instFieldE _
    modE hat resB hhat_zero hhat_mul hhat_sum hresB_hat hresB_mem_m (fun _ _ => rfl)

/-- **Noetherian Gabber's Theorem**:
For any Noetherian commutative `ℚ`-algebra `A`, any `StarData n A` on `A`, any finitely generated
`A`-module `M` admitting a `FirstOrderDeform S M`, and any minimal prime
`P ∈ (Module.annihilator A M).minimalPrimes`: `P` is closed under the Poisson bracket `S.bracket`. -/
theorem noetherian_gabber {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A] [IsNoetherianRing A]
    (S : StarData n A) {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (D : FirstOrderDeform S M) {P : Ideal A}
    (hP : P ∈ (Module.annihilator A M).minimalPrimes) :
    ∀ f ∈ P, ∀ g ∈ P, S.bracket f g ∈ P := by
  classical
  have : P.IsPrime := hP.1.1
  let B := Localization.AtPrime P
  let j := algebraMap A B
  let S' := S.locStarData P.primeCompl
  let M_P := LocalizedModule P.primeCompl M
  let D_P := D.localize P.primeCompl
  let 𝔪 := maximalIdeal B
  have hM_P_fg : Module.Finite B M_P := by
    obtain ⟨s, hs⟩ := (Module.finite_def (R := A) (M := M)).mp inferInstance
    rw [Module.finite_def]
    refine ⟨s.image (LocalizedModule.mkLinearMap P.primeCompl M), ?_⟩
    have hgen : ∀ m ∈ Submodule.span A (s : Set M),
        LocalizedModule.mkLinearMap P.primeCompl M m ∈
          Submodule.span B (s.image (LocalizedModule.mkLinearMap P.primeCompl M) : Set M_P) := by
      intro m hm
      induction hm using Submodule.span_induction with
      | mem u hu =>
        exact Submodule.subset_span (Finset.mem_image_of_mem _ hu)
      | zero => simp
      | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
      | smul a u _ hu =>
        have hsc : LocalizedModule.mkLinearMap P.primeCompl M (a • u) =
            j a • LocalizedModule.mkLinearMap P.primeCompl M u := by
          change LocalizedModule.mk (a • u) 1 = Localization.mk a 1 • LocalizedModule.mk u 1
          rw [LocalizedModule.mk_smul_mk, mul_one]
        rw [hsc]
        exact Submodule.smul_mem _ _ hu
    rw [eq_top_iff]
    intro x _
    induction x using LocalizedModule.induction_on with | h m t =>
    have hsmul : LocalizedModule.mk m t =
        Localization.mk 1 t • LocalizedModule.mkLinearMap P.primeCompl M m := by
      change LocalizedModule.mk m t = Localization.mk 1 t • LocalizedModule.mk m 1
      rw [LocalizedModule.mk_smul_mk, one_smul, mul_one]
    rw [hsmul]
    exact Submodule.smul_mem _ _ (hgen m (hs.symm ▸ Submodule.mem_top))
  have hM_P_nt : Nontrivial M_P := by
    obtain ⟨s, hs⟩ := (Module.finite_def (R := A) (M := M)).mp inferInstance
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hann (u : M) : ∃ t : P.primeCompl, t.val • u = 0 := by
      have h0 : LocalizedModule.mk u 1 = (0 : M_P) := Subsingleton.elim _ _
      rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h0
      obtain ⟨t, ht⟩ := h0
      exact ⟨t, by simpa [Submonoid.smul_def] using ht⟩
    choose tf htf using hann
    let tProd : P.primeCompl := ∏ u ∈ s, tf u
    have hkill : tProd.val ∈ Module.annihilator A M := by
      rw [Module.mem_annihilator]
      intro m
      have hm : m ∈ Submodule.span A (s : Set M) := hs.symm ▸ Submodule.mem_top
      induction hm using Submodule.span_induction with
      | mem u hu =>
        have hdvd : (tf u).val ∣ tProd.val := by
          have : tProd.val = ∏ v ∈ s, (tf v).val := map_prod (Submonoid.subtype P.primeCompl) tf s
          rw [this]
          exact Finset.dvd_prod_of_mem (fun v => (tf v).val) hu
        obtain ⟨c, hc⟩ := hdvd
        rw [hc, mul_comm, mul_smul, htf u, smul_zero]
      | zero => simp
      | add _ _ _ _ ha hb => rw [smul_add, ha, hb, add_zero]
      | smul a _ _ hu => rw [smul_comm, hu, smul_zero]
    exact tProd.property (hP.1.2 hkill)
  have hle_rad : 𝔪 ≤ ((Module.annihilator A M).map j).radical := by
    rw [Ideal.radical_eq_sInf, le_sInf_iff]
    rintro q ⟨hq_le, hq_prime⟩
    have hq_comap : q.comap j ∈ {I : Ideal A | I.IsPrime ∧ Module.annihilator A M ≤ I} := by
      refine ⟨hq_prime.comap j, ?_⟩
      rwa [Ideal.map_le_iff_le_comap] at hq_le
    have hq_le_P : q.comap j ≤ P :=
      ((IsLocalization.AtPrime.orderIsoOfPrime B P) ⟨q, hq_prime⟩).property.2
    have hP_eq : q.comap j = P := le_antisymm hq_le_P (hP.2 hq_comap hq_le_P)
    have hq_eq : q = 𝔪 := by
      have hmap : (q.comap j).map j = q := IsLocalization.map_under P.primeCompl B q
      rw [← hmap, hP_eq]
      exact (IsLocalization.AtPrime.map_eq_maximalIdeal P B)
    rw [hq_eq]
  have : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  obtain ⟨d₀, hd₀⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian 𝔪)
  let d : ℕ := d₀ + 1
  have hmd_ann : ∀ x ∈ 𝔪 ^ d, ∀ m : M_P, x • m = 0 := by
    intro x hx m
    have hx' : x ∈ (Module.annihilator A M).map j :=
      (Ideal.pow_le_pow_right (Nat.le_succ d₀)).trans hd₀ hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, ha, rfl⟩ := hy
      induction m using LocalizedModule.induction_on with | h u s =>
      change Localization.mk a 1 • LocalizedModule.mk u s = 0
      rw [LocalizedModule.mk_smul_mk, Module.mem_annihilator.mp ha u, LocalizedModule.zero_mk]
    | zero => simp
    | add u v _ _ hu hv => rw [add_smul, hu, hv, add_zero]
    | smul b u _ hu => rw [smul_eq_mul, mul_smul, hu, smul_zero]
  intro f hf g hg
  have hfB : j f ∈ 𝔪 := by
    change algebraMap A B f ∈ maximalIdeal B
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B]
    exact Ideal.mem_map_of_mem _ hf
  have hgB : j g ∈ 𝔪 := by
    change algebraMap A B g ∈ maximalIdeal B
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B]
    exact Ideal.mem_map_of_mem _ hg
  have hmem_m : j (S.bracket f g) ∈ 𝔪 := by
    rw [← S.locStarData_bracket P.primeCompl f g]
    exact local_gabber_artinian S' D_P (Nat.succ_pos d₀) hmd_ann (j f) hfB (j g) hgB
  have hcomap : 𝔪.comap j = P := by
    have hdisj : Disjoint (P.primeCompl : Set A) (P : Set A) := Set.disjoint_left.mpr fun _ hx => hx
    change (maximalIdeal B).under A = P
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P B]
    exact IsLocalization.under_map_of_isPrime_disjoint P.primeCompl B hP.1.1 hdisj
  rw [← hcomap]
  exact hmem_m

/-- **Noetherian Gabber's Theorem (Radical Form)**:
Under the hypotheses of `noetherian_gabber`, `(Module.annihilator A M).radical` is closed under
the Poisson bracket `S.bracket`. -/
theorem noetherian_gabber_radical {n : ℕ} {A : Type*} [CommRing A] [Algebra ℚ A] [IsNoetherianRing A]
    (S : StarData n A) {M : Type*} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (D : FirstOrderDeform S M) :
    ∀ f ∈ (Module.annihilator A M).radical, ∀ g ∈ (Module.annihilator A M).radical,
      S.bracket f g ∈ (Module.annihilator A M).radical := by
  intro f hf g hg
  rw [← Ideal.sInf_minimalPrimes] at hf hg ⊢
  rw [Submodule.mem_sInf] at hf hg ⊢
  intro P hP
  exact noetherian_gabber S D hP f (hf P hP) g (hg P hP)

end NoetherianGabber

end DualDeformSection

end Gromov.CurvedNonlinear.Frontier
end
