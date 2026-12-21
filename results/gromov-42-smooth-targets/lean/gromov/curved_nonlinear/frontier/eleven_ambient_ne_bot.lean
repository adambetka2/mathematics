module

public import gromov.curved_nonlinear.frontier.noetherian_gabber
public import gromov.curved_nonlinear.frontier.nullity_two_r2
public import gromov.curved_nonlinear.eleven.moving_m2
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/-! # Unconditional Nonvanishing of `Ambient.I 11 67`, Radical-Involutivity Reduction, & Global Frontier

Combines our self-contained Noetherian Gabber theorem (`noetherian_gabber_radical`),
minimal-prime involutivity (`minimal_prime_involutive`), the unconditional moving-branch
exclusion at `loss = 5` (`Eleven.exclude_loss5`), and the complete nullity-two `r ≥ 2` closure
(`nullity_two_r2`) to prove three landmark results on the Gromov Item 42 smooth-target frontier:

1. **Unconditional Nonvanishing of the Universal Curved Multiplier Ideal across `InLoss5Region`
   and at `11 → 67`** (`ambient_I_ne_bot_loss5`, `ambient_I_ne_bot_11_67`):
   `Ambient.I 11 67 ≠ ⊥` (and `Ambient.I n q ≠ ⊥` for all `(n, q) ∈ Eleven.InLoss5Region`).
   Previously, `Ambient.survives` only guaranteed `Ambient.I n q ≠ ⊥` for `q ≥ n + slots n - 1`
   (`q ≥ 76` at `n = 11`). Here we construct the formal Taylor embedding
     `taylorHom : Pol n q →+* MvPowerSeries (Fin n) (FractionRing (Pol n q))`
   into the **Noetherian** formal power series ring `S = Frac(Pol n q)[[x₁, …, xₙ]]`, package
   the subprincipal graded system `Vec_S ⧸ leading_S` into a `FirstOrderDeform` over the
   Noetherian ring `S[ξ₁, …, ξₙ]`, apply `noetherian_gabber_radical` to deduce Poisson closure of
   the pullback radical ideal `J₀ = (ann_S(M_S)).radical.comap φ_S`, and derive a contradiction
   from `Ambient.I n q = ⊥` via `minimal_prime_involutive` + `Eleven.exclude_loss5`.
   Geometrically, this proves that `11 → 67` admits nonzero universal curved differential
   multipliers (`⊥ < Ambient.I 11 67`), so the sole remaining obstruction to full `Case42 11 67`
   is whether every multiplier vanishes on the flat locus `zeroPrime 11 67`.

2. **Exact Reduction of `11 → 67` to Radical Poisson Closure of `Ambient.Graded.ann 11 67`**
   (`no_persistent_11_67_of_radical_involutive`, `dilation_lift_11_67_of_radical_involutive`,
   `case42_11_67_of_radical_involutive`, `nonlinear_case42_11_67_of_radical_involutive`):
   if `(Ambient.Graded.ann 11 67).radical` is closed under `Quadratic.poisson (horizontal 67)`,
   then `¬Coisotropic.Persistent 11 67`, `Dilation.Lift 11 67`, `Curved.Case42 11 67`, and
   `NonlinearCase42 11 67` all hold unconditionally.

3. **Sharp Global Reduction of Gromov's Conjecture 42** (`conjecture42_iff_remaining_frontier`):
   `Curved.Conjecture42` holds if and only if `Curved.Case42 n q` holds on
     `Remaining42Frontier n q := (n = 11 ∧ q = 67) ∨ (12 ≤ n ∧ slots n < q ∧ 3 * (q - slots n + 3) ≤ n)`.
   Every single nullity-two dimension pair in all of `ℕ × ℕ` except `(11, 67)` is unconditionally closed! -/

set_option autoImplicit false
noncomputable section

namespace Gromov.CurvedNonlinear.Frontier

open MvPolynomial LinearMap Module Gromov.Jets Gromov.Curved Gromov.Curved.Conormal
open Gromov.Curved.Conormal.Ambient Gromov.Curved.Conormal.Ambient.Graded
open Gromov.Curved.Conormal.Quadratic Gromov.Curved.Conormal.SymbolPair
open Gromov.CurvedNonlinear Gromov.CurvedNonlinear.Eleven

/-! ### 1. Formal Taylor Embedding `Pol n q →+* MvPowerSeries (Fin n) (FractionRing (Pol n q))` -/

section TaylorHom

def iterDList {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (α : Fin n →₀ ℕ) : List (Fin n) → R → R
  | [] => id
  | i :: l => fun f => iterDList D α l ((D i)^[α i] f)

private lemma iter_comm {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) (i j : Fin n) (k : ℕ) (f : R) :
    D i ((D j)^[k] f) = (D j)^[k] (D i f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hcomm i j f]

private lemma iter_add {R : Type} [CommRing R] [Algebra ℚ R] (d : Derivation ℚ R R)
    (k : ℕ) (f g : R) : d^[k] (f + g) = d^[k] f + d^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, map_add, ih]

private lemma iter_zero {R : Type} [CommRing R] [Algebra ℚ R] (d : Derivation ℚ R R) (k : ℕ) :
    d^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma iterDList_add {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (α : Fin n →₀ ℕ) (l : List (Fin n)) (f g : R) :
    iterDList D α l (f + g) = iterDList D α l f + iterDList D α l g := by
  induction l generalizing f g with
  | nil => rfl
  | cons j l ih =>
    simp only [iterDList, iter_add, ih]

private lemma iterDList_zero_fun {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (α : Fin n →₀ ℕ) (l : List (Fin n)) :
    iterDList D α l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => simp only [iterDList, iter_zero, ih]

private lemma iterDList_zero_idx {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (l : List (Fin n)) (f : R) :
    iterDList D 0 l f = f := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih => simp only [iterDList, FunLike.coe_zero, Pi.zero_apply, Function.iterate_zero,
      id_eq, ih]

private lemma iterDList_congr {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) {α β : Fin n →₀ ℕ} (l : List (Fin n))
    (h : ∀ j ∈ l, α j = β j) (f : R) :
    iterDList D α l f = iterDList D β l f := by
  induction l generalizing f with
  | nil => rfl
  | cons j l ih =>
    simp only [iterDList, h j List.mem_cons_self]
    exact ih (fun k hk => h k (List.mem_cons_of_mem j hk)) _

private lemma iterDList_add_single {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D)
    (l : List (Fin n)) (hnd : l.Nodup) {i : Fin n} (hi : i ∈ l) (α : Fin n →₀ ℕ) (f : R) :
    iterDList D (α + Finsupp.single i 1) l f = iterDList D α l (D i f) := by
  induction l generalizing f with
  | nil => cases hi
  | cons j l ih =>
    rw [List.nodup_cons] at hnd
    by_cases hji : j = i
    · subst hji
      simp only [iterDList, add_apply, Finsupp.single_eq_same, Function.iterate_succ_apply]
      exact iterDList_congr D l (fun k hk => by
        have hkj : k ≠ j := fun he => hnd.1 (he ▸ hk)
        simp [Finsupp.single_eq_of_ne hkj]) _
    · have hi' : i ∈ l := (List.mem_cons.mp hi).resolve_left (Ne.symm hji)
      simp only [iterDList, add_apply, Finsupp.single_eq_of_ne hji, add_zero]
      rw [ih hnd.2 hi', iter_comm hcomm i j (α j) f]

def iterD {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (α : Fin n →₀ ℕ) (f : R) : R :=
  iterDList D α (List.finRange n) f

private lemma iterD_add_single {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) (i : Fin n) (α : Fin n →₀ ℕ) (f : R) :
    iterD D (α + Finsupp.single i 1) f = iterD D α (D i f) :=
  iterDList_add_single hcomm (List.finRange n) (List.nodup_finRange n) (List.mem_finRange i) α f

private lemma iterD_zero {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (f : R) : iterD D 0 f = f :=
  iterDList_zero_idx D (List.finRange n) f

private lemma iterD_add {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (α : Fin n →₀ ℕ) (f g : R) :
    iterD D α (f + g) = iterD D α f + iterD D α g :=
  iterDList_add D α (List.finRange n) f g

private lemma iterD_zero_fun {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (α : Fin n →₀ ℕ) : iterD D α 0 = 0 :=
  iterDList_zero_fun D α (List.finRange n)

private lemma iterD_one_of_ne_zero {R : Type} [CommRing R] [Algebra ℚ R] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) {α : Fin n →₀ ℕ} (hα : α ≠ 0) :
    iterD D α 1 = 0 := by
  have hex : ∃ i : Fin n, α i ≠ 0 := by
    by_contra h
    push Not at h
    exact hα (Finsupp.ext h)
  obtain ⟨i, hi⟩ := hex
  let β : Fin n →₀ ℕ := α - Finsupp.single i 1
  have hα_eq : α = β + Finsupp.single i 1 := by
    ext j
    by_cases hji : j = i
    · subst hji; simp [β]; omega
    · simp [β, Finsupp.single_eq_of_ne hji]
  rw [hα_eq, iterD_add_single hcomm, Derivation.map_one_eq_zero, iterD_zero_fun]

private lemma factProd_ne_zero {n : ℕ} {K : Type} [Field K] [CharZero K] (α : Fin n →₀ ℕ) :
    (∏ j : Fin n, ((α j).factorial : K)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (α j))

private lemma factProd_add_single {n : ℕ} {K : Type} [Field K] (α : Fin n →₀ ℕ) (i : Fin n) :
    (∏ j : Fin n, (((α + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : K)) =
      ((α i : K) + 1) * (∏ j : Fin n, ((α j).factorial : K)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => ((α j).factorial : K)) (Finset.mem_univ i)]
  have hhead : (((α + Finsupp.single i 1 : Fin n →₀ ℕ) i).factorial : K) =
      ((α i : K) + 1) * ((α i).factorial : K) := by
    simp only [add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one]
  have hrest : ∏ j ∈ Finset.univ.erase i, (((α + Finsupp.single i 1 : Fin n →₀ ℕ) j).factorial : K) =
      ∏ j ∈ Finset.univ.erase i, ((α j).factorial : K) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    simp [add_apply, Finsupp.single_eq_of_ne hji]
  rw [hhead, hrest, mul_assoc]

/-- Underlying function of the formal Taylor series embedding
`R → MvPowerSeries (Fin n) K` along a commuting family `D` of derivations. -/
def taylorFun {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] {n : ℕ}
    (D : Fin n → Derivation ℚ R R) (ι : R →+* K) (f : R) : MvPowerSeries (Fin n) K :=
  fun α => ι (iterD D α f) / (∏ j : Fin n, ((α j).factorial : K))

lemma coeff_taylorFun {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {n : ℕ} (D : Fin n → Derivation ℚ R R) (ι : R →+* K) (f : R) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (taylorFun D ι f) =
      ι (iterD D α f) / (∏ j : Fin n, ((α j).factorial : K)) := rfl

lemma pderiv_taylorFun {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {n : ℕ} {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) (ι : R →+* K)
    (i : Fin n) (f : R) :
    MvPowerSeries.pderiv i (taylorFun D ι f) = taylorFun D ι (D i f) := by
  ext α
  rw [MvPowerSeries.coeff_pderiv, coeff_taylorFun, coeff_taylorFun,
    iterD_add_single hcomm i α f, factProd_add_single (K := K) α i]
  have h1 : ((α i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (α i)
  have h2 : (∏ j : Fin n, ((α j).factorial : K)) ≠ 0 := factProd_ne_zero α
  field_simp [h1, h2]

lemma constantCoeff_taylorFun {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K]
    {n : ℕ} (D : Fin n → Derivation ℚ R R) (ι : R →+* K) (f : R) :
    MvPowerSeries.constantCoeff (taylorFun D ι f) = ι f := by
  change MvPowerSeries.coeff 0 (taylorFun D ι f) = ι f
  rw [coeff_taylorFun, iterD_zero]
  simp

/-- Formal Taylor ring homomorphism `R →+* MvPowerSeries (Fin n) K` intertwining a commuting
family `D` of `ℚ`-derivations on `R` with the formal partial derivatives `MvPowerSeries.pderiv`. -/
def taylorHom {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) (ι : R →+* K) :
    R →+* MvPowerSeries (Fin n) K where
  toFun := taylorFun D ι
  map_one' := by
    ext α
    rw [coeff_taylorFun, MvPowerSeries.coeff_one]
    by_cases hα : α = 0
    · subst hα; rw [iterD_zero]; simp
    · simp [hα, iterD_one_of_ne_zero hcomm hα]
  map_zero' := by
    ext α
    simp [coeff_taylorFun, iterD_zero_fun]
  map_add' f g := by
    ext α
    rw [map_add, coeff_taylorFun, coeff_taylorFun, coeff_taylorFun, iterD_add, map_add, add_div]
  map_mul' f g := by
    have hdeg : ∀ m : ℕ, ∀ α : Fin n →₀ ℕ, (∑ j : Fin n, α j) = m →
        ∀ a b : R, MvPowerSeries.coeff α (taylorFun D ι (a * b)) =
          MvPowerSeries.coeff α (taylorFun D ι a * taylorFun D ι b) := by
      intro m
      induction m with
      | zero =>
        intro α hα a b
        have hα0 : α = 0 := by
          ext j
          rw [zero_apply]
          have hle : α j ≤ ∑ k : Fin n, α k :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
          omega
        subst hα0
        change MvPowerSeries.constantCoeff (taylorFun D ι (a * b)) =
          MvPowerSeries.constantCoeff (taylorFun D ι a * taylorFun D ι b)
        rw [map_mul, constantCoeff_taylorFun, constantCoeff_taylorFun, constantCoeff_taylorFun,
          map_mul]
      | succ m ih =>
        intro α hα a b
        have hex : ∃ i : Fin n, α i ≠ 0 := by
          by_contra h
          push Not at h
          have h0 : ∑ j : Fin n, α j = 0 := Finset.sum_eq_zero fun j _ => h j
          omega
        obtain ⟨i, hi⟩ := hex
        let β : Fin n →₀ ℕ := α - Finsupp.single i 1
        have hα_eq : α = β + Finsupp.single i 1 := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [β]; omega
          · simp [β, Finsupp.single_eq_of_ne hji]
        have hβ_deg : ∑ j : Fin n, β j = m := by
          have hsum : ∑ j : Fin n, α j = (∑ j : Fin n, β j) + 1 := by
            rw [hα_eq]
            simp only [add_apply, Finset.sum_add_distrib]
            congr 1
            rw [Finset.sum_eq_single i]
            · simp
            · intro j _ hji; simp [Finsupp.single_eq_of_ne hji]
            · intro h; exact (h (Finset.mem_univ i)).elim
          omega
        have hne : ((β i : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (β i)
        apply mul_right_cancel₀ hne
        rw [hα_eq, ← MvPowerSeries.coeff_pderiv (i := i), ← MvPowerSeries.coeff_pderiv (i := i)]
        rw [pderiv_taylorFun hcomm ι i (a * b), Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul,
          pderiv_taylorFun hcomm ι i a, pderiv_taylorFun hcomm ι i b]
        have hadd : ∀ u v : R, taylorFun D ι (u + v) = taylorFun D ι u + taylorFun D ι v := by
          intro u v; ext γ
          rw [map_add, coeff_taylorFun, coeff_taylorFun, coeff_taylorFun, iterD_add, map_add, add_div]
        rw [hadd, map_add, map_add, ih β hβ_deg a (D i b), ih β hβ_deg b (D i a),
          mul_comm (taylorFun D ι b)]
    ext α
    exact hdeg (∑ j : Fin n, α j) α rfl f g

lemma pderiv_taylorHom {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) (ι : R →+* K) (i : Fin n) (f : R) :
    MvPowerSeries.pderiv i (taylorHom hcomm ι f) = taylorHom hcomm ι (D i f) :=
  pderiv_taylorFun hcomm ι i f

lemma constantCoeff_taylorHom {R K : Type} [CommRing R] [Algebra ℚ R] [Field K] [CharZero K] {n : ℕ}
    {D : Fin n → Derivation ℚ R R} (hcomm : Commutes D) (ι : R →+* K) (f : R) :
    MvPowerSeries.constantCoeff (taylorHom hcomm ι f) = ι f :=
  constantCoeff_taylorFun D ι f

end TaylorHom

/-! ### 2. General First-Order Deformation for the Graded Module `VecS ⧸ leadingS` -/

section GeneralGradedDeform

abbrev RowS (n : ℕ) (S : Type) [CommRing S] := Universal.Slot n →₀ S
abbrev SymbS (n : ℕ) (S : Type) [CommRing S] := MvPolynomial (Fin n) S
abbrev VecS (n : ℕ) (S : Type) [CommRing S] := SymSlot n → SymbS n S

variable {n q : ℕ} {S : Type} [CommRing S] [Algebra ℚ S]

/-- Horizontal prolongation operator `nextS D i` on `RowS n S`. -/
def nextS (D : Fin n → Derivation ℚ S S) (i : Fin n) : RowS n S →+ RowS n S :=
  Finsupp.mapRange.addMonoidHom (D i).toLinearMap.toAddMonoidHom +
    Finsupp.mapDomain.addMonoidHom (Universal.inc i)

lemma nextS_apply (D : Fin n → Derivation ℚ S S) (i : Fin n) (w : RowS n S) :
    nextS D i w = Finsupp.mapRange (D i) (map_zero _) w +
      Finsupp.mapDomain (Universal.inc i) w := rfl

lemma nextS_product (D : Fin n → Derivation ℚ S S) (i : Fin n) (c : S) (w : RowS n S) :
    nextS D i (c • w) = D i c • w + c • nextS D i w := by
  rw [nextS_apply, nextS_apply, Finsupp.mapDomain_smul, smul_add, ← add_assoc]
  congr 1
  apply Finsupp.ext
  intro s
  simp only [Finsupp.mapRange_apply, smul_apply, add_apply, smul_eq_mul, Derivation.leibniz]
  rw [add_comm, mul_comm (w s)]

lemma nextS_step (D : Fin n → Derivation ℚ S S) (i : Fin n) (w : RowS n S)
    (s : SymSlot n) (a : MI n) :
    nextS D i w (s, a + unitMI i) = D i (w (s, a + unitMI i)) + w (s, a) := by
  rw [nextS_apply, add_apply, Finsupp.mapRange_apply]
  exact congrArg (_ + ·) (Finsupp.mapDomain_apply_of_injective (inc_inj i) w (s, a))

lemma nextS_fixed (D : Fin n → Derivation ℚ S S) (i : Fin n) (w : RowS n S)
    (s : SymSlot n) (a : MI n) (ha : a i = 0) :
    nextS D i w (s, a) = D i (w (s, a)) := by
  have hn : (s, a) ∉ Set.range (Universal.inc i) := by
    rintro ⟨⟨t, b⟩, hh⟩
    have := congrFun (congrArg Prod.snd hh) i
    simp [Universal.inc, unitMI, ha] at this
  rw [nextS_apply, add_apply, Finsupp.mapRange_apply,
    Finsupp.mapDomain_of_notMem_range _ _ hn, add_zero]

/-- Iterated prolongation along a word `l : List (Fin n)`. -/
def wordDS (D : Fin n → Derivation ℚ S S) : List (Fin n) → RowS n S →+ RowS n S
  | [] => AddMonoidHom.id _
  | i :: l => (wordDS D l).comp (nextS D i)

lemma wordDS_append (D : Fin n → Derivation ℚ S S) (i : Fin n) (l : List (Fin n)) (w : RowS n S) :
    nextS D i (wordDS D l w) = wordDS D (l ++ [i]) w := by
  induction l generalizing w with
  | nil => rfl
  | cons j l ih => exact ih (nextS D j w)

/-- Differential consequences of `F : Fin q → RowS n S` over `S`. -/
def equationsS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) : Submodule S (RowS n S) :=
  Submodule.span S {w | ∃ r l, w = wordDS D l (F r)}

lemma wordDS_mem (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S)
    (r : Fin q) (l : List (Fin n)) : wordDS D l (F r) ∈ equationsS D F :=
  Submodule.subset_span ⟨r, l, rfl⟩

lemma equationsS_closed (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S)
    (i : Fin n) {w : RowS n S} (hw : w ∈ equationsS D F) :
    nextS D i w ∈ equationsS D F := by
  unfold equationsS at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, l, rfl⟩ := h
    rw [wordDS_append]
    exact wordDS_mem D F r _
  | zero => simp
  | add _ _ _ _ hv hw => rw [map_add]; exact (equationsS D F).add_mem hv hw
  | smul a _ hv ih =>
    rw [nextS_product]
    exact (equationsS D F).add_mem ((equationsS D F).smul_mem _ hv) ((equationsS D F).smul_mem _ ih)

/-- Two-order matching predicate `LayerS`, `PairS`, `LeadS`, `FirstS` over arbitrary `S`. -/
def LayerS (w : RowS n S) (u v : VecS n S) (d : ℕ) : Prop :=
  ∀ (s : SymSlot n) (a : MI n), d ≤ deg a + 1 → w (s, a) =
    if deg a = d then (u s).coeff (idx a)
    else if deg a + 1 = d then (v s).coeff (idx a) else 0

def PairS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) (u v : VecS n S) : Prop :=
  ∀ d : ℕ, ∃ w ∈ equationsS D F, LayerS w u v d

def LeadS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) (u : VecS n S) : Prop :=
  ∃ v, PairS D F u v

def FirstS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) (u : VecS n S) : Prop :=
  ∀ d : ℕ, ∃ w ∈ equationsS D F, ∀ (s : SymSlot n) (a : MI n), d ≤ deg a →
    w (s, a) = if deg a = d then (u s).coeff (idx a) else 0

def rateS (D : Fin n → Derivation ℚ S S) (i : Fin n) (u : VecS n S) : VecS n S :=
  fun s => dx (D i) (u s)

def crossS (D : Fin n → Derivation ℚ S S) (f : SymbS n S) (u : VecS n S) : VecS n S :=
  ∑ i : Fin n, pderiv i f • rateS D i u

lemma pairS_zero (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) :
    PairS D F (0 : VecS n S) 0 :=
  fun _ => ⟨0, Submodule.zero_mem _, fun _ _ _ => by simp⟩

lemma pairS_add {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S}
    {u v u' v' : VecS n S} (h : PairS D F u v) (g : PairS D F u' v') :
    PairS D F (u + u') (v + v') := by
  intro d
  obtain ⟨x, hx, he⟩ := h d
  obtain ⟨y, hy, hf⟩ := g d
  refine ⟨x + y, Submodule.add_mem _ hx hy, fun s a ha => ?_⟩
  rw [add_apply, he _ _ ha, hf _ _ ha]
  split_ifs <;> simp

lemma pairS_const {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S}
    {u v : VecS n S} (h : PairS D F u v) (r : S) :
    PairS D F ((C r : SymbS n S) • u) ((C r : SymbS n S) • v) := by
  intro d
  obtain ⟨x, hx, he⟩ := h d
  refine ⟨r • x, Submodule.smul_mem _ r hx, fun s a ha => ?_⟩
  rw [smul_apply, he _ _ ha]
  split_ifs <;> simp [smul_eq_mul]

lemma pairS_axis {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S}
    {u v : VecS n S} (h : PairS D F u v) (i : Fin n) :
    PairS D F ((X i : SymbS n S) • u) ((X i : SymbS n S) • v + rateS D i u) := by
  rintro (_ | d)
  · refine ⟨0, Submodule.zero_mem _, fun s a _ => ?_⟩
    by_cases he : deg a = 0
    · have h0 : a i = 0 := Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := a)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans he.le)
      simp [he, smul_eq_mul, coeff_X_mul', h0]
    · simp [he]
  · obtain ⟨w, hw, hl⟩ := h d
    refine ⟨nextS D i w, equationsS_closed D F i hw, fun s a ha => ?_⟩
    have he : d ≤ deg a := by omega
    by_cases hz : a i = 0
    · rw [nextS_fixed D i w s a hz, hl s a (by omega)]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, coeff_X_mul', Finsupp.mem_support_iff,
        idx_val, hz, ne_eq, not_true_eq_false, ite_false, AddMonoidAlgebra.coeff_add, add_apply,
        zero_add, rateS, dx_coeff]
      split_ifs <;> first | omega | simp
    · obtain ⟨b, rfl⟩ := pred_idx a i hz
      rw [deg_step] at he
      rw [nextS_step D i w s b, hl s _ (by rw [deg_step]; omega), hl s _ (by omega)]
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, idx_add, idx_unit,
        AddMonoidAlgebra.coeff_add, add_apply, rateS, dx_coeff, mul_comm (X i : SymbS n S),
        coeff_mul_X, deg_step]
      split_ifs <;> first | omega | simp [add_comm]

lemma crossS_axis (D : Fin n → Derivation ℚ S S) (i : Fin n) (f : SymbS n S)
    (u : VecS n S) :
    crossS D (f * X i) u = crossS D f ((X i : SymbS n S) • u) + f • rateS D i u := by
  funext s
  simp only [crossS, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rateS,
    dx_mul, dx_X, zero_mul, zero_add, pderiv_mul, pderiv_X, add_mul, Finset.sum_add_distrib]
  simp [Pi.single_apply, ite_mul, mul_ite, mul_assoc, mul_left_comm, mul_comm]

lemma pairS_apply {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S}
    {u v : VecS n S} (h : PairS D F u v) (f : SymbS n S) :
    PairS D F (f • u) (f • v + crossS D f u) := by
  induction f using MvPolynomial.induction_on generalizing u v with
  | C a => simpa [crossS] using pairS_const h a
  | add f g hf hg =>
    have hh : crossS D (f + g) u = crossS D f u + crossS D g u := by
      simp only [crossS, map_add, add_smul, Finset.sum_add_distrib]
    rw [add_smul, add_smul, hh, add_add_add_comm]
    exact pairS_add (hf h) (hg h)
  | mul_X f i hf =>
    rw [mul_smul, mul_smul, crossS_axis, add_comm (crossS D _ _), ← add_assoc, ← smul_add]
    exact hf (pairS_axis h i)

lemma leadS_first {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S} {u : VecS n S}
    (h : LeadS D F u) : FirstS D F u := by
  obtain ⟨v, hv⟩ := h
  intro d
  obtain ⟨w, hw, he⟩ := hv d
  exact ⟨w, hw, fun s a ha => by rw [he s a (by omega), ite_eq_right (by omega : deg a + 1 ≠ d)]⟩

omit [Algebra ℚ S] in
lemma bound_supportS (u : VecS n S) :
    ∃ b : ℕ, ∀ d > b, ∀ s a, deg a = d → (u s).coeff (idx a) = 0 := by
  let L := (Finset.univ : Finset (SymSlot n)).biUnion fun s => (u s).support
  let h := fun t : Pow n => deg (fun i => t i)
  refine ⟨L.sup h, fun d hd s a ha => ?_⟩
  by_contra hn
  have hh : idx a ∈ L := Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, mem_support_iff.mpr hn⟩
  have he : h (idx a) ≤ L.sup h := Finset.le_sup (f := h) hh
  simp only [h, idx_val, ha] at he
  exact (not_le_of_gt hd) he

omit [Algebra ℚ S] in
lemma finite_rowsS (w : ℕ → RowS n S) (b : ℕ) :
    ∃ v : VecS n S, ∀ s a, (v s).coeff (idx a) =
      if deg a + 1 ≤ b then w (deg a + 1) (s, a) else 0 := by
  classical
  let T := ((Finset.range (b + 1)).biUnion fun j => (w j).support).image Prod.snd
  let f := fun s a => if deg a + 1 ≤ b then w (deg a + 1) (s, a) else 0
  refine ⟨fun s => ∑ a ∈ T, monomial (idx a) (f s a), fun s a => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single a]
  · simp [f]
  · intro j _ hj; simp [coeff_monomial, idx_inj.ne hj.symm]
  · intro ha
    by_contra hn
    obtain ⟨h, h'⟩ : deg a + 1 ≤ b ∧ w (deg a + 1) (s, a) ≠ 0 := by
      by_cases hh : deg a + 1 ≤ b <;> simp [f, hh] at hn ⊢
      · exact hn.2
      · omega
    exact ha (Finset.mem_image.mpr ⟨(s, a), Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_range.mpr (by omega), Finsupp.mem_support_iff.mpr h'⟩, rfl⟩)

lemma firstS_lead {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S} {u : VecS n S}
    (h : FirstS D F u) : LeadS D F u := by
  choose w hw he using h
  obtain ⟨b, hb⟩ := bound_supportS u
  obtain ⟨v, hv⟩ := finite_rowsS w b
  refine ⟨v, fun d => ?_⟩
  by_cases hd : d ≤ b
  · refine ⟨w d, hw d, fun s a ha => ?_⟩
    by_cases h1 : deg a + 1 = d
    · rw [ite_eq_right (by omega : deg a ≠ d), ite_eq_left h1, hv, h1, ite_eq_left hd]
    · rw [he d s a (by omega), ite_eq_right h1]
  · refine ⟨0, Submodule.zero_mem _, fun s a ha => ?_⟩
    rw [hv, ite_eq_right (by omega : ¬ deg a + 1 ≤ b)]
    split_ifs with he
    · exact (hb d (by omega) s a he).symm
    · rfl
    · rfl

lemma pairS_drop {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S} {u : VecS n S}
    (h : PairS D F 0 u) : LeadS D F u := by
  apply firstS_lead
  intro d
  obtain ⟨w, hw, he⟩ := h (d + 1)
  exact ⟨w, hw, fun s a ha => by rw [he s a (by omega)]; split_ifs <;> first | omega | simp⟩

lemma leadS_pair_zero {D : Fin n → Derivation ℚ S S} {F : Fin q → RowS n S} {u : VecS n S}
    (h : LeadS D F u) : PairS D F 0 u := by
  have hf := leadS_first h
  rintro (_ | d)
  · refine ⟨0, Submodule.zero_mem _, fun s a _ => ?_⟩
    rw [ite_eq_right (Nat.succ_ne_zero (deg a))]
    split_ifs <;> simp
  · obtain ⟨w, hw, he⟩ := hf d
    refine ⟨w, hw, fun s a ha => ?_⟩
    rw [he s a (by omega)]
    split_ifs <;> first | omega | simp

/-- Leading-symbol submodule `leadingS D F : Submodule (SymbS n S) (VecS n S)`. -/
def leadingS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) :
    Submodule (SymbS n S) (VecS n S) where
  carrier := {u | LeadS D F u}
  zero_mem' := ⟨0, pairS_zero D F⟩
  add_mem' := by rintro u v ⟨_, h⟩ ⟨_, g⟩; exact ⟨_, pairS_add h g⟩
  smul_mem' := by rintro f u ⟨_, h⟩; exact ⟨_, pairS_apply h f⟩

/-- `StarData` on `SymbS n S = MvPolynomial (Fin n) S` with `dX i = ∂/∂ξ_i` and `dR i = dx (D i)`. -/
def starDataS (D : Fin n → Derivation ℚ S S) : StarData n (SymbS n S) where
  dX := fun i => (MvPolynomial.pderiv i).restrictScalars ℚ
  dR := fun i => Slice.lift (D i)

lemma starDataS_bracket (D : Fin n → Derivation ℚ S S) (f g : SymbS n S) :
    (starDataS D).bracket f g = Conormal.poisson D f g := by
  simp only [StarData.bracket, StarData.star1, starDataS, Derivation.restrictScalars_apply,
    Conormal.poisson, Finset.sum_sub_distrib]
  rfl

lemma crossS_smul (D : Fin n → Derivation ℚ S S) (f g : SymbS n S) (u : VecS n S) :
    crossS D f (g • u) = (starDataS D).star1 f g • u + g • crossS D f u := by
  funext s
  simp only [crossS, StarData.star1, starDataS, Derivation.restrictScalars_apply,
    Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rateS, dx_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change pderiv i f * (dx (D i) g * u s + g * dx (D i) (u s)) =
    pderiv i f * dx (D i) g * u s + g * (pderiv i f * dx (D i) (u s))
  ring

lemma crossS_mul (D : Fin n → Derivation ℚ S S) (f g : SymbS n S) (u : VecS n S) :
    crossS D (f * g) u = f • crossS D g u + g • crossS D f u := by
  funext s
  simp only [crossS, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    pderiv_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Dedicated product type for `(u, v) : VecS n S × VecS n S` carrying the
`DualDeform (starDataS D)`-module action `⟨f, g⟩ • ⟨u, v⟩ = ⟨f • u, f • v + g • u + crossS D f u⟩`. -/
structure PairVec (n : ℕ) (S : Type) [CommRing S] where
  fst : VecS n S
  snd : VecS n S

namespace PairVec

omit [Algebra ℚ S] in
lemma mk_eq {p q : PairVec n S} (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; simp_all

instance : Zero (PairVec n S) := ⟨⟨0, 0⟩⟩
instance : Add (PairVec n S) := ⟨fun p q => ⟨p.fst + q.fst, p.snd + q.snd⟩⟩
instance : Neg (PairVec n S) := ⟨fun p => ⟨-p.fst, -p.snd⟩⟩
instance : Sub (PairVec n S) := ⟨fun p q => ⟨p.fst - q.fst, p.snd - q.snd⟩⟩

instance : AddCommGroup (PairVec n S) where
  add_assoc _ _ _ := mk_eq (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := mk_eq (zero_add _) (zero_add _)
  add_zero _ := mk_eq (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := mk_eq (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := mk_eq (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := mk_eq (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

omit [Algebra ℚ S] in
@[simp] lemma add_fst (p q : PairVec n S) : (p + q).fst = p.fst + q.fst := rfl
omit [Algebra ℚ S] in
@[simp] lemma add_snd (p q : PairVec n S) : (p + q).snd = p.snd + q.snd := rfl
omit [Algebra ℚ S] in
@[simp] lemma zero_fst : (0 : PairVec n S).fst = 0 := rfl
omit [Algebra ℚ S] in
@[simp] lemma zero_snd : (0 : PairVec n S).snd = 0 := rfl
omit [Algebra ℚ S] in
@[simp] lemma neg_fst (p : PairVec n S) : (-p).fst = -p.fst := rfl
omit [Algebra ℚ S] in
@[simp] lemma neg_snd (p : PairVec n S) : (-p).snd = -p.snd := rfl
omit [Algebra ℚ S] in
@[simp] lemma sub_fst (p q : PairVec n S) : (p - q).fst = p.fst - q.fst := rfl
omit [Algebra ℚ S] in
@[simp] lemma sub_snd (p q : PairVec n S) : (p - q).snd = p.snd - q.snd := rfl

end PairVec

lemma crossS_zero_left (D : Fin n → Derivation ℚ S S) (u : VecS n S) :
    crossS D 0 u = 0 := by
  funext s; simp [crossS]

lemma crossS_one_left (D : Fin n → Derivation ℚ S S) (u : VecS n S) :
    crossS D 1 u = 0 := by
  funext s; simp [crossS]

lemma crossS_zero_right (D : Fin n → Derivation ℚ S S) (f : SymbS n S) :
    crossS D f 0 = 0 := by
  funext s; simp [crossS, rateS, dx_zero]

lemma crossS_add_left (D : Fin n → Derivation ℚ S S) (f g : SymbS n S) (u : VecS n S) :
    crossS D (f + g) u = crossS D f u + crossS D g u := by
  simp only [crossS, map_add, add_smul, Finset.sum_add_distrib]

lemma crossS_add_right (D : Fin n → Derivation ℚ S S) (f : SymbS n S) (u v : VecS n S) :
    crossS D f (u + v) = crossS D f u + crossS D f v := by
  funext s
  simp only [crossS, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, rateS, dx_add, smul_add,
    Finset.sum_add_distrib]

/-- Explicit `DualDeform (starDataS D)`-module structure on `PairVec n S`. -/
@[instance_reducible]
def pairVecModule (D : Fin n → Derivation ℚ S S) :
    Module (StarData.DualDeform (starDataS D)) (PairVec n S) where
  smul a p := ⟨a.fst • p.fst, a.fst • p.snd + a.snd • p.fst + crossS D a.fst p.fst⟩
  one_smul p := PairVec.mk_eq (one_smul _ _) (by
    change (1 : SymbS n S) • p.snd + (0 : SymbS n S) • p.fst + crossS D 1 p.fst = p.snd
    simp [crossS_one_left])
  mul_smul a b p := PairVec.mk_eq (mul_smul _ _ _) (by
    change (a.fst * b.fst) • p.snd +
        (a.fst * b.snd + a.snd * b.fst + (starDataS D).star1 a.fst b.fst) • p.fst +
        crossS D (a.fst * b.fst) p.fst =
      a.fst • (b.fst • p.snd + b.snd • p.fst + crossS D b.fst p.fst) +
        a.snd • (b.fst • p.fst) + crossS D a.fst (b.fst • p.fst)
    rw [crossS_mul, crossS_smul, smul_add, smul_add, add_smul, add_smul, mul_smul, mul_smul,
      mul_smul]
    abel)
  smul_zero a := PairVec.mk_eq (smul_zero _) (by
    change a.fst • (0 : VecS n S) + a.snd • 0 + crossS D a.fst 0 = 0
    simp [crossS_zero_right])
  smul_add a p q := PairVec.mk_eq (smul_add _ _ _) (by
    change a.fst • (p.snd + q.snd) + a.snd • (p.fst + q.fst) + crossS D a.fst (p.fst + q.fst) =
      (a.fst • p.snd + a.snd • p.fst + crossS D a.fst p.fst) +
        (a.fst • q.snd + a.snd • q.fst + crossS D a.fst q.fst)
    rw [crossS_add_right, smul_add, smul_add]; abel)
  add_smul a b p := PairVec.mk_eq (add_smul _ _ _) (by
    change (a.fst + b.fst) • p.snd + (a.snd + b.snd) • p.fst + crossS D (a.fst + b.fst) p.fst =
      (a.fst • p.snd + a.snd • p.fst + crossS D a.fst p.fst) +
        (b.fst • p.snd + b.snd • p.fst + crossS D b.fst p.fst)
    rw [crossS_add_left, add_smul, add_smul]; abel)
  zero_smul p := PairVec.mk_eq (zero_smul _ _) (by
    change (0 : SymbS n S) • p.snd + (0 : SymbS n S) • p.fst + crossS D 0 p.fst = 0
    simp [crossS_zero_left])

/-- The `DualDeform (starDataS D)`-submodule of `PairVec n S` cut out by `PairS D F`. -/
def pairSubS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) :
    @Submodule (StarData.DualDeform (starDataS D)) (PairVec n S) _ _ (pairVecModule D) := by
  let _instPV : Module (StarData.DualDeform (starDataS D)) (PairVec n S) := pairVecModule D
  exact
    { carrier := {p | PairS D F p.fst p.snd}
      zero_mem' := pairS_zero D F
      add_mem' := fun hp hq => pairS_add hp hq
      smul_mem' := by
        intro a p hp
        have h1 : PairS D F (a.fst • p.fst) (a.fst • p.snd + crossS D a.fst p.fst) :=
          pairS_apply hp a.fst
        have h2 : PairS D F 0 (a.snd • p.fst) := by
          apply leadS_pair_zero
          exact (leadingS D F).smul_mem a.snd ⟨p.snd, hp⟩
        have h12 := pairS_add h1 h2
        have hfst : a.fst • p.fst + 0 = a.fst • p.fst := add_zero _
        have hsnd : a.fst • p.snd + crossS D a.fst p.fst + a.snd • p.fst =
            a.fst • p.snd + a.snd • p.fst + crossS D a.fst p.fst := by abel
        change PairS D F (a.fst • p.fst) (a.fst • p.snd + a.snd • p.fst + crossS D a.fst p.fst)
        rwa [hfst, hsnd] at h12 }

/-- **Canonical First-Order Deformation of `VecS n S ⧸ leadingS D F`**:
Packages `PairVec n S ⧸ pairSubS D F` into `FirstOrderDeform (starDataS D) (VecS n S ⧸ leadingS D F)`. -/
def firstOrderDeformS (D : Fin n → Derivation ℚ S S) (F : Fin q → RowS n S) :
    FirstOrderDeform (starDataS D) (VecS n S ⧸ leadingS D F) := by
  let _instPV : Module (StarData.DualDeform (starDataS D)) (PairVec n S) := pairVecModule D
  let Psub := pairSubS D F
  let Mt := PairVec n S ⧸ Psub
  let M := VecS n S ⧸ leadingS D F
  let mkM : VecS n S →+ M := (Submodule.mkQ (leadingS D F)).toAddMonoidHom
  let mkMt : PairVec n S →+ Mt := (Submodule.mkQ Psub).toAddMonoidHom
  have hmemP (p : PairVec n S) : p ∈ Psub ↔ PairS D F p.fst p.snd := Iff.rfl
  let ι_hom : M →+ Mt :=
    QuotientAddGroup.lift (leadingS D F).toAddSubgroup
      { toFun := fun u => mkMt ⟨0, u⟩
        map_zero' := by simp [mkMt]; rfl
        map_add' := fun u v => by
          have : (⟨0, u + v⟩ : PairVec n S) = ⟨0, u⟩ + ⟨0, v⟩ :=
            PairVec.mk_eq (by simp) (by simp)
          rw [this, map_add] }
      (fun u hu => by
        change Submodule.Quotient.mk (⟨0, u⟩ : PairVec n S) = 0
        rw [Submodule.Quotient.mk_eq_zero, hmemP]
        exact leadS_pair_zero hu)
  let π_hom : Mt →+ M :=
    QuotientAddGroup.lift Psub.toAddSubgroup
      { toFun := fun p => mkM p.fst
        map_zero' := by simp [mkM]
        map_add' := fun p q => by simp [mkM] }
      (fun p hp => by
        change Submodule.Quotient.mk p.fst = 0
        rw [Submodule.Quotient.mk_eq_zero]
        exact ⟨p.snd, hp⟩)
  have hι_mk (u : VecS n S) : ι_hom (Submodule.Quotient.mk u) = Submodule.Quotient.mk ⟨0, u⟩ := rfl
  have hπ_mk (p : PairVec n S) : π_hom (Submodule.Quotient.mk p) = Submodule.Quotient.mk p.fst := rfl
  refine
    { Mtilde := Mt
      ι := ι_hom
      π := π_hom
      ι_inj := by
        intro x₁ x₂ h
        obtain ⟨u₁, rfl⟩ := Submodule.Quotient.mk_surjective _ x₁
        obtain ⟨u₂, rfl⟩ := Submodule.Quotient.mk_surjective _ x₂
        rw [hι_mk, hι_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_eq_zero] at h
        rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
        have h0 : (⟨0, u₁⟩ - ⟨0, u₂⟩ : PairVec n S) = ⟨0, u₁ - u₂⟩ :=
          PairVec.mk_eq (by simp) (by simp)
        rw [h0, hmemP] at h
        exact pairS_drop h
      π_surj := by
        intro y
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        exact ⟨Submodule.Quotient.mk ⟨u, 0⟩, rfl⟩
      exact := by
        intro z
        obtain ⟨⟨u, v⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [hπ_mk, Submodule.Quotient.mk_eq_zero]
        constructor
        · rintro ⟨v', hv'⟩
          refine ⟨Submodule.Quotient.mk (v - v'), ?_⟩
          rw [hι_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
          have hsub : (⟨0, v - v'⟩ - ⟨u, v⟩ : PairVec n S) = -⟨u, v'⟩ :=
            PairVec.mk_eq (by simp) (by simp)
          rw [hsub]
          exact Psub.neg_mem ((hmemP ⟨u, v'⟩).mpr hv')
        · rintro ⟨y, hy⟩
          obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
          rw [hι_mk, ← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero] at hy
          have hsub : (⟨0, w⟩ - ⟨u, v⟩ : PairVec n S) = ⟨-u, w - v⟩ :=
            PairVec.mk_eq (by simp) (by simp)
          rw [hsub] at hy
          have hneg : PairS D F u (v - w) := by
            have h' := Psub.neg_mem hy
            have heq : -(⟨-u, w - v⟩ : PairVec n S) = ⟨u, v - w⟩ :=
              PairVec.mk_eq (by simp) (by simp)
            rw [heq, hmemP] at h'
            exact h'
          exact ⟨v - w, hneg⟩
      π_smul := by
        intro a z
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        change π_hom (Submodule.Quotient.mk (a • p)) = a.fst • π_hom (Submodule.Quotient.mk p)
        rw [hπ_mk, hπ_mk]
        rfl
      smul_ι := by
        intro a y
        obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ y
        rw [hι_mk]
        change Submodule.Quotient.mk (a • (⟨0, u⟩ : PairVec n S)) =
          ι_hom (Submodule.Quotient.mk (a.fst • u))
        rw [hι_mk]
        congr 1
        refine PairVec.mk_eq (smul_zero _) ?_
        change a.fst • u + a.snd • 0 + crossS D a.fst 0 = a.fst • u
        simp [crossS_zero_right]
      T_smul := by
        intro z
        obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ z
        rw [hπ_mk, hι_mk]
        change Submodule.Quotient.mk ((starDataS D).T • p) = Submodule.Quotient.mk ⟨0, p.fst⟩
        congr 1
        refine PairVec.mk_eq (zero_smul _ _) ?_
        change (0 : SymbS n S) • p.snd + (1 : SymbS n S) • p.fst + crossS D 0 p.fst = p.fst
        simp [crossS_zero_left] }

end GeneralGradedDeform

/-! ### 3. Pushforward/Pullback via `taylorHom` & Noetherian Radical Poisson Closure -/

section TaylorGabber

variable {n q : ℕ}

abbrev FracPol (n q : ℕ) := FractionRing (Pol n q)
abbrev PowSer (n q : ℕ) := MvPowerSeries (Fin n) (FracPol n q)
abbrev DerivQ (S : Type) [CommRing S] [Algebra ℚ S] := Derivation ℚ S S

lemma charZero_fracPol (n q : ℕ) : CharZero (FracPol n q) :=
  (RingHom.charZero_iff (IsFractionRing.injective (Pol n q) (FracPol n q))).mp inferInstance

/-- Polymorphic constructor for `DerivQ S` using the canonical `CommRing.toCommSemiring` and
`Algebra.toModule` instances, avoiding `MvPowerSeries` instance diamonds. -/
def mkDerivQ {S : Type} [CommRing S] [Algebra ℚ S] (f : S → S)
    (hadd : ∀ a b, f (a + b) = f a + f b)
    (hsmul : ∀ (c : ℚ) (a : S), f (c • a) = c • f a)
    (hone : f 1 = 0)
    (hleib : ∀ a b, f (a * b) = a * f b + b * f a) : DerivQ S where
  toFun := f
  map_add' := hadd
  map_smul' := fun c a => by simpa using hsmul c a
  map_one_eq_zero' := hone
  leibniz' := fun a b => by simpa [smul_eq_mul] using hleib a b

def pderivQ (n q : ℕ) (i : Fin n) : DerivQ (PowSer n q) :=
  mkDerivQ (S := PowSer n q)
    (fun f => MvPowerSeries.pderiv i f)
    (fun f g => map_add (MvPowerSeries.pderiv i) f g)
    (fun c f => by
      rw [Algebra.smul_def, Algebra.smul_def,
        IsScalarTower.algebraMap_apply ℚ (FracPol n q) (PowSer n q) c,
        Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, smul_eq_mul, mul_zero,
        add_zero])
    (MvPowerSeries.pderiv i).map_one_eq_zero
    (fun f g => by simp [smul_eq_mul])

/-- Canonical Taylor ring hom `Pol n q →+* MvPowerSeries (Fin n) (FractionRing (Pol n q))`. -/
def ambientTaylor (n q : ℕ) : Pol n q →+* PowSer n q :=
  have : CharZero (FracPol n q) := charZero_fracPol n q
  taylorHom (D := horizontal q) commute (algebraMap (Pol n q) (FracPol n q))

lemma pderivQ_ambientTaylor (n q : ℕ) (i : Fin n) (f : Pol n q) :
    pderivQ n q i (ambientTaylor n q f) = ambientTaylor n q (horizontal q i f) := by
  have : CharZero (FracPol n q) := charZero_fracPol n q
  change MvPowerSeries.pderiv i (ambientTaylor n q f) = ambientTaylor n q (horizontal q i f)
  exact pderiv_taylorHom (D := horizontal q) commute (algebraMap (Pol n q) (FracPol n q)) i f

lemma constantCoeff_ambientTaylor (n q : ℕ) (f : Pol n q) :
    MvPowerSeries.constantCoeff (ambientTaylor n q f) = algebraMap (Pol n q) (FracPol n q) f := by
  have : CharZero (FracPol n q) := charZero_fracPol n q
  exact constantCoeff_taylorHom (D := horizontal q) commute (algebraMap (Pol n q) (FracPol n q)) f

/-- Coefficientwise map `Row n q →+ RowS n (PowSer n q)` induced by `ambientTaylor`. -/
def mapRow (n q : ℕ) : Row n q →+ RowS n (PowSer n q) :=
  Finsupp.mapRange.addMonoidHom (ambientTaylor n q).toAddMonoidHom

private lemma mapRow_next (n q : ℕ) (i : Fin n) (w : Row n q) :
    mapRow n q (Ambient.next q i w) = nextS (pderivQ n q) i (mapRow n q w) := by
  apply Finsupp.ext
  rintro ⟨s, a⟩
  simp only [mapRow, Finsupp.mapRange.addMonoidHom_apply, Ambient.next_apply, nextS_apply,
    add_apply, Finsupp.mapRange_apply, map_add]
  congr 1
  · exact (pderivQ_ambientTaylor n q i (w (s, a))).symm
  · by_cases h : (s, a) ∈ Set.range (Universal.inc i)
    · rcases h with ⟨⟨t, b⟩, ht⟩
      rw [← ht, Finsupp.mapDomain_apply_of_injective (inc_inj i),
        Finsupp.mapDomain_apply_of_injective (inc_inj i), Finsupp.mapRange_apply]
    · rw [Finsupp.mapDomain_of_notMem_range _ _ h, Finsupp.mapDomain_of_notMem_range _ _ h, map_zero]

private lemma mapRow_wordD (n q : ℕ) (l : List (Fin n)) (w : Row n q) :
    mapRow n q (wordD q l w) = wordDS (pderivQ n q) l (mapRow n q w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih => exact (ih (Ambient.next q i w)).trans (congrArg _ (mapRow_next n q i w))

def rowS (n q : ℕ) (r : Fin q) : RowS n (PowSer n q) :=
  mapRow n q (Ambient.row r)

def phiS (n q : ℕ) : Symb n q →+* SymbS n (PowSer n q) :=
  MvPolynomial.map (ambientTaylor n q)

private lemma phiS_dx (n q : ℕ) (i : Fin n) (f : Symb n q) :
    phiS n q (dx (horizontal q i) f) = dx (pderivQ n q i) (phiS n q f) := by
  ext m
  simp only [phiS, coeff_map, dx_coeff, pderivQ_ambientTaylor]

private lemma phiS_pderiv (n q : ℕ) (i : Fin n) (f : Symb n q) :
    phiS n q (pderiv i f) = pderiv i (phiS n q f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [phiS]
  | add f g hf hg => simp [map_add, hf, hg]
  | mul_X f j hf =>
    rw [pderiv_mul, map_add, map_mul, map_mul, map_mul, pderiv_mul, hf]
    simp only [phiS, map_X, pderiv_X, Pi.single_apply]
    split_ifs <;> simp

private lemma phiS_poisson (n q : ℕ) (f g : Symb n q) :
    phiS n q (Conormal.poisson (horizontal q) f g) =
      (starDataS (pderivQ n q)).bracket (phiS n q f) (phiS n q g) := by
  rw [starDataS_bracket]
  simp only [Conormal.poisson, map_sum, map_sub, map_mul, phiS_pderiv, phiS_dx]

private lemma equations_pushforward (n q : ℕ) {w : Row n q} (hw : w ∈ equations (Ambient.row (n := n) (q := q))) :
    mapRow n q w ∈ equationsS (pderivQ n q) (rowS n q) := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, l, rfl⟩ := h
    rw [mapRow_wordD]
    exact wordDS_mem (pderivQ n q) (rowS n q) r l
  | zero => simp
  | add _ _ _ _ hv hw => rw [map_add]; exact (equationsS _ _).add_mem hv hw
  | smul a v _ ih =>
    have hsm : mapRow n q (a • v) = ambientTaylor n q a • mapRow n q v := by
      ext t; simp [mapRow, smul_eq_mul]
    rw [hsm]
    exact (equationsS _ _).smul_mem _ ih

private def basicS (n q : ℕ) (s : SymSlot n) : VecS n (PowSer n q) := Pi.single s 1

private lemma basis_sumS (u : VecS n (PowSer n q)) : ∑ s, u s • basicS n q s = u := by
  funext s
  simp [basicS, Finset.sum_apply, Pi.single_apply]

private lemma ann_le_annS (n q : ℕ) {F : Symb n q} (hF : F ∈ ann n q) :
    phiS n q F ∈ Module.annihilator (SymbS n (PowSer n q))
      (VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q)) := by
  rw [Module.mem_annihilator]
  intro x
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change Submodule.Quotient.mk (phiS n q F • u) = 0
  rw [Submodule.Quotient.mk_eq_zero, ← basis_sumS u, Finset.smul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [smul_comm]
  refine (leadingS _ _).smul_mem (u s) ?_
  have hlead : Lead (F • Graded.basic q s) := hF (Graded.basic q s)
  obtain ⟨v, hv⟩ := hlead
  refine ⟨fun s' => phiS n q (v s'), fun d => ?_⟩
  obtain ⟨w, hw, hlay⟩ := hv d
  refine ⟨mapRow n q w, equations_pushforward n q hw, fun s' a ha => ?_⟩
  change ambientTaylor n q (w (s', a)) = _
  rw [hlay s' a ha]
  split_ifs with h1 h2
  · by_cases hs : s' = s
    · subst hs
      simp only [Pi.smul_apply, smul_eq_mul, Graded.basic, basicS, Pi.single_eq_same, mul_one,
        phiS]
      exact (MvPolynomial.coeff_map (ambientTaylor n q) F (idx a)).symm
    · simp [Graded.basic, basicS, Pi.single_eq_of_ne hs]
  · simp only [phiS]
    exact (MvPolynomial.coeff_map (ambientTaylor n q) (v s') (idx a)).symm
  · simp

/-- **Pullback-at-Zero Lemma for `equationsS`**: evaluating any `w_S ∈ equationsS (pderivQ n q) (rowS n q)`
at `x = 0` (`MvPowerSeries.constantCoeff`) yields a `Frac(Pol n q)`-combination of `equations row`;
clearing the finitely many denominators yields a nonzero `d : Pol n q` and `w ∈ equations row`
with `algebraMap (w t) = algebraMap d * constantCoeff (w_S t)`. -/
private lemma equationsS_pullback_zero (n q : ℕ) {wS : RowS n (PowSer n q)}
    (hwS : wS ∈ equationsS (pderivQ n q) (rowS n q)) :
    ∃ d : Pol n q, d ≠ 0 ∧ ∃ w ∈ equations (Ambient.row (n := n) (q := q)),
      ∀ t : Universal.Slot n,
        algebraMap (Pol n q) (FracPol n q) (w t) =
          algebraMap (Pol n q) (FracPol n q) d * MvPowerSeries.constantCoeff (wS t) := by
  unfold equationsS at hwS
  induction hwS using Submodule.span_induction with
  | mem w h =>
    obtain ⟨r, l, rfl⟩ := h
    refine ⟨1, one_ne_zero, wordD q l (Ambient.row r), word_mem Ambient.row r l, fun t => ?_⟩
    rw [rowS, ← mapRow_wordD]
    change algebraMap (Pol n q) (FracPol n q) (wordD q l (Ambient.row r) t) =
      algebraMap (Pol n q) (FracPol n q) 1 *
        MvPowerSeries.constantCoeff (ambientTaylor n q (wordD q l (Ambient.row r) t))
    rw [constantCoeff_ambientTaylor, map_one, one_mul]
  | zero =>
    refine ⟨1, one_ne_zero, 0, Submodule.zero_mem _, fun t => by simp⟩
  | add u v _ _ ihu ihv =>
    obtain ⟨d₁, hd₁, w₁, hw₁, he₁⟩ := ihu
    obtain ⟨d₂, hd₂, w₂, hw₂, he₂⟩ := ihv
    refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • w₁ + d₁ • w₂,
      Submodule.add_mem _ (Submodule.smul_mem _ d₂ hw₁) (Submodule.smul_mem _ d₁ hw₂), fun t => ?_⟩
    simp only [add_apply, smul_apply, smul_eq_mul, map_add, map_mul, he₁ t, he₂ t]
    ring
  | smul c v _ ihv =>
    obtain ⟨d₁, hd₁, w₁, hw₁, he₁⟩ := ihv
    obtain ⟨a, s, hs, hfrac⟩ := IsFractionRing.div_surjective (Pol n q)
      (MvPowerSeries.constantCoeff c)
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    refine ⟨s * d₁, mul_ne_zero hs0 hd₁, a • w₁, Submodule.smul_mem _ a hw₁, fun t => ?_⟩
    simp only [smul_apply, smul_eq_mul, map_mul, he₁ t, ← hfrac]
    have hsi : algebraMap (Pol n q) (FracPol n q) s ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (Pol n q) (FracPol n q))).mpr hs0
    field_simp [hsi]

/-- **Pullback-at-Zero Lemma for the Annihilator**: if `phiS n q G` annihilates
`VecS ⧸ leadingS` over `PowSer n q[ξ]`, then `∃ d ≠ 0, C d * G ∈ ann n q`. -/
private lemma annS_pullback_zero (n q : ℕ) {G : Symb n q}
    (hG : phiS n q G ∈ Module.annihilator (SymbS n (PowSer n q))
      (VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q))) :
    ∃ d : Pol n q, d ≠ 0 ∧ C d * G ∈ ann n q := by
  classical
  have hfirstS (s : SymSlot n) : FirstS (pderivQ n q) (rowS n q) (phiS n q G • basicS n q s) := by
    apply leadS_first
    have h0 := Module.mem_annihilator.mp hG (Submodule.Quotient.mk (basicS n q s))
    change Submodule.Quotient.mk (phiS n q G • basicS n q s) = 0 at h0
    exact (Submodule.Quotient.mk_eq_zero (leadingS (pderivQ n q) (rowS n q))).mp h0
  let Bdeg : ℕ := G.support.sup (fun t : Pow n => deg (fun i => t i))
  have hBdeg : ∀ a : MI n, Bdeg < deg a → G.coeff (idx a) = 0 := by
    intro a ha
    by_contra hnz
    have hmem : idx a ∈ G.support := mem_support_iff.mpr hnz
    have hle : deg (fun i => idx a i) ≤ Bdeg := Finset.le_sup (f := fun t : Pow n => deg (fun i => t i)) hmem
    simp only [idx_val] at hle
    change deg a ≤ Bdeg at hle
    omega
  have hex (s : SymSlot n) (k : Fin (Bdeg + 1)) :
      ∃ d : Pol n q, d ≠ 0 ∧ ∃ w ∈ equations (Ambient.row (n := n) (q := q)),
        ∀ (s' : SymSlot n) (a : MI n), k.val ≤ deg a →
          w (s', a) = if deg a = k.val then ((C d * G) • Graded.basic q s) s' |>.coeff (idx a) else 0 := by
    obtain ⟨wS, hwS, hlayS⟩ := hfirstS s k.val
    obtain ⟨d, hd, w, hw, hev⟩ := equationsS_pullback_zero n q hwS
    refine ⟨d, hd, w, hw, fun s' a ha => ?_⟩
    apply IsFractionRing.injective (Pol n q) (FracPol n q)
    rw [hev (s', a), hlayS s' a ha]
    split_ifs with hdeg
    · simp only [Pi.smul_apply, smul_eq_mul, Graded.basic, basicS, Pi.single_apply, phiS]
      by_cases hs : s' = s
      · subst hs
        simp only [↓reduceIte, mul_one, coeff_map, constantCoeff_ambientTaylor, coeff_C_mul, map_mul]
      · simp [hs]
    · simp
  choose df hdf wf hwf hlayf using hex
  let dAll : Pol n q := ∏ s : SymSlot n, ∏ k : Fin (Bdeg + 1), df s k
  have hdAll : dAll ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun s _ => Finset.prod_ne_zero_iff.mpr fun k _ => hdf s k
  refine ⟨dAll, hdAll, ?_⟩
  intro u
  rw [← Graded.basis_sum u]
  simp only [id_eq]
  rw [Finset.smul_sum]
  refine Submodule.sum_mem _ fun s _ => ?_
  rw [smul_comm]
  refine (leading n q).smul_mem (u s) ?_
  apply Graded.First.lead
  intro d
  by_cases hle : d ≤ Bdeg
  · let k : Fin (Bdeg + 1) := ⟨d, Nat.lt_succ_of_le hle⟩
    have hdvd : df s k ∣ dAll := by
      have h1 : df s k ∣ ∏ j : Fin (Bdeg + 1), df s j :=
        Finset.dvd_prod_of_mem (fun j => df s j) (Finset.mem_univ k)
      have h2 : (∏ j : Fin (Bdeg + 1), df s j) ∣ dAll :=
        Finset.dvd_prod_of_mem (fun s' => ∏ j : Fin (Bdeg + 1), df s' j) (Finset.mem_univ s)
      exact h1.trans h2
    obtain ⟨qfac, hqfac⟩ := hdvd
    refine ⟨qfac • wf s k, Submodule.smul_mem _ qfac (hwf s k), fun s' a ha => ?_⟩
    rw [smul_apply, hlayf s k s' a ha]
    split_ifs with hdeg
    · simp only [Pi.smul_apply, smul_eq_mul, Graded.basic, Pi.single_apply]
      by_cases hs : s' = s
      · subst hs
        simp only [↓reduceIte, mul_one, coeff_C_mul, hqfac]
        ring
      · simp [hs]
    · simp
  · refine ⟨0, Submodule.zero_mem _, fun s' a ha => ?_⟩
    simp only [zero_apply]
    split_ifs with hdeg
    · simp only [Pi.smul_apply, smul_eq_mul, Graded.basic, Pi.single_apply]
      by_cases hs : s' = s
      · subst hs
        simp only [↓reduceIte, mul_one, coeff_C_mul, hBdeg a (by omega), mul_zero]
      · simp [hs]
    · rfl

/-- The Noetherian-Gabber radical Poisson-closed ideal `J0 n q ⊆ Symb n q` obtained by pulling back
the radical of the annihilator of the finitely generated `PowSer n q[ξ]`-module `VecS ⧸ leadingS`. -/
def taylorRadAnn (n q : ℕ) : Ideal (Symb n q) :=
  (Module.annihilator (SymbS n (PowSer n q))
    (VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q))).radical.comap (phiS n q)

lemma taylorRadAnn_radical (n q : ℕ) : (taylorRadAnn n q).radical = taylorRadAnn n q := by
  ext F
  constructor
  · rintro ⟨m, hm⟩
    change (phiS n q (F ^ m)) ∈
      (Module.annihilator (SymbS n (PowSer n q))
        (VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q))).radical at hm
    rw [map_pow] at hm
    obtain ⟨k, hk⟩ := hm
    exact ⟨m * k, by rw [pow_mul]; exact hk⟩
  · exact fun h => Ideal.le_radical h

lemma ann_le_taylorRadAnn (n q : ℕ) : ann n q ≤ taylorRadAnn n q :=
  fun _ hF => Ideal.le_radical (ann_le_annS n q hF)

/-- **Unconditional Poisson Closure of `taylorRadAnn n q`**:
Follows directly from `noetherian_gabber_radical` applied to the finitely generated module
`VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q)` over the Noetherian ring
`MvPolynomial (Fin n) (MvPowerSeries (Fin n) (FractionRing (Pol n q)))`. -/
theorem taylorRadAnn_closed (n q : ℕ) :
    Quadratic.Closed (horizontal q) (taylorRadAnn n q) := by
  have : CharZero (FracPol n q) := charZero_fracPol n q
  have : IsNoetherianRing (PowSer n q) := MvPowerSeries.isNoetherianRing (FracPol n q)
  have : IsNoetherianRing (SymbS n (PowSer n q)) := MvPolynomial.isNoetherianRing
  let M_S := VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q)
  have : Module.Finite (SymbS n (PowSer n q)) M_S :=
    Module.Finite.of_surjective (Submodule.mkQ (leadingS (pderivQ n q) (rowS n q)))
      (Submodule.mkQ_surjective _)
  intro F hF G hG
  change phiS n q (Conormal.poisson (horizontal q) F G) ∈
    (Module.annihilator (SymbS n (PowSer n q)) M_S).radical
  rw [phiS_poisson n q F G]
  exact noetherian_gabber_radical (starDataS (pderivQ n q))
    (firstOrderDeformS (pderivQ n q) (rowS n q)) (phiS n q F) hF (phiS n q G) hG

lemma taylorRadAnn_le_ker_of_inj {n q : ℕ} {K : Type} [Field K]
    {r : Pol n q →+* K} {η : Fin n → K} (hr : RingHom.ker r = ⊥)
    (hann : ∀ F ∈ ann n q, eval₂Hom r η F = 0) :
    taylorRadAnn n q ≤ RingHom.ker (eval₂Hom r η) := by
  intro F hF
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (phiS n q F) ^ m ∈
      Module.annihilator (SymbS n (PowSer n q))
        (VecS n (PowSer n q) ⧸ leadingS (pderivQ n q) (rowS n q)) := hF
  rw [← map_pow] at hm
  obtain ⟨d, hd, hdF⟩ := annS_pullback_zero n q hm
  have hev : eval₂Hom r η (C d * F ^ m) = 0 := hann _ hdF
  rw [map_mul, MvPolynomial.eval₂Hom_C, map_pow] at hev
  have hrd : r d ≠ 0 := fun h0 => hd (by
    have hmem : d ∈ RingHom.ker r := h0
    rw [hr] at hmem
    exact hmem)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hev).resolve_left hrd)

end TaylorGabber

/-! ### 4. Unconditional `Ambient.I 11 67 ≠ ⊥` & Radical-Involutivity Reduction at `11 → 67` -/

section ElevenFrontier

/-- Weakening a `Slice.Freedom` obstruction budget from `budget` to any `budget' ≥ budget`. -/
lemma freedom_relax_budget {n q : ℕ} {K : Type} [Field K] [CharZero K]
    {p : Pol n q →+* K} {ξ : Fin n → K} {budget budget' : ℕ}
    (hle : budget ≤ budget') (h : Slice.Freedom p ξ budget) :
    Slice.Freedom p ξ budget' := by
  intro ι E _ _ _ f t ht w
  obtain ⟨obs, ho⟩ := h f t ht w
  let obs' : E →ₗ[K] (Fin budget' → K) :=
    { toFun := fun e i => if hi : i.val < budget then obs e ⟨i.val, hi⟩ else 0
      map_add' := fun x y => by ext i; by_cases hi : i.val < budget <;> simp [hi]
      map_smul' := fun c x => by ext i; by_cases hi : i.val < budget <;> simp [hi] }
  refine ⟨obs', fun e he => ho e ?_⟩
  ext ⟨j, hj⟩
  have h0 : obs' e ⟨j, lt_of_lt_of_le hj hle⟩ = 0 := congrFun he ⟨j, lt_of_lt_of_le hj hle⟩
  simpa [obs', hj] using h0

/-- **Unified Exclusion Engine at `loss = 5`**:
Given `(n, q) ∈ InLoss5Region`, a mobile horizontally-stable prime `P ≥ Ambient.I n q`,
and a radical Poisson-closed ideal `J₀ ≥ ann n q` that vanishes at every algebraically-closed
characteristic point over `P`: derive `False` via `minimal_prime_involutive` + `Eleven.exclude_loss5`. -/
theorem exclude_mobile_of_rad_closed_loss5 {n q : ℕ} (hreg : InLoss5Region n q)
    {P : Ideal (Pol n q)} (hp : P.IsPrime) (hI : Ambient.I n q ≤ P)
    (hs : Stable (horizontal q) P) (hm : mobile P)
    {J₀ : Ideal (Symb n q)} (hrad : J₀.radical = J₀) (hJ₀_cl : Quadratic.Closed (horizontal q) J₀)
    (hann_le : ann n q ≤ J₀)
    (hJ₀_ker : ∀ {K : Type} [Field K] [CharZero K] {r : Pol n q →+* K} {η : Fin n → K},
      RingHom.ker r = P → (∀ F ∈ ann n q, eval₂Hom r η F = 0) → J₀ ≤ RingHom.ker (eval₂Hom r η)) :
    False := by
  have hn : 11 ≤ n := hreg.1
  have hq : slots n < q := hreg.2.1
  have hu : 2 * n ≤ q := two_mul_le_of_loss5 hn hq
  obtain ⟨E, hE, r, z, hker_r, hz, hJ⟩ := at_infinity hq hp hI hs hm
  have : CharZero E := (RingHom.charZero_iff
    (r.comp (algebraMap ℚ (Pol n q))).injective).mp inferInstance
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hz
  let η : Fin n → E := (z j)⁻¹ • z
  have hη : η j = 1 := inv_mul_cancel₀ hj
  have hl : ∀ F ∈ ann n q, eval₂Hom r η F = 0 := SymbolPair.scale_ann hJ (z j)⁻¹
  -- Lift `(E, r, η)` to the algebraic closure `K := AlgebraicClosure E`
  let K := AlgebraicClosure E
  let emb : E →+* K := algebraMap E K
  let r' : Pol n q →+* K := emb.comp r
  let η' : Fin n → K := fun i => emb (η i)
  have hker_r' : RingHom.ker r' = P := by
    ext x
    rw [RingHom.mem_ker, RingHom.comp_apply, map_eq_zero_iff emb emb.injective, ← RingHom.mem_ker,
      hker_r]
  have hη' : η' j = 1 := by simp [η', hη]
  have hη'_ne : η' ≠ 0 := fun h0 => one_ne_zero (α := K) (hη'.symm.trans (congrFun h0 j))
  have hl' : ∀ F ∈ ann n q, eval₂Hom r' η' F = 0 := by
    intro F hF
    have hcomp : eval₂Hom r' η' F = emb (eval₂Hom r η F) := by
      have : eval₂Hom r' η' = emb.comp (eval₂Hom r η) := by
        apply MvPolynomial.ringHom_ext
        · intro a; simp [r']
        · intro i; simp [η']
      rw [this, RingHom.comp_apply]
    rw [hcomp, hl F hF, map_zero]
  have hm' : mobile (RingHom.ker r') := hker_r' ▸ hm
  have hJ₀_le : J₀ ≤ RingHom.ker (eval₂Hom r' η') := hJ₀_ker hker_r' hl'
  have : (RingHom.ker (eval₂Hom r' η')).IsPrime := RingHom.ker_isPrime (eval₂Hom r' η')
  obtain ⟨J, hJ_min, hJ_le⟩ := Ideal.exists_minimalPrimes_le hJ₀_le
  have hJ_cl : Quadratic.Closed (horizontal q) J :=
    minimal_prime_involutive (horizontal q) hrad hJ₀_cl hJ_min
  obtain ⟨μ, hμ, ⟨A⟩⟩ := adapt r' (Adapter.rank (no_tests hm') hu)
  have hf_sub : Slice.Freedom r' η' (n - 1) := SymbolPair.free hm' hη'
  have hf : Slice.Freedom r' η' := freedom_relax_budget (Nat.sub_le n 1) hf_sub
  have hv : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ ann n q := by
    intro s
    rw [A.sub]
    exact minor_mem _ _ (A.normal_c s)
  obtain ⟨b, c, t, hbc⟩ := A.pairs_of hq hη'_ne (slow hm' hl') (fun s => hl' _ (hv s))
  have hc : Adapter.contract η' c = 0 :=
    hbc.either.resolve_right (fun hh =>
      hbc.fixed_simple hη'_ne hh (hf.fixed A) (hq.trans_le A.count))
  have hroom := room5_of_loss5 hreg hbc hc hη'_ne (hf.fixed A)
  obtain ⟨d, _, ⟨B⟩⟩ := hroom.board (by omega)
  exact Eleven.exclude_loss5 B hn (by omega) hroom hf hJ_min.1.1 hJ_le hJ_cl
    (fun s => hJ_min.1.2 (hann_le (hv s)))

/-- **Unconditional Nonvanishing of `Ambient.I n q` across `InLoss5Region`**
(`11 ≤ n`, `slots n < q`, `n ≤ 2(q - slots n) + 9`, covering `11 → 67`, `13 → 93`, and the entire
loss-5 boundary `n = 2r + 9, q = slots n + r`). -/
theorem ambient_I_ne_bot_loss5 :
    ∀ n q : ℕ, InLoss5Region n q → Ambient.I n q ≠ ⊥ := by
  intro n q hreg hbot
  have hP_prime : (⊥ : Ideal (Pol n q)).IsPrime := by
    have hker : RingHom.ker (RingHom.id (Pol n q)) = ⊥ := by ext x; simp
    rw [← hker]
    exact RingHom.ker_isPrime (RingHom.id (Pol n q))
  have hI_le : Ambient.I n q ≤ ⊥ := le_of_eq hbot
  have hstab : Stable (horizontal q) (⊥ : Ideal (Pol n q)) := by
    intro i f hf
    rw [Ideal.mem_bot] at hf ⊢
    rw [hf, map_zero]
  have hmob : mobile (⊥ : Ideal (Pol n q)) := by
    intro l a _ f hf
    rw [Ideal.mem_bot] at hf ⊢
    simp [Ambient.diff, hf]
  exact exclude_mobile_of_rad_closed_loss5 hreg hP_prime hI_le hstab hmob
    (taylorRadAnn_radical n q) (taylorRadAnn_closed n q) (ann_le_taylorRadAnn n q)
    (fun hker hann => taylorRadAnn_le_ker_of_inj hker hann)

/-- **Unconditional Nonvanishing of the Universal Curved Multiplier Ideal at `11 → 67`**:
`Ambient.I 11 67 ≠ ⊥`, i.e., there exists a nonzero universal curved differential-algebraic
multiplier for Gromov's isometric-immersion problem at `11 → 67`. -/
theorem ambient_I_ne_bot_11_67 : Ambient.I 11 67 ≠ ⊥ :=
  ambient_I_ne_bot_loss5 11 67 ⟨by decide, by decide, by decide⟩

/-- **Radical-Involutivity Exclusion of Persistence across `InLoss5Region`**:
If `(Ambient.Graded.ann n q).radical` is closed under `Quadratic.poisson (horizontal q)`,
then `¬Coisotropic.Persistent n q`. -/
theorem no_persistent_of_radical_involutive_loss5 {n q : ℕ} (hreg : InLoss5Region n q)
    (hinv : Quadratic.Closed (horizontal q) (ann n q).radical) :
    ¬Coisotropic.Persistent n q := by
  intro hpers
  have hu : 2 * n ≤ q := two_mul_le_of_loss5 hreg.1 hreg.2.1
  have hI_zero : Ambient.I n q ≤ Dilation.zeroPrime n q :=
    (Dilation.canonical (by have := hreg.1; omega) hreg.2.1 hu).mp hpers
  exact exclude_mobile_of_rad_closed_loss5 hreg
    (RingHom.ker_isPrime Dilation.project) hI_zero
    (Dilation.zero_stable n q) (Dilation.zero_mobile n q)
    (Ideal.radical_idem (ann n q)) hinv Ideal.le_radical
    (fun _ hann F ⟨m, hm⟩ => eq_zero_of_pow_eq_zero (by rw [← map_pow]; exact hann (F ^ m) hm))

/-- **Exact Reduction of `11 → 67` Persistence to Radical Poisson Closure of `ann 11 67`**. -/
theorem no_persistent_11_67_of_radical_involutive
    (hinv : Quadratic.Closed (horizontal 67) (ann 11 67).radical) :
    ¬Coisotropic.Persistent 11 67 :=
  no_persistent_of_radical_involutive_loss5 ⟨by decide, by decide, by decide⟩ hinv

/-- **Exact Reduction of `Dilation.Lift 11 67` to Radical Poisson Closure of `ann 11 67`**. -/
theorem dilation_lift_11_67_of_radical_involutive
    (hinv : Quadratic.Closed (horizontal 67) (ann 11 67).radical) :
    Dilation.Lift 11 67 :=
  Classical.byContradiction fun hnl =>
    no_persistent_11_67_of_radical_involutive hinv
      ((Dilation.persistent_iff (by decide) (by decide) (by decide)).mpr hnl)

/-- **Exact Reduction of `Curved.Case42 11 67` to Radical Poisson Closure of `ann 11 67`**. -/
theorem case42_11_67_of_radical_involutive
    (hinv : Quadratic.Closed (horizontal 67) (ann 11 67).radical) :
    Curved.Case42 11 67 :=
  Eleven.case42_11_67_of_dilation_lift (dilation_lift_11_67_of_radical_involutive hinv)

/-- **Exact Reduction of `NonlinearCase42 11 67` to Radical Poisson Closure of `ann 11 67`**. -/
theorem nonlinear_case42_11_67_of_radical_involutive
    (hinv : Quadratic.Closed (horizontal 67) (ann 11 67).radical) :
    NonlinearCase42 11 67 :=
  Eleven.nonlinear_case42_11_67_of_dilation_lift (dilation_lift_11_67_of_radical_involutive hinv)

end ElevenFrontier

/-! ### 5. Sharp Global Frontier Reduction for Gromov's Conjecture 42 -/

section GlobalFrontierReduction

/-- **Exact Remaining Open Frontier of Gromov's Conjecture 42**:
Every pair `(n, q)` with `0 < n` and `slots n < q` is now unconditionally closed EXCEPT:
- the single isolated nullity-two boundary point `(11, 67)`, and
- the nullity `≥ 3` regime `12 ≤ n ∧ slots n < q ∧ 3 * (q - slots n + 3) ≤ n`
  (starting at `12 → 79`, `15 → 122`, `18 → 174`, …). -/
def Remaining42Frontier (n q : ℕ) : Prop :=
  (n = 11 ∧ q = 67) ∨ (12 ≤ n ∧ slots n < q ∧ 3 * (q - slots n + 3) ≤ n)

/-- **Global Frontier Reduction**:
`Gromov.Curved.Conjecture42` is equivalent to `Curved.Case42 n q` on `Remaining42Frontier`. -/
theorem conjecture42_iff_remaining_frontier :
    Curved.Conjecture42 ↔ ∀ n q : ℕ, Remaining42Frontier n q → Curved.Case42 n q := by
  constructor
  · intro hconj n q hrem
    rcases hrem with ⟨rfl, rfl⟩ | ⟨hn, hq, _⟩
    · exact hconj 11 67 (by decide) (by decide)
    · exact hconj n q (by omega) hq
  · intro hrem n q hn hq
    by_cases h3 : n < 3 * (q - slots n + 3)
    · by_cases h11 : (n, q) = (11, 67)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h11
        exact hrem 11 67 (Or.inl ⟨rfl, rfl⟩)
      · exact case42_nullity_two_except_11_67 n q hn hq h3 h11
    · exact hrem n q (Or.inr ⟨by omega, hq, by omega⟩)

/-- **Nonlinear Global Frontier Reduction**:
If `Curved.Case42` holds on `Remaining42Frontier`, then `NonlinearCase42 n q` holds for ALL
`0 < n` and `slots n < q`. -/
theorem nonlinear_all_of_remaining_frontier
    (hrem : ∀ n q : ℕ, Remaining42Frontier n q → Curved.Case42 n q) :
    ∀ n q : ℕ, 0 < n → slots n < q → NonlinearCase42 n q :=
  fun n q hn hq => case42_nonlinear (conjecture42_iff_remaining_frontier.mpr hrem n q hn hq)

end GlobalFrontierReduction

end Gromov.CurvedNonlinear.Frontier
end