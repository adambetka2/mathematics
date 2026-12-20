module

public import gromov.universal_seed
public import Mathlib.RingTheory.FiniteType

@[expose] public section

/-! Finite polynomial subalgebras, contraction of the full multiplier ideal,
and the first guaranteed nonzero finite-order contraction. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets MvPolynomial

namespace Gromov.Universal

variable {n q k : ℕ}

def allowed (k : ℕ) (a : MI n) : Prop := a ≠ 0 ∧ deg a ≤ k

def generators (n q k : ℕ) : Set (RingX n q) :=
  {z | ∃ t : Index n q, allowed k t.2 ∧ z = X t}

def coeffs (n q k : ℕ) : Subalgebra ℝ (RingX n q) :=
  Algebra.adjoin ℝ (generators n q k)

lemma coeff_X (r : Fin q) {a : MI n} (ha : allowed k a) :
    X (r,a) ∈ coeffs n q k :=
  Algebra.subset_adjoin ⟨(r,a), ha, rfl⟩

theorem coeff_mono {l : ℕ} (h : k ≤ l) : coeffs n q k ≤ coeffs n q l := by
  apply Algebra.adjoin_mono
  rintro z ⟨t,⟨ht,hd⟩,rfl⟩
  exact ⟨t,⟨ht,hd.trans h⟩,rfl⟩

lemma generators_finite (n q k : ℕ) : Set.Finite (generators n q k) := by
  let g : Fin q × Box n (k+1) → RingX n q := fun t => X (t.1,coord t.2)
  apply (Set.finite_range g).subset
  rintro z ⟨⟨r,a⟩,⟨_,ha⟩,rfl⟩
  have hb (i : Fin n) : a i ≤ k :=
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha
  exact ⟨(r,fun i => ⟨a i, Nat.lt_succ_of_le (hb i)⟩),rfl⟩

theorem noetherian (n q k : ℕ) : IsNoetherianRing (coeffs n q k) := by
  classical
  have hfg : (coeffs n q k).FG := by
    refine ⟨(generators_finite n q k).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    rfl
  have := (coeffs n q k).fg_iff_finiteType.mp hfg
  exact Algebra.FiniteType.isNoetherianRing ℝ _

theorem deriv_raises (i : Fin n) {p : RingX n q} (hp : p ∈ coeffs n q k) :
    rationalTotal q i p ∈ coeffs n q (k+1) := by
  change total q i p ∈ _
  unfold coeffs at hp
  induction hp using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨r,a⟩,⟨_,h⟩,rfl⟩ := hz
    rw [total_X]
    apply coeff_X
    change deg a ≤ k at h
    refine ⟨?_, by rw [deg_step]; omega⟩
    intro he
    have := congrFun he i
    simp [unitMI] at this
  | algebraMap r => simp
  | add p r _ _ hp hr =>
    rw [map_add]
    exact add_mem hp hr
  | mul p r hp hr hdp hdr =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have h := coeff_mono (n := n) (q := q) (Nat.le_succ k)
    exact add_mem (mul_mem (h hp) hdr) (mul_mem (h hr) hdp)

open Classical in
def cropped (k : ℕ) (t : Index n q) : RingX n q :=
  if allowed k t.2 then X t else 0

def truncate (k : ℕ) : RingX n q →ₐ[ℝ] RingX n q :=
  MvPolynomial.aeval (cropped k)

lemma truncate_mem (k : ℕ) (p : RingX n q) : truncate k p ∈ coeffs n q k := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [truncate, aeval_C]
    exact (coeffs n q k).algebraMap_mem a
  | add p r hp hr =>
    rw [map_add]
    exact add_mem hp hr
  | mul_X p t hp =>
    rw [map_mul]
    apply mul_mem hp
    rw [truncate, aeval_X]
    unfold cropped
    split
    · exact coeff_X t.1 (a := t.2) (by assumption)
    · exact zero_mem _

lemma finite_dependence (k : ℕ) (p : RingX n q)
    (h : ∀ Z Y : Jet n (Fin q) ℝ, (∀ r a, allowed k a → Z r a = Y r a) →
       atJet Z p = atJet Y p) : p ∈ coeffs n q k := by
  have he : truncate k p = p := by
    apply MvPolynomial.funext
    intro z
    let Z : Jet n (Fin q) ℝ := fun r a => z (r,a)
    let Y : Jet n (Fin q) ℝ := fun r a => eval z (cropped k (r,a))
    have ha : (eval z).comp (truncate k).toRingHom = atJet Y := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp [truncate, atJet, MvPolynomial.algebraMap_eq]
      · intro t
        simp [truncate, atJet, Y]
    change ((eval z).comp (truncate k).toRingHom) p = atJet Z p
    rw [ha]
    apply h
    intro r a h
    simp [Y, Z, cropped, h]
  exact he ▸ truncate_mem k p

/-- The order bound here pays for rectangular degree boxes. -/
def start (n : ℕ) := n * (side n + 1)

def contracted (n q k : ℕ) : Ideal (coeffs n q k) :=
  Ideal.comap (coeffs n q k).toSubring.subtype (ideal n q)

theorem first_multiplier (hq : slots n < q) :
    ∃ p ∈ coeffs n q (start n), p ∈ ideal n q ∧ p ≠ 0 := by
  obtain ⟨m, f, π, hm, hn⟩ := seed hq
  refine ⟨_, ?_, hm, hn⟩
  apply finite_dependence
  intro Z Y h
  have he : adjointPencil n (side n) q Z = adjointPencil n (side n) q Y := by
    apply adjoint_finite
    intro r a ha hb
    refine h r a ⟨ha, ?_⟩
    have hsum : (∑ i, a i) ≤ ∑ _i : Fin n, (side n + 1) :=
      Finset.sum_le_sum (fun i _ => hb i)
    simpa [start, deg] using hsum
  rw [map_pow, map_pow, RingHom.map_det, RingHom.map_det, symbolic_eval, symbolic_eval]
  simp only [Pencil.minor, he]

theorem contracted_ne_bot (hq : slots n < q) :
    contracted n q (start n) ≠ ⊥ := by
  obtain ⟨p,hc,hi,hne⟩ := first_multiplier hq
  intro he
  have hp : (⟨p,hc⟩ : coeffs n q (start n)) ∈ contracted n q (start n) := hi
  rw [he, Ideal.mem_bot] at hp
  exact hne (congrArg Subtype.val hp)

end Gromov.Universal
end
