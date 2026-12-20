module

public import gromov.two_jet
public import Mathlib.RingTheory.Derivation.Basic

@[expose] public section

/-! A pointwise two-jet obstruction in terms of actual field derivations.
Variation of all coefficients by a derivation automatically differentiates
the fixed-direction rank conditions. The conormal is defined independently
of every rank condition, using the trace pairing with the variations of Z. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Conormal LinearMap Module

namespace Gromov.TwoJet

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n q : ℕ}

def dPair (δ : Derivation k K K) (u : Pair K n) : Pair K n :=
  (fun p => δ (u.1 p), fun i => δ (u.2 i))

lemma dPair_add (δ : Derivation k K K) (u v : Pair K n) :
    dPair δ (u+v) = dPair δ u + dPair δ v := by
  ext <;> simp [dPair]

lemma dPair_smul (δ : Derivation k K K) (a : K) (u : Pair K n) :
    dPair δ (a • u) = a • dPair δ u + δ a • u := by
  ext <;> simp [dPair, Derivation.leibniz, mul_comm]

lemma dPair_symbol (δ : Derivation k K K) (u : Pair K n) (x : Vec k n) (i : Fin n) :
    symbol k K n (dPair δ u) x i = δ (symbol k K n u x i) := by
  simp [symbol,dPair]

/-- Entrywise differentiation in the coordinate bases, written without
converting to a matrix. The two derivatives of the input cancel. -/
def vary (Z : Pair K n →ₗ[K] Vec K q) (δ : Derivation k K K) :
    Pair K n →ₗ[K] Vec K q where
  toFun := fun u r => δ (Z u r) - Z (dPair δ u) r
  map_add' := by
    intro u v
    ext r
    simp [dPair_add]
    ring
  map_smul' := by
    intro a u
    ext r
    simp [dPair_smul, Derivation.leibniz]
    ring

def traceForm (L : Pair K n →ₗ[K] Vec K q) : Dual K (Vec K q →ₗ[K] Pair K n) where
  toFun := fun t => ∑ r : Fin q, L (t (Pi.single r 1)) r
  map_add' := by intros; simp [Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum]

lemma trace_rank_one (L : Pair K n →ₗ[K] Vec K q) (c : Dual K (Vec K q)) (u : Pair K n) :
    traceForm L (c.smulRight u) = c (L u) := by
  have hw (v : Vec K q) : (∑ j, v j • (Pi.single j 1 : Vec K q)) = v := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  have h := congrArg c (hw (L u))
  rw [map_sum] at h
  simp only [map_smul, smul_eq_mul] at h
  simpa only [traceForm, coe_mk, AddHom.coe_mk, smulRight_apply, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm] using h

/-- All linear relations among the coordinate differentials of Z,
represented as maps in the opposite direction by the trace pairing. -/
def relations (k : Type*) [Field k] [Algebra k K] (Z : Pair K n →ₗ[K] Vec K q) :
    Submodule K (Vec K q →ₗ[K] Pair K n) :=
  ⨅ δ : Derivation k K K, LinearMap.ker (traceForm (vary Z δ))

lemma rank_one_iff (Z : Pair K n →ₗ[K] Vec K q) (c : Dual K (Vec K q)) (u : Pair K n)
    (hz : Z u = 0) :
    c.smulRight u ∈ relations k Z ↔ ∀ δ : Derivation k K K, c (Z (dPair δ u)) = 0 := by
  simp only [relations, Submodule.mem_iInf, LinearMap.mem_ker, trace_rank_one]
  have he (δ : Derivation k K K) : vary Z δ u = -Z (dPair δ u) := by
    ext r
    simp [vary,hz]
  simp [he]

theorem contains (k : Type*) [Field k] [Algebra k K] (Z : Pair K n →ₗ[K] Vec K q) :
    ContainsNormals Z (symbol k K n) (relations k Z) where
  plain := by
    intro u hz c hc
    rw [rank_one_iff _ _ _ hz]
    intro δ
    exact LinearMap.congr_fun hc (dPair δ u)
  stacked := by
    intro x _ u hz he b c hc
    rw [rank_one_iff _ _ _ hz]
    intro δ
    have hu : symbol k K n (dPair δ u) x = 0 := by
      ext i
      rw [dPair_symbol, he]
      simp
    have eq : c (Z (dPair δ u)) = b (symbol k K n (dPair δ u) x) :=
      LinearMap.congr_fun hc (dPair δ u)
    rw [eq,hu,map_zero]

def first (Z : Pair K n →ₗ[K] Vec K q) : Vec K n →ₗ[K] Vec K q :=
  Z.comp (LinearMap.inr K _ _)

lemma first_apply (Z : Pair K n →ₗ[K] Vec K q) (y : Vec K n) : first Z y = Z (0,y) := rfl

theorem rank_drop (k : Type*) [Field k] [Algebra k K] (hq : slots n < q)
    (Z : Pair K n →ₗ[K] Vec K q) (bad : ¬ Function.Injective (first Z)) :
    n < finrank K (relations k Z) := by
  obtain ⟨y,hy,hy'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (mt ker_eq_bot.mp bad)
  let u : Pair K n := (0,y)
  have hu : u ≠ 0 := fun h => hy' (congrArg Prod.snd h)
  let A := (LinearMap.range (first Z)).dualAnnihilator
  have mem (c : A) : c.val.smulRight u ∈ relations k Z := by
    rw [rank_one_iff Z c.val u hy]
    intro δ
    have he : Z (dPair δ u) = first Z (fun i => δ (y i)) := by
      simp [first_apply,u,dPair]
      rfl
    rw [he]
    exact (Submodule.mem_dualAnnihilator _).mp c.property _ ⟨_,rfl⟩
  let f : A →ₗ[K] relations k Z :=
    ((LinearMap.smulRightₗ.flip u).domRestrict A).codRestrict _ mem
  have hi : Function.Injective f := by
    intro c b h
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    have e : c.val z • u = b.val z • u := LinearMap.congr_fun (congrArg Subtype.val h) z
    exact smul_left_injective K hu e
  have hk : 0 < finrank K (LinearMap.ker (first Z)) := by
    refine (finrank_pos_iff (R := K) (M := ↥(LinearMap.ker (first Z)))).mpr ?_
    exact ⟨⟨⟨y,hy⟩,0,fun h => hy' (congrArg Subtype.val h)⟩⟩
  have ha := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range (first Z))
  have hb := (first Z).finrank_range_add_finrank_ker
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  change finrank K A ≤ finrank K (relations k Z) at hc
  change _ + finrank K A = _ at ha
  have hn : finrank K (Vec K n) = n := by simp [Vec]
  have hq' : finrank K (Vec K q) = q := by simp [Vec]
  have := rank_drop_gap hq
  omega

/-- A point with at most n independent differential relations necessarily
admits a full-rank stack for a direction defined over the base field.
No regularity, transversality or incidence assumption on Z is used. -/
theorem good_direction [Infinite k] (hn : 0 < n) (hq : slots n < q)
    (Z : Pair K n →ₗ[K] Vec K q) (low : finrank K (relations k Z) ≤ n) :
    Function.Injective (first Z) ∧ ∃ x : Vec k n, x ≠ 0 ∧
      ∀ u, Z u = 0 → symbol k K n u x = 0 → u = 0 := by
  have full : Function.Injective (first Z) := by
    by_contra h
    exact Nat.not_lt_of_ge low (rank_drop k hq Z h)
  refine ⟨full,?_⟩
  by_contra! h
  apply Nat.not_lt_of_ge low (conormal_gap hn hq Z full _ (contains k Z) ?_)
  intro x hx
  obtain ⟨u,hz,he,hu⟩ := h x hx
  exact ⟨u,hu,hz,he⟩

end Gromov.TwoJet
end
