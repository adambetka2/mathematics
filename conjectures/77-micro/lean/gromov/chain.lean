module

public import gromov.differential

@[expose] public section

/-! No change of generic point is required to exploit a free next derivative.
Differentiating a vector in the kernel produces an infinite chain. On its
finite-dimensional span the two evaluations have incompatible ranks. -/

set_option autoImplicit false
noncomputable section

open LinearMap Module

namespace Gromov

variable {K D B : Type*} [Field K] [CharZero K]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    [AddCommGroup B] [Module K B]

theorem chain_zero (P : Submodule K D) (A M : D →ₗ[K] B)
    (hi : ∀ u ∈ P, M u = 0 → u = 0)
    (v : ℕ → D) (hv : ∀ r, v r ∈ P)
    (hz : A (v 0) = 0) (step : ∀ r : ℕ, A (v (r+1)) = -((r:K)+1) • M (v r)) :
    v 0 = 0 := by
  let L := Submodule.span K (Set.range v)
  have incl : L ≤ P := Submodule.span_le.mpr (Set.range_subset_iff.mpr hv)
  have mem (r : ℕ) : v r ∈ L := Submodule.subset_span (Set.mem_range_self r)
  have sub : LinearMap.range (M.domRestrict L) ≤ LinearMap.range (A.domRestrict L) := by
    rw [range_domRestrict, range_domRestrict, Submodule.map_le_iff_le_comap]
    apply Submodule.span_le.mpr
    rintro _ ⟨r,rfl⟩
    change M (v r) ∈ Submodule.map A L
    have h : -((r:K)+1) • M (v r) ∈ Submodule.map A L := ⟨v (r+1), mem _,step r⟩
    exact (Submodule.smul_mem_iff _ (neg_ne_zero.mpr (by exact_mod_cast Nat.succ_ne_zero r :
      (r:K)+1 ≠ 0))).mp h
  have hm : Function.Injective (M.domRestrict L) :=
    (injective_iff_map_eq_zero _).mpr fun x h =>
      Subtype.ext (hi x.val (incl x.property) h)
  have ha := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj hm] at ha
  have hr := (A.domRestrict L).finrank_range_add_finrank_ker
  have hk : LinearMap.ker (A.domRestrict L) = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  have hu : (⟨v 0,mem 0⟩ : L) ∈ LinearMap.ker (A.domRestrict L) := hz
  rw [hk,Submodule.mem_bot] at hu
  exact congrArg Subtype.val hu

namespace TwoJet

variable {k : Type*} [Field k] [Algebra k K] {n q : ℕ}

omit [CharZero K] in
lemma diff_vector (δ : Derivation k K K) (u : Pair K n) (g : Vec K n)
    (x : Vec k n) (hg : ∀ i, δ (g i) = algebraMap k K (x i)) (j : Fin n) :
    δ (symbol K K n u g j) =
      symbol K K n (dPair δ u) g j + symbol k K n u x j := by
  simp only [symbol, dPair, coe_mk, AddHom.coe_mk, map_sum,
    smul_eq_mul, Derivation.leibniz, hg, Finset.sum_add_distrib, Algebra.smul_def]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

omit [CharZero K] in
lemma vary_zero_ker (Z : Pair K n →ₗ[K] Vec K q) (δ : Derivation k K K)
    (hd : vary Z δ = 0) {u : Pair K n} (hz : Z u = 0) : Z (dPair δ u) = 0 := by
  ext i
  have h := congrFun (LinearMap.congr_fun hd u) i
  simpa [vary,hz] using h

/-- If δ fixes the two-jet and carries a covector g to a good constant
direction x, evaluation at g already gives an injective stack. -/
theorem along_derivation (Z : Pair K n →ₗ[K] Vec K q)
    (δ : Derivation k K K) (hd : vary Z δ = 0)
    (g : Vec K n) (x : Vec k n) (hg : ∀ i, δ (g i) = algebraMap k K (x i))
    (good : ∀ u, Z u = 0 → symbol k K n u x = 0 → u = 0)
    (u : Pair K n) (hz : Z u = 0) (he : symbol K K n u g = 0) :
    u = 0 := by
  let v : ℕ → Pair K n := fun r => (dPair δ)^[r] u
  have vs (r : ℕ) : v (r+1) = dPair δ (v r) := Function.iterate_succ_apply' _ _ _
  have mem (r : ℕ) : Z (v r) = 0 := by
    induction r with
    | zero => exact hz
    | succ r ih => rw [vs]; exact vary_zero_ker Z δ hd ih
  apply chain_zero (LinearMap.ker Z) (Conormal.atDirection (symbol K K n) g)
    (Conormal.atDirection (symbol k K n) x) good v mem he
  intro r
  change symbol K K n (v (r+1)) g = -((r:K)+1) • symbol k K n (v r) x
  induction r with
  | zero =>
    rw [vs]
    ext i
    have h := diff_vector δ u g x hg i
    rw [he] at h
    change symbol K K n (dPair δ u) g i = (_ • symbol k K n u x) i
    simp at h ⊢
    exact eq_neg_of_add_eq_zero_left h.symm
  | succ r ih =>
    rw [vs (r+1)]
    ext i
    have h := diff_vector δ (v (r+1)) g x hg i
    rw [ih,Pi.smul_apply,smul_eq_mul,Derivation.leibniz, map_neg, map_add,
      Derivation.map_one_eq_zero, Derivation.map_natCast, ← dPair_symbol, ← vs] at h
    simp only [smul_eq_mul, add_zero, neg_zero, mul_zero] at h
    rw [Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
    rw [eq_sub_iff_add_eq.mpr h.symm]
    ring

end TwoJet
end Gromov
