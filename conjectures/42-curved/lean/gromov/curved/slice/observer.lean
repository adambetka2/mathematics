module

public import gromov.curved.slice.flow

@[expose] public section

/-! Constant terms of iterates along the field are independent finite coefficient functionals annihilating the formal ideal. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Slice
open MvPowerSeries

variable {σ K : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ]

abbrev Probe (σ K : Type) [Field K] := Series σ K →ₗ[K] K

def jet (V : Vector σ K) : ℕ → Probe σ K
  | 0 => coeff 0
  | k+1 => (jet V k).comp V.toLinearMap

def Short (L : Probe σ K) :=
  ∃ E : Finset (Power σ), ∀ F, (∀ a ∈ E, coeff a F = 0) → L F = 0

def lower (E : Finset (Power σ)) :=
  E.biUnion fun a => (Finset.antidiagonal a).image Prod.snd

omit [CharZero K] [Fintype σ] in
lemma lower_mul (E : Finset (Power σ)) (F G : Series σ K)
    (h : ∀ a ∈ lower E, coeff a G = 0) (a : Power σ) (ha : a ∈ E) :
    coeff a (F * G) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [h _ (Finset.mem_biUnion.mpr ⟨_,ha,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩),mul_zero]

omit [CharZero K] in
lemma jet_short (b : σ → Series σ K) (j : ℕ) : Short (jet (flow b) j) := by
  induction j with
  | zero => exact ⟨{0},fun F h => h _ (Finset.mem_singleton_self _)⟩
  | succ j ih =>
    obtain ⟨E,hE⟩ := ih
    refine ⟨Finset.univ.biUnion (fun i => (lower E).image (fun a => a + unit i)),fun F h => ?_⟩
    change jet (flow b) j (flow b F) = 0
    apply hE
    intro a ha
    rw [flow_apply,map_sum]
    refine Finset.sum_eq_zero fun i _ => lower_mul E _ _ ?_ _ ha
    intro d hd
    rw [coeff_pderiv,h _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
      Finset.mem_image.mpr ⟨d,hd,rfl⟩⟩),zero_mul]

omit [CharZero K] [Fintype σ] [DecidableEq σ] in
lemma jet_diag {V : Vector σ K} {w : σ} (h : V (X w) = 1) (j k : ℕ) :
    jet V j (X w ^ k) = if j = k then (k.factorial : K) else 0 := by
  induction j generalizing k with
  | zero =>
    change coeff 0 _ = _
    rw [coeff_zero_eq_constantCoeff_apply,map_pow,constantCoeff_X]
    cases k <;> simp
  | succ j ih =>
    change jet V j (V (X w ^ k)) = _
    cases k with
    | zero => simp
    | succ k =>
      rw [Derivation.leibniz_pow,h,smul_eq_mul,mul_one,map_nsmul,Nat.succ_sub_one,ih]
      by_cases he : j = k <;> simp [he,Nat.factorial_succ,nsmul_eq_mul]

variable {R : Type} [CommRing R] [Algebra ℚ R] {D : σ → Derivation ℚ R R}

lemma jet_zero {V : Vector σ K} {hc : Commutes D} {p : R →+* K}
    (h : ∀ F ∈ (RingHom.ker p).map (taylor hc p), V F ∈ (RingHom.ker p).map (taylor hc p))
    (j : ℕ) (F : Series σ K) (hf : F ∈ (RingHom.ker p).map (taylor hc p)) : jet V j F = 0 := by
  induction j generalizing F with
  | zero =>
    have he : (RingHom.ker p).map (taylor hc p) ≤ RingHom.ker constantCoeff := by
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      change constantCoeff (taylor hc p x) = 0
      rw [taylor_const]; exact hx
    change coeff 0 F = 0
    rw [coeff_zero_eq_constantCoeff_apply]
    exact he hf
  | succ j ih => exact ih _ (h _ hf)

open Module
theorem avoid (hc : Commutes D) (p : R →+* K) (ht : Tangential D (RingHom.ker p))
    (L : Finset (Power σ)) :
    ∃ B : Probe σ K, Short B ∧ (∀ a ∈ L, B (monomial a 1) = 0) ∧
      (∀ F ∈ (RingHom.ker p).map (taylor hc p), B F = 0) ∧ ∃ F, B F ≠ 0 := by
  obtain ⟨b,w,hw,hb⟩ := formal_flow hc p ht
  let k := L.card + 1
  let V := flow b
  let A : (Fin k → K) →ₗ[K] Probe σ K := {
    toFun := fun c => ∑ i, c i • jet V i.val
    map_add' := by intros; simp [add_smul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.smul_sum,mul_smul] }
  have ha (c) (F : Series σ K) : A c F = ∑ i, c i * jet V i.val F := by
    simp [A,LinearMap.sum_apply]
  let R₀ : (Fin k → K) →ₗ[K] (L → K) := LinearMap.pi fun a =>
    (LinearMap.applyₗ (monomial a.val (1 : K))).comp A
  have hn : LinearMap.ker R₀ ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simp [k])
  obtain ⟨c,hc',hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  refine ⟨A c,?_,fun a h => congrFun (LinearMap.mem_ker.mp hc') ⟨a,h⟩,?_,?_⟩
  · choose S hS using jet_short b
    refine ⟨Finset.univ.biUnion (fun i : Fin k => S i.val),fun F hF => ?_⟩
    rw [ha]
    apply Finset.sum_eq_zero
    intro i hi
    rw [show jet V i.val F = 0 from hS _ _ (fun a h => hF _ (Finset.mem_biUnion.mpr
      ⟨i,hi,h⟩)),mul_zero]
  · intro F hF
    rw [ha]
    exact Finset.sum_eq_zero fun i _ => by rw [show jet V i.val F = 0 from jet_zero hb _ _ hF,mul_zero]
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    refine ⟨X w ^ i.val,?_⟩
    change V (X w) = 1 at hw
    rw [ha]
    simp only [jet_diag hw,Fin.val_inj,mul_ite,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    exact mul_ne_zero hi (by exact_mod_cast i.val.factorial_ne_zero)

end Gromov.Curved.Conormal.Slice
end
