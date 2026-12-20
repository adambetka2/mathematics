module

public import gromov.coordinates

@[expose] public section

/-! Bound the space of two-jet relations by the number of omitted
coordinates. The adjoint trace is computed on individual coordinates,
including both copies of a mixed second derivative. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial LinearMap Module

namespace Gromov.Universal

abbrev Tangent (n q : ℕ) (K : Type*) [Field K] := Vec K q →ₗ[K] Pair K n

variable {K : Type*} [Field K] {n q k d : ℕ}

def measure (t : Tangent n q K) (z : Index n q → K) : K :=
  ∑ r : Fin q, ((∑ i, ∑ j, z (r,unitMI j + unitMI i) *
    (t (Pi.single r 1)).1 (Sym2.mk i j)) + ∑ j, z (r,unitMI j) * (t (Pi.single r 1)).2 j)

def form : Tangent n q K →ₗ[K] Dual K (Index n q → K) :=
  LinearMap.mk₂ K measure
    (by intros; simp [measure,mul_add,Finset.sum_add_distrib]; exact add_add_add_comm _ _ _ _)
    (by intros; simp [measure,Finset.mul_sum,mul_add,mul_left_comm])
    (by intros; simp [measure,add_mul,Finset.sum_add_distrib]; exact add_add_add_comm _ _ _ _)
    (by intros; simp [measure,Finset.mul_sum,mul_add,mul_assoc])

lemma single_deg (i : Fin n) : deg (unitMI i) = 1 := by simp [deg,unitMI]

lemma form_congr (t : Tangent n q K) {z w : Index n q → K}
    (h : ∀ u ∈ level n q 2, z u = w u) : form t z = form t w := by
  have hh (r : Fin q) (i j : Fin n) : z (r,unitMI j + unitMI i) = w (r,unitMI j + unitMI i) :=
    h _ (mem_level.mpr ⟨fun e => by
      have hh : deg (unitMI j + unitMI i) = deg (0 : MI n) := congrArg deg e
      simp [deg_step,single_deg,show deg (0 : MI n) = 0 by simp [deg]] at hh,
      by simp [deg_step,single_deg]⟩)
  have hu (r : Fin q) (i : Fin n) : z (r,unitMI i) = w (r,unitMI i) :=
    h _ (mem_level.mpr ⟨fun e => (unitMI_pos i).ne (congrArg toLex e.symm),
      by simp [single_deg]⟩)
  change measure t z = measure t w
  simp only [measure,hh,hu]

lemma unit_ne_pair (i j l : Fin n) : unitMI l ≠ unitMI j + unitMI i := by
  intro h
  have he := congrArg deg h
  simp [deg_step,single_deg] at he

lemma double_slot (i j : Fin n) (p : SymSlot n) :
    unitMI j + unitMI i = pairIndex p ↔ Sym2.mk i j = p := by
  have he : pairIndex (Sym2.mk i j) = unitMI j + unitMI i := by
    unfold pairIndex
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨e,d⟩ | ⟨e,d⟩
    · rw [e,d,add_comm]
    · rw [e,d]
  rw [← he,pair_injective.eq_iff]

lemma trace_separates [CharZero K] (t : Tangent n q K) (h : ∀ z, form t z = 0) : t = 0 := by
  classical
  have hs (r : Fin q) : t (Pi.single r 1) = 0 := by
    apply Prod.ext
    · ext p
      let F := (Finset.univ : Finset (Fin n × Fin n)).filter
        fun b => Sym2.mk b.1 b.2 = p
      have hp : F.Nonempty := ⟨p.out,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Sym2.mk_fst_out_snd_out p⟩⟩
      have he := h (Pi.single (r,pairIndex p) 1)
      change measure t _ = 0 at he
      rw [measure,Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at he
      · have hv (l : Fin n) : unitMI l ≠ pairIndex p := unit_ne_pair _ _ l
        simp only [Pi.single_apply,Prod.mk.injEq, hv, and_false, ↓reduceIte, zero_mul,
          Finset.sum_const_zero,add_zero, true_and, double_slot,ite_mul,one_mul] at he
        have hsum : ∑ b ∈ F, (t (Pi.single r 1)).1 p = 0 := by
          unfold F
          rw [Finset.sum_filter,Fintype.sum_prod_type]
          convert he using 1
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : Sym2.mk i j = p <;> simp [h]
        rw [Finset.sum_const,nsmul_eq_mul] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast Finset.card_pos.mpr hp |>.ne')
      · intro s _ hsr
        simp [hsr]
    · ext i
      have he := h (Pi.single (r,unitMI i) 1)
      change measure t _ = 0 at he
      rw [measure,Finset.sum_eq_single_of_mem r (Finset.mem_univ _)] at he
      · have hv (l j : Fin n) : unitMI j + unitMI l ≠ unitMI i := (unit_ne_pair _ _ _).symm
        simpa [Pi.single_apply,hv,unit_inj] using he
      · intro s _ hsr
        simp [hsr]
  apply LinearMap.ext
  intro y
  have he : y = ∑ r, y r • (Pi.single r 1 : Vec K q) := by
    ext i
    simp [Pi.single_apply,Finset.sum_apply]
  rw [he,map_sum]
  simp [hs]

variable [Algebra ℝ K]

lemma vary_at (p : Point n q K) (δ : Derivation ℝ K K) (u : Pair K n) (r : Fin q) :
    vary (twoJet p) δ u r =
      (∑ i, ∑ j, δ (p (X (r,unitMI j + unitMI i))) * u.1 (Sym2.mk i j)) +
      ∑ j, δ (p (X (r,unitMI j))) * u.2 j := by
  change δ (twoJet p u r) - twoJet p (dPair δ u) r = _
  simp only [twoJet, LinearMap.coe_mk, AddHom.coe_mk, U, total_X, map_add, map_sum,
    Derivation.leibniz, smul_eq_mul, dPair, Finset.sum_add_distrib,
    mul_comm (u.1 _), mul_comm (u.2 _)]
  ring

lemma trace_vary (p : Point n q K) (δ : Derivation ℝ K K) (t : Tangent n q K) :
    traceForm (vary (twoJet p) δ) t = form t (fun j => δ (p (X j))) := by
  change (∑ r, vary (twoJet p) δ (t (Pi.single r 1)) r) = measure t (fun j => δ (p (X j)))
  exact Finset.sum_congr rfl fun r _ => vary_at p δ _ r

def extendZero (B : Finset (Index n q)) : (B → K) →ₗ[K] (Index n q → K) where
  toFun := fun x j => if h : j ∈ B then x ⟨j,h⟩ else 0
  map_add' := by intros; ext j; by_cases h : j ∈ B <;> simp [h]
  map_smul' := by intros; ext j; by_cases h : j ∈ B <;> simp [h]

theorem low_of_small [CharZero K] (p : Point n q K) (hk : 2 ≤ k) (h : Small p k d) :
    finrank K (relations ℝ (twoJet p)) ≤ d := by
  obtain ⟨S,hs,hi,hb⟩ := h
  let B := level n q k \ S
  let T := relations ℝ (twoJet p)
  let L : T →ₗ[K] Dual K (B → K) := {
    toFun := fun t => (form t.val).comp (extendZero B)
    map_add' := by intros; apply LinearMap.ext; intro z; simp
    map_smul' := by intros; apply LinearMap.ext; intro z; simp }
  have inj : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro t ht
    apply Subtype.ext
    apply trace_separates
    intro z
    obtain ⟨δ,hδ⟩ := prescribe p hi z
    let w (i : Index n q) := δ (p (X i))
    have hw : form t.val w = 0 := by
      rw [show w = (fun i => δ (p (X i))) from rfl,← trace_vary]
      have ht' : t.val ∈ relations ℝ (twoJet p) := t.property
      simp only [relations, Submodule.mem_iInf, LinearMap.mem_ker] at ht'
      exact ht' δ
    let y : B → K := fun i => z i - w i
    have e : form t.val (extendZero B y) = 0 := LinearMap.congr_fun ht y
    have hz : form t.val z = form t.val (extendZero B y + w) := by
      apply form_congr
      intro i h
      obtain ⟨hi,hdeg⟩ := mem_level.mp h
      by_cases his : i ∈ S
      · have hnot : i ∉ B := fun h => (Finset.mem_sdiff.mp h).2 his
        simp [extendZero,hnot,w,hδ i his]
      · have hin : i ∈ B := Finset.mem_sdiff.mpr ⟨mem_level.mpr ⟨hi,hdeg.trans hk⟩,his⟩
        simp [extendZero,hin,y]
    rw [hz,map_add,e,hw,add_zero]
  have bd := LinearMap.finrank_le_finrank_of_injective inj
  rw [Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_coe] at bd
  exact bd.trans hb

end Gromov.Universal
end
