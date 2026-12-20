module

public import higher_order_pde.defs.waring
public import higher_order_pde.waring.algebra
public import higher_order_pde.engine.poly_pencil
public import gromov.seed

@[expose] public section

/-! Universal polynomial multiplier seed for the Differential Waring operator
`Φ_p(f) = ∑_{a=1}^q (df^a)^{⊗p}` at the sharp Gromov threshold `q > s_{n,p} = C(n + p - 1, p)`
for ALL `n ≥ 1` and ALL `p ≥ 2` (in particular `p = 3` and general `p ≥ 3`).

Proof architecture:
1. Build the formal adjoint rows `F_Waring n p q : Fin q → RowT n q (SymSlotP n p)` and verify
   `adjT P s h (F_Waring r) = linWaring_op P p s (Pi.single r (-h))`.
2. Define the truncated real adjoint family `A_Waring : Jet n (Fin q) ℝ → DensityP n p s →ₗ[ℝ] OutputsP n s q`
   with box side `s = sideP n p` giving `finrank (DensityP n p s) < finrank (OutputsP n s q)`.
3. Using simultaneous Veronese general position at degrees `p - 2` and `p - 1` plus triangular
   surjectivity of the constant-coefficient divergence `divP`, build a single nonzero polynomial
   `Q : RingX n q` such that whenever `atJet Z Q ≠ 0` and `M(Z).det ≠ 0`:
   - `S_bad = {a | contract2 (valueMapP e) (grad Z a) = 0}` has `S_bad.card ≤ symDim n (p - 2) - 1`;
   - for `a ∉ S_bad`, `family_tangent` + triangular `pulse` surjectivity puts `{a} × Box n s ⊆ range (A_Waring Z)`;
   - on any superset `S ⊇ S_bad` of size `symDim n (p - 2) - 1`, `atJet Z P_S ≠ 0` forces
     `π_S ∘ A_Waring Z` to be surjective;
   - hence `range (A_Waring Z) = ⊤`, contradicting `finrank E < finrank W`, forcing `valueMapP e = 0`.
4. Multiplying the `family_cramer_identity` by `Q` yields a universal nonzero polynomial multiplier
   `b = Q * det(symbolicMinor)^2 ∈ idealWaring n p q`! -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix Module Filter Topology
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.Waring

section FormalAdjoint

variable {n p q : ℕ}

/-- Formal adjoint rows of `linPhiP p` on `Fin q` in `RowT n q (SymSlotP n p)`. -/
def F_Waring (n p q : ℕ) (a : Fin q) : RowT n q (SymSlotP n p) :=
  ∑ t : SymSlotP n p, ∑ r : Fin p,
    nextT q (repT t r) (Finsupp.single (t, 0) (∏ m ∈ Finset.univ.erase r, U a (repT t m)))

/-- Multiplier ideal of the linearized Differential Waring operator `linPhiP p`. -/
def idealWaring (n p q : ℕ) : Ideal (RingX n q) :=
  idealT (F_Waring n p q)

/-- Abstract linearized Waring operator on a commuting differential algebra realization `P`. -/
def linWaring_op {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n q S) (p : ℕ) (t : SymSlotP n p) : (Fin q → S) →+ S where
  toFun Y := ∑ a : Fin q, ∑ r : Fin p,
    P.D (repT t r) (Y a) * ∏ m ∈ Finset.univ.erase r, P.ev (U a (repT t m))
  map_zero' := by simp
  map_add' Y₁ Y₂ := by
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

lemma adjT_F_Waring {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n q S) (s : SymSlotP n p) (h : S) (a : Fin q) :
    adjT P s h (F_Waring n p q a) = linWaring_op P p s (Pi.single a (-h)) := by
  unfold F_Waring linWaring_op
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_sum, Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · rw [map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [adjT_next, adjT_single]
      simp only [↓reduceIte, Realization.signed_zero, map_prod, Pi.single_eq_same, map_neg]
      ring
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
  · intro t _ hts
    rw [map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [adjT_next, adjT_single]
    simp [hts]

end FormalAdjoint

section SlotErasure

variable {n : ℕ}

lemma repT_mem {d : ℕ} (t : SymSlotP n d) (r : Fin d) : repT t r ∈ t.val := by
  have ht : t.val = Multiset.ofList (List.ofFn (repT t)) :=
    (congrArg Subtype.val (symOfTuple_repT t)).symm
  rw [ht, Multiset.mem_coe, List.mem_ofFn]
  exact ⟨r, rfl⟩

lemma multiset_map_univ_eq {d : ℕ} (t : SymSlotP n d) :
    Multiset.map (repT t) (Finset.univ : Finset (Fin d)).val = t.val := by
  have ht : t.val = Multiset.ofList (List.ofFn (repT t)) :=
    (congrArg Subtype.val (symOfTuple_repT t)).symm
  rw [ht, List.ofFn_eq_map]
  rfl

/-- Remove the `r`-th entry of `repT t` from a symmetric `p`-slot to obtain a symmetric `(p - 1)`-slot. -/
def eraseSlot {p : ℕ} (t : SymSlotP n p) (r : Fin p) : SymSlotP n (p - 1) :=
  ⟨t.val.erase (repT t r), by
    rw [Multiset.card_erase_of_mem (repT_mem t r), t.property]; rfl⟩

lemma eraseSlot_val_eq_map {p : ℕ} (t : SymSlotP n p) (r : Fin p) :
    (eraseSlot t r).val = Multiset.map (repT t) (Finset.univ.erase r).val := by
  unfold eraseSlot
  dsimp only
  have hu : (Finset.univ : Finset (Fin p)).val = r ::ₘ (Finset.univ.erase r).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase r _), Finset.insert_erase (Finset.mem_univ r)]
  rw [← multiset_map_univ_eq t, hu, Multiset.map_cons, Multiset.erase_cons_head]

lemma prod_erase_eq_veronese {p : ℕ} (w : Fin n → ℝ) (t : SymSlotP n p) (r : Fin p) :
    (∏ m ∈ Finset.univ.erase r, w (repT t m)) = veronese (p - 1) w (eraseSlot t r) := by
  unfold veronese
  change (Multiset.map (w ∘ repT t) (Finset.univ.erase r).val).prod =
    (Multiset.map (w ∘ repT (eraseSlot t r)) (Finset.univ : Finset (Fin (p - 1))).val).prod
  rw [← Multiset.map_map w (repT t), ← Multiset.map_map w (repT (eraseSlot t r)),
    ← eraseSlot_val_eq_map, multiset_map_univ_eq]

/-- Remove the `r`-th and `m`-th entries (`m ≠ r`) of `repT t` to obtain a symmetric `(p - 2)`-slot. -/
def eraseSlot2 {p : ℕ} (t : SymSlotP n p) (r : Fin p) (m : Fin p) (hm : m ∈ Finset.univ.erase r) :
    SymSlotP n (p - 2) :=
  ⟨Multiset.map (repT t) ((Finset.univ.erase r).erase m).val, by
    rw [Multiset.card_map, Finset.card_val, Finset.card_erase_of_mem hm,
      Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_fin]
    omega⟩

lemma prod_erase2_eq_veronese {p : ℕ} (w : Fin n → ℝ) (t : SymSlotP n p)
    (r m : Fin p) (hm : m ∈ Finset.univ.erase r) :
    (∏ l ∈ (Finset.univ.erase r).erase m, w (repT t l)) =
      veronese (p - 2) w (eraseSlot2 t r m hm) := by
  unfold veronese
  change (Multiset.map (w ∘ repT t) ((Finset.univ.erase r).erase m).val).prod =
    (Multiset.map (w ∘ repT (eraseSlot2 t r m hm))
      (Finset.univ : Finset (Fin (p - 2))).val).prod
  rw [← Multiset.map_map w (repT t), ← Multiset.map_map w (repT (eraseSlot2 t r m hm)),
    multiset_map_univ_eq]
  rfl

lemma slot_val_from_eraseSlot2 {p : ℕ} (t : SymSlotP n p)
    (r m : Fin p) (hm : m ∈ Finset.univ.erase r) :
    t.val = repT t r ::ₘ repT t m ::ₘ (eraseSlot2 t r m hm).val := by
  have h1 : (Finset.univ : Finset (Fin p)).val = r ::ₘ (Finset.univ.erase r).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase r _), Finset.insert_erase (Finset.mem_univ r)]
  have h2 : (Finset.univ.erase r).val = m ::ₘ ((Finset.univ.erase r).erase m).val := by
    rw [← Finset.insert_val_of_notMem (Finset.notMem_erase m _), Finset.insert_erase hm]
  rw [← multiset_map_univ_eq t, h1, h2, Multiset.map_cons, Multiset.map_cons]
  rfl

end SlotErasure

section TruncatedAdjoint

variable {n p q s : ℕ}

abbrev DensityP (n p s : ℕ) := (SymSlotP n p × Box n (s + 1)) → ℝ
abbrev OutputsP (n s q : ℕ) := (Fin q × Box n s) → ℝ

def extendP (e : DensityP n p s) (t : SymSlotP n p) (a : MI n) : ℝ :=
  if h : ∀ i, a i < s + 1 then e (t, fun i => ⟨a i, h i⟩) else 0

def restrictDensityP (s : ℕ) (u : SlotT n (SymSlotP n p) → ℝ) : DensityP n p s :=
  fun x => u (x.1, coord x.2)

lemma extendP_add (e₁ e₂ : DensityP n p s) (t : SymSlotP n p) :
    extendP (e₁ + e₂) t = extendP e₁ t + extendP e₂ t := by
  funext a; unfold extendP; simp only [Pi.add_apply]; split <;> simp

lemma extendP_smul (c : ℝ) (e : DensityP n p s) (t : SymSlotP n p) :
    extendP (c • e) t = c • extendP e t := by
  funext a; unfold extendP; simp only [Pi.smul_apply]; split <;> simp

lemma restrictP_extendP (e : DensityP n p s) :
    restrictDensityP s (fun x => extendP e x.1 x.2) = e := by
  funext ⟨t, α⟩
  unfold restrictDensityP extendP
  dsimp only
  have hlt : ∀ i, coord α i < s + 1 := fun i => (α i).isLt
  rw [dite_eq_left hlt]
  rfl

def valueMapP (n p s : ℕ) : DensityP n p s →ₗ[ℝ] (SymSlotP n p → ℝ) where
  toFun e t := extendP e t 0
  map_add' e₁ e₂ := by funext t; simp [extendP]
  map_smul' c e := by funext t; simp [extendP]

lemma restrictP_value (u : SlotT n (SymSlotP n p) → ℝ) (t : SymSlotP n p) :
    valueMapP n p s (restrictDensityP s u) t = u (t, 0) := by
  change extendP (restrictDensityP s u) t 0 = u (t, 0)
  unfold extendP restrictDensityP
  have hlt : ∀ i : Fin n, (0 : MI n) i < s + 1 := fun _ => Nat.zero_lt_succ s
  rw [dite_eq_left hlt]
  rfl

/-- Product of `p - 1` first-order shifted jet derivatives `∏_{m ≠ r} ∂_{I m} Y`. -/
def prodDerivs (Y : Scalar n ℝ) (I : Fin p → Fin n) (r : Fin p) : Scalar n ℝ :=
  timesProd (Finset.univ.erase r) (fun m => delta (I m) Y)

/-- Product of `p - 2` first-order shifted jet derivatives `∏_{l ≠ r, m} ∂_{I l} Y`. -/
def prodDerivs2 (Y : Scalar n ℝ) (I : Fin p → Fin n) (r m : Fin p) : Scalar n ℝ :=
  timesProd ((Finset.univ.erase r).erase m) (fun l => delta (I l) Y)

/-- Truncated real adjoint family `A_Waring` as a nonlinear (degree `p - 1`) family of linear maps
from `DensityP n p s` to `OutputsP n s q`. -/
def A_Waring (n p s q : ℕ) (Z : Jet n (Fin q) ℝ) : DensityP n p s →ₗ[ℝ] OutputsP n s q where
  toFun e := fun (a, α) =>
    ∑ t : SymSlotP n p, ∑ r : Fin p,
      times (extendP e t) (prodDerivs (Z a) (repT t) r) (coord α + unitMI (repT t r))
  map_add' e₁ e₂ := by
    funext ⟨a, α⟩
    simp only [Pi.add_apply, extendP_add, times_add_left, Finset.sum_add_distrib]
  map_smul' c e := by
    funext ⟨a, α⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendP_smul, times_scale_left,
      Finset.mul_sum]

/-- Box side guaranteeing `finrank (DensityP n p s) < finrank (OutputsP n s q)` whenever `symDim n p < q`. -/
def sideP (n p : ℕ) : ℕ := (symDim n p + 1) * n + 1

lemma waring_box_gap (hq : symDim n p < q) :
    finrank ℝ (DensityP n p (sideP n p)) < finrank ℝ (OutputsP n (sideP n p) q) := by
  simp only [DensityP, OutputsP, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    symSlotP_card, Box, Fintype.card_fun, Fintype.card_fin]
  have gap := Gromov.box_gap (symDim n p) 1 n (sideP n p) (by unfold sideP; omega)
  exact lt_of_lt_of_le gap (Nat.mul_le_mul_right _ hq)

/-- Exact directional derivative of `t ↦ A_Waring (Z + t • Pi.single a h) e` at `t = 0`. -/
def revWaring (n p s : ℕ) (Y : Scalar n ℝ) (e : DensityP n p s) :
    Scalar n ℝ →ₗ[ℝ] (Box n s → ℝ) where
  toFun h := fun α =>
    ∑ t : SymSlotP n p, ∑ r : Fin p, ∑ m ∈ Finset.univ.erase r,
      times (times (extendP e t) (prodDerivs2 Y (repT t) r m)) (delta (repT t m) h)
        (coord α + unitMI (repT t r))
  map_add' h₁ h₂ := by
    funext α
    have hd (i : Fin n) : delta i (h₁ + h₂) = delta i h₁ + delta i h₂ := rfl
    simp only [Pi.add_apply, hd, times_add, Finset.sum_add_distrib]
  map_smul' c h := by
    funext α
    have hd (i : Fin n) : delta i (c • h) = c • delta i h := rfl
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hd, times_scale, Finset.mul_sum]

lemma hasDerivAt_A_Waring_single (Z : Jet n (Fin q) ℝ) (e : DensityP n p s)
    (a : Fin q) (h : Scalar n ℝ) :
    HasDerivAt (fun τ : ℝ => A_Waring n p s q (Z + τ • (Pi.single a h : Jet n (Fin q) ℝ)) e)
      (fun p' : Fin q × Box n s => if p'.1 = a then revWaring n p s (Z a) e h p'.2 else 0) 0 := by
  let H : Jet n (Fin q) ℝ := Pi.single a h
  change HasDerivAt (fun τ : ℝ => A_Waring n p s q (Z + τ • H) e) _ 0
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : ContinuousLinearMap.toSpanSingleton ℝ
      (fun p' : Fin q × Box n s => if p'.1 = a then revWaring n p s (Z a) e h p'.2 else 0) =
      ContinuousLinearMap.pi fun p' : Fin q × Box n s =>
        ContinuousLinearMap.toSpanSingleton ℝ
          (if p'.1 = a then revWaring n p s (Z a) e h p'.2 else 0) := by
    ext p'; simp
  rw [hpi, hasFDerivAt_pi]
  intro ⟨b, α⟩
  suffices HasDerivAt (fun τ : ℝ => A_Waring n p s q (Z + τ • H) e (b, α))
      (if b = a then revWaring n p s (Z a) e h α else 0) 0 by
    exact this.hasFDerivAt
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte]
    have hHb : H b = h := by simp [H]
    have hterm (t : SymSlotP n p) (r : Fin p) :
        HasDerivAt
          (fun τ : ℝ => times (extendP e t)
            (prodDerivs ((Z + τ • H) b) (repT t) r) (coord α + unitMI (repT t r)))
          (∑ m ∈ Finset.univ.erase r,
            times (times (extendP e t) (prodDerivs2 (Z b) (repT t) r m)) (delta (repT t m) h)
              (coord α + unitMI (repT t r))) 0 := by
      have hlin_f : ∀ m ∈ Finset.univ.erase r, ∀ c : MI n,
          HasDerivAt (fun τ : ℝ => delta (repT t m) ((Z + τ • H) b) c)
            (delta (repT t m) h c) 0 := by
        intro m _ c
        have heq : (fun τ : ℝ => delta (repT t m) ((Z + τ • H) b) c) =
            fun τ : ℝ => Z b (c + unitMI (repT t m)) + τ * h (c + unitMI (repT t m)) := by
          funext τ; simp [delta, hHb]
        rw [heq]
        have hd := (hasDerivAt_const (0 : ℝ) (Z b (c + unitMI (repT t m)))).add
          ((hasDerivAt_id (0 : ℝ)).mul_const (h (c + unitMI (repT t m))))
        rw [zero_add, one_mul] at hd
        exact hd
      have hpd : ∀ c : MI n, HasDerivAt
          (fun τ : ℝ => prodDerivs ((Z + τ • H) b) (repT t) r c)
          (∑ m ∈ Finset.univ.erase r,
            times (delta (repT t m) h) (prodDerivs2 (Z b) (repT t) r m) c) 0 := by
        intro c
        simpa [prodDerivs, prodDerivs2] using
          hasDerivAt_timesProd (Finset.univ.erase r)
            (fun m τ => delta (repT t m) ((Z + τ • H) b))
            (fun m => delta (repT t m) h) hlin_f c
      have ht := hasDerivAt_times (f := fun _ => extendP e t) (f' := 0)
        (fun c => hasDerivAt_const 0 _) hpd (coord α + unitMI (repT t r))
      rw [times_zero_left, zero_add] at ht
      have hlin_sum :
          times (extendP e t) (fun c => ∑ m ∈ Finset.univ.erase r,
            times (delta (repT t m) h) (prodDerivs2 (Z b) (repT t) r m) c)
            (coord α + unitMI (repT t r)) =
          ∑ m ∈ Finset.univ.erase r,
            times (times (extendP e t) (prodDerivs2 (Z b) (repT t) r m)) (delta (repT t m) h)
              (coord α + unitMI (repT t r)) := by
        have haux : ∀ (T : Finset (Fin p)) (G : Fin p → Scalar n ℝ),
            times (extendP e t) (fun c => ∑ m ∈ T, G m c) (coord α + unitMI (repT t r)) =
              ∑ m ∈ T, times (extendP e t) (G m) (coord α + unitMI (repT t r)) := by
          intro T G
          induction T using Finset.induction_on with
          | empty => simp only [Finset.sum_empty]; exact times_zero_right ..
          | insert u S hu ih =>
            have hfn : (fun c => ∑ m ∈ insert u S, G m c) = G u + fun c => ∑ m ∈ S, G m c := by
              funext c; exact Finset.sum_insert hu
            rw [hfn, times_add, Finset.sum_insert hu, ih]
        rw [haux]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [times_comm_fun (delta (repT t m) h), ← times_assoc]
      rw [hlin_sum] at ht
      exact ht
    simpa [A_Waring, revWaring] using
      HasDerivAt.fun_sum fun t (_ : t ∈ Finset.univ) =>
        HasDerivAt.fun_sum fun r (_ : r ∈ Finset.univ) => hterm t r
  · simp only [hba, ↓reduceIte]
    have hconst : (fun τ : ℝ => A_Waring n p s q (Z + τ • H) e (b, α)) =
        fun _ => A_Waring n p s q Z e (b, α) := by
      funext τ
      have hzb : (Z + τ • H) b = Z b := by simp [H, Pi.single_eq_of_ne hba]
      unfold A_Waring
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [hzb]
    rw [hconst]
    exact hasDerivAt_const 0 _

end TruncatedAdjoint

section ContractionAndReverse

variable {n p q s : ℕ}

/-- Gradient covector `∇f^a(0)` extracted from a real jet `Y : Scalar n ℝ`. -/
def gradVec (Y : Scalar n ℝ) : Fin n → ℝ :=
  fun i => Y (unitMI i)

/-- Contraction of a symmetric `p`-tensor `v` with `(p - 2)` copies of `w : Fin n → ℝ`
producing a symmetric 2-tensor on `SymSlot n`. -/
def contract2 (p : ℕ) (v : SymSlotP n p → ℝ) (w : Fin n → ℝ) (p₂ : SymSlot n) : ℝ :=
  ∑ t : SymSlotP n p, ∑ r : Fin p, ∑ m ∈ Finset.univ.erase r,
    if Sym2.mk (repT t r) (repT t m) = p₂ then
      v t * ∏ l ∈ (Finset.univ.erase r).erase m, w (repT t l)
    else 0

/-- Coefficient of the degree-`(p - 2)` Veronese vector in `contract2 p v w p₂`. -/
def coeff2 (p : ℕ) (v : SymSlotP n p → ℝ) (p₂ : SymSlot n) (t'' : SymSlotP n (p - 2)) : ℝ :=
  ∑ t : SymSlotP n p, ∑ r : Fin p, ∑ m : Fin p,
    if h : m ∈ Finset.univ.erase r then
      if Sym2.mk (repT t r) (repT t m) = p₂ ∧ eraseSlot2 t r m h = t'' then v t else 0
    else 0

lemma contract2_eq_sum_veronese (v : SymSlotP n p → ℝ) (w : Fin n → ℝ) (p₂ : SymSlot n) :
    contract2 p v w p₂ = ∑ t'' : SymSlotP n (p - 2), coeff2 p v p₂ t'' * veronese (p - 2) w t'' := by
  unfold contract2 coeff2
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  have hrhs :
      (∑ m : Fin p, ∑ t'' : SymSlotP n (p - 2),
        (if h : m ∈ Finset.univ.erase r then
          if Sym2.mk (repT t r) (repT t m) = p₂ ∧ eraseSlot2 t r m h = t'' then v t else 0
        else 0) * veronese (p - 2) w t'') =
      ∑ m ∈ Finset.univ.erase r, ∑ t'' : SymSlotP n (p - 2),
        (if h : m ∈ Finset.univ.erase r then
          if Sym2.mk (repT t r) (repT t m) = p₂ ∧ eraseSlot2 t r m h = t'' then v t else 0
        else 0) * veronese (p - 2) w t'' := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase r))]
    intro m _ hm
    simp [hm]
  rw [hrhs]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.sum_eq_single_of_mem (eraseSlot2 t r m hm) (Finset.mem_univ _)]
  · simp only [hm, ↓reduceDIte, and_true]
    split_ifs
    · rw [prod_erase2_eq_veronese w t r m hm]
    · simp
  · intro t'' _ ht''
    simp [hm, Ne.symm ht'']

/-- If `p ≥ 2` and `v ≠ 0`, then `coeff2 p v` has a nonzero entry `(p₂, t'')`. -/
lemma coeff2_ne_zero (hp : 2 ≤ p) {v : SymSlotP n p → ℝ} (hv : v ≠ 0) :
    ∃ (p₂ : SymSlot n) (t'' : SymSlotP n (p - 2)), coeff2 p v p₂ t'' ≠ 0 := by
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hv
  let r₀ : Fin p := ⟨0, by omega⟩
  let m₀ : Fin p := ⟨1, by omega⟩
  have hm₀ : m₀ ∈ Finset.univ.erase r₀ :=
    Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [r₀, m₀] at this, Finset.mem_univ _⟩
  let p₂ : SymSlot n := Sym2.mk (repT t₀ r₀) (repT t₀ m₀)
  let t₀'' : SymSlotP n (p - 2) := eraseSlot2 t₀ r₀ m₀ hm₀
  refine ⟨p₂, t₀'', ?_⟩
  unfold coeff2
  rw [Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ _)]
  · have hpos : 0 < ∑ r : Fin p, ∑ m : Fin p,
        if h : m ∈ Finset.univ.erase r then
          if Sym2.mk (repT t₀ r) (repT t₀ m) = p₂ ∧ eraseSlot2 t₀ r m h = t₀'' then (1 : ℕ) else 0
        else 0 := by
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨r₀, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨m₀, Finset.mem_univ _, ?_⟩
      simp [hm₀, p₂, t₀'']
    have heq : (∑ r : Fin p, ∑ m : Fin p,
        if h : m ∈ Finset.univ.erase r then
          if Sym2.mk (repT t₀ r) (repT t₀ m) = p₂ ∧ eraseSlot2 t₀ r m h = t₀'' then v t₀ else 0
        else 0) =
        ((∑ r : Fin p, ∑ m : Fin p,
          if h : m ∈ Finset.univ.erase r then
            if Sym2.mk (repT t₀ r) (repT t₀ m) = p₂ ∧ eraseSlot2 t₀ r m h = t₀'' then (1 : ℕ) else 0
          else 0 : ℕ) : ℝ) * v t₀ := by
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [heq]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hpos.ne') ht₀
  · intro t _ htt₀
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun m _ => ?_
    split_ifs with h1 h2
    · exfalso
      apply htt₀
      apply Subtype.ext
      rw [slot_val_from_eraseSlot2 t r m h1, slot_val_from_eraseSlot2 t₀ r₀ m₀ hm₀, h2.2]
      rcases Sym2.eq_iff.mp h2.1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [ha, hb]
      · rw [ha, hb, Multiset.cons_swap]
    · rfl
    · rfl

/-- If every `symDim n (p - 2)` gradients have linearly independent `(p - 2)`-Veronese vectors,
then for any nonzero `v`, AT MOST `symDim n (p - 2) - 1` indices satisfy `contract2 p v (w a) = 0`. -/
lemma bad_card_lt (hp : 2 ≤ p) {w : Fin q → Fin n → ℝ}
    (hver : ∀ S : Finset (Fin q), S.card = symDim n (p - 2) →
      LinearIndependent ℝ (fun a : S => veronese (p - 2) (w a.val)))
    {v : SymSlotP n p → ℝ} (hv : v ≠ 0) :
    (Finset.univ.filter fun a : Fin q => contract2 p v (w a) = 0).card < symDim n (p - 2) := by
  classical
  by_contra hge
  push Not at hge
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
  have hli := hver S hS_card
  have hspan_top : Submodule.span ℝ (Set.range (fun a : S => veronese (p - 2) (w a.val))) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_coe, hS_card, Module.finrank_pi, symSlotP_card]
  obtain ⟨p₂, t₀'', hc_ne⟩ := coeff2_ne_zero hp hv
  let φ : (SymSlotP n (p - 2) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => ∑ t'' : SymSlotP n (p - 2), coeff2 p v p₂ t'' * u t''
      map_add' := fun u₁ u₂ => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t'' _ => by ring }
  have hker : ∀ u ∈ Submodule.span ℝ (Set.range (fun a : S => veronese (p - 2) (w a.val))),
      φ u = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      have ha : contract2 p v (w a.val) = 0 := (Finset.mem_filter.mp (hS_sub a.property)).2
      have hp2 := congrFun ha p₂
      rw [contract2_eq_sum_veronese] at hp2
      exact hp2
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [map_smul, hx, smul_zero]
  have h0 := hker (Pi.single t₀'' 1) (by rw [hspan_top]; trivial)
  apply hc_ne
  simpa [φ, Pi.single_apply] using h0

/-- Principal-part extraction for `revWaring` on high-degree pulses `h`. -/
lemma revWaring_top (Y : Scalar n ℝ) (e : DensityP n p s) (h : Scalar n ℝ) (α : Box n s)
    (hlow : ∀ c, deg c < deg (coord α) + 2 → h c = 0) :
    revWaring n p s Y e h α =
      ∑ p₂ : SymSlot n, contract2 p (valueMapP n p s e) (gradVec Y) p₂ *
        h (coord α + pairIndex p₂) := by
  unfold revWaring
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hterm (t : SymSlotP n p) (r : Fin p) (m : Fin p) :
      times (times (extendP e t) (prodDerivs2 Y (repT t) r m)) (delta (repT t m) h)
        (coord α + unitMI (repT t r)) =
      (valueMapP n p s e t * ∏ l ∈ (Finset.univ.erase r).erase m, gradVec Y (repT t l)) *
        h (coord α + pairIndex (Sym2.mk (repT t r) (repT t m))) := by
    rw [times_principal]
    · have h0 : times (extendP e t) (prodDerivs2 Y (repT t) r m) 0 =
          valueMapP n p s e t * ∏ l ∈ (Finset.univ.erase r).erase m, gradVec Y (repT t l) := by
        rw [times_zero]
        congr 1
        unfold prodDerivs2
        rw [timesProd_zero]
        refine Finset.prod_congr rfl fun l _ => ?_
        simp [delta, gradVec]
      rw [h0]
      congr 1
      unfold delta pairIndex
      have hpair : unitMI (repT t r) + unitMI (repT t m) =
          unitMI (Sym2.mk (repT t r) (repT t m)).out.1 +
          unitMI (Sym2.mk (repT t r) (repT t m)).out.2 := by
        rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk (repT t r) (repT t m))) with
          ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2]
        · rw [h1, h2, add_comm]
      rw [add_assoc, hpair]
    · intro c hc
      exact hlow (c + unitMI (repT t m)) (by rw [deg_step]; rw [deg_step] at hc; omega)
  have hsum : (∑ t : SymSlotP n p, ∑ r : Fin p, ∑ m ∈ Finset.univ.erase r,
      times (times (extendP e t) (prodDerivs2 Y (repT t) r m)) (delta (repT t m) h)
        (coord α + unitMI (repT t r))) =
      ∑ t : SymSlotP n p, ∑ r : Fin p, ∑ m ∈ Finset.univ.erase r,
        (valueMapP n p s e t * ∏ l ∈ (Finset.univ.erase r).erase m, gradVec Y (repT t l)) *
          h (coord α + pairIndex (Sym2.mk (repT t r) (repT t m))) := by
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun m _ => hterm t r m
  rw [hsum]
  unfold contract2
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_eq_single_of_mem (Sym2.mk (repT t r) (repT t m)) (Finset.mem_univ _)]
  · simp
  · intro p₂ _ hp₂; simp [Ne.symm hp₂]

/-- Triangular surjectivity of `revWaring n p s Y e` whenever `contract2 p (valueMapP e) (gradVec Y) ≠ 0`. -/
theorem revWaring_surjective (Y : Scalar n ℝ) (e : DensityP n p s)
    (hne : contract2 p (valueMapP n p s e) (gradVec Y) ≠ 0) :
    Function.Surjective (revWaring n p s Y e) := by
  classical
  let c2 : SymSlot n → ℝ := contract2 p (valueMapP n p s e) (gradVec Y)
  let F := Finset.univ.filter fun p₂ : SymSlot n => c2 p₂ ≠ 0
  have hF : F.Nonempty := by
    obtain ⟨p₂, hp₂⟩ := Function.ne_iff.mp hne
    exact ⟨p₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₂⟩⟩
  obtain ⟨p₂, hp₂F, hmax⟩ := F.exists_max_image (fun t => toLex (pairIndex t)) hF
  have hp₂_ne : c2 p₂ ≠ 0 := (Finset.mem_filter.mp hp₂F).2
  have hp₂_max : ∀ t : SymSlot n, c2 t ≠ 0 → toLex (pairIndex t) ≤ toLex (pairIndex p₂) :=
    fun t ht => hmax t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  have hpulse_top (α β : Box n s) (hdeg : deg (coord α) ≤ deg (coord β)) :
      revWaring n p s Y e (pulse p₂ β) α =
        ∑ t : SymSlot n, c2 t * pulse p₂ β (coord α + pairIndex t) := by
    apply revWaring_top
    intro c hc
    apply ite_eq_right
    intro eq
    rw [eq, deg_add, pair_degree] at hc
    omega
  have hpivot (α : Box n s) : revWaring n p s Y e (pulse p₂ α) α = c2 p₂ := by
    rw [hpulse_top α α le_rfl, Finset.sum_eq_single_of_mem p₂ (Finset.mem_univ _)]
    · simp [pulse]
    · intro t _ ht
      have hn : coord α + pairIndex t ≠ coord α + pairIndex p₂ :=
        fun h => ht (pair_injective (add_left_cancel h))
      simp [pulse, hn]
  have habove (α β : Box n s) (hdeg : deg (coord α) ≤ deg (coord β))
      (hlex : deg (coord α) = deg (coord β) → toLex (coord α) < toLex (coord β)) :
      revWaring n p s Y e (pulse p₂ β) α = 0 := by
    rw [hpulse_top α β hdeg]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases ht : c2 t = 0
    · rw [ht, zero_mul]
    have hn : coord α + pairIndex t ≠ coord β + pairIndex p₂ := by
      intro eq
      have dg := congrArg deg eq
      rw [deg_add, deg_add, pair_degree, pair_degree] at dg
      have hlt := hlex (by omega)
      have hne' : toLex (coord α + pairIndex t) < toLex (coord β + pairIndex p₂) := by
        change toLex (coord α) + toLex (pairIndex t) < toLex (coord β) + toLex (pairIndex p₂)
        exact add_lt_add_of_lt_of_le hlt (hp₂_max t ht)
      exact hne'.ne (congrArg toLex eq)
    simp [pulse, hn]
  suffices Function.Injective ((revWaring n p s Y e).comp (pack (k := s) p₂)) by
    intro w
    obtain ⟨c, hc⟩ := LinearMap.injective_iff_surjective.mp this w
    exact ⟨pack p₂ c, hc⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  by_contra hc_ne
  let Ssupp := Finset.univ.filter fun α : Box n s => c α ≠ 0
  have hSsupp : Ssupp.Nonempty := by
    obtain ⟨α, hα⟩ := Function.ne_iff.mp hc_ne
    exact ⟨α, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩⟩
  obtain ⟨d, hd, hmin⟩ := Ssupp.exists_min_image (fun α => deg (coord α)) hSsupp
  let G := Ssupp.filter fun α => deg (coord α) = deg (coord d)
  obtain ⟨α, hα, hle⟩ := G.exists_min_image (fun α => toLex (coord α))
    ⟨d, Finset.mem_filter.mpr ⟨hd, rfl⟩⟩
  obtain ⟨hαS, hαd⟩ := Finset.mem_filter.mp hα
  have h := congrFun hc α
  change revWaring n p s Y e (pack p₂ c) α = 0 at h
  simp only [pack, Fintype.linearCombination_apply, map_sum, map_smul,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single_of_mem α (Finset.mem_univ _)] at h
  · rw [hpivot] at h
    exact (mul_ne_zero (Finset.mem_filter.mp hαS).2 hp₂_ne) h
  · intro β _ hβα
    by_cases hz : c β = 0
    · rw [hz, zero_mul]
    have hβ : β ∈ Ssupp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩
    have bd : deg (coord α) ≤ deg (coord β) := hαd.trans_le (hmin β hβ)
    have bl : deg (coord α) = deg (coord β) → toLex (coord α) < toLex (coord β) := by
      intro eq
      have hβG : β ∈ G := Finset.mem_filter.mpr ⟨hβ, eq.symm.trans hαd⟩
      exact lt_of_le_of_ne (hle β hβG) fun heq => hβα (coord_injective (toLex.injective heq.symm))
    rw [habove α β bd bl, mul_zero]

end ContractionAndReverse

section ConstantDivergence

variable {n p q s : ℕ}

/-- Constant-coefficient divergence `DensityP n p s →ₗ[ℝ] (SymSlotP n (p - 1) × Box n s → ℝ)`
arising at any linear map `Z_lin`. -/
def divP (n p s : ℕ) : DensityP n p s →ₗ[ℝ] (SymSlotP n (p - 1) × Box n s → ℝ) where
  toFun e := fun (t', α) =>
    ∑ t : SymSlotP n p, ∑ r : Fin p,
      if eraseSlot t r = t' then extendP e t (coord α + unitMI (repT t r)) else 0
  map_add' e₁ e₂ := by
    funext ⟨t', α⟩
    simp only [Pi.add_apply, extendP_add]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  map_smul' c e := by
    funext ⟨t', α⟩
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, extendP_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring

/-- Insert coordinate `i0` into a symmetric `(p - 1)`-slot to get a symmetric `p`-slot (for `p ≥ 1`). -/
def consSlot (hp : 1 ≤ p) (i0 : Fin n) (t' : SymSlotP n (p - 1)) : SymSlotP n p :=
  ⟨i0 ::ₘ t'.val, by rw [Multiset.card_cons, t'.property]; omega⟩

lemma consSlot_injective (hp : 1 ≤ p) (i0 : Fin n) : Function.Injective (consSlot hp i0) := by
  intro t₁ t₂ h
  apply Subtype.ext
  have hval := congrArg Subtype.val h
  exact (Multiset.cons_inj_right i0).mp hval

lemma count_consSlot_lt (hp : 1 ≤ p) (i0 : Fin n) (t' t'' : SymSlotP n (p - 1)) (r : Fin p)
    (heq : eraseSlot (consSlot hp i0 t'') r = t') (hne : repT (consSlot hp i0 t'') r ≠ i0) :
    Multiset.count i0 t''.val < Multiset.count i0 t'.val := by
  have hval : t'.val = (i0 ::ₘ t''.val).erase (repT (consSlot hp i0 t'') r) :=
    congrArg Subtype.val heq.symm
  rw [hval, Multiset.count_erase_of_ne (Ne.symm hne), Multiset.count_cons_self]
  omega

/-- Triangular surjectivity of `divP n p s` for every `n ≥ 1`, `p ≥ 1`, `s : ℕ`. -/
theorem divP_surjective (hn : 0 < n) (hp : 1 ≤ p) :
    Function.Surjective (divP n p s) := by
  classical
  let i0 : Fin n := ⟨0, hn⟩
  let shift0 (α : Box n s) : Box n (s + 1) :=
    fun j => if j = i0 then ⟨(α j).val + 1, by have := (α j).isLt; omega⟩
             else ⟨(α j).val, by have := (α j).isLt; omega⟩
  have hshift0_coord (α : Box n s) : coord (shift0 α) = coord α + unitMI i0 := by
    funext j
    by_cases hj : j = i0
    · subst hj; simp [shift0, coord, unitMI]
    · simp [shift0, coord, unitMI, hj]
  -- Embed `u : SymSlotP n (p - 1) × Box n s → ℝ` into `DensityP n p s` supported on `consSlot hp i0 t'`
  -- at `shift0 α`! Since `divP ∘ embed0` is triangular in `Multiset.count i0 t'.val`, it is injective,
  -- hence surjective by finite-dimensionality!
  let embed0 : (SymSlotP n (p - 1) × Box n s → ℝ) →ₗ[ℝ] DensityP n p s :=
    { toFun := fun u (t, β) =>
        if h : ∃ t' α, consSlot hp i0 t' = t ∧ shift0 α = β then
          u (h.choose, h.choose_spec.choose)
        else 0
      map_add' := fun u₁ u₂ => by funext ⟨t, β⟩; dsimp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c u => by funext ⟨t, β⟩; dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> simp }
  have hshift0_inj : Function.Injective shift0 := by
    intro α₁ α₂ h
    funext j
    have hj := congrArg Fin.val (congrFun h j)
    by_cases hji : j = i0
    · subst hji; apply Fin.ext; simp [shift0] at hj; omega
    · apply Fin.ext; simpa [shift0, hji] using hj
  have hembed_at (u : SymSlotP n (p - 1) × Box n s → ℝ) (t' : SymSlotP n (p - 1)) (α : Box n s) :
      extendP (embed0 u) (consSlot hp i0 t') (coord α + unitMI i0) = u (t', α) := by
    unfold extendP
    have hlt : ∀ j, (coord α + unitMI i0) j < s + 1 := by
      intro j; by_cases hj : j = i0 <;> simp [coord, unitMI, hj]
    rw [dite_eq_left hlt]
    have hbox : (fun j => ⟨(coord α + unitMI i0) j, hlt j⟩ : Box n (s + 1)) = shift0 α := by
      funext j; apply Fin.ext; by_cases hj : j = i0 <;> simp [shift0, coord, unitMI, hj]
    rw [hbox]
    simp only [embed0, LinearMap.coe_mk, AddHom.coe_mk]
    have hex : ∃ t₁ α₁, consSlot hp i0 t₁ = consSlot hp i0 t' ∧ shift0 α₁ = shift0 α :=
      ⟨t', α, rfl, rfl⟩
    rw [dite_eq_left hex]
    have ht1 : hex.choose = t' := consSlot_injective hp i0 hex.choose_spec.choose_spec.1
    have hα1 : hex.choose_spec.choose = α := hshift0_inj hex.choose_spec.choose_spec.2
    exact congrArg u (Prod.ext ht1 hα1)
  have hembed_zero_of_not (u : SymSlotP n (p - 1) × Box n s → ℝ) (t : SymSlotP n p) (b : MI n)
      (hnot : ¬ ∃ t', consSlot hp i0 t' = t) :
      extendP (embed0 u) t b = 0 := by
    unfold extendP
    split_ifs with hlt
    · simp only [embed0, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dite_eq_right]
      rintro ⟨t', _, ht', _⟩
      exact hnot ⟨t', ht'⟩
    · rfl
  suffices Function.Injective ((divP n p s).comp embed0) by
    intro w
    obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp this w
    exact ⟨embed0 u, hu⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro u hu
  -- Show `u (t', α) = 0` by strong induction on `c = Multiset.count i0 t'.val`!
  suffices ∀ c : ℕ, ∀ t' : SymSlotP n (p - 1), Multiset.count i0 t'.val = c →
      ∀ α : Box n s, u (t', α) = 0 by
    funext ⟨t', α⟩; exact this _ t' rfl α
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro t' hct' α
    have h0 := congrFun hu (t', α)
    change ∑ t : SymSlotP n p, ∑ r : Fin p,
      (if eraseSlot t r = t' then extendP (embed0 u) t (coord α + unitMI (repT t r)) else 0) = 0 at h0
    rw [Finset.sum_eq_single_of_mem (consSlot hp i0 t') (Finset.mem_univ _)] at h0
    · -- Only `r` with `repT (consSlot hp i0 t') r = i0` survive!
      have hdiag : (∑ r : Fin p,
          if eraseSlot (consSlot hp i0 t') r = t' then
            extendP (embed0 u) (consSlot hp i0 t') (coord α + unitMI (repT (consSlot hp i0 t') r))
          else 0) =
          ((Multiset.count i0 (consSlot hp i0 t').val : ℕ) : ℝ) * u (t', α) := by
        have hcount : Multiset.count i0 (consSlot hp i0 t').val =
            (Finset.univ.filter fun r : Fin p => repT (consSlot hp i0 t') r = i0).card := by
          have hval : (consSlot hp i0 t').val =
              Multiset.ofList (List.ofFn (repT (consSlot hp i0 t'))) :=
            (congrArg Subtype.val (symOfTuple_repT (consSlot hp i0 t'))).symm
          rw [hval, Multiset.coe_count, List.count_ofFn]
        rw [hcount, ← nsmul_eq_mul, ← Finset.sum_const,
          ← Finset.sum_subset (Finset.filter_subset (fun r : Fin p => repT (consSlot hp i0 t') r = i0) Finset.univ)]
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hri : repT (consSlot hp i0 t') r = i0 := (Finset.mem_filter.mp hr).2
          have her : eraseSlot (consSlot hp i0 t') r = t' := by
            apply Subtype.ext
            change (consSlot hp i0 t').val.erase (repT (consSlot hp i0 t') r) = t'.val
            rw [hri]
            simp [consSlot]
          simp [her, hri, hembed_at]
        · intro r _ hr
          have hne : repT (consSlot hp i0 t') r ≠ i0 := by
            intro heq; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩)
          split_ifs with her
          · exfalso
            have hlt := count_consSlot_lt hp i0 t' t' r her hne
            omega
          · rfl
      rw [hdiag] at h0
      have hpos : (0 : ℕ) < Multiset.count i0 (consSlot hp i0 t').val := by
        simp [consSlot]
      exact (mul_eq_zero.mp h0).resolve_left (Nat.cast_ne_zero.mpr hpos.ne')
    · intro t _ ht_ne
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with her
      · by_cases hex : ∃ t'', consSlot hp i0 t'' = t
        · obtain ⟨t'', rfl⟩ := hex
          have hne : repT (consSlot hp i0 t'') r ≠ i0 := by
            intro hri
            apply ht_ne
            have hteq : t'' = t' := by
              apply Subtype.ext
              have hval := congrArg Subtype.val her
              change (consSlot hp i0 t'').val.erase (repT (consSlot hp i0 t'') r) = t'.val at hval
              rw [hri] at hval
              simpa [consSlot] using hval
            rw [hteq]
          have hlt := count_consSlot_lt hp i0 t' t'' r her hne
          unfold extendP
          split_ifs with hltb
          · simp only [embed0, LinearMap.coe_mk, AddHom.coe_mk]
            split_ifs with hex2
            · have ht2 : hex2.choose = t'' := consSlot_injective hp i0 hex2.choose_spec.choose_spec.1
              exact ih (Multiset.count i0 hex2.choose.val) (by rw [ht2, ← hct']; exact hlt)
                hex2.choose rfl hex2.choose_spec.choose
            · rfl
          · rfl
        · exact hembed_zero_of_not u t _ hex
      · rfl

/-- Linear jet `Z_lin w` having gradient `w a` at order 1 and zero at all other orders. -/
def linearJet (w : Fin q → Fin n → ℝ) : Jet n (Fin q) ℝ :=
  fun a β => if h : ∃ i : Fin n, β = unitMI i then w a h.choose else 0

lemma delta_linearJet (w : Fin q → Fin n → ℝ) (a : Fin q) (i : Fin n) :
    delta i (linearJet w a) = (w a i) • oneScalar n := by
  funext b
  unfold delta linearJet oneScalar
  by_cases hb : b = 0
  · subst hb
    have hex : ∃ j : Fin n, (0 : MI n) + unitMI i = unitMI j := ⟨i, zero_add _⟩
    rw [dite_eq_left hex]
    have hch : hex.choose = i := unit_inj (by simpa using hex.choose_spec.symm)
    rw [hch]
    simp
  · have hno : ¬ ∃ j : Fin n, b + unitMI i = unitMI j := by
      rintro ⟨j, hj⟩
      have hd := congrArg deg hj
      rw [deg_step] at hd
      have hdj : deg (unitMI j) = 1 := by
        simpa [show deg (0 : MI n) = 0 by simp [deg]] using deg_step (0 : MI n) j
      have hdb0 : deg b = 0 := by omega
      apply hb
      funext k
      have hle : b k ≤ deg b := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
      have h0 : (0 : MI n) k = 0 := rfl
      omega
    rw [dite_eq_right hno]
    simp [hb]

lemma A_Waring_linearJet (w : Fin q → Fin n → ℝ) (e : DensityP n p s) (a : Fin q) (α : Box n s) :
    A_Waring n p s q (linearJet w) e (a, α) =
      ∑ t' : SymSlotP n (p - 1), veronese (p - 1) (w a) t' * divP n p s e (t', α) := by
  unfold A_Waring divP
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hterm (t : SymSlotP n p) (r : Fin p) :
      times (extendP e t) (prodDerivs (linearJet w a) (repT t) r) (coord α + unitMI (repT t r)) =
        veronese (p - 1) (w a) (eraseSlot t r) * extendP e t (coord α + unitMI (repT t r)) := by
    unfold prodDerivs
    have hcongr : timesProd (Finset.univ.erase r) (fun m => delta (repT t m) (linearJet w a)) =
        timesProd (Finset.univ.erase r) (fun m => (w a (repT t m)) • oneScalar n) :=
      timesProd_congr rfl fun m _ => delta_linearJet w a (repT t m)
    rw [hcongr, timesProd_const, times_scale, times_one_right, prod_erase_eq_veronese]
  simp_rw [hterm]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single_of_mem (eraseSlot t r) (Finset.mem_univ _)]
  · simp
  · intro t' _ ht'; simp [Ne.symm ht']

/-- Restriction of `OutputsP n s q` to coordinates in `S ⊆ Fin q`. -/
def restrictOutputs (S : Finset (Fin q)) : OutputsP n s q →ₗ[ℝ] (S × Box n s → ℝ) where
  toFun y := fun (a, α) => y (a.val, α)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- At `linearJet w`, whenever `{veronese (p - 1) (w a) : a ∈ S}` is linearly independent,
the restricted adjoint `restrictOutputs S ∘ A_Waring (linearJet w)` is SURJECTIVE! -/
lemma restrict_A_Waring_linearJet_surjective (hn : 0 < n) (hp : 1 ≤ p)
    (w : Fin q → Fin n → ℝ) (S : Finset (Fin q))
    (hli : LinearIndependent ℝ (fun a : S => veronese (p - 1) (w a.val))) :
    Function.Surjective ((restrictOutputs S).comp (A_Waring n p s q (linearJet w))) := by
  let L := Fintype.linearCombination ℝ (fun a : S => veronese (p - 1) (w a.val))
  have hinj : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hli
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  intro y
  let u : SymSlotP n (p - 1) × Box n s → ℝ :=
    fun (t', α) => ∑ b : S, π (Pi.single t' 1) b * y (b, α)
  obtain ⟨e, he⟩ := divP_surjective (n := n) (p := p) (s := s) hn hp u
  refine ⟨e, ?_⟩
  funext ⟨a, α⟩
  change A_Waring n p s q (linearJet w) e (a.val, α) = y (a, α)
  rw [A_Waring_linearJet, he]
  simp only [u, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hcoef (b : S) :
      (∑ t' : SymSlotP n (p - 1), veronese (p - 1) (w a.val) t' * π (Pi.single t' 1) b) =
        if b = a then 1 else 0 := by
    have hdecomp : veronese (p - 1) (w a.val) =
        ∑ t' : SymSlotP n (p - 1), (veronese (p - 1) (w a.val) t') • Pi.single t' (1 : ℝ) := by
      funext s'
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem s' (Finset.mem_univ _)]
      · simp
      · intro t' _ ht'; simp [Ne.symm ht']
    have h1 := congrFun (LinearMap.congr_fun hπ (Pi.single a 1)) b
    change π (L (Pi.single a 1)) b = (Pi.single a (1 : ℝ) : S → ℝ) b at h1
    have hL : L (Pi.single a 1) = veronese (p - 1) (w a.val) := by
      simp [L, Fintype.linearCombination_apply, Pi.single_apply]
    rw [hL, hdecomp, map_sum] at h1
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, Pi.single_apply] at h1
    exact h1
  have hstep : (∑ b : S, ∑ t' : SymSlotP n (p - 1),
      veronese (p - 1) (w a.val) t' * (π (Pi.single t' 1) b * y (b, α))) =
      ∑ b : S, (if b = a then 1 else 0) * y (b, α) := by
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hcoef b, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t' _ => by ring
  rw [hstep]
  simp

end ConstantDivergence

section UniversalSeed

variable {n p q : ℕ}

/-- Observed rows in `equationsT (F_Waring n p q)` corresponding to `(a, α)`. -/
def obsWaring (n p q : ℕ) (a : Fin q) (α : MI n) : RowT n q (SymSlotP n p) :=
  wordDT q (word_exists α).choose (F_Waring n p q a)

lemma obsWaring_mem (a : Fin q) (α : MI n) :
    obsWaring n p q a α ∈ equationsT (F_Waring n p q) :=
  wordT_mem (F_Waring n p q) a _

lemma agreesP {s : ℕ} (u : SlotT n (SymSlotP n p) → ℝ) (t : SymSlotP n p) (α : Box n s)
    (i : Fin n) (Y : Scalar n ℝ) :
    times (fun c => u (t, c)) Y (coord α + unitMI i) =
      times (extendP (restrictDensityP s u) t) Y (coord α + unitMI i) := by
  rw [times_symm, times_symm (extendP _ t)]
  apply times_agree
  intro b hb
  have hlt (j : Fin n) : b j < s + 1 := by
    have ha : coord α j < s := (α j).isLt
    have h := hb j
    simp only [Pi.add_apply, unitMI] at h
    split at h <;> omega
  unfold extendP
  rw [dite_eq_left hlt]
  rfl

lemma obsWaring_test {s : ℕ} (Z : Jet n (Fin q) ℝ) (u : SlotT n (SymSlotP n p) → ℝ)
    (a : Fin q) (α : Box n s) :
    atJet Z (testT q u (obsWaring n p q a (coord α))) =
      A_Waring n p s q Z (restrictDensityP s u) (a, α) := by
  unfold obsWaring F_Waring A_Waring
  dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hw : wordDT q (word_exists (coord α)).choose
      (nextT q (repT t r) (Finsupp.single (t, 0) (∏ m ∈ Finset.univ.erase r, U a (repT t m)))) =
      wordDT q (repT t r :: (word_exists (coord α)).choose)
        (Finsupp.single (t, 0) (∏ m ∈ Finset.univ.erase r, U a (repT t m))) := rfl
  rw [hw, wordDT_single_test]
  have hd : ∀ j, (repT t r :: (word_exists (coord α)).choose).count j =
      (coord α + unitMI (repT t r)) j := by
    intro j
    by_cases hj : repT t r = j
    · subst hj; simp [(word_exists (coord α)).choose_spec, unitMI]
    · simp [(word_exists (coord α)).choose_spec, unitMI, hj, Ne.symm hj]
  have hjet : jetEval Z (∏ m ∈ Finset.univ.erase r, U a (repT t m)) =
      prodDerivs (Z a) (repT t) r := by
    rw [jetEval_finset_prod]
    exact timesProd_congr rfl fun m _ => jetEval_U Z a (repT t m)
  rw [hjet]
  have hadd0 : (fun c => u (t, c + 0)) = fun c => u (t, c) := by funext c; simp
  rw [hadd0, ← times_word _ _ _ _ hd]
  exact agreesP u t α (repT t r) _

/-- Contraction, symbolic minor, solve row, and lifted row for `F_Waring n p q`. -/
def contractWaring {m : ℕ} (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) :
    RowT n q (SymSlotP n p) :=
  ∑ x : Fin q × Box n (sideP n p),
    (MvPolynomial.C (π (Pi.single x 1) i) : RingX n q) • obsWaring n p q x.1 (coord x.2)

lemma contractWaring_mem {m : ℕ} (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) :
    contractWaring (n := n) (p := p) (q := q) π i ∈ equationsT (F_Waring n p q) :=
  (equationsT _).sum_mem fun _ _ => (equationsT _).smul_mem _ (obsWaring_mem _ _)

lemma contractWaring_eval {m : ℕ} (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m)
    (Z : Jet n (Fin q) ℝ) (u : SlotT n (SymSlotP n p) → ℝ) :
    atJet Z (testT q u (contractWaring (n := n) (p := p) (q := q) π i)) =
      π (A_Waring n p (sideP n p) q Z (restrictDensityP (sideP n p) u)) i := by
  let w := A_Waring n p (sideP n p) q Z (restrictDensityP (sideP n p) u)
  have ex : (∑ x, w x • (Pi.single x 1 : OutputsP n (sideP n p) q)) = w := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro x _ hx; simp [Ne.symm hx]
  have h := congrFun (congrArg π ex) i
  rw [← h]
  have ec (r : ℝ) : atJet Z (MvPolynomial.C r) = r := MvPolynomial.eval_C _
  simp only [contractWaring, map_sum, map_smul, smul_eq_mul, map_mul, ec, obsWaring_test,
    Finset.sum_apply, Pi.smul_apply, w]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def symbolicMinorWaring {m : ℕ} (f : Fin m → DensityP n p (sideP n p))
    (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin m) (RingX n q) :=
  Matrix.of fun i j =>
    testT q (fun x => extendP (f j) x.1 x.2) (contractWaring (n := n) (p := p) (q := q) π i)

lemma symbolicMinorWaring_eval {m : ℕ} (f : Fin m → DensityP n p (sideP n p))
    (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (Z : Jet n (Fin q) ℝ) :
    (atJet Z).mapMatrix (symbolicMinorWaring f π) =
      familyMinor (A_Waring n p (sideP n p) q) f π Z := by
  ext i j
  change atJet Z (testT q (fun x => extendP (f j) x.1 x.2) (contractWaring π i)) = _
  rw [contractWaring_eval, restrictP_extendP]
  rfl

def solveRowWaring {m : ℕ} (f : Fin m → DensityP n p (sideP n p))
    (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) : RowT n q (SymSlotP n p) :=
  ∑ j, (symbolicMinorWaring f π).adjugate i j • contractWaring π j

def liftRowWaring {m : ℕ} (f : Fin m → DensityP n p (sideP n p))
    (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (t : SymSlotP n p) : RowT n q (SymSlotP n p) :=
  (symbolicMinorWaring f π).det •
    ∑ i, (MvPolynomial.C (valueMapP n p (sideP n p) (f i) t) : RingX n q) • solveRowWaring f π i

lemma liftRowWaring_mem {m : ℕ} (f : Fin m → DensityP n p (sideP n p))
    (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (t : SymSlotP n p) :
    liftRowWaring f π t ∈ equationsT (F_Waring n p q) := by
  let S := equationsT (F_Waring n p q)
  exact S.smul_mem _ (S.sum_mem fun i _ => S.smul_mem _
    (S.sum_mem fun j _ => S.smul_mem _ (contractWaring_mem π j)))

lemma liftRowWaring_eval {m : ℕ} (f : Fin m → DensityP n p (sideP n p))
    (π : OutputsP n (sideP n p) q →ₗ[ℝ] (Fin m → ℝ)) (t : SymSlotP n p)
    (Z : Jet n (Fin q) ℝ) (u : SlotT n (SymSlotP n p) → ℝ) :
    let e := restrictDensityP (sideP n p) u
    let M := familyMinor (A_Waring n p (sideP n p) q) f π Z
    atJet Z (testT q u (liftRowWaring f π t)) =
      (M.det • valueMapP n p (sideP n p)
        (∑ i, (M.adjugate *ᵥ π (A_Waring n p (sideP n p) q Z e)) i • f i)) t := by
  dsimp only
  have ec (r : ℝ) : atJet Z (MvPolynomial.C r) = r := MvPolynomial.eval_C _
  have hsolve (i : Fin m) :
      atJet Z (testT q u (solveRowWaring f π i)) =
        ((familyMinor (A_Waring n p (sideP n p) q) f π Z).adjugate *ᵥ
          π (A_Waring n p (sideP n p) q Z (restrictDensityP (sideP n p) u))) i := by
    rw [← symbolicMinorWaring_eval f π Z, ← RingHom.map_adjugate]
    simp only [solveRowWaring, map_sum, map_smul, smul_eq_mul, map_mul, contractWaring_eval,
      Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [liftRowWaring, map_smul, map_sum, smul_eq_mul, map_mul, RingHom.map_det,
    symbolicMinorWaring_eval, ec, hsolve, Pi.smul_apply, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Lift a gradient polynomial in `MvPolynomial (Fin q × Fin n) ℝ` to `RingX n q`. -/
def liftGradPoly (P : MvPolynomial (Fin q × Fin n) ℝ) : RingX n q :=
  MvPolynomial.rename (fun pair : Fin q × Fin n => (pair.1, unitMI pair.2)) P

lemma atJet_liftGradPoly (Z : Jet n (Fin q) ℝ) (P : MvPolynomial (Fin q × Fin n) ℝ) :
    atJet Z (liftGradPoly P) = MvPolynomial.eval (fun pair : Fin q × Fin n => Z pair.1 (unitMI pair.2)) P := by
  unfold atJet liftGradPoly
  rw [MvPolynomial.eval_rename]
  rfl

/-- For any fixed `S : Finset (Fin q)` where `restrictOutputs S ∘ A_Waring (linearJet w)` is surjective,
there exists a polynomial `P_S : RingX n q` with `atJet (linearJet w) P_S ≠ 0` such that
`atJet Z P_S ≠ 0` implies `restrictOutputs S ∘ A_Waring Z` is surjective! -/
lemma exists_restrict_surj_poly (w : Fin q → Fin n → ℝ) (S : Finset (Fin q))
    (hsurj : Function.Surjective ((restrictOutputs S).comp (A_Waring n p (sideP n p) q (linearJet w)))) :
    ∃ P : RingX n q,
      atJet (linearJet w) P ≠ 0 ∧
      ∀ Z : Jet n (Fin q) ℝ, atJet Z P ≠ 0 →
        Function.Surjective ((restrictOutputs S).comp (A_Waring n p (sideP n p) q Z)) := by
  classical
  obtain ⟨σ, hσ⟩ := LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr hsurj)
  let g : S × Box n (sideP n p) → DensityP n p (sideP n p) := fun idx => σ (Pi.single idx 1)
  let symM : Matrix (S × Box n (sideP n p)) (S × Box n (sideP n p)) (RingX n q) :=
    Matrix.of fun idx₁ idx₂ =>
      testT q (fun x => extendP (g idx₂) x.1 x.2) (obsWaring n p q idx₁.1.val (coord idx₁.2))
  have hMeval (Z : Jet n (Fin q) ℝ) :
      (atJet Z).mapMatrix symM =
        Matrix.of fun idx₁ idx₂ => A_Waring n p (sideP n p) q Z (g idx₂) (idx₁.1.val, idx₁.2) := by
    ext idx₁ idx₂
    change atJet Z (testT q (fun x => extendP (g idx₂) x.1 x.2)
      (obsWaring n p q idx₁.1.val (coord idx₁.2))) = _
    rw [obsWaring_test, restrictP_extendP]
    rfl
  refine ⟨symM.det, ?_, ?_⟩
  · rw [RingHom.map_det, hMeval]
    have h1 : (Matrix.of fun idx₁ idx₂ : S × Box n (sideP n p) =>
        A_Waring n p (sideP n p) q (linearJet w) (g idx₂) (idx₁.1.val, idx₁.2)) = 1 := by
      ext idx₁ idx₂
      have heq := congrFun (LinearMap.congr_fun hσ (Pi.single idx₂ 1)) idx₁
      simpa [g, restrictOutputs, Pi.single_apply, Matrix.one_apply] using heq
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  · intro Z hne y
    rw [RingHom.map_det, hMeval] at hne
    let M := Matrix.of fun idx₁ idx₂ : S × Box n (sideP n p) =>
      A_Waring n p (sideP n p) q Z (g idx₂) (idx₁.1.val, idx₁.2)
    let c : S × Box n (sideP n p) → ℝ := (M.det)⁻¹ • (M.adjugate *ᵥ y)
    refine ⟨∑ idx, c idx • g idx, ?_⟩
    funext idx₁
    change A_Waring n p (sideP n p) q Z (∑ idx, c idx • g idx) (idx₁.1.val, idx₁.2) = y idx₁
    rw [map_sum, Finset.sum_apply]
    have hmv : (∑ idx, (A_Waring n p (sideP n p) q Z (c idx • g idx)) (idx₁.1.val, idx₁.2)) =
        (M *ᵥ c) idx₁ := by
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, M, Matrix.mulVec, dotProduct, Matrix.of_apply]
      exact Finset.sum_congr rfl fun idx _ => mul_comm _ _
    rw [hmv]
    have hMc : M *ᵥ c = y := by
      have hMdet : M.det ≠ 0 := hne
      simp only [c, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul]
      rw [inv_mul_cancel₀ hMdet, one_smul]
    rw [hMc]

/-- **Sharp Universal Polynomial Multiplier Seed for Differential Waring `Φ_p`**
(Gromov Items 13–15, p. 9 & Item 53, p. 48):
for EVERY `n ≥ 1`, EVERY `p ≥ 2` (in particular `p = 3` and general `p ≥ 3`), and EVERY
`q > s_{n,p} = C(n + p - 1, p)`, there exists a universal nonzero polynomial multiplier
`b ∈ idealWaring n p q`! -/
theorem waring_universal_seed (hn : 0 < n) (hp : 2 ≤ p) (hq : symDim n p < q) :
    ∃ b : RingX n q, b ∈ idealWaring n p q ∧ b ≠ 0 := by
  classical
  have hp1 : 1 ≤ p := by omega
  have hdm2 : symDim n (p - 2) ≤ symDim n p := symDim_mono hn (by omega)
  have hdm1 : symDim n (p - 2) - 1 ≤ symDim n (p - 1) :=
    (Nat.sub_le _ _).trans (symDim_mono hn (by omega))
  -- Step 1: pick a single Veronese general-position tuple `w : Fin q → Fin n → ℝ`
  -- simultaneously good for degrees `p - 2` and `p - 1`, and witness polynomial `P_Ver`!
  let F_ver : Finset (Finset (Fin q)) := Finset.univ.filter fun S => S.card = symDim n (p - 2)
  have hver_each : ∀ S : F_ver, ∃ P : MvPolynomial (Fin q × Fin n) ℝ,
      P ≠ 0 ∧ ∀ w : Fin q → Fin n → ℝ,
        MvPolynomial.eval (fun pair => w pair.1 pair.2) P ≠ 0 →
        LinearIndependent ℝ (fun a : S.val => veronese (p - 2) (w a.val)) :=
    fun S => exists_veronese_minor_poly S.val (le_of_eq (Finset.mem_filter.mp S.property).2)
  choose Pver_each hPver_ne hPver_li using hver_each
  let F_sub : Finset (Finset (Fin q)) := Finset.univ.filter fun S => S.card = symDim n (p - 2) - 1
  have hsub_each : ∀ S : F_sub, ∃ P : MvPolynomial (Fin q × Fin n) ℝ,
      P ≠ 0 ∧ ∀ w : Fin q → Fin n → ℝ,
        MvPolynomial.eval (fun pair => w pair.1 pair.2) P ≠ 0 →
        LinearIndependent ℝ (fun a : S.val => veronese (p - 1) (w a.val)) :=
    fun S => exists_veronese_minor_poly S.val ((Finset.mem_filter.mp S.property).2.le.trans hdm1)
  choose Psub_each hPsub_ne hPsub_li using hsub_each
  let P_all_w : MvPolynomial (Fin q × Fin n) ℝ :=
    (∏ S : F_ver, Pver_each S) * (∏ S : F_sub, Psub_each S)
  have hP_all_ne : P_all_w ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun S _ => hPver_ne S)
      (Finset.prod_ne_zero_iff.mpr fun S _ => hPsub_ne S)
  have hex_w : ∃ x : Fin q × Fin n → ℝ, MvPolynomial.eval x P_all_w ≠ 0 := by
    by_contra hall; push Not at hall; exact hP_all_ne (MvPolynomial.funext hall)
  obtain ⟨xw, hxw⟩ := hex_w
  let w₀ : Fin q → Fin n → ℝ := fun a i => xw (a, i)
  have hxw_eq : (fun pair : Fin q × Fin n => w₀ pair.1 pair.2) = xw := by funext ⟨_, _⟩; rfl
  rw [← hxw_eq, map_mul, map_prod, map_prod] at hxw
  have hw₀_ver : ∀ S : F_ver, MvPolynomial.eval (fun pair => w₀ pair.1 pair.2) (Pver_each S) ≠ 0 := by
    intro S h0; apply hxw; rw [Finset.prod_eq_zero (Finset.mem_univ S) h0, zero_mul]
  have hw₀_sub : ∀ S : F_sub, MvPolynomial.eval (fun pair => w₀ pair.1 pair.2) (Psub_each S) ≠ 0 := by
    intro S h0; apply hxw; rw [Finset.prod_eq_zero (Finset.mem_univ S) h0, mul_zero]
  -- Step 2: build the surjectivity minor polynomial `P_S : RingX n q` for every `S ∈ F_sub`!
  have hsurj_each : ∀ S : F_sub, ∃ P : RingX n q,
      atJet (linearJet w₀) P ≠ 0 ∧
      ∀ Z : Jet n (Fin q) ℝ, atJet Z P ≠ 0 →
        Function.Surjective ((restrictOutputs S.val).comp (A_Waring n p (sideP n p) q Z)) :=
    fun S => exists_restrict_surj_poly w₀ S.val
      (restrict_A_Waring_linearJet_surjective hn hp1 w₀ S.val (hPsub_li S w₀ (hw₀_sub S)))
  choose Psurj hPsurj_w₀ hPsurj_imp using hsurj_each
  -- Combine into a single nonzero polynomial `Q : RingX n q`!
  let Q : RingX n q := (∏ S : F_ver, liftGradPoly (Pver_each S)) * (∏ S : F_sub, Psurj S)
  have hQ_w₀ : atJet (linearJet w₀) Q ≠ 0 := by
    rw [map_mul, map_prod, map_prod]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun S _ => ?_)
      (Finset.prod_ne_zero_iff.mpr fun S _ => hPsurj_w₀ S)
    rw [atJet_liftGradPoly]
    have hgrad : (fun pair : Fin q × Fin n => linearJet w₀ pair.1 (unitMI pair.2)) =
        fun pair => w₀ pair.1 pair.2 := by
      funext ⟨a, i⟩
      have h := congrFun (delta_linearJet w₀ a i) 0
      simpa [delta, oneScalar] using h
    rw [hgrad]
    exact hw₀_ver S
  have hQ_ne : Q ≠ 0 := fun h0 => hQ_w₀ (by rw [h0, map_zero])
  -- Step 3: take maximal-rank basis `f` and compressor `π` of `A_Waring`!
  obtain ⟨m, Z_max, f, hi_max, hm_max⟩ := family_maximal (A_Waring n p (sideP n p) q)
  obtain ⟨π, hπ_max⟩ := familyMinor_unit hi_max
  let detPoly : RingX n q := (symbolicMinorWaring f π).det
  have hdet_ne : detPoly ≠ 0 := by
    intro h0
    have h := congrArg (atJet Z_max) h0
    rw [map_zero, RingHom.map_det, symbolicMinorWaring_eval, hπ_max, Matrix.det_one] at h
    exact one_ne_zero h
  -- Step 4: prove `atJet Z Q ≠ 0 ∧ (familyMinor ... Z).det ≠ 0 → ker (A_Waring Z) ≤ ker valueMapP`!
  have hker_of_good : ∀ Z : Jet n (Fin q) ℝ,
      atJet Z Q ≠ 0 → (familyMinor (A_Waring n p (sideP n p) q) f π Z).det ≠ 0 →
      ∀ e : DensityP n p (sideP n p), A_Waring n p (sideP n p) q Z e = 0 →
        valueMapP n p (sideP n p) e = 0 := by
    intro Z hQZ hdetZ e he
    by_contra hv_ne
    have hliZ : LinearIndependent ℝ (A_Waring n p (sideP n p) q Z ∘ f) :=
      family_independent_of_det hdetZ
    rw [map_mul, map_prod, map_prod] at hQZ
    have hQZ_ver : ∀ S : F_ver, atJet Z (liftGradPoly (Pver_each S)) ≠ 0 := by
      intro S h0; apply hQZ; rw [Finset.prod_eq_zero (Finset.mem_univ S) h0, zero_mul]
    have hQZ_surj : ∀ S : F_sub, atJet Z (Psurj S) ≠ 0 := by
      intro S h0; apply hQZ; rw [Finset.prod_eq_zero (Finset.mem_univ S) h0, mul_zero]
    -- Bound the bad coordinates `S_bad`!
    let S_bad : Finset (Fin q) :=
      Finset.univ.filter fun a : Fin q => contract2 p (valueMapP n p (sideP n p) e) (gradVec (Z a)) = 0
    have hbad_lt : S_bad.card < symDim n (p - 2) := by
      apply bad_card_lt hp _ hv_ne
      intro S hS_card
      let SF : F_ver := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card⟩⟩
      have hne' := hQZ_ver SF
      rw [atJet_liftGradPoly] at hne'
      exact hPver_li SF (fun a => gradVec (Z a)) hne'
    have hbad_le : S_bad.card ≤ symDim n (p - 2) - 1 := by omega
    obtain ⟨S, hS_sup, hS_card⟩ :=
      Finset.exists_superset_card_eq hbad_le (by rw [Fintype.card_fin]; omega)
    -- Show `range (A_Waring Z) = ⊤`!
    have hrange_top : LinearMap.range (A_Waring n p (sideP n p) q Z) = ⊤ := by
      rw [eq_top_iff]
      intro y _
      -- First match `y` on `S` using `Psurj`!
      let SF : F_sub := ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_card⟩⟩
      have hsurjS := hPsurj_imp SF Z (hQZ_surj SF)
      obtain ⟨eS, heS⟩ := hsurjS (restrictOutputs S y)
      let rem : OutputsP n (sideP n p) q := y - A_Waring n p (sideP n p) q Z eS
      have hremS : ∀ a ∈ S, ∀ α, rem (a, α) = 0 := by
        intro a ha α
        have h1 := congrFun heS (⟨a, ha⟩, α)
        change A_Waring n p (sideP n p) q Z eS (a, α) = y (a, α) at h1
        simp [rem, h1]
      -- Now match `rem` on each `a ∉ S` via `revWaring_surjective` + `family_tangent`!
      have hrem_mem : rem ∈ LinearMap.range (A_Waring n p (sideP n p) q Z) := by
        have hdecomp : rem = ∑ a ∈ Finset.univ \ S,
            (fun p' : Fin q × Box n (sideP n p) => if p'.1 = a then rem (a, p'.2) else 0) := by
          funext ⟨b, α⟩
          rw [Finset.sum_apply]
          by_cases hb : b ∈ S
          · rw [hremS b hb α]
            symm
            refine Finset.sum_eq_zero fun a ha => ?_
            have hba : b ≠ a := fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hb)
            simp [hba]
          · rw [Finset.sum_eq_single_of_mem b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩)]
            · simp
            · intro a _ hab; simp [Ne.symm hab]
        rw [hdecomp]
        refine Submodule.sum_mem _ fun a ha => ?_
        have ha_not_bad : a ∉ S_bad := fun hbad => (Finset.mem_sdiff.mp ha).2 (hS_sup hbad)
        have hc2_ne : contract2 p (valueMapP n p (sideP n p) e) (gradVec (Z a)) ≠ 0 := by
          intro h0; exact ha_not_bad (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
        obtain ⟨h, hh⟩ := revWaring_surjective (Z a) e hc2_ne (fun α => rem (a, α))
        have hderiv := hasDerivAt_A_Waring_single Z e a h
        have hcont : ∀ j : Fin m, ContinuousAt
            (fun τ : ℝ => A_Waring n p (sideP n p) q (Z + τ • (Pi.single a h : Jet n (Fin q) ℝ)) (f j)) 0 :=
          fun j => (hasDerivAt_A_Waring_single Z (f j) a h).continuousAt
        have htan := family_tangent hliZ hm_max hcont he hderiv
        have hv_eq : (fun p' : Fin q × Box n (sideP n p) =>
            if p'.1 = a then revWaring n p (sideP n p) (Z a) e h p'.2 else 0) =
            fun p' : Fin q × Box n (sideP n p) => if p'.1 = a then rem (a, p'.2) else 0 := by
          funext ⟨b, α⟩
          split_ifs
          · exact congrFun hh α
          · rfl
        rwa [hv_eq] at htan
      have hy_eq : y = A_Waring n p (sideP n p) q Z eS + rem := by simp [rem]
      rw [hy_eq]
      exact Submodule.add_mem _ ⟨eS, rfl⟩ hrem_mem
    have hfr_eq : finrank ℝ (OutputsP n (sideP n p) q) =
        finrank ℝ (LinearMap.range (A_Waring n p (sideP n p) q Z)) := by
      rw [hrange_top, finrank_top]
    have hle := LinearMap.finrank_range_le (A_Waring n p (sideP n p) q Z)
    exact (not_lt_of_ge (hfr_eq.trans_le hle)) (waring_box_gap hq)
  -- Step 5: assemble the universal multiplier `b = Q * detPoly^2 ∈ idealWaring n p q`!
  let b : RingX n q := Q * detPoly ^ 2
  refine ⟨b, ?_, mul_ne_zero hQ_ne (pow_ne_zero 2 hdet_ne)⟩
  intro t
  have eq : b • valueRowT q t = Q • liftRowWaring f π t := by
    apply rowT_ext
    intro Z u
    simp only [LinearMap.map_smul, smul_eq_mul, map_mul, liftRowWaring_eval, valueRowT,
      testT_single, one_mul]
    have ec (r : ℝ) : atJet Z (MvPolynomial.C r) = r := MvPolynomial.eval_C _
    rw [ec]
    by_cases hQZ : atJet Z Q = 0
    · simp [b, hQZ]
    by_cases hdetZ : (familyMinor (A_Waring n p (sideP n p) q) f π Z).det = 0
    · have hdet_p : atJet Z detPoly = 0 := by
        change atJet Z (symbolicMinorWaring f π).det = 0
        rw [RingHom.map_det, symbolicMinorWaring_eval]
        exact hdetZ
      simp [b, hdet_p, hdetZ]
    have hcram := congrFun (family_cramer_identity (value := valueMapP n p (sideP n p))
      (f := f) (π := π) hm_max (hker_of_good Z hQZ hdetZ) (restrictDensityP (sideP n p) u)) t
    simp only [Pi.smul_apply, smul_eq_mul, restrictP_value] at hcram
    have hdet_eq : atJet Z b =
        atJet Z Q * (familyMinor (A_Waring n p (sideP n p) q) f π Z).det ^ 2 := by
      simp only [b, map_mul, map_pow, detPoly, RingHom.map_det, symbolicMinorWaring_eval]
    rw [hdet_eq, mul_assoc, hcram]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [eq]
  exact (equationsT (F_Waring n p q)).smul_mem Q (liftRowWaring_mem f π t)

/-- Explicit `p = 3` sharp universal polynomial multiplier seed (`q > s_{n,3} = C(n + 2, 3)`). -/
theorem waring_p3_universal_seed (hn : 0 < n) (hq : symDim n 3 < q) :
    ∃ b : RingX n q, b ∈ idealWaring n 3 q ∧ b ≠ 0 :=
  waring_universal_seed hn (by decide) hq

end UniversalSeed

end HigherOrderPDE.Waring
end
