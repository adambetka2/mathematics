module

public import higher_order_pde.defs.monge_ampere
public import higher_order_pde.engine.bridge
public import higher_order_pde.monge_ampere.lower
public import gromov.prolong
public import gromov.seed
public import gromov.pencil

@[expose] public section

/-! Universal polynomial multiplier seed for the linearized Monge–Ampère / Von Kármán system
`linVK` at the sharp threshold `k > kThreshold n = n(n - 1)/2` for every `n ≥ 1`.

Key geometric idea:
Restrict the symmetric 2-tensor density `e ∈ Density n s` to the divergence-free subspace
`E_df = ker(divOp n s)` annihilated by the linear `w`-adjoint equations. Because `divOp` admits
an explicit diagonal right inverse `divRightInv` with `valueMap ∘ divRightInv = 0`, we have:
  `finrank E_df = s_{n,2}(s+1)^n - n s^n < k s^n = finrank (Outputs n s k)`
for `s = side n` whenever `k > n(n-1)/2`. Applying `Gromov.Pencil.seed` to the `v`-adjoint
pencil restricted to `E_df` yields a universal nonzero polynomial multiplier `b ∈ idealT (F_VK n k)`
whose variables lie solely in the `v`-jet coordinates! -/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix Module
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine

namespace HigherOrderPDE.MongeAmpere

section FormalAdjoint

variable {n k : ℕ}

/-- Formal adjoint rows of `linVK` on `Fin (k + n)` in `RowT n (k + n) (SymSlot n)`.
- For `a : Fin k` (`Fin.castAdd n a`): `(1/2) • F n (k + n) (Fin.castAdd n a)`.
- For `m : Fin n` (`Fin.natAdd k m`): `(1/2) • ∑ t, ((if m = t.out.2 then ∂_{t.out.1} e_t) + (if m = t.out.1 then ∂_{t.out.2} e_t))`. -/
def F_VK_v (n k : ℕ) (a : Fin k) : RowT n (k + n) (SymSlot n) :=
  (C (1 / 2 : ℝ) : RingX n (k + n)) • F n (k + n) (Fin.castAdd n a)

def F_VK_w (n k : ℕ) (m : Fin n) : RowT n (k + n) (SymSlot n) :=
  (C (1 / 2 : ℝ) : RingX n (k + n)) •
    ∑ t : SymSlot n,
      ((if m = t.out.2 then nextT (k + n) t.out.1 (Finsupp.single (t, 0) 1) else 0) +
       (if m = t.out.1 then nextT (k + n) t.out.2 (Finsupp.single (t, 0) 1) else 0))

def F_VK (n k : ℕ) : Fin (k + n) → RowT n (k + n) (SymSlot n) :=
  Fin.addCases (F_VK_v n k) (F_VK_w n k)

/-- The multiplier ideal of the linearized Von Kármán operator in `RingX n (k + n)`. -/
def idealVK (n k : ℕ) : Ideal (RingX n (k + n)) :=
  idealT (F_VK n k)

lemma nextT_const_smul (q : ℕ) (i : Fin n) (c : ℝ) (w : RowT n q (SymSlot n)) :
    nextT q i ((C c : RingX n q) • w) = (C c : RingX n q) • nextT q i w := by
  rw [nextT_product]
  have hz : rationalTotal q i (C c : RingX n q) = 0 := by
    change total q i (C c : RingX n q) = 0
    simp
  rw [hz, zero_smul, zero_add]

lemma wordDT_const_smul (q : ℕ) (l : List (Fin n)) (c : ℝ) (w : RowT n q (SymSlot n)) :
    wordDT q l ((C c : RingX n q) • w) = (C c : RingX n q) • wordDT q l w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change wordDT q l (nextT q i ((C c : RingX n q) • w)) = (C c : RingX n q) • wordDT q l (nextT q i w)
    rw [nextT_const_smul, ih]

/-- Abstract linearized Von Kármán operator on a commuting differential algebra realization `P`. -/
def linVK_op {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n (k + n) S) (s : SymSlot n) : (Fin (k + n) → S) →+ S where
  toFun Y :=
    P.ev (C (1 / 2 : ℝ)) *
      ((∑ a : Fin k,
        (P.ev (U (Fin.castAdd n a) s.out.1) * P.D s.out.2 (Y (Fin.castAdd n a)) +
         P.ev (U (Fin.castAdd n a) s.out.2) * P.D s.out.1 (Y (Fin.castAdd n a)))) +
       (P.D s.out.1 (Y (Fin.natAdd k s.out.2)) + P.D s.out.2 (Y (Fin.natAdd k s.out.1))))
  map_zero' := by simp
  map_add' Y₁ Y₂ := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]
    ring

lemma adjT_F_VK {S : Type} [CommRing S] [Algebra ℝ S]
    (P : Realization n (k + n) S) (s : SymSlot n) (h : S) (r : Fin (k + n)) :
    adjT P s h (F_VK n k r) = linVK_op P s (Pi.single r (-h)) := by
  refine Fin.addCases (fun a => ?_) (fun m => ?_) r
  · simp only [F_VK, Fin.addCases_left, F_VK_v, adjT_scale]
    have hmetric : adjT P s (P.ev (C (1 / 2 : ℝ)) * h) (F n (k + n) (Fin.castAdd n a)) =
        P.metric s (Pi.single (Fin.castAdd n a) (-(P.ev (C (1 / 2 : ℝ)) * h))) :=
      P.adj_F s (P.ev (C (1 / 2 : ℝ)) * h) (Fin.castAdd n a)
    rw [hmetric, P.metric_single]
    have hD1 (i : Fin n) : P.D i (-(P.ev (C (1 / 2 : ℝ)) * h)) = P.ev (C (1 / 2 : ℝ)) * P.D i (-h) := by
      have hc : P.ev (C (1 / 2 : ℝ)) = algebraMap ℝ S (1 / 2 : ℝ) := P.ev.commutes (1 / 2 : ℝ)
      rw [← mul_neg, hc, ← Algebra.smul_def, (P.D i).map_smul, Algebra.smul_def]
    rw [hD1, hD1]
    unfold linVK_op
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hnat (j : Fin n) : (Pi.single (Fin.castAdd n a) (-h) : Fin (k + n) → S) (Fin.natAdd k j) = 0 := by
      apply Pi.single_eq_of_ne
      intro heq
      have hlt : (Fin.castAdd n a).val < k := a.isLt
      have hge : k ≤ (Fin.natAdd k j).val := Nat.le_add_right k j.val
      have hval := congrArg Fin.val heq
      omega
    rw [hnat, hnat, map_zero, map_zero, add_zero, add_zero]
    rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    · simp only [Pi.single_eq_same]
      ring
    · intro b _ hb
      have hne : Fin.castAdd n b ≠ Fin.castAdd n a := fun heq => hb (Fin.ext (by simpa using congrArg Fin.val heq))
      simp [Pi.single_eq_of_ne hne]
  · simp only [F_VK, Fin.addCases_right, F_VK_w, adjT_scale, map_sum, map_add]
    rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _)]
    · have hterm (p : Prop) [Decidable p] (i : Fin n) :
          adjT P s (P.ev (C (1 / 2 : ℝ)) * h)
            (if p then nextT (k + n) i (Finsupp.single (s, 0) 1) else 0) =
          if p then P.ev (C (1 / 2 : ℝ)) * P.D i (-h) else 0 := by
        split_ifs with hp
        · rw [adjT_next, adjT_single]
          simp only [↓reduceIte, Realization.signed_zero, map_one, one_mul]
          have hc : P.ev (C (1 / 2 : ℝ)) = algebraMap ℝ S (1 / 2 : ℝ) := P.ev.commutes (1 / 2 : ℝ)
          rw [hc, ← Algebra.smul_def, (P.D i).map_smul, map_neg, Algebra.smul_def]
          ring
        · simp
      rw [hterm, hterm]
      unfold linVK_op
      dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hcast (a : Fin k) : (Pi.single (Fin.natAdd k m) (-h) : Fin (k + n) → S) (Fin.castAdd n a) = 0 := by
        apply Pi.single_eq_of_ne
        intro heq
        have hlt : (Fin.castAdd n a).val < k := a.isLt
        have hge : k ≤ (Fin.natAdd k m).val := Nat.le_add_right k m.val
        have hval := congrArg Fin.val heq
        omega
      simp only [hcast, map_zero, mul_zero, add_zero, Finset.sum_const_zero, zero_add]
      have hs1 : (Pi.single (Fin.natAdd k m) (-h) : Fin (k + n) → S) (Fin.natAdd k s.out.2) =
          if m = s.out.2 then -h else 0 := by
        by_cases hm : m = s.out.2
        · subst hm; simp
        · have hne : Fin.natAdd k s.out.2 ≠ Fin.natAdd k m := fun heq =>
            hm (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          rw [Pi.single_eq_of_ne hne, ite_eq_right hm]
      have hs2 : (Pi.single (Fin.natAdd k m) (-h) : Fin (k + n) → S) (Fin.natAdd k s.out.1) =
          if m = s.out.1 then -h else 0 := by
        by_cases hm : m = s.out.1
        · subst hm; simp
        · have hne : Fin.natAdd k s.out.1 ≠ Fin.natAdd k m := fun heq =>
            hm (Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
          rw [Pi.single_eq_of_ne hne, ite_eq_right hm]
      rw [hs1, hs2]
      split_ifs <;> simp [mul_add]
    · intro t _ hts
      have h0 (p : Prop) [Decidable p] (i : Fin n) :
          adjT P s (P.ev (C (1 / 2 : ℝ)) * h)
            (if p then nextT (k + n) i (Finsupp.single (t, 0) 1) else 0) = 0 := by
        split_ifs
        · rw [adjT_next, adjT_single]; simp [hts]
        · simp
      rw [h0, h0, add_zero]

end FormalAdjoint

section DivergenceSubspace

variable {n k s : ℕ}

/-- Constant-coefficient divergence operator corresponding to the `w`-adjoint rows on `Density n s`. -/
def divOp (n s : ℕ) : Density n s →ₗ[ℝ] Outputs n s n where
  toFun e := fun (m, a) =>
    (1 / 2 : ℝ) * ∑ t : SymSlot n,
      ((if m = t.out.2 then extend e t (coord a + unitMI t.out.1) else 0) +
       (if m = t.out.1 then extend e t (coord a + unitMI t.out.2) else 0))
  map_add' e₁ e₂ := by
    funext ⟨m, a⟩
    have hext (t : SymSlot n) (b : MI n) : extend (e₁ + e₂) t b = extend e₁ t b + extend e₂ t b := by
      unfold extend; split_ifs <;> simp
    simp only [Pi.add_apply, hext]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  map_smul' c e := by
    funext ⟨m, a⟩
    have hext (t : SymSlot n) (b : MI n) : extend (c • e) t b = c * extend e t b := by
      unfold extend; split_ifs <;> simp
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, hext]
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring

/-- Explicit diagonal right inverse to `divOp n s` whose order-0 value vanishes identically. -/
def divRightInv (n s : ℕ) : Outputs n s n →ₗ[ℝ] Density n s where
  toFun u := fun ⟨t, α⟩ =>
    if hdiag : t.out.1 = t.out.2 then
      let m := t.out.1
      if hbox : 0 < (α m).val ∧ ∀ i, i ≠ m → (α i).val < s then
        u (m, fun i => if hi : i = m then ⟨(α m).val - 1, by have := (α m).isLt; omega⟩
                        else ⟨(α i).val, hbox.2 i hi⟩)
      else 0
    else 0
  map_add' u₁ u₂ := by
    funext ⟨t, α⟩
    dsimp only [Pi.add_apply]
    split_ifs <;> simp
  map_smul' c u := by
    funext ⟨t, α⟩
    dsimp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

lemma sym2_diag_out {i : Fin n} :
    (Sym2.mk i i).out.1 = i ∧ (Sym2.mk i i).out.2 = i := by
  have h := Sym2.mk_fst_out_snd_out (Sym2.mk i i)
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨h1, h2⟩

lemma divOp_rightInv (u : Outputs n s n) : divOp n s (divRightInv n s u) = u := by
  funext ⟨m, a⟩
  simp only [divOp, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single_of_mem (Sym2.mk m m) (Finset.mem_univ _)]
  · obtain ⟨h1, h2⟩ := sym2_diag_out (i := m)
    rw [h1, h2]
    simp only [↓reduceIte]
    have hlt : ∀ i : Fin n, (coord a + unitMI m) i < s + 1 := by
      intro i
      by_cases hi : i = m
      · subst hi; simp [coord, unitMI]
      · simp [coord, unitMI, hi]
    have hext : extend (divRightInv n s u) (Sym2.mk m m) (coord a + unitMI m) = u (m, a) := by
      unfold extend
      rw [dite_eq_left hlt]
      simp only [divRightInv, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, ↓reduceDIte]
      have hbox : 0 < (coord a + unitMI m) m ∧ ∀ i, i ≠ m → (coord a + unitMI m) i < s := by
        refine ⟨by simp [coord, unitMI], fun i hi => by simp [coord, unitMI, hi]⟩
      rw [dite_eq_left hbox]
      congr 1
      refine Prod.ext rfl (funext fun i => ?_)
      by_cases hi : i = m
      · subst hi; apply Fin.ext; simp [coord, unitMI]
      · apply Fin.ext; simp [coord, unitMI, hi]
    rw [hext]
    ring
  · intro t _ htm
    by_cases hdiag : t.out.1 = t.out.2
    · have hne1 : m ≠ t.out.1 := by
        intro h
        apply htm
        have ht : t = Sym2.mk t.out.1 t.out.2 := (Sym2.mk_fst_out_snd_out t).symm
        rw [ht, ← hdiag, ← h]
      have hne2 : m ≠ t.out.2 := by rwa [← hdiag]
      simp [hne1, hne2]
    · have hex0 (b : MI n) : extend (divRightInv n s u) t b = 0 := by
        unfold extend
        split_ifs <;> simp [divRightInv, hdiag]
      simp [hex0]

lemma divOp_surjective (n s : ℕ) : Function.Surjective (divOp n s) :=
  fun u => ⟨divRightInv n s u, divOp_rightInv u⟩

lemma valueMap_divRightInv (u : Outputs n s n) :
    valueMap n s (divRightInv n s u) = 0 := by
  funext t
  change extend (divRightInv n s u) t 0 = 0
  have hlt : ∀ i : Fin n, (0 : MI n) i < s + 1 := fun _ => Nat.succ_pos _
  unfold extend
  rw [dite_eq_left hlt]
  simp only [divRightInv, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with hdiag hbox
  · exfalso; exact Nat.lt_irrefl 0 hbox.1
  · rfl
  · rfl

/-- Divergence-free symmetric 2-tensor densities of box side `s`. -/
abbrev DivFree (n s : ℕ) := LinearMap.ker (divOp n s)

lemma finrank_divFree_lt (hk : kThreshold n < k) :
    finrank ℝ (DivFree n (side n)) < finrank ℝ (Outputs n (side n) k) := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (divOp n (side n))
  rw [LinearMap.range_eq_top.mpr (divOp_surjective n (side n)), finrank_top] at hrank
  have hgap : finrank ℝ (Density n (side n)) < finrank ℝ (Outputs n (side n) (k + n)) := by
    apply adjoint_gap
    have hslots : slots n = n * (n + 1) / 2 := rfl
    have hkn := kThreshold_add_n_eq n
    omega
  have hsplit : finrank ℝ (Outputs n (side n) (k + n)) =
      finrank ℝ (Outputs n (side n) k) + finrank ℝ (Outputs n (side n) n) := by
    simp only [Outputs, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    ring
  change finrank ℝ (LinearMap.ker (divOp n (side n))) < finrank ℝ (Outputs n (side n) k)
  omega

/-- The `v`-adjoint bilinear pencil restricted to divergence-free densities `DivFree n s`. -/
def vkPencil (n s k : ℕ) : Jet n (Fin k) ℝ →ₗ[ℝ] DivFree n s →ₗ[ℝ] Outputs n s k where
  toFun Z := (adjointPencil n s k Z).comp (DivFree n s).subtype
  map_add' Z₁ Z₂ := by ext e x; simp
  map_smul' c Z := by ext e x; simp

lemma vkPencil_onto (e : DivFree n s) (he : valueMap n s e.val ≠ 0) :
    Function.Surjective (fun Z => vkPencil n s k Z e) :=
  adjoint_onto e.val he

/-- Finite-dimensional real determinant seed for the restricted divergence-free pencil. -/
theorem vk_real_seed (hk : kThreshold n < k) :
    ∃ (m : ℕ) (f : Fin m → DivFree n (side n))
      (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (Z₀ : Jet n (Fin k) ℝ),
      Pencil.minor (vkPencil n (side n) k) f π Z₀ = 1 ∧
      ∀ (Z : Jet n (Fin k) ℝ) (e : DivFree n (side n)),
        let A := vkPencil n (side n) k
        let M := Pencil.minor A f π Z
        M.det ^ 2 • valueMap n (side n) e.val =
          M.det • valueMap n (side n) (∑ i, (M.adjugate *ᵥ π (A Z e)) i • (f i).val) := by
  let valDF : DivFree n (side n) →ₗ[ℝ] (SymSlot n → ℝ) :=
    (valueMap n (side n)).comp (DivFree n (side n)).subtype
  have hseed := Pencil.seed (vkPencil n (side n) k) valDF (finrank_divFree_lt hk)
    (fun e he => vkPencil_onto e he)
  obtain ⟨m, f, π, Z₀, hu, he⟩ := hseed
  refine ⟨m, f, π, Z₀, hu, fun Z e => ?_⟩
  simpa [valDF, map_sum, map_smul] using he Z e

end DivergenceSubspace

section UniversalLift

variable {n k : ℕ}

/-- Observed `v`-row at multi-index `a` in `equationsT (F_VK n k)`. -/
def obsV (a : Fin k) (α : MI n) : RowT n (k + n) (SymSlot n) :=
  wordDT (k + n) (word_exists α).choose (F_VK n k (Fin.castAdd n a))

lemma obsV_mem (a : Fin k) (α : MI n) : obsV a α ∈ equationsT (F_VK n k) :=
  wordT_mem (F_VK n k) (Fin.castAdd n a) _

lemma wordDT_eq_wordD (q : ℕ) (l : List (Fin n)) (w : RowT n q (SymSlot n)) :
    wordDT q l w = wordD q l w := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih => exact ih (nextT q i w)

lemma obsV_eq_observed (a : Fin k) (α : MI n) :
    obsV (n := n) (k := k) a α = observed (Fin.castAdd n a) α := by
  unfold obsV observed F_VK
  rw [Fin.addCases_left, F_VK_v, wordDT_const_smul, wordDT_eq_wordD]

/-- Observed `w`-row at multi-index `α` in `equationsT (F_VK n k)`. -/
def obsW (m : Fin n) (α : MI n) : RowT n (k + n) (SymSlot n) :=
  wordDT (k + n) (word_exists α).choose (F_VK n k (Fin.natAdd k m))

lemma obsW_mem (m : Fin n) (α : MI n) : obsW (k := k) m α ∈ equationsT (F_VK n k) :=
  wordT_mem (F_VK n k) (Fin.natAdd k m) _

lemma wordDT_single_one (q : ℕ) (t : SymSlot n) (l : List (Fin n)) (b : MI n)
    (Z : Jet n (Fin q) ℝ) (u : SlotT n (SymSlot n) → ℝ) :
    atJet Z (testT q u (wordDT q l (Finsupp.single (t, b) (1 : RingX n q)))) =
      u (t, b + fun j => l.count j) := by
  induction l generalizing b with
  | nil =>
    change atJet Z (testT q u (Finsupp.single (t, b) 1)) = u (t, b + 0)
    rw [testT_single, one_mul, add_zero]
    exact MvPolynomial.eval_C _
  | cons i l ih =>
    change atJet Z (testT q u (wordDT q l (nextT q i (Finsupp.single (t, b) 1)))) = _
    rw [nextT_single, Derivation.map_one_eq_zero, Finsupp.single_zero, zero_add]
    change atJet Z (testT q u (wordDT q l (Finsupp.single (t, b + unitMI i) 1))) = _
    rw [ih]
    congr 2
    funext j
    simp only [Pi.add_apply, unitMI, List.count_cons, beq_iff_eq]
    by_cases h : i = j
    · subst h; simp; omega
    · simp [h, Ne.symm h]

lemma obsV_test (Z : Jet n (Fin (k + n)) ℝ) (u : SlotT n (SymSlot n) → ℝ)
    (a : Fin k) (α : Box n (side n)) :
    atJet Z (testT (k + n) u (obsV a (coord α))) =
      adjointPencil n (side n) k (fun r => Z (Fin.castAdd n r)) (restrictDensity (side n) u) (a, α) := by
  rw [obsV_eq_observed]
  have h := observed_test (k := side n) Z u (Fin.castAdd n a) α
  change atJet Z (test (k + n) u (observed (Fin.castAdd n a) (coord α))) = _
  rw [h, adjoint_eval, adjoint_eval]

lemma obsW_test (Z : Jet n (Fin (k + n)) ℝ) (u : SlotT n (SymSlot n) → ℝ)
    (m : Fin n) (α : Box n (side n)) :
    atJet Z (testT (k + n) u (obsW (k := k) m (coord α))) =
      divOp n (side n) (restrictDensity (side n) u) (m, α) := by
  unfold obsW F_VK
  rw [Fin.addCases_right, F_VK_w, wordDT_const_smul, map_smul, smul_eq_mul, map_mul]
  have hc : atJet Z (C (1 / 2 : ℝ)) = 1 / 2 := MvPolynomial.eval_C _
  rw [hc, map_sum, map_sum, map_sum]
  simp only [divOp, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_add, map_add, map_add]
  have hterm (p : Prop) [Decidable p] (i : Fin n) :
      atJet Z (testT (k + n) u (wordDT (k + n) (word_exists (coord α)).choose
        (if p then nextT (k + n) i (Finsupp.single (t, 0) 1) else 0))) =
      if p then extend (restrictDensity (side n) u) t (coord α + unitMI i) else 0 := by
    split_ifs with hp
    · have hw : wordDT (k + n) (word_exists (coord α)).choose
          (nextT (k + n) i (Finsupp.single (t, 0) 1)) =
          wordDT (k + n) (i :: (word_exists (coord α)).choose) (Finsupp.single (t, 0) 1) := rfl
      rw [hw, wordDT_single_one]
      have hmi : (0 : MI n) + (fun j => (i :: (word_exists (coord α)).choose).count j) =
          coord α + unitMI i := by
        funext j
        simp only [Pi.add_apply, Pi.zero_apply, zero_add, List.count_cons, beq_iff_eq,
          (word_exists (coord α)).choose_spec, unitMI]
        by_cases hj : i = j
        · subst hj; simp
        · simp [hj, Ne.symm hj]
      rw [hmi]
      have hlt : ∀ j : Fin n, (coord α + unitMI i) j < side n + 1 := by
        intro j
        by_cases hj : j = i
        · subst hj; simp [coord, unitMI]
        · simp [coord, unitMI, hj]
      unfold extend
      rw [dite_eq_left hlt]
      rfl
    · simp
  rw [hterm, hterm]

/-- Corrected `v`-row in `equationsT (F_VK n k)` whose test evaluation at `(Z, u)` equals
`vkPencil Z_v (e - divRightInv (divOp e)) (a, α)`, projecting `u` onto `DivFree`. -/
def corrRow (a : Fin k) (α : Box n (side n)) : RowT n (k + n) (SymSlot n) :=
  obsV a (coord α) -
    ∑ t : Fin n × Box n (side n),
      testT (k + n) (fun s => extend (divRightInv n (side n) (Pi.single t 1)) s.1 s.2)
        (obsV a (coord α)) •
      obsW t.1 (coord t.2)

lemma corrRow_mem (a : Fin k) (α : Box n (side n)) :
    corrRow a α ∈ equationsT (F_VK n k) :=
  (equationsT (F_VK n k)).sub_mem (obsV_mem a (coord α))
    ((equationsT (F_VK n k)).sum_mem fun t _ =>
      (equationsT (F_VK n k)).smul_mem _ (obsW_mem t.1 (coord t.2)))

lemma corrRow_test (Z : Jet n (Fin (k + n)) ℝ) (u : SlotT n (SymSlot n) → ℝ)
    (a : Fin k) (α : Box n (side n)) :
    let e := restrictDensity (side n) u
    let edf : DivFree n (side n) := ⟨e - divRightInv n (side n) (divOp n (side n) e),
      by simp [LinearMap.mem_ker, divOp_rightInv]⟩
    atJet Z (testT (k + n) u (corrRow a α)) =
      vkPencil n (side n) k (fun r => Z (Fin.castAdd n r)) edf (a, α) := by
  dsimp only
  let e := restrictDensity (side n) u
  let Zv : Jet n (Fin k) ℝ := fun r => Z (Fin.castAdd n r)
  have hdecomp : divRightInv n (side n) (divOp n (side n) e) =
      ∑ t : Fin n × Box n (side n),
        (divOp n (side n) e t) • divRightInv n (side n) (Pi.single t 1) := by
    have hbasis : divOp n (side n) e =
        ∑ t : Fin n × Box n (side n), (divOp n (side n) e t) • Pi.single t (1 : ℝ) := by
      funext t₀
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem t₀ (Finset.mem_univ _)]
      · simp
      · intro t _ ht; simp [Ne.symm ht]
    conv_lhs => rw [hbasis]
    rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => map_smul ..
  unfold corrRow
  rw [map_sub, map_sub, map_sum, map_sum, obsV_test]
  change adjointPencil n (side n) k Zv e (a, α) - _ =
    adjointPencil n (side n) k Zv (e - divRightInv n (side n) (divOp n (side n) e)) (a, α)
  rw [map_sub, Pi.sub_apply]
  congr 1
  rw [hdecomp, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, obsW_test, obsV_test, restrict_extend, map_smul,
    Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Contraction, symbolic minor, adjugate solve row, and lifted row for `F_VK n k`. -/
def contractVK {m : ℕ} (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) :
    RowT n (k + n) (SymSlot n) :=
  ∑ t : Fin k × Box n (side n), (C (π (Pi.single t 1) i) : RingX n (k + n)) • corrRow t.1 t.2

lemma contractVK_mem {m : ℕ} (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) :
    contractVK (k := k) π i ∈ equationsT (F_VK n k) :=
  (equationsT _).sum_mem fun _ _ => (equationsT _).smul_mem _ (corrRow_mem _ _)

lemma contractVK_eval {m : ℕ} (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m)
    (Z : Jet n (Fin (k + n)) ℝ) (u : SlotT n (SymSlot n) → ℝ) :
    let e := restrictDensity (side n) u
    let edf : DivFree n (side n) := ⟨e - divRightInv n (side n) (divOp n (side n) e),
      by simp [LinearMap.mem_ker, divOp_rightInv]⟩
    atJet Z (testT (k + n) u (contractVK (k := k) π i)) =
      π (vkPencil n (side n) k (fun r => Z (Fin.castAdd n r)) edf) i := by
  dsimp only
  let e := restrictDensity (side n) u
  let edf : DivFree n (side n) := ⟨e - divRightInv n (side n) (divOp n (side n) e),
    by simp [LinearMap.mem_ker, divOp_rightInv]⟩
  let w := vkPencil n (side n) k (fun r => Z (Fin.castAdd n r)) edf
  have ex : (∑ t, w t • (Pi.single t 1 : Outputs n (side n) k)) = w := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · simp
    · intro t _ ht; simp [Ne.symm ht]
  have h := congrFun (congrArg π ex) i
  rw [← h]
  have ec (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
  simp only [contractVK, map_sum, map_smul, smul_eq_mul, map_mul, ec, corrRow_test,
    Finset.sum_apply, Pi.smul_apply, w, edf, e]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

def symbolicMinorVK {m : ℕ} (f : Fin m → DivFree n (side n))
    (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) : Matrix (Fin m) (Fin m) (RingX n (k + n)) :=
  Matrix.of fun i j => testT (k + n) (fun s => extend (f j).val s.1 s.2) (contractVK (k := k) π i)

lemma symbolicMinorVK_eval {m : ℕ} (f : Fin m → DivFree n (side n))
    (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (Z : Jet n (Fin (k + n)) ℝ) :
    (atJet Z).mapMatrix (symbolicMinorVK (k := k) f π) =
      Pencil.minor (vkPencil n (side n) k) f π (fun r => Z (Fin.castAdd n r)) := by
  ext i j
  change atJet Z (testT (k + n) (fun s => extend (f j).val s.1 s.2) (contractVK (k := k) π i)) = _
  rw [contractVK_eval]
  have hdf : restrictDensity (side n) (fun s => extend (f j).val s.1 s.2) = (f j).val :=
    restrict_extend (f j).val
  have hsub : (⟨restrictDensity (side n) (fun s => extend (f j).val s.1 s.2) -
      divRightInv n (side n) (divOp n (side n) (restrictDensity (side n) (fun s => extend (f j).val s.1 s.2))),
      by simp [LinearMap.mem_ker, divOp_rightInv]⟩ : DivFree n (side n)) = f j := by
    apply Subtype.ext
    dsimp only
    rw [hdf, LinearMap.mem_ker.mp (f j).property, map_zero, sub_zero]
  rw [hsub]
  rfl

def solveRowVK {m : ℕ} (f : Fin m → DivFree n (side n))
    (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (i : Fin m) : RowT n (k + n) (SymSlot n) :=
  ∑ j, (symbolicMinorVK (k := k) f π).adjugate i j • contractVK (k := k) π j

def liftRowVK {m : ℕ} (f : Fin m → DivFree n (side n))
    (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (p : SymSlot n) : RowT n (k + n) (SymSlot n) :=
  (symbolicMinorVK (k := k) f π).det •
    ∑ i, (C (valueMap n (side n) (f i).val p) : RingX n (k + n)) • solveRowVK (k := k) f π i

lemma liftRowVK_mem {m : ℕ} (f : Fin m → DivFree n (side n))
    (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (p : SymSlot n) :
    liftRowVK (k := k) f π p ∈ equationsT (F_VK n k) := by
  let S := equationsT (F_VK n k)
  exact S.smul_mem _ (S.sum_mem fun i _ => S.smul_mem _
    (S.sum_mem fun j _ => S.smul_mem _ (contractVK_mem π j)))

lemma liftRowVK_eval {m : ℕ} (f : Fin m → DivFree n (side n))
    (π : Outputs n (side n) k →ₗ[ℝ] (Fin m → ℝ)) (p : SymSlot n)
    (Z : Jet n (Fin (k + n)) ℝ) (u : SlotT n (SymSlot n) → ℝ) :
    let e := restrictDensity (side n) u
    let edf : DivFree n (side n) := ⟨e - divRightInv n (side n) (divOp n (side n) e),
      by simp [LinearMap.mem_ker, divOp_rightInv]⟩
    let Zv : Jet n (Fin k) ℝ := fun r => Z (Fin.castAdd n r)
    let M := Pencil.minor (vkPencil n (side n) k) f π Zv
    atJet Z (testT (k + n) u (liftRowVK (k := k) f π p)) =
      (M.det • valueMap n (side n)
        (∑ i, (M.adjugate *ᵥ π (vkPencil n (side n) k Zv edf)) i • (f i).val)) p := by
  dsimp only
  have ec (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
  have hsolve (i : Fin m) :
      atJet Z (testT (k + n) u (solveRowVK (k := k) f π i)) =
        ((Pencil.minor (vkPencil n (side n) k) f π (fun r => Z (Fin.castAdd n r))).adjugate *ᵥ
          π (vkPencil n (side n) k (fun r => Z (Fin.castAdd n r))
            ⟨restrictDensity (side n) u - divRightInv n (side n) (divOp n (side n) (restrictDensity (side n) u)),
              by simp [LinearMap.mem_ker, divOp_rightInv]⟩)) i := by
    rw [← symbolicMinorVK_eval f π Z, ← RingHom.map_adjugate]
    simp only [solveRowVK, map_sum, map_smul, smul_eq_mul, map_mul, contractVK_eval,
      Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [liftRowVK, map_smul, map_sum, smul_eq_mul, map_mul, RingHom.map_det,
    symbolicMinorVK_eval, ec, hsolve, Pi.smul_apply, Finset.sum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Sharp universal multiplier seed for Monge–Ampère / Von Kármán:
for every `n ≥ 1` and `k > kThreshold n = n(n - 1)/2`, there exists a nonzero polynomial
multiplier `b ∈ idealVK n k` (which in fact depends ONLY on the `v`-jets, never on `w`). -/
theorem vk_universal_seed (hk : kThreshold n < k) :
    ∃ b : RingX n (k + n),
      b ∈ idealVK n k ∧ b ≠ 0 ∧
      ∀ Z₁ Z₂ : Jet n (Fin (k + n)) ℝ,
        (∀ a : Fin k, Z₁ (Fin.castAdd n a) = Z₂ (Fin.castAdd n a)) →
        atJet Z₁ b = atJet Z₂ b := by
  obtain ⟨m, f, π, Z₀, hu, he⟩ := vk_real_seed hk
  let b : RingX n (k + n) := (symbolicMinorVK (k := k) f π).det ^ 2
  refine ⟨b, ?_, ?_, ?_⟩
  · intro p
    have eq : b • valueRowT (k + n) p = liftRowVK (k := k) f π p := by
      apply rowT_ext
      intro Z u
      let e := restrictDensity (side n) u
      let edf : DivFree n (side n) := ⟨e - divRightInv n (side n) (divOp n (side n) e),
        by simp [LinearMap.mem_ker, divOp_rightInv]⟩
      let Zv : Jet n (Fin k) ℝ := fun r => Z (Fin.castAdd n r)
      have es := congrFun (he Zv edf) p
      rw [liftRowVK_eval]
      rw [map_smul, smul_eq_mul, map_mul, map_pow, RingHom.map_det, symbolicMinorVK_eval,
        valueRowT, testT_single, one_mul]
      have ec (r : ℝ) : atJet Z (C r) = r := MvPolynomial.eval_C _
      rw [ec]
      have hval : valueMap n (side n) edf.val p = u (p, 0) := by
        change valueMap n (side n) (e - divRightInv n (side n) (divOp n (side n) e)) p = _
        rw [map_sub, valueMap_divRightInv, sub_zero]
        exact restrict_value u p
      rw [← hval]
      exact es
    rw [eq]
    exact liftRowVK_mem f π p
  · intro hz
    let Z₀ext : Jet n (Fin (k + n)) ℝ := Fin.addCases Z₀ (fun _ _ => 0)
    have h := congrArg (atJet Z₀ext) hz
    have hzv : (fun r : Fin k => Z₀ext (Fin.castAdd n r)) = Z₀ := by
      funext r; simp [Z₀ext]
    rw [map_pow, RingHom.map_det, symbolicMinorVK_eval, hzv, hu, det_one, one_pow, map_zero] at h
    exact one_ne_zero h
  · intro Z₁ Z₂ heq
    have hzv : (fun r : Fin k => Z₁ (Fin.castAdd n r)) = fun r : Fin k => Z₂ (Fin.castAdd n r) :=
      funext heq
    simp only [b, map_pow, RingHom.map_det, symbolicMinorVK_eval, hzv]

end UniversalLift
end HigherOrderPDE.MongeAmpere
end
