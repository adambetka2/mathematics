module

public import higher_order_pde.higher_isometric.all_points.statement
public import gromov.curved.graded_core
public import gromov.curved.covariant_motion

@[expose] public section

/-!
Universal `GL_q(ℝ)` shear invariance, target-translation invariance, 2-jet algebraic
independence, and component-localized covariant motion for Gromov Items 73–74
(`Psi2`, `idealPsi2 n q`), valid for ALL `n ≥ 1` and ALL `q > qThreshold n`.

Main results:
1. `shear_idealPsi2` / `shear_minimal_psi2`: target shears `shear n r s` preserve
   `idealPsi2 n q` and every minimal prime `P ∈ (idealPsi2 n q).minimalPrimes`.
2. `pderiv_zero_idealPsi2` / `pderiv_zero_minimal_psi2`: target translations `pderiv (r, 0)`
   preserve `idealPsi2 n q` and every minimal prime `P`.
3. `shear_retarget`: any active relation `f ∈ P ∩ subringOf (indices n q a)` can be retargeted
   to be active on any prescribed ambient component `r₁ : Fin q`.
4. `independent_twoJet_of_omit` and `last_active_ge_three`: for ALL `n ≥ 1`, `q > qThreshold n`,
   and `Omit p B` with `B.card ≤ n`, the entire 2-jet `indices n q 2` is algebraically
   independent at `p`, and the last active order satisfies `a ≥ 3`.
5. `movement_on_component`: covariant motion derivation `δ` fixing all of `indices n q a` AND
   every coordinate `(r, γ)` of degree `≤ a + 1` on every component `r ≠ u.1`, while moving
   `gradient p f` to any prescribed direction `x`.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Conormal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.Waring HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.HigherIsometric.AllPoints

section ShearAndTranslation

variable {n q : ℕ}

/-- Lift a derivation `D : Derivation ℝ (RingX n q) (RingX n q)` coefficientwise to `RowT n q (Slot2 n)`. -/
def liftRowT (D : Derivation ℝ (RingX n q) (RingX n q)) :
    RowT n q (Slot2 n) →+ RowT n q (Slot2 n) :=
  Finsupp.mapRange.addMonoidHom D.toLinearMap.toAddMonoidHom

lemma liftRowT_single (D : Derivation ℝ (RingX n q) (RingX n q))
    (s : SlotT n (Slot2 n)) (f : RingX n q) :
    liftRowT D (Finsupp.single s f) = Finsupp.single s (D f) := by
  change Finsupp.mapRange D (map_zero _) (Finsupp.single s f) = _
  rw [Finsupp.mapRange_single]

lemma liftRowT_product (D : Derivation ℝ (RingX n q) (RingX n q))
    (f : RingX n q) (w : RowT n q (Slot2 n)) :
    liftRowT D (f • w) = D f • w + f • liftRowT D w := by
  apply Finsupp.ext
  intro s
  change D (f • w s) = D f • w s + f • D (w s)
  rw [smul_eq_mul, Derivation.leibniz, add_comm, smul_eq_mul, mul_comm (w s)]
  rfl

lemma liftRowT_nextT (D : Derivation ℝ (RingX n q) (RingX n q))
    (hcomm : ∀ i f, D (total q i f) = total q i (D f))
    (i : Fin n) (w : RowT n q (Slot2 n)) :
    liftRowT D (nextT q i w) = nextT q i (liftRowT D w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s f =>
    rw [nextT_single, map_add, liftRowT_single, liftRowT_single, liftRowT_single,
      nextT_single, hcomm]

lemma liftRowT_wordDT (D : Derivation ℝ (RingX n q) (RingX n q))
    (hcomm : ∀ i f, D (total q i f) = total q i (D f))
    (l : List (Fin n)) (w : RowT n q (Slot2 n)) :
    liftRowT D (wordDT q l w) = wordDT q l (liftRowT D w) := by
  induction l generalizing w with
  | nil => rfl
  | cons i l ih =>
    change liftRowT D (wordDT q l (nextT q i w)) = wordDT q l (nextT q i (liftRowT D w))
    rw [ih, liftRowT_nextT D hcomm]

/-- Target-coordinate shear action on `RowT n q (Slot2 n)`. -/
def actionT (n : ℕ) (r s : Fin q) : RowT n q (Slot2 n) →+ RowT n q (Slot2 n) :=
  liftRowT (shear n r s)

lemma actionT_gramRow (r s v : Fin q) (t4 : SymSlotP n 4) (J : Fin 4 → Fin n) :
    actionT n r s (gramRow t4 v J) = if v = r then gramRow t4 s J else 0 := by
  unfold actionT gramRow
  by_cases h : v = r
  · subst h
    simp [liftRowT_nextT _ (shear_total v s), liftRowT_single, shear_X]
  · simp [liftRowT_nextT _ (shear_total r s), liftRowT_single, shear_X, h]

lemma actionT_F_Psi2 (r s v : Fin q) :
    actionT n r s (F_Psi2 n q v) = if v = r then F_Psi2 n q s else 0 := by
  unfold F_Psi2
  rw [map_add, map_sum]
  have hsmul :
      actionT n r s ((MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) •
        ∑ t4 : SymSlotP n 4,
          let I := repT t4
          gramRow t4 v I + gramRow t4 v ![I 0, I 2, I 1, I 3] +
            gramRow t4 v ![I 0, I 3, I 1, I 2]) =
      (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) •
        ∑ t4 : SymSlotP n 4,
          actionT n r s
            (gramRow t4 v (repT t4) +
             gramRow t4 v ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
             gramRow t4 v ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]) := by
    rw [actionT, liftRowT_product, MvPolynomial.derivation_C, zero_smul, zero_add, ← actionT, map_sum]
  rw [hsmul]
  have h1 : ∀ t2 : SymSlotP n 2,
      actionT n r s
        (nextT q (repT t2 1) (Finsupp.single (.inl t2, 0) (U v (repT t2 0))) +
         nextT q (repT t2 0) (Finsupp.single (.inl t2, 0) (U v (repT t2 1)))) =
      if v = r then
        nextT q (repT t2 1) (Finsupp.single (.inl t2, 0) (U s (repT t2 0))) +
        nextT q (repT t2 0) (Finsupp.single (.inl t2, 0) (U s (repT t2 1)))
      else 0 := by
    intro t2
    unfold actionT U
    by_cases h : v = r
    · subst h
      simp [liftRowT_nextT _ (shear_total v s), liftRowT_single, shear_X]
    · simp [liftRowT_nextT _ (shear_total r s), liftRowT_single, shear_X, h]
  have h2 : ∀ t4 : SymSlotP n 4,
      actionT n r s
        (gramRow t4 v (repT t4) +
         gramRow t4 v ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
         gramRow t4 v ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]) =
      if v = r then
        gramRow t4 s (repT t4) +
        gramRow t4 s ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
        gramRow t4 s ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]
      else 0 := by
    intro t4
    simp only [map_add, actionT_gramRow]
    by_cases h : v = r <;> simp [h]
  simp_rw [h1, h2]
  by_cases h : v = r <;> simp [h]

lemma actionT_equationsT_psi2 (r s : Fin q) {w : RowT n q (Slot2 n)}
    (hw : w ∈ equationsT (F_Psi2 n q)) :
    actionT n r s w ∈ equationsT (F_Psi2 n q) := by
  unfold equationsT at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, l, rfl⟩ := hw
    rw [actionT, liftRowT_wordDT _ (shear_total r s), ← actionT, actionT_F_Psi2]
    split_ifs
    · exact wordT_mem (F_Psi2 n q) s l
    · simp
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx ih =>
    rw [actionT, liftRowT_product]
    exact (equationsT _).add_mem ((equationsT _).smul_mem _ hx) ((equationsT _).smul_mem _ ih)

/-- `GL_q(ℝ)` shear derivations preserve `idealPsi2 n q`. -/
theorem shear_idealPsi2 (r s : Fin q) {f : RingX n q} (hf : f ∈ idealPsi2 n q) :
    shear n r s f ∈ idealPsi2 n q := by
  intro t
  have he := actionT_equationsT_psi2 r s (hf t)
  simpa [actionT, liftRowT_product, valueRowT, liftRowT_single] using he

/-- Every minimal prime over `idealPsi2 n q` is invariant under all `GL_q(ℝ)` shears. -/
theorem shear_minimal_psi2 {P : Ideal (RingX n q)} (hP : P ∈ (idealPsi2 n q).minimalPrimes)
    (r s : Fin q) {f : RingX n q} (hf : f ∈ P) :
    shear n r s f ∈ P :=
  minimal_stable hP ((shear n r s).restrictScalars ℚ) (fun _ hg => shear_idealPsi2 r s hg) f hf

lemma pderiv_zero_total (r : Fin q) (i : Fin n) (f : RingX n q) :
    pderiv (r, (0 : MI n)) (total q i f) = total q i (pderiv (r, (0 : MI n)) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul_X f t hf =>
    obtain ⟨v, b⟩ := t
    have hne : (v, b + unitMI i) ≠ (r, (0 : MI n)) := by
      intro he
      have h0 : (b + unitMI i) i = (0 : MI n) i := congrFun (congrArg Prod.snd he) i
      simp [unitMI] at h0
    have hX : pderiv (r, (0 : MI n)) (total q i (X (v, b))) =
        total q i (pderiv (r, (0 : MI n)) (X (v, b))) := by
      rw [total_X, pderiv_X, pderiv_X]
      simp only [Pi.single_apply, hne, ↓reduceIte]
      split_ifs <;> simp
    simp only [Derivation.leibniz, smul_eq_mul, map_add, hf, hX]
    ring

lemma pderiv_zero_equationsT_psi2 (r : Fin q) {w : RowT n q (Slot2 n)}
    (hw : w ∈ equationsT (F_Psi2 n q)) :
    liftRowT (pderiv (r, (0 : MI n))) w ∈ equationsT (F_Psi2 n q) := by
  have hF0 (v : Fin q) : liftRowT (pderiv (r, (0 : MI n))) (F_Psi2 n q v) = 0 := by
    have hne1 (i : Fin n) : (v, unitMI i) ≠ (r, (0 : MI n)) := by
      intro he; have := congrFun (congrArg Prod.snd he) i; simp [unitMI] at this
    have hne2 (i j : Fin n) : (v, unitMI i + unitMI j) ≠ (r, (0 : MI n)) := by
      intro he; have := congrFun (congrArg Prod.snd he) i; simp [unitMI] at this
    have hgram (t4 : SymSlotP n 4) (J : Fin 4 → Fin n) :
        liftRowT (pderiv (r, (0 : MI n))) (gramRow t4 v J) = 0 := by
      unfold gramRow
      simp [liftRowT_nextT _ (pderiv_zero_total r), liftRowT_single, pderiv_X, hne2]
    unfold F_Psi2
    rw [map_add, map_sum, liftRowT_product, pderiv_C, zero_smul, zero_add, map_sum]
    have h1 : ∀ t2 : SymSlotP n 2,
        liftRowT (pderiv (r, (0 : MI n)))
          (nextT q (repT t2 1) (Finsupp.single (.inl t2, 0) (U v (repT t2 0))) +
           nextT q (repT t2 0) (Finsupp.single (.inl t2, 0) (U v (repT t2 1)))) = 0 := by
      intro t2
      simp [U, liftRowT_nextT _ (pderiv_zero_total r), liftRowT_single, pderiv_X, hne1]
    have h2 : ∀ t4 : SymSlotP n 4,
        liftRowT (pderiv (r, (0 : MI n)))
          (gramRow t4 v (repT t4) +
           gramRow t4 v ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
           gramRow t4 v ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]) = 0 := by
      intro t4
      simp [map_add, hgram]
    simp [h1, h2]
  unfold equationsT at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, l, rfl⟩ := hw
    rw [liftRowT_wordDT _ (pderiv_zero_total r), hF0, map_zero]
    exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x hx ih =>
    rw [liftRowT_product]
    exact (equationsT _).add_mem ((equationsT _).smul_mem _ hx) ((equationsT _).smul_mem _ ih)

/-- Order-0 partial derivatives `pderiv (r, 0)` preserve `idealPsi2 n q`. -/
theorem pderiv_zero_idealPsi2 (r : Fin q) {f : RingX n q} (hf : f ∈ idealPsi2 n q) :
    pderiv (r, (0 : MI n)) f ∈ idealPsi2 n q := by
  intro t
  have he := pderiv_zero_equationsT_psi2 r (hf t)
  simpa [liftRowT_product, valueRowT, liftRowT_single] using he

/-- Every minimal prime over `idealPsi2 n q` is invariant under target translations `pderiv (r, 0)`. -/
theorem pderiv_zero_minimal_psi2 {P : Ideal (RingX n q)} (hP : P ∈ (idealPsi2 n q).minimalPrimes)
    (r : Fin q) {f : RingX n q} (hf : f ∈ P) :
    pderiv (r, (0 : MI n)) f ∈ P :=
  minimal_stable hP ((pderiv (r, (0 : MI n))).restrictScalars ℚ)
    (fun _ hg => pderiv_zero_idealPsi2 r hg) f hf

lemma shear_subringOf_indices (r s : Fin q) {a : ℕ} {f : RingX n q}
    (hf : f ∈ subringOf (indices n q a)) :
    shear n r s f ∈ subringOf (indices n q a) := by
  rw [subringOf, supported_eq_adjoin_X] at hf ⊢
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨v, b⟩, hb, rfl⟩ := hz
    rw [shear_X]
    split_ifs
    · exact Algebra.subset_adjoin ⟨(s, b), included.mpr (show deg b ≤ a from included.mp hb), rfl⟩
    · exact zero_mem _
  | algebraMap c => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

lemma pderiv_shear_comm (r s : Fin q) (hrs : r ≠ s) (β : MI n) (f : RingX n q) :
    pderiv (s, β) (shear n r s f) - shear n r s (pderiv (s, β) f) = pderiv (r, β) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp
  | add x y hx hy =>
    simp only [map_add]
    linear_combination hx + hy
  | mul_X f t hf =>
    obtain ⟨v, b⟩ := t
    have hX : pderiv (s, β) (shear n r s (X (v, b))) -
        shear n r s (pderiv (s, β) (X (v, b))) = pderiv (r, β) (X (v, b)) := by
      rw [shear_X, pderiv_X]
      by_cases hvr : v = r
      · subst hvr
        have hne : (v, b) ≠ (s, β) := fun e => hrs (congrArg Prod.fst e)
        simp only [↓reduceIte, hne, Pi.single_apply, map_zero, sub_zero, pderiv_X]
        by_cases hbe : b = β <;> simp [hbe]
      · simp only [hvr, ↓reduceIte, map_zero, zero_sub, Pi.single_apply]
        by_cases hvs : (v, b) = (s, β)
        · have hne' : (s, β) ≠ (r, β) := fun e => hrs (congrArg Prod.fst e).symm
          simp [hvs, hne']
        · have hne' : (v, b) ≠ (r, β) := fun e => hvr (congrArg Prod.fst e)
          simp [hvs, hne']
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    linear_combination (X (v, b)) * hf + f * hX

/-- Retargeting lemma: any active polynomial `f ∈ P ∩ subringOf (indices n q a)` at `(r₀, β)`
can be retargeted via `shear` to be active at `(r₁, β)` for any desired component `r₁ : Fin q`. -/
theorem shear_retarget {L : Type} [Field L] [Algebra ℝ L]
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {a : ℕ} {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) (hf0 : p f = 0)
    (r₀ r₁ : Fin q) (β : MI n) (hne : p (pderiv (r₀, β) f) ≠ 0) :
    ∃ f' ∈ subringOf (indices n q a), p f' = 0 ∧ p (pderiv (r₁, β) f') ≠ 0 := by
  by_cases h1 : p (pderiv (r₁, β) f) ≠ 0
  · exact ⟨f, hf, hf0, h1⟩
  · push Not at h1
    have hrs : r₀ ≠ r₁ := fun e => hne (e ▸ h1)
    refine ⟨shear n r₀ r₁ f, shear_subringOf_indices r₀ r₁ hf,
      shear_minimal_psi2 hP r₀ r₁ hf0, ?_⟩
    have hcomm := congrArg p (pderiv_shear_comm r₀ r₁ hrs β f)
    rw [map_sub] at hcomm
    have h0 : p (shear n r₀ r₁ (pderiv (r₁, β) f)) = 0 :=
      shear_minimal_psi2 hP r₀ r₁ h1
    rw [h0, sub_zero] at hcomm
    rwa [hcomm]

end ShearAndTranslation

section TwoJetIndependence

variable {n q : ℕ}

/-- Multi-index map indexing all nonzero multi-indices of degree `1` or `2`
by `Fin n ⊕ SymSlotP n 2`. -/
def miOf12 : Fin n ⊕ SymSlotP n 2 → MI n
  | .inl i => unitMI i
  | .inr t2 => unitMI (repT t2 0) + unitMI (repT t2 1)

lemma deg_miOf12 (x : Fin n ⊕ SymSlotP n 2) :
    deg (miOf12 x) = match x with | .inl _ => 1 | .inr _ => 2 := by
  cases x with
  | inl i => exact deg_unitMI i
  | inr t2 => rw [miOf12, deg_add, deg_unitMI, deg_unitMI]

lemma miOf12_le_two (x : Fin n ⊕ SymSlotP n 2) : deg (miOf12 x) ≤ 2 := by
  rw [deg_miOf12]; cases x <;> norm_num

private lemma symOfTuple_two_count (a b k : Fin n) :
    Multiset.count k (symOfTuple ![a, b]).val = (unitMI a + unitMI b) k := by
  have h1 : (symOfTuple ![a, b]).val = (a ::ₘ b ::ₘ (0 : Multiset (Fin n))) := by
    change Multiset.ofList (List.ofFn ![a, b]) = _
    simp [List.ofFn_succ]
    rfl
  rw [h1]
  simp only [Multiset.count_cons, Multiset.count_zero, Pi.add_apply, unitMI]
  by_cases ha : k = a <;> by_cases hb : k = b <;> simp [ha, hb, eq_comm] <;> omega

lemma miOf12_injective : Function.Injective (miOf12 (n := n)) := by
  intro x y h
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (unit_inj.mp h)
    | inr t =>
      have hd := congrArg deg h
      rw [deg_miOf12, deg_miOf12] at hd
      norm_num at hd
  | inr t =>
    cases y with
    | inl j =>
      have hd := congrArg deg h
      rw [deg_miOf12, deg_miOf12] at hd
      norm_num at hd
    | inr t' =>
      congr 1
      have ht : symOfTuple ![repT t 0, repT t 1] = t := by
        have hrep : ![repT t 0, repT t 1] = repT t := by ext k; fin_cases k <;> rfl
        rw [hrep]; exact symOfTuple_repT t
      have ht' : symOfTuple ![repT t' 0, repT t' 1] = t' := by
        have hrep : ![repT t' 0, repT t' 1] = repT t' := by ext k; fin_cases k <;> rfl
        rw [hrep]; exact symOfTuple_repT t'
      rw [← ht, ← ht']
      apply Subtype.ext
      rw [Multiset.ext]
      intro k
      rw [symOfTuple_two_count, symOfTuple_two_count]
      exact congrFun h k

lemma miOf12_surjective {β : MI n} (h1 : 1 ≤ deg β) (h2 : deg β ≤ 2) :
    ∃ x : Fin n ⊕ SymSlotP n 2, miOf12 x = β := by
  by_cases hd1 : deg β = 1
  · have hne : β ≠ 0 := fun e => by rw [e, show deg (0 : MI n) = 0 by simp [deg]] at hd1; omega
    obtain ⟨i, rfl⟩ := first_index β ⟨hne, by omega⟩
    exact ⟨.inl i, rfl⟩
  · have hd2 : deg β = 2 := by omega
    induction β using mi_induction with
    | base => simp [deg] at hd2
    | step a i _ =>
      rw [deg_step] at hd2
      have ha1 : deg a = 1 := by omega
      have hne : a ≠ 0 := fun e => by rw [e, show deg (0 : MI n) = 0 by simp [deg]] at ha1; omega
      obtain ⟨j, rfl⟩ := first_index a ⟨hne, by omega⟩
      let t2 : SymSlotP n 2 := symOfTuple ![j, i]
      refine ⟨.inr t2, ?_⟩
      funext k
      change (unitMI (repT t2 0) + unitMI (repT t2 1)) k = (unitMI j + unitMI i) k
      rw [← symOfTuple_two_count, ← symOfTuple_two_count]
      have hrep : ![repT t2 0, repT t2 1] = repT t2 := by ext m; fin_cases m <;> rfl
      rw [hrep, symOfTuple_repT t2]

lemma two_mul_le_symDim_four_add_one {n : ℕ} (hn : 0 < n) :
    2 * n ≤ symDim n 4 + 1 := by
  unfold symDim
  match n, hn with
  | 1, _ => decide
  | 2, _ => decide
  | m + 3, _ =>
    have heq : m + 3 + 4 - 1 = m + 6 := by omega
    rw [heq]
    have hmul : 24 * Nat.choose (m + 6) 4 = (m + 6) * (m + 5) * (m + 4) * (m + 3) := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose (m + 6) 4
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.factorial] at h1
      rw [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega,
          show m + 6 - 3 = m + 3 by omega, Nat.sub_zero] at h1
      linarith
    have hbound : 24 * (2 * (m + 3)) ≤ (m + 6) * (m + 5) * (m + 4) * (m + 3) := by
      have h48 : 48 ≤ (m + 6) * (m + 5) * (m + 4) := by
        have h6 : 6 ≤ m + 6 := by omega
        have h5 : 5 ≤ m + 5 := by omega
        have h4 : 4 ≤ m + 4 := by omega
        calc 48 ≤ 6 * 5 * 4 := by decide
          _ ≤ (m + 6) * (m + 5) * (m + 4) := Nat.mul_le_mul (Nat.mul_le_mul h6 h5) h4
      calc 24 * (2 * (m + 3)) = 48 * (m + 3) := by ring
        _ ≤ (m + 6) * (m + 5) * (m + 4) * (m + 3) := Nat.mul_le_mul_right _ h48
    omega

lemma card_miOf12 {n : ℕ} (hn : 0 < n) :
    Fintype.card (Fin n ⊕ SymSlotP n 2) = n + symDim n 2 := by
  have _ := hn
  rw [Fintype.card_sum, Fintype.card_fin, Sym.card_sym_eq_multichoose, Fintype.card_fin,
    Nat.multichoose_eq, symDim]

lemma shear_expand_indices2 (r s : Fin q) {f : RingX n q}
    (hf : f ∈ subringOf (indices n q 2)) :
    shear n r s f =
      X (s, (0 : MI n)) * pderiv (r, (0 : MI n)) f +
      ∑ x : Fin n ⊕ SymSlotP n 2, X (s, miOf12 x) * pderiv (r, miOf12 x) f := by
  rw [subringOf, supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨⟨v, β⟩, hβ, rfl⟩ := hz
    have hdeg : deg β ≤ 2 := included.mp hβ
    by_cases h0 : deg β = 0
    · have hb0 : β = 0 := degree_zero β h0
      subst hb0
      have hsum : (∑ x : Fin n ⊕ SymSlotP n 2,
          (X (s, miOf12 x) : RingX n q) * pderiv (r, miOf12 x) (X (v, (0 : MI n)))) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        have hne : (v, (0 : MI n)) ≠ (r, miOf12 x) := by
          intro he
          have hd := congrArg deg (congrArg Prod.snd he)
          rw [deg_miOf12] at hd
          have hd0 : deg (0 : MI n) = 0 := by simp [deg]
          rw [hd0] at hd
          cases x <;> norm_num at hd
        rw [pderiv_X, Pi.single_apply, ite_eq_right hne, mul_zero]
      rw [hsum, add_zero, shear_X, pderiv_X, Pi.single_apply]
      by_cases hvr : v = r <;> simp [hvr]
    · obtain ⟨x₀, hx₀⟩ := miOf12_surjective (by omega) hdeg
      subst hx₀
      have hne0 : (v, miOf12 x₀) ≠ (r, (0 : MI n)) := by
        intro he
        have hd := congrArg deg (congrArg Prod.snd he)
        rw [deg_miOf12] at hd
        have hd0 : deg (0 : MI n) = 0 := by simp [deg]
        rw [hd0] at hd
        cases x₀ <;> norm_num at hd
      rw [pderiv_X, Pi.single_apply, ite_eq_right hne0, mul_zero, zero_add]
      rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ _)]
      · rw [shear_X, pderiv_X, Pi.single_apply]
        by_cases hvr : v = r <;> simp [hvr]
      · intro x _ hxx₀
        have hne : (v, miOf12 x₀) ≠ (r, miOf12 x) := fun e =>
          hxx₀ (miOf12_injective (congrArg Prod.snd e).symm)
        rw [pderiv_X, Pi.single_apply, ite_eq_right hne, mul_zero]
  | algebraMap c => simp
  | add a b _ _ ha hb =>
    simp only [map_add, ha, hb, mul_add, Finset.sum_add_distrib]
    abel
  | mul a b _ _ ha hb =>
    simp only [Derivation.leibniz, smul_eq_mul, ha, hb, mul_add, Finset.mul_sum,
      Finset.sum_add_distrib]
    have hsum :
        (∑ x : Fin n ⊕ SymSlotP n 2, a * (X (s, miOf12 x) * pderiv (r, miOf12 x) b) +
         ∑ x : Fin n ⊕ SymSlotP n 2, b * (X (s, miOf12 x) * pderiv (r, miOf12 x) a)) =
        ∑ x : Fin n ⊕ SymSlotP n 2, X (s, miOf12 x) * (a * pderiv (r, miOf12 x) b) +
        ∑ x : Fin n ⊕ SymSlotP n 2, X (s, miOf12 x) * (b * pderiv (r, miOf12 x) a) := by
      congr 1 <;> refine Finset.sum_congr rfl fun _ _ => by ring
    linear_combination hsum

/-- Universal 2-jet algebraic independence for Gromov 73–74: for ALL `n ≥ 1`, ALL
`q > qThreshold n`, any minimal prime `P = ker p` of `idealPsi2 n q`, and any `B` with
`B.card ≤ n` and `Omit p B`, the entire 2-jet `indices n q 2` is algebraically independent! -/
theorem independent_twoJet_of_omit {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hB : B.card ≤ n) (homit : Omit p B) :
    Independent p (indices n q 2) := by
  classical
  intro g hg hgp
  by_contra hgne
  have hex : ∃ d, ∃ f ∈ subringOf (indices n q 2), p f = 0 ∧ f ≠ 0 ∧ f.totalDegree = d :=
    ⟨_, g, hg, hgp, hgne, rfl⟩
  obtain ⟨f, hf, hfp, hfne, hdeg⟩ := Nat.find_spec hex
  have hzero (r : Fin q) : p (pderiv (r, (0 : MI n)) f) = 0 :=
    pderiv_zero_minimal_psi2 hP r hfp
  have hvars : f.vars.Nonempty := by
    by_contra hemp
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have h₀ : algebraMap ℝ L (f.coeff 0) = 0 := (p.commutes _).symm.trans (hc ▸ hfp)
    have hz : f.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℝ L).injective).mp h₀
    exact hfne (hc.trans (by rw [hz, map_zero]))
  obtain ⟨⟨r₀, β₀⟩, hv⟩ := hvars
  have hpd_ne : p (pderiv (r₀, β₀) f) ≠ 0 := by
    obtain ⟨hp_ne, hp_lt⟩ := partial_degree hv
    rw [hdeg] at hp_lt
    intro hz
    exact Nat.find_min hex hp_lt ⟨_, pderiv_supported hf _, hz, hp_ne, rfl⟩
  have hβ0_ne : β₀ ≠ 0 := fun e => hpd_ne (e ▸ hzero r₀)
  have hβ0_le : deg β₀ ≤ 2 := included.mp (mem_supported.mp hf hv)
  have hβ0_ge : 1 ≤ deg β₀ := by
    by_contra hlt
    exact hβ0_ne (degree_zero β₀ (by omega))
  obtain ⟨x₀, hx₀⟩ := miOf12_surjective hβ0_ge hβ0_le
  -- Collect the ≥ q - n ambient components completely untouched by `B`.
  let freeRows : Finset (Fin q) := Finset.univ \ B.image Prod.fst
  have hcard_free : n + symDim n 2 ≤ freeRows.card := by
    have himg : (B.image Prod.fst).card ≤ B.card := Finset.card_image_le
    have hsub : freeRows.card = q - (B.image Prod.fst).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h2n := two_mul_le_symDim_four_add_one hn
    unfold qThreshold at hq
    omega
  have hcard_le : Fintype.card (Fin n ⊕ SymSlotP n 2) ≤ freeRows.card := by
    rw [card_miOf12 hn]; exact hcard_free
  obtain ⟨ι⟩ := Function.Embedding.nonempty_of_card_le (by simpa using hcard_le :
    Fintype.card (Fin n ⊕ SymSlotP n 2) ≤ Fintype.card ↥freeRows)
  -- Build the square matrix `M(X)_{y, x} = X((ι y).1, miOf12 x)` on free rows!
  let M : Matrix (Fin n ⊕ SymSlotP n 2) (Fin n ⊕ SymSlotP n 2) (RingX n q) :=
    Matrix.of fun y x => X ((ι y).1, miOf12 x)
  let S_M : Finset (Index n q) :=
    Finset.univ.image fun yx : (Fin n ⊕ SymSlotP n 2) × (Fin n ⊕ SymSlotP n 2) =>
      ((ι yx.1).1, miOf12 yx.2)
  have hdisj : Disjoint S_M B := by
    refine Finset.disjoint_left.mpr fun t ht htB => ?_
    obtain ⟨⟨y, x⟩, _, rfl⟩ := Finset.mem_image.mp ht
    have hmem : (ι y).1 ∈ freeRows := (ι y).2
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_image_of_mem Prod.fst htB)
  have hdet_mem : M.det ∈ subringOf S_M := by
    rw [Matrix.det_apply]
    refine (subringOf S_M).sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    refine zsmul_mem ?_ _
    refine (subringOf S_M).prod_mem fun y _ => subring_X ?_
    exact Finset.mem_image.mpr ⟨(σ y, y), Finset.mem_univ _, rfl⟩
  have hdet_ne : M.det ≠ 0 := by
    intro h0
    let z : Index n q → ℝ := fun t =>
      if ∃ y : Fin n ⊕ SymSlotP n 2, t = ((ι y).1, miOf12 y) then 1 else 0
    have hev := congrArg (MvPolynomial.eval z) h0
    rw [map_zero, RingHom.map_det] at hev
    have hId : (MvPolynomial.eval z).mapMatrix M = 1 := by
      ext y x
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, M, Matrix.of_apply,
        MvPolynomial.eval_X, Matrix.one_apply, z]
      by_cases hyx : y = x
      · subst hyx; simp only [↓reduceIte]; exact ite_eq_left ⟨y, rfl⟩
      · simp only [hyx, ↓reduceIte]
        refine ite_eq_right ?_
        rintro ⟨w, hw⟩
        have h1 : (ι y).1 = (ι w).1 := congrArg Prod.fst hw
        have h2 : miOf12 x = miOf12 w := congrArg Prod.snd hw
        have hyw : y = w := ι.injective (Subtype.ext h1)
        have hxw : x = w := miOf12_injective h2
        exact hyx (hyw.trans hxw.symm)
    rw [hId, Matrix.det_one] at hev
    exact one_ne_zero hev
  have hpdet : (p.toRingHom.mapMatrix M).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h0 => hdet_ne (homit S_M hdisj M.det hdet_mem h0)
  -- On every row `y`, `shear n r₀ (ι y).1 f ∈ P` gives `p(M) *ᵥ v = 0`!
  let v : (Fin n ⊕ SymSlotP n 2) → L := fun x => p (pderiv (r₀, miOf12 x) f)
  have hMv : (p.toRingHom.mapMatrix M) *ᵥ v = 0 := by
    ext y
    have hsh : p (shear n r₀ (ι y).1 f) = 0 := shear_minimal_psi2 hP r₀ (ι y).1 hfp
    rw [shear_expand_indices2 r₀ (ι y).1 hf, map_add, map_mul, hzero r₀, mul_zero, zero_add,
      map_sum] at hsh
    simpa [Matrix.mulVec, dotProduct, M, v] using hsh
  have hv0 : v = 0 := by
    have hmul := congrArg ((p.toRingHom.mapMatrix M).adjugate *ᵥ ·) hMv
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact (smul_eq_zero.mp hmul).resolve_left hpdet
  exact hpd_ne (hx₀ ▸ congrFun hv0 x₀)

/-- Combining `higher_isometric_universal_seed`, `Omission.last_active`, and
`independent_twoJet_of_omit`: for ALL `n ≥ 1` and ALL `q > qThreshold n`, every minimal prime
omitting at most `n` coordinates has last active order `a ≥ 3`. -/
theorem last_active_ge_three {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn : 0 < n) (hq : qThreshold n < q)
    (p : Point n q L) (hP : RingHom.ker p.toRingHom ∈ (idealPsi2 n q).minimalPrimes)
    {B : Finset (Index n q)} (hB : B.card ≤ n) (homit : Omit p B) :
    ∃ a : ℕ, 3 ≤ a ∧ ActiveAt p a ∧ ∀ j > a, FreeAt p j := by
  obtain ⟨b, hb_mem, hb_ne⟩ := higher_isometric_universal_seed hn hq
  obtain ⟨a, hact, hfree⟩ := last_active p homit ⟨b, hP.1.2 hb_mem, hb_ne⟩
  have hind2 := independent_twoJet_of_omit hn hq p hP hB homit
  have ha3 : 3 ≤ a := by
    by_contra hlt
    have ha2 : a ≤ 2 := by omega
    obtain ⟨f, hf, hf0, t, _, hne⟩ := hact
    have hf2 : f ∈ subringOf (indices n q 2) :=
      subring_mono (fun _ hu => included.mpr ((included.mp hu).trans ha2)) hf
    have hfz : f = 0 := hind2 f hf2 hf0
    rw [hfz, map_zero, map_zero] at hne
    exact hne rfl
  exact ⟨a, ha3, hact, hfree⟩

/-- Component-localized covariant motion: refines `Curved.Poly.movement` by recording that
the derivation `δ` only moves variables on component `u.1` at order `a + 1`, hence fixes ALL
coordinates `(r, γ)` of degree `≤ a + 1` on every component `r ≠ u.1`. -/
theorem movement_on_component {L : Type} [Field L] [Algebra ℝ L] {a : ℕ}
    (ha₀ : 1 ≤ a) (p : Point n q L) (free : FreeAt p (a + 1))
    {f : RingX n q} (hf : f ∈ subringOf (indices n q a)) (u : Index n q)
    (hu : u ∈ level n q a) (ha : deg u.2 = a) (hw : p (pderiv u f) ≠ 0)
    (x : Vec L n) :
    ∃ δ : Derivation ℝ L L,
      Fixed p a δ ∧
      (∀ t ∈ indices n q (a + 1), t.1 ≠ u.1 → δ (p (X t)) = 0) ∧
      ∀ i, δ (gradient p f i) = x i := by
  let w (t : Index n q) := p (pderiv t f)
  obtain ⟨b, hb, hba, hbu, hs⟩ := shift_onto w u hu ha hw
  obtain ⟨c, hc⟩ := hs x
  have hc' (i : Fin n) :
      ∑ j, c j * effect a w (Universal.shift j b) i = x i := by
    simpa [Fintype.linearCombination_apply, Finset.sum_apply] using congrFun hc i
  have hd (j : Fin n) : deg (Universal.shift j b).2 = a + 1 := by
    simp [Universal.shift, deg_step, hba]
  choose D hD using fun j => free (Universal.shift j b) (hd j)
  have old (j : Fin n) : Fixed p a (D j) := by
    intro t ht
    have hb' := included.mp ht
    have ne : t ≠ Universal.shift j b := by
      intro he; rw [he, hd] at hb'; omega
    rw [hD j t (included.mpr (hb'.trans (Nat.le_succ _)))]
    simp [ne]
  have other (j : Fin n) (t : Index n q) (ht : t ∈ indices n q (a + 1)) (hcomp : t.1 ≠ u.1) :
      D j (p (X t)) = 0 := by
    have ne : t ≠ Universal.shift j b := fun he =>
      hcomp ((congrArg Prod.fst he).trans hbu)
    rw [hD j t ht, ite_eq_right ne]
  have hg (j i : Fin n) : D j (gradient p f i) = effect a w (Universal.shift j b) i := by
    rw [shifted ha₀ p (D j) (old j) hf i]
    exact Finset.sum_congr rfl fun t ht => by
      rw [hD j _ (included.mpr (mem_level.mp (shift_mem ht i)).2)]
  let δ := ∑ j, c j • D j
  have ev (z : L) : δ z = ∑ j, c j * D j z := by
    change dEval z δ = _
    rw [show δ = ∑ j, c j • D j from rfl, map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul (dEval z) _ _
  refine ⟨δ, ?_, ?_, ?_⟩
  · intro t ht
    rw [ev]
    exact Finset.sum_eq_zero fun j _ => by rw [old j t ht, mul_zero]
  · intro t ht hcomp
    rw [ev]
    exact Finset.sum_eq_zero fun j _ => by rw [other j t ht hcomp, mul_zero]
  · intro i
    rw [ev, ← hc' i]
    exact Finset.sum_congr rfl fun j _ => by rw [hg]

end TwoJetIndependence

end HigherOrderPDE.HigherIsometric.AllPoints
end
