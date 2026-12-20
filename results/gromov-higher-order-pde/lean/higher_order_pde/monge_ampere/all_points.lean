module

public import higher_order_pde.monge_ampere.openness
public import higher_order_pde.higher_isometric.axis.minor
public import higher_order_pde.higher_isometric.axis.variation
public import higher_order_pde.higher_isometric.axis.dependence
public import higher_order_pde.higher_isometric.axis.symbol
public import higher_order_pde.higher_isometric.all_points.symmetry
public import gromov.curved.certificate
public import gromov.curved.graded_core

@[expose] public section

/-!
# All-Points Global Strong Whitney Openness for Monge–Ampère / Von Kármán Systems

Upgrades `monge_ampere_sharp_local_openness` (which fixed a single base point `x₀ : ℝ^n` first)
to a **global all-points theorem** for EVERY `n ≥ 1` and EVERY `k > kThreshold n = n(n - 1) / 2`:

1. **Exact order-0 Hessian reduction**:
   `H_VK a := F_VK_v a - ∑ m, U(a, m) • F_VK_w m = ∑ t : SymSlot n, X(a, e_{t₁} + e_{t₂}) • valueRowT t`.
   Thus `equationsT (F_VK n k)` is generated purely by `wordDT l (H_VK a)` and `wordDT l (F_VK_w m)`,
   containing NO `0`-jets, NO `1`-jets, and NO `w`-jets.
2. **Unconditional 1-jet independence & `a ≥ 2`**:
   Every `pderiv t` with `k ≤ t.1.val ∨ deg t.2 ≤ 1` preserves `idealVK n k` and every minimal prime
   `P ∈ (idealVK n k).minimalPrimes`, giving `Independent p (indices n (k + n) 1)` and last active
   order `a ≥ 2` without needing `GL(k)` shear retargeting or row omission.
3. **Slack rank alternative (`k ≥ kThreshold n + 1`)**:
   Since ALL `k` Hessian rows remain frozen by `Fixed p 2 δ`, each independent kernel vector
   contributes a row-count slack `k - kThreshold n ≥ 1` in `count_tests`, yielding
   `|I| + (n - 1) ≤ |B| ≤ n` with `|I| ≥ 2` (as `⋂_i keep i = ∅`), an immediate contradiction
   for every `n ≥ 2`! (And `n = 1` is settled directly by `X(0, d) ∈ idealVK 1 k` for all `d ≥ 2`.)
4. **Finite regular cover & all-points openness**:
   `Curved.Poly.certificate_of` + `Engine.strongGeneric_of_cover` + `vk_machine_of_multiplier` +
   `monge_ampere_sufficiency_of_machine` yield ONE finite jet order `d`, ONE smooth right-inverse
   machine `S : GenMachine (vkOp n k) d`, and ONE strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^{k+n})`
   working simultaneously at EVERY point `x ∈ ℝ^n` and on EVERY compact pair `K ⊆ interior L`!
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators ContDiff
open MvPolynomial Matrix Module Filter Topology Set
open Gromov Gromov.Jets Gromov.Universal Gromov.Targets Gromov.Nash Gromov.TwoJet
open Gromov.Curved.Poly Gromov.Curved.Descent Gromov.Curved.Conormal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric.Axis
open HigherOrderPDE.HigherIsometric.AllPoints

namespace HigherOrderPDE.MongeAmpere

/-! ### 1. Exact Order-0 Hessian Reduction and Generator Characterization -/

section HessianReduction

variable {n k : ℕ}

/-- Exact order-0 Hessian row obtained by cancelling the first-order `∂e` terms of `F_VK_v a`
against `∑ m, U(a, m) • F_VK_w m`. -/
def H_VK (n k : ℕ) (a : Fin k) : RowT n (k + n) (SymSlot n) :=
  F_VK_v n k a - ∑ m : Fin n, U (Fin.castAdd n a) m • F_VK_w n k m

lemma H_VK_mem (a : Fin k) : H_VK n k a ∈ equationsT (F_VK n k) := by
  refine (equationsT (F_VK n k)).sub_mem ?_ ((equationsT (F_VK n k)).sum_mem fun m _ =>
    (equationsT (F_VK n k)).smul_mem _ ?_)
  · exact Submodule.subset_span ⟨Fin.castAdd n a, [], by simp [wordDT, F_VK]⟩
  · exact Submodule.subset_span ⟨Fin.natAdd k m, [], by simp [wordDT, F_VK]⟩

/-- Coordinate multi-index `unitMI t.out.1 + unitMI t.out.2` of a symmetric 2-slot `t`. -/
def slotMI (t : SymSlot n) : MI n := unitMI t.out.1 + unitMI t.out.2

lemma deg_slotMI (t : SymSlot n) : deg (slotMI t) = 2 := by
  unfold slotMI
  rw [deg_add]
  simp [deg, unitMI]

lemma slotMI_injective : Function.Injective (slotMI (n := n)) := by
  intro s t h
  have hs : s = s(s.out.1, s.out.2) := (Sym2.mk_fst_out_snd_out s).symm
  have ht : t = s(t.out.1, t.out.2) := (Sym2.mk_fst_out_snd_out t).symm
  rw [hs, ht, Sym2.eq_iff]
  have h1 : (slotMI s) s.out.1 = (slotMI t) s.out.1 := congrFun h s.out.1
  have h2 : (slotMI s) s.out.2 = (slotMI t) s.out.2 := congrFun h s.out.2
  simp only [slotMI, Pi.add_apply, unitMI] at h1 h2
  split_ifs at h1 h2 <;> omega

private lemma nextT_single_one (q : ℕ) (i : Fin n) (t : SymSlot n) :
    nextT q i (Finsupp.single (t, (0 : MI n)) (1 : RingX n q)) =
      Finsupp.single (t, unitMI i) (1 : RingX n q) := by
  rw [nextT_single, Derivation.map_one_eq_zero, Finsupp.single_zero, zero_add]
  simp [incT]

private lemma nextT_single_U (q : ℕ) (r : Fin q) (i j : Fin n) (t : SymSlot n) :
    nextT q i (Finsupp.single (t, (0 : MI n)) (X (r, unitMI j) : RingX n q)) =
      (X (r, unitMI i + unitMI j) : RingX n q) • valueRowT q t +
        (X (r, unitMI j) : RingX n q) • nextT q i (Finsupp.single (t, (0 : MI n)) (1 : RingX n q)) := by
  rw [nextT_single, nextT_single_one, total_X, valueRowT, Finsupp.smul_single,
    Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one, add_comm (unitMI j)]
  simp [incT]

/-- Exact formula: `H_VK n k a = ∑ t : SymSlot n, X (Fin.castAdd n a, slotMI t) • valueRowT (k + n) t`. -/
theorem H_VK_eq (a : Fin k) :
    H_VK n k a = ∑ t : SymSlot n, (X (Fin.castAdd n a, slotMI t) : RingX n (k + n)) • valueRowT (k + n) t := by
  let r : Fin (k + n) := Fin.castAdd n a
  have h1 : F_VK_v n k a =
      (C (1 / 2 : ℝ) : RingX n (k + n)) •
        ∑ t : SymSlot n,
          ((2 : RingX n (k + n)) * X (r, slotMI t)) • valueRowT (k + n) t +
      (C (1 / 2 : ℝ) : RingX n (k + n)) •
        ∑ t : SymSlot n,
          ((X (r, unitMI t.out.2) : RingX n (k + n)) • nextT (k + n) t.out.1 (Finsupp.single (t, 0) (1 : RingX n (k + n))) +
           (X (r, unitMI t.out.1) : RingX n (k + n)) • nextT (k + n) t.out.2 (Finsupp.single (t, 0) (1 : RingX n (k + n)))) := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    unfold F_VK_v F summand
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    change nextT (k + n) t.out.1 (Finsupp.single (t, 0) (X (r, unitMI t.out.2))) +
        nextT (k + n) t.out.2 (Finsupp.single (t, 0) (X (r, unitMI t.out.1))) = _
    rw [nextT_single_U, nextT_single_U]
    have hcomm : unitMI t.out.2 + unitMI t.out.1 = slotMI t := add_comm _ _
    rw [hcomm, show unitMI t.out.1 + unitMI t.out.2 = slotMI t from rfl]
    rw [two_mul, add_smul]
    abel
  have h2 : (∑ m : Fin n, U r m • F_VK_w n k m) =
      (C (1 / 2 : ℝ) : RingX n (k + n)) •
        ∑ t : SymSlot n,
          ((X (r, unitMI t.out.2) : RingX n (k + n)) • nextT (k + n) t.out.1 (Finsupp.single (t, 0) (1 : RingX n (k + n))) +
           (X (r, unitMI t.out.1) : RingX n (k + n)) • nextT (k + n) t.out.2 (Finsupp.single (t, 0) (1 : RingX n (k + n)))) := by
    unfold F_VK_w U
    simp_rw [smul_comm (X (r, _)) (C (1 / 2 : ℝ)), ← Finset.smul_sum]
    congr 1
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [smul_add, Finset.sum_add_distrib, smul_ite, smul_zero]
    congr 1
    · rw [Finset.sum_eq_single_of_mem t.out.2 (Finset.mem_univ _)]
      · simp
      · intro m _ hm; simp [hm]
    · rw [Finset.sum_eq_single_of_mem t.out.1 (Finset.mem_univ _)]
      · simp
      · intro m _ hm; simp [hm]
  unfold H_VK
  rw [h1, h2, add_sub_cancel_right, Finset.smul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smul_smul]
  congr 1
  rw [← mul_assoc, show (C (1 / 2 : ℝ) : RingX n (k + n)) * 2 = 1 by
    rw [show (2 : RingX n (k + n)) = C (2 : ℝ) from (map_ofNat C 2).symm, ← map_mul]; norm_num, one_mul]

/-- The reduced generating set `{wordDT l (H_VK a)} ∪ {wordDT l (F_VK_w m)}` of `equationsT (F_VK n k)`. -/
def vkGenSet (n k : ℕ) : Set (RowT n (k + n) (SymSlot n)) :=
  {w | ∃ l : List (Fin n),
    (∃ a : Fin k, w = wordDT (k + n) l (H_VK n k a)) ∨
    (∃ m : Fin n, w = wordDT (k + n) l (F_VK_w n k m))}

lemma equationsT_F_VK_eq_span :
    equationsT (F_VK n k) = Submodule.span (RingX n (k + n)) (vkGenSet n k) := by
  apply le_antisymm
  · have hclosed : ∀ (i : Fin n) (w : RowT n (k + n) (SymSlot n)),
        w ∈ Submodule.span (RingX n (k + n)) (vkGenSet n k) →
        nextT (k + n) i w ∈ Submodule.span (RingX n (k + n)) (vkGenSet n k) := by
      intro i w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨l, ⟨a, rfl⟩ | ⟨m, rfl⟩⟩ := hw
        · rw [wordDT_append]; exact Submodule.subset_span ⟨l ++ [i], Or.inl ⟨a, rfl⟩⟩
        · rw [wordDT_append]; exact Submodule.subset_span ⟨l ++ [i], Or.inr ⟨m, rfl⟩⟩
      | zero => simp
      | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
      | smul c x hx ih =>
        rw [nextT_product]
        exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)
    have hword (l : List (Fin n)) (w : RowT n (k + n) (SymSlot n))
        (hw : w ∈ Submodule.span (RingX n (k + n)) (vkGenSet n k)) :
        wordDT (k + n) l w ∈ Submodule.span (RingX n (k + n)) (vkGenSet n k) := by
      induction l generalizing w with
      | nil => exact hw
      | cons i l ih => exact ih _ (hclosed i w hw)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, l, rfl⟩
    apply hword l
    refine Fin.addCases (fun a => ?_) (fun m => ?_) r
    · simp only [F_VK, Fin.addCases_left]
      have hdecomp : F_VK_v n k a =
          H_VK n k a + ∑ m : Fin n, U (Fin.castAdd n a) m • F_VK_w n k m := by
        unfold H_VK; abel
      rw [hdecomp]
      exact add_mem (Submodule.subset_span ⟨[], Or.inl ⟨a, rfl⟩⟩)
        (Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨[], Or.inr ⟨m, rfl⟩⟩))
    · simp only [F_VK, Fin.addCases_right]
      exact Submodule.subset_span ⟨[], Or.inr ⟨m, rfl⟩⟩
  · refine Submodule.span_le.mpr ?_
    have hword (l : List (Fin n)) (w : RowT n (k + n) (SymSlot n))
        (hw : w ∈ equationsT (F_VK n k)) : wordDT (k + n) l w ∈ equationsT (F_VK n k) := by
      induction l generalizing w with
      | nil => exact hw
      | cons i l ih => exact ih _ (equationsT_closed (F_VK n k) i w hw)
    rintro _ ⟨l, ⟨a, rfl⟩ | ⟨m, rfl⟩⟩
    · exact hword l _ (H_VK_mem a)
    · exact hword l _ (Submodule.subset_span ⟨Fin.natAdd k m, [], by simp [wordDT, F_VK]⟩)

/-- Every variable occurring in any coefficient of `wordDT l (H_VK n k a)` or `wordDT l (F_VK_w n k m)`
is a `v`-jet of order `≥ 2`. -/
lemma vkGenSet_vars {w : RowT n (k + n) (SymSlot n)} (hw : w ∈ vkGenSet n k)
    (s : SlotT n (SymSlot n)) {t : Index n (k + n)} (ht : t ∈ (w s).vars) :
    t.1.val < k ∧ 2 ≤ deg t.2 := by
  have hstep : ∀ (i : Fin n) (u : RowT n (k + n) (SymSlot n)),
      (∀ s' t', t' ∈ (u s').vars → t'.1.val < k ∧ 2 ≤ deg t'.2) →
      ∀ s' t', t' ∈ (nextT (k + n) i u s').vars → t'.1.val < k ∧ 2 ≤ deg t'.2 := by
    intro i u hu s' t' ht'
    rw [nextT_apply, add_apply] at ht'
    rcases Finset.mem_union.mp (vars_add_subset _ _ ht') with h1 | h2
    · rw [Finsupp.mapRange_apply] at h1
      have htot_supp : ∀ g ∈ supported ℝ {v : Index n (k + n) | v.1.val < k ∧ 2 ≤ deg v.2},
          total (k + n) i g ∈ supported ℝ {v : Index n (k + n) | v.1.val < k ∧ 2 ≤ deg v.2} := by
        intro g hg
        induction hg using Algebra.adjoin_induction with
        | mem x hx =>
          obtain ⟨v, hv', rfl⟩ := hx
          rw [total_X]
          exact Algebra.subset_adjoin ⟨(v.1, v.2 + unitMI i),
            ⟨hv'.1, by have := hv'.2; rw [deg_step]; omega⟩, rfl⟩
        | algebraMap r => simp
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | mul x y hx' hy' hx hy =>
          rw [Derivation.leibniz]
          exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)
      exact mem_supported.mp (htot_supp (u s') (mem_supported.mpr fun v hv => hu s' v hv)) h1
    · have hmem : Finsupp.mapDomain (incT i) u s' ∈
          supported ℝ {v : Index n (k + n) | v.1.val < k ∧ 2 ≤ deg v.2} := by
        rw [Finsupp.mapDomain, Finsupp.sum]
        change (FunLike.evalAddMonoidHom (RowT n (k + n) (SymSlot n)) s')
          (∑ s0 ∈ u.support, Finsupp.single (incT i s0) (u s0)) ∈ _
        rw [map_sum]
        refine Subalgebra.sum_mem _ fun s0 _ => ?_
        change Finsupp.single (incT i s0) (u s0) s' ∈ _
        by_cases he : incT i s0 = s'
        · rw [he, Finsupp.single_eq_same]
          exact mem_supported.mpr fun v hv => hu s0 v hv
        · rw [Finsupp.single_eq_of_ne (Ne.symm he)]; exact zero_mem _
      exact mem_supported.mp hmem h2
  have hword : ∀ (l : List (Fin n)) (u : RowT n (k + n) (SymSlot n)),
      (∀ s' t', t' ∈ (u s').vars → t'.1.val < k ∧ 2 ≤ deg t'.2) →
      ∀ s' t', t' ∈ (wordDT (k + n) l u s').vars → t'.1.val < k ∧ 2 ≤ deg t'.2 := by
    intro l
    induction l with
    | nil => intro u hu; exact hu
    | cons i l ih => intro u hu; exact ih _ (hstep i u hu)
  obtain ⟨l, ⟨a, rfl⟩ | ⟨m, rfl⟩⟩ := hw
  · refine hword l (H_VK n k a) (fun s' t' ht' => ?_) s t ht
    have hmem : H_VK n k a s' ∈
        supported ℝ {v : Index n (k + n) | v.1.val < k ∧ 2 ≤ deg v.2} := by
      rw [H_VK_eq]
      change (FunLike.evalAddMonoidHom (RowT n (k + n) (SymSlot n)) s') _ ∈ _
      rw [map_sum]
      refine Subalgebra.sum_mem _ fun p _ => ?_
      change ((X (Fin.castAdd n a, slotMI p) : RingX n (k + n)) • valueRowT (k + n) p) s' ∈ _
      rw [valueRowT, Finsupp.smul_single, smul_eq_mul, mul_one]
      by_cases he : (p, (0 : MI n)) = s'
      · rw [he, Finsupp.single_eq_same]
        exact Algebra.subset_adjoin ⟨(Fin.castAdd n a, slotMI p),
          ⟨a.isLt, by rw [deg_slotMI]⟩, rfl⟩
      · rw [Finsupp.single_eq_of_ne (Ne.symm he)]; exact zero_mem _
    exact mem_supported.mp hmem ht'
  · refine hword l (F_VK_w n k m) (fun s' t' ht' => ?_) s t ht
    have hconst : F_VK_w n k m s' ∈ supported ℝ (∅ : Set (Index n (k + n))) := by
      unfold F_VK_w
      change C (1 / 2 : ℝ) * (FunLike.evalAddMonoidHom (RowT n (k + n) (SymSlot n)) s') _ ∈ _
      rw [map_sum]
      refine mul_mem (Subalgebra.algebraMap_mem _ _) (Subalgebra.sum_mem _ fun p _ => ?_)
      change (if m = p.out.2 then nextT (k + n) p.out.1 (Finsupp.single (p, 0) (1 : RingX n (k + n))) else 0) s' +
        (if m = p.out.1 then nextT (k + n) p.out.2 (Finsupp.single (p, 0) (1 : RingX n (k + n))) else 0) s' ∈ _
      have hsingle (p : SymSlot n) (i : Fin n) :
          nextT (k + n) i (Finsupp.single (p, (0 : MI n)) (1 : RingX n (k + n))) s' ∈
            supported ℝ (∅ : Set (Index n (k + n))) := by
        rw [nextT_single_one]
        by_cases h : (p, unitMI i) = s'
        · rw [h, Finsupp.single_eq_same]; exact one_mem _
        · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; exact zero_mem _
      refine add_mem ?_ ?_
      · split_ifs
        · exact hsingle p p.out.1
        · rw [zero_apply]; exact zero_mem _
      · split_ifs
        · exact hsingle p p.out.2
        · rw [zero_apply]; exact zero_mem _
    exact False.elim (mem_supported.mp hconst ht')

/-- Lift a derivation coefficientwise to `RowT n (k + n) (SymSlot n)`. -/
def liftRowDerVK (D : Derivation ℝ (RingX n (k + n)) (RingX n (k + n))) :
    RowT n (k + n) (SymSlot n) →+ RowT n (k + n) (SymSlot n) :=
  Finsupp.mapRange.addMonoidHom D.toLinearMap.toAddMonoidHom

lemma liftRowDerVK_product (D : Derivation ℝ (RingX n (k + n)) (RingX n (k + n)))
    (f : RingX n (k + n)) (w : RowT n (k + n) (SymSlot n)) :
    liftRowDerVK D (f • w) = D f • w + f • liftRowDerVK D w := by
  apply Finsupp.ext
  intro s
  change D (f * w s) = D f * w s + f * D (w s)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- Every partial derivative `pderiv t` with `k ≤ t.1.val ∨ deg t.2 ≤ 1` preserves `idealVK n k`. -/
theorem pderiv_low_idealVK {t : Index n (k + n)} (ht : k ≤ t.1.val ∨ deg t.2 ≤ 1)
    {f : RingX n (k + n)} (hf : f ∈ idealVK n k) :
    pderiv t f ∈ idealVK n k := by
  have hEq (w : RowT n (k + n) (SymSlot n)) (hw : w ∈ equationsT (F_VK n k)) :
      liftRowDerVK (pderiv t) w ∈ equationsT (F_VK n k) := by
    rw [equationsT_F_VK_eq_span] at hw ⊢
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have hz : liftRowDerVK (pderiv t) w = 0 := by
        apply Finsupp.ext
        intro s
        change pderiv t (w s) = 0
        apply pderiv_eq_zero_of_notMem_vars
        intro hmem
        have ⟨h1, h2⟩ := vkGenSet_vars hw s hmem
        omega
      rw [hz]; exact zero_mem _
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul a x hx ih =>
      rw [liftRowDerVK_product]
      exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ ih)
  intro p
  have he := hEq _ (hf p)
  have hval : liftRowDerVK (pderiv t) (valueRowT (k + n) p) = 0 := by
    apply Finsupp.ext; intro s
    change pderiv t (valueRowT (k + n) p s) = 0
    unfold valueRowT
    by_cases hs : (p, (0 : MI n)) = s
    · rw [hs, Finsupp.single_eq_same]; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm hs), map_zero]
  rw [liftRowDerVK_product, hval, smul_zero, add_zero] at he
  exact he

/-- Every minimal prime over `idealVK n k` is invariant under `pderiv t` for `k ≤ t.1.val ∨ deg t.2 ≤ 1`. -/
theorem pderiv_low_minimal_vk {P : Ideal (RingX n (k + n))}
    (hP : P ∈ (idealVK n k).minimalPrimes) {t : Index n (k + n)}
    (ht : k ≤ t.1.val ∨ deg t.2 ≤ 1) {f : RingX n (k + n)} (hf : f ∈ P) :
    pderiv t f ∈ P :=
  minimal_stable hP ((pderiv t).restrictScalars ℚ) (fun _ hg => pderiv_low_idealVK ht hg) f hf

/-- **Unconditional 1-jet independence**: in EVERY minimal prime `ker p` of `idealVK n k`,
the entire 1-jet `indices n (k + n) 1` is algebraically independent! -/
theorem independent_oneJet_vk {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (p : Point n (k + n) L) (hP : RingHom.ker p.toRingHom ∈ (idealVK n k).minimalPrimes) :
    Independent p (indices n (k + n) 1) := by
  classical
  intro g hg hgp
  by_contra hgne
  have hex : ∃ d, ∃ f ∈ subringOf (indices n (k + n) 1), p f = 0 ∧ f ≠ 0 ∧ f.totalDegree = d :=
    ⟨_, g, hg, hgp, hgne, rfl⟩
  obtain ⟨f, hf, hfp, hfne, hdeg⟩ := Nat.find_spec hex
  have hvars : f.vars.Nonempty := by
    by_contra hemp
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp hemp)
    have h₀ : algebraMap ℝ L (f.coeff 0) = 0 := (p.commutes _).symm.trans (hc ▸ hfp)
    have hz : f.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℝ L).injective).mp h₀
    exact hfne (hc.trans (by rw [hz, map_zero]))
  obtain ⟨t, ht⟩ := hvars
  have ht1 : deg t.2 ≤ 1 := included.mp (mem_supported.mp hf ht)
  have hp0 : p (pderiv t f) = 0 := pderiv_low_minimal_vk hP (Or.inr ht1) hfp
  obtain ⟨hp_ne, hp_lt⟩ := partial_degree ht
  rw [hdeg] at hp_lt
  exact Nat.find_min hex hp_lt ⟨_, pderiv_supported hf _, hp0, hp_ne, rfl⟩

/-- Every minimal prime `ker p` of `idealVK n k` omitting a finite set `B` has a last active
order `a ≥ 2`, yielding an active `f ∈ ker p` and a derivation `δ` fixing ALL `2`-jets on
ALL `k + n` components while moving `gradient p f` to any prescribed covector `x ∈ L^n`! -/
theorem move_fixing_twoJets_vk {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hk : kThreshold n < k)
    (p : Point n (k + n) L) (hP : RingHom.ker p.toRingHom ∈ (idealVK n k).minimalPrimes)
    {B : Finset (Index n (k + n))} (homit : Omit p B) :
    ∃ (f : RingX n (k + n)), p f = 0 ∧
      ∀ x : Vec L n, ∃ δ : Derivation ℝ L L,
        Fixed p 2 δ ∧ ∀ i : Fin n, δ (gradient p f i) = x i := by
  obtain ⟨b, hb_mem, hb_ne, _⟩ := vk_universal_seed hk
  obtain ⟨a, hact, hfree⟩ := last_active p homit ⟨b, hP.1.2 hb_mem, hb_ne⟩
  have hind1 := independent_oneJet_vk p hP
  have ha2 : 2 ≤ a := by
    by_contra hlt
    have ha1 : a ≤ 1 := by omega
    obtain ⟨f, hf, hf0, t, _, hne⟩ := hact
    have hf1 : f ∈ subringOf (indices n (k + n) 1) :=
      subring_mono (fun _ hu => included.mpr ((included.mp hu).trans ha1)) hf
    have hfz : f = 0 := hind1 f hf1 hf0
    rw [hfz, map_zero, map_zero] at hne
    exact hne rfl
  obtain ⟨f, hf, hf0, u, hu_deg, hu_ne⟩ := hact
  have hu_lvl : u ∈ level n (k + n) a := mem_level.mpr ⟨fun h0 => by
    rw [h0, show deg (0 : MI n) = 0 by simp [deg]] at hu_deg; omega, hu_deg.le⟩
  refine ⟨f, hf0, fun x => ?_⟩
  obtain ⟨δ, hfix_a, _, hgrad⟩ := movement_on_component (by omega : 1 ≤ a) p
    (hfree (a + 1) (Nat.lt_succ_self a)) hf u hu_lvl hu_deg hu_ne x
  exact ⟨δ, fun t ht => hfix_a t (included.mpr ((included.mp ht).trans ha2)), hgrad⟩

end HessianReduction

/-! ### 2. Slack Rank Alternative (`|R| ≥ |S i| + 1`) and Axis Injectivity for `n ≥ 2` -/

section SlackRankAlternative

variable {L J I R B D : Type} [Field L] [Algebra ℝ L]
  [Fintype I] [Fintype J] [Fintype R] [Fintype B] [Fintype D]
  [DecidableEq J]

/-- Slack refinement of `Axis.count_tests`: whenever `|S i| + 1 ≤ |R|` for every `i : I`,
each independent kernel vector contributes `+1` row slack in addition to `Fintype.card D`,
giving `Fintype.card I + Fintype.card D ≤ Fintype.card B`. -/
theorem count_tests_slack {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L} (move : Varies Z E)
    {S : I → Finset J} (hs : ∀ i, (S i).card + 1 ≤ Fintype.card R)
    {v : I → J → L} (hi : LinearIndependent L v) (hz : ∀ i, Z.mulVec (v i) = 0)
    (H : (I → J → L) →ₗ[L] (D → L))
    (hH : ∀ d, ∃ w, Within S w ∧ H w = d)
    (hf : ∀ δ : Derivation ℝ L L, ∃ w, Within S w ∧ H w = 0 ∧
      ∀ i, Z.mulVec (w i) = Z.mulVec (fun j => δ (v i j))) :
    Fintype.card I + Fintype.card D ≤ Fintype.card B := by
  classical
  have hsurj : Function.Surjective (linearTest S Z E v H) := by
    rintro ⟨y, d⟩
    obtain ⟨w, hw, hd⟩ := hH d
    obtain ⟨Y, hY⟩ := matrix_action hi (fun i => y i + Z.mulVec (w i))
    obtain ⟨δ, e, he⟩ := move Y
    obtain ⟨u, hu, hu0, hue⟩ := hf δ
    have hu' : Within S (u + w) := fun i j h => by simp [hu i j h, hw i j h]
    obtain ⟨b, hb⟩ := inside_lift hu'
    refine ⟨(b, e), Prod.ext (funext fun i => ?_) ?_⟩
    · change (E e).mulVec (v i) - Z.mulVec (insertZeros L S b i) = y i
      rw [hb, Pi.add_apply, Matrix.mulVec_add, hue, ← sub_sub, ← varied_kernel (hz i) he, hY]
      exact add_sub_cancel_right _ _
    · change H (insertZeros L S b) = d
      rw [hb, map_add, hd, hu0, zero_add]
  have h := LinearMap.finrank_le_finrank_of_surjective hsurj
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi_fintype,
    Module.finrank_pi_fintype L (M := fun i => ↥(S i) → L)] at h
  simp only [Module.finrank_pi, Fintype.card_coe] at h
  have hsum_R : ∑ _ : I, Fintype.card R = Fintype.card I * Fintype.card R := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hle : ∑ i : I, ((S i).card + 1) ≤ Fintype.card I * Fintype.card R := by
    rw [← hsum_R]; exact Finset.sum_le_sum fun i _ => hs i
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hle
  rw [hsum_R] at h
  omega

theorem independent_cost_slack {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L}
    (move : Varies Z E) {S : I → Finset J} (hs : ∀ i, (S i).card + 1 ≤ Fintype.card R)
    {v : I → J → L} (hi : LinearIndependent L v) (hz : ∀ i, Z.mulVec (v i) = 0)
    (hv : Within S v) : 2 * Fintype.card I ≤ Fintype.card B := by
  classical
  choose p hp using fun i => Function.ne_iff.mp (hi.ne_zero i)
  change ∀ i, v i (p i) ≠ 0 at hp
  have hc := count_tests_slack move hs hi hz (pivots L p)
    (fun d => ⟨fun i => (d i / v i (p i)) • v i, fun i j h => by simp [hv i j h],
      funext fun i => div_mul_cancel₀ _ (hp i)⟩)
    (fun δ => by
      let a := fun i => δ (v i (p i)) / v i (p i)
      refine ⟨fun i => (fun j => δ (v i j)) - a i • v i,
        fun i j h => by simp [hv i j h],
        funext fun i => sub_eq_zero.mpr (div_mul_cancel₀ _ (hp i)).symm,
        fun i => by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hz, smul_zero, sub_zero]⟩)
  omega

theorem relation_cost_slack {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L}
    (move : Varies Z E) {S : I → Finset J} (hs : ∀ i, (S i).card + 1 ≤ Fintype.card R)
    {v : I → J → L} (hi : LinearIndependent L v) (hz : ∀ i, Z.mulVec (v i) = 0)
    (hv : Within S v) {c : I → L} {i₀ : I} (hc : c i₀ ≠ 0)
    {T : Finset J} (ht : T ⊆ S i₀) (hr : ∀ j ∈ T, (∑ i, c i * v i j) = 0) :
    Fintype.card I + T.card ≤ Fintype.card B := by
  classical
  rw [← Fintype.card_coe]
  apply count_tests_slack move hs hi hz (relation c T)
  · intro d
    let w : I → J → L := fun i j => if i = i₀ then
      if h : j ∈ T then d ⟨j, h⟩ / c i₀ else 0 else 0
    refine ⟨w, fun i j h => ?_, funext fun j => ?_⟩
    · by_cases h' : i = i₀
      · subst i; simp [w, mt (@ht j) h]
      · simp [w, h']
    · change ∑ i, c i * w i j = d j
      rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      · simp [w, j.property, mul_div_cancel₀ _ hc]
      · intro i _ h; simp [w, h]
  · intro δ
    let a := fun i => δ (c i) / c i
    refine ⟨fun i => (fun j => δ (v i j)) + a i • v i,
      fun i j h => by simp [hv i j h], funext fun j => ?_,
      fun i => by rw [Matrix.mulVec_add, Matrix.mulVec_smul, hz, smul_zero, add_zero]⟩
    change ∑ i, c i * (δ (v i j) + a i * v i j) = 0
    rw [← map_zero δ, ← hr j j.property, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    by_cases h : c i = 0
    · simp [h]
    · rw [mul_add, ← mul_assoc, show c i * a i = δ (c i) from mul_div_cancel₀ _ h,
        mul_comm (δ (c i))]

/-- **Slack rank alternative**: if `|S i| + 1 ≤ |R|`, `⋂_i S i = ∅`, `|B| < 2 * |I|`, and
`2 + |S i \ S j| > |B|` for all `i ≠ j`, then `Z` is injective on `S i` for some `i : I`! -/
theorem rank_alternative_slack {Z : Matrix R J L} {E : (B → L) →ₗ[L] Matrix R J L}
    (move : Varies Z E) {S : I → Finset J}
    (hs : ∀ i, (S i).card + 1 ≤ Fintype.card R)
    (hempty : ∀ j : J, ∃ i : I, j ∉ S i)
    (hb : Fintype.card B < 2 * Fintype.card I)
    (hsep : ∀ i j, i ≠ j → Fintype.card B < 2 + (S i \ S j).card) :
    ∃ i : I, ∀ v : J → L, (∀ j, j ∉ S i → v j = 0) → Z.mulVec v = 0 → v = 0 := by
  classical
  by_contra! h
  choose v hv hz hn using h
  obtain ⟨K, a, ha, hspan, hi⟩ := exists_linearIndependent' L v
  let : Fintype K := Fintype.ofInjective a ha
  have hK2 : 2 ≤ Fintype.card K := by
    by_cases hK0 : Fintype.card K = 0
    · have : IsEmpty K := Fintype.card_eq_zero_iff.mp hK0
      have : Nonempty I := by
        by_contra hI
        rw [not_nonempty_iff] at hI
        have hI0 : Fintype.card I = 0 := Fintype.card_eq_zero
        omega
      let i0 : I := Classical.arbitrary I
      have hmem : v i0 ∈ Submodule.span L (Set.range (v ∘ a)) := by
        rw [hspan]; exact Submodule.subset_span (Set.mem_range_self _)
      rw [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at hmem
      exact False.elim (hn i0 hmem)
    · by_cases hK1 : Fintype.card K = 1
      · obtain ⟨k₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card K)
        have huniq (r : K) : r = k₀ := Fintype.card_le_one_iff.mp (by omega) r k₀
        have hv0 : v (a k₀) = 0 := by
          funext j
          obtain ⟨i, hiS⟩ := hempty j
          have hmem : v i ∈ Submodule.span L (Set.range (v ∘ a)) := by
            rw [hspan]; exact Submodule.subset_span (Set.mem_range_self _)
          obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
          have hck : c k₀ ≠ 0 := by
            intro hc0
            apply hn i
            rw [← hc]
            exact Finset.sum_eq_zero fun r _ => by rw [huniq r, hc0, zero_smul]
          have hev := congrFun hc j
          rw [Finset.sum_eq_single_of_mem k₀ (Finset.mem_univ _)
            (fun r _ hr => absurd (huniq r) hr)] at hev
          rw [hv i j hiS] at hev
          exact (mul_eq_zero.mp hev).resolve_left hck
        exact False.elim (hn (a k₀) hv0)
      · omega
  have hc := independent_cost_slack (S := S ∘ a) move (fun i => hs (a i)) hi
    (fun i => hz (a i)) (fun i => hv (a i))
  have hns : ¬ Function.Surjective a := fun e => by
    have := Fintype.card_le_of_surjective a e
    omega
  unfold Function.Surjective at hns
  push Not at hns
  obtain ⟨j, hj⟩ := hns
  have hmem : v j ∈ Submodule.span L (Set.range (v ∘ a)) := by
    rw [hspan]; exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem
  obtain ⟨i, hi'⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h0
    exact hn j (by rw [← hc']; simp [h0])
  have hrel := relation_cost_slack (S := S ∘ a) move (fun r => hs (a r)) hi
    (fun r => hz (a r)) (fun r => hv (a r)) hi' (T := S (a i) \ S j) Finset.sdiff_subset
    (fun l hl => by
      have e := congrFun hc' l
      rw [hv j l (Finset.mem_sdiff.mp hl).2] at e
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using e)
  have hlt := hsep (a i) j (hj i)
  omega

end SlackRankAlternative

/-! ### 3. Monge–Ampère Axis Avoidance (`n = 1` and `n ≥ 2`) and Prime Exclusion -/

section Exclusion

variable {n k : ℕ}

/-- Coordinate subset of `SymSlot n` avoiding axis `i : Fin n`: cardinality `kThreshold n`. -/
def vkKeep (i : Fin n) : Finset (SymSlot n) :=
  Finset.univ.filter fun t : SymSlot n => i ∉ t

lemma vkKeep_card (i : Fin n) : (vkKeep i).card = kThreshold n := by
  classical
  let f : Sym2 {j : Fin n // j ≠ i} → ↥(vkKeep i) := fun s =>
    ⟨s.map Subtype.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      intro hmem
      obtain ⟨x, _, hx⟩ := Sym2.mem_map.mp hmem
      exact x.property hx⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun s₁ s₂ h => Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h),
      fun ⟨s, hs⟩ => ?_⟩
    revert hs
    refine Sym2.ind (fun a b hs => ?_) s
    have hi : i ∉ s(a, b) := (Finset.mem_filter.mp hs).2
    exact ⟨s(⟨a, fun h => hi (h ▸ Sym2.mem_mk_left a b)⟩,
             ⟨b, fun h => hi (h ▸ Sym2.mem_mk_right a b)⟩), rfl⟩
  rw [← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Sym2.card]
  have hcard : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  rw [hcard, kThreshold]
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [Nat.choose_two_right]
    simp [mul_comm]

lemma vkKeep_sdiff_card {i j : Fin n} (hij : i ≠ j) :
    (vkKeep i \ vkKeep j).card = n - 1 := by
  classical
  let f : {l : Fin n // l ≠ i} → ↥(vkKeep i \ vkKeep j) := fun l =>
    ⟨s(j, l.val), Finset.mem_sdiff.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        intro h; rcases Sym2.mem_iff.mp h with h1 | h2
        · exact hij h1
        · exact l.property h2.symm⟩,
      by simp [vkKeep]⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => ?_, fun ⟨t, ht⟩ => ?_⟩
    · have hval : s(j, a.val) = s(j, b.val) := congrArg Subtype.val h
      rw [Sym2.eq_iff] at hval
      rcases hval with ⟨_, hab⟩ | ⟨hja, hbj⟩
      · exact Subtype.ext hab
      · exact Subtype.ext (hbj.trans hja)
    · have ht1 : i ∉ t := (Finset.mem_filter.mp (Finset.mem_sdiff.mp ht).1).2
      have ht2 : j ∈ t := by
        have := (Finset.mem_sdiff.mp ht).2
        simp [vkKeep] at this; exact this
      obtain ⟨l, rfl⟩ := Sym2.mem_iff_exists.mp ht2
      have hli : l ≠ i := fun h => ht1 (h ▸ Sym2.mem_mk_right j l)
      exact ⟨⟨l, hli⟩, Subtype.ext rfl⟩
  rw [← Fintype.card_coe, ← Fintype.card_of_bijective hbij, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq, Fintype.card_fin]

lemma vkKeep_empty (t : SymSlot n) : ∃ i : Fin n, t ∉ vkKeep i := by
  refine ⟨t.out.1, ?_⟩
  simp only [vkKeep, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
  have hmem : t.out.1 ∈ s(t.out.1, t.out.2) := Sym2.mem_mk_left _ _
  rwa [Sym2.mk_fst_out_snd_out] at hmem

/-- `v`-Hessian 2-jet variable map `(a, t) ↦ (Fin.castAdd n a, slotMI t)`. -/
def vkVar (n k : ℕ) (z : Fin k × SymSlot n) : Index n (k + n) :=
  (Fin.castAdd n z.1, slotMI z.2)

lemma vkVar_inj : Function.Injective (vkVar n k) := by
  rintro ⟨a₁, t₁⟩ ⟨a₂, t₂⟩ h
  have h1 : a₁ = a₂ := Fin.ext (by simpa [vkVar] using congrArg (fun u => u.1.val) h)
  have h2 : t₁ = t₂ := slotMI_injective (congrArg Prod.snd h)
  exact Prod.ext h1 h2

/-- The `k × SymSlot n` Hessian matrix of `v`-2-jets evaluated at `p`. -/
def vkHessian {L : Type} [Field L] [Algebra ℝ L] (p : Point n (k + n) L) :
    Matrix (Fin k) (SymSlot n) L :=
  Matrix.of fun a t => p (X (vkVar n k (a, t)))

def vkErrors (L : Type) [Field L] (B : Finset (Index n (k + n))) :
    (↥B → L) →ₗ[L] Matrix (Fin k) (SymSlot n) L where
  toFun e := Matrix.of fun a t =>
    if h : vkVar n k (a, t) ∈ B then e ⟨vkVar n k (a, t), h⟩ else 0
  map_add' e f := by ext a t; simp only [Matrix.of_apply, Matrix.add_apply]; split <;> simp
  map_smul' c e := by
    ext a t; simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply]; split <;> simp

lemma vary_vkHessian {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    {p : Point n (k + n) L} {B : Finset (Index n (k + n))} (ho : Omit p B) :
    Varies (vkHessian p) (vkErrors L B) := by
  classical
  intro Y
  let g : Fin k × SymSlot n → L := fun z => Y z.1 z.2
  let y := Function.extend (vkVar n k) g (0 : Index n (k + n) → L)
  let S := indices n (k + n) 2 \ B
  obtain ⟨δ, hδ⟩ := prescribe p (ho S Finset.sdiff_disjoint) y
  let e : ↥B → L := fun t => y t.val - δ (p (X t.val))
  refine ⟨δ, e, fun a t => ?_⟩
  let u := vkVar n k (a, t)
  have he : y u = Y a t := (vkVar_inj (n := n) (k := k)).extend_apply g _ (a, t)
  change Y a t = δ (p (X u)) + (if h : u ∈ B then e ⟨u, h⟩ else 0)
  split_ifs with h
  · rw [← he]; exact (add_sub_cancel _ _).symm
  · have hu : u ∈ S := Finset.mem_sdiff.mpr ⟨included.mpr (by dsimp only [u, vkVar]; rw [deg_slotMI]), h⟩
    rw [add_zero, hδ u hu, he]

/-- For `n ≥ 2` and `k > kThreshold n`, some coordinate axis `i : Fin n` makes `vkHessian p`
injective on `vkKeep i`. -/
theorem vk_frozen_axis {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn2 : 2 ≤ n) (hk : kThreshold n < k)
    {p : Point n (k + n) L} {B : Finset (Index n (k + n))}
    (hb : B.card ≤ n) (ho : Omit p B) :
    ∃ i : Fin n, ∀ e : SymSlot n → L, (∀ t, t ∉ vkKeep i → e t = 0) →
      (vkHessian p).mulVec e = 0 → e = 0 := by
  apply rank_alternative_slack (S := vkKeep) (vary_vkHessian ho)
  · intro i; rw [vkKeep_card, Fintype.card_fin]; omega
  · exact vkKeep_empty
  · rw [Fintype.card_coe, Fintype.card_fin]; omega
  · intro i j hij
    rw [Fintype.card_coe, vkKeep_sdiff_card hij]
    omega

/-- Symbol matrix of the `w`-divergence equations along covector `ξ : Fin n → R`. -/
def vkDivMat {R : Type} [CommRing R] [Algebra ℝ R] (ξ : Fin n → R) :
    Matrix (Fin n) (SymSlot n) R :=
  Matrix.of fun m t =>
    algebraMap ℝ R (1 / 2 : ℝ) *
      ((if m = t.out.2 then ξ t.out.1 else 0) + (if m = t.out.1 then ξ t.out.2 else 0))

/-- Combined `(k + n) × SymSlot n` matrix stacking the `k` order-0 Hessian rows on top
of the `n` first-order `w`-divergence symbol rows along `ξ`. -/
def vkStack {R : Type} [CommRing R] [Algebra ℝ R]
    (Z : Matrix (Fin k) (SymSlot n) R) (ξ : Fin n → R) :
    Matrix (Fin k ⊕ Fin n) (SymSlot n) R :=
  Matrix.of fun r t =>
    match r with
    | .inl a => Z a t
    | .inr m => vkDivMat ξ m t

def vkSymHess (n k : ℕ) : Matrix (Fin k) (SymSlot n) (RingX n (k + n)) :=
  Matrix.of fun a t => X (vkVar n k (a, t))

def vkConstrain (f : RingX n (k + n)) :
    Matrix (Fin k ⊕ Fin n) (SymSlot n) (RingX n (k + n)) :=
  vkStack (vkSymHess n k) (fun i => rationalTotal (k + n) i f)

lemma map_vkStack {L : Type} [Field L] [Algebra ℝ L] (p : Point n (k + n) L)
    (f : RingX n (k + n)) :
    (vkConstrain f).map p.toRingHom =
      vkStack (vkHessian p) (gradient p f) := by
  ext r t
  cases r with
  | inl a => rfl
  | inr m =>
    simp only [Matrix.map_apply, vkConstrain, vkStack, vkDivMat, Matrix.of_apply,
      map_mul, map_add, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    congr 1
    congr 1 <;> (split_ifs <;> simp [gradient, rationalTotal])

/-- At a coordinate axis `ξ = axis L i`, `vkDivMat (axis L i) *ᵥ e = 0` kills every slot
containing `i`, i.e. every `t ∉ vkKeep i`. -/
lemma vkDivMat_axis_kills {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (i : Fin n) {e : SymSlot n → L} (h : (vkDivMat (axis L i)).mulVec e = 0)
    (t : SymSlot n) (ht : t ∉ vkKeep i) : e t = 0 := by
  have hi : i ∈ t := by simpa [vkKeep] using ht
  obtain ⟨m, hm⟩ := Sym2.mem_iff_exists.mp hi
  have hm0 := congrFun h m
  simp only [Matrix.mulVec, dotProduct, vkDivMat, Matrix.of_apply, Pi.zero_apply] at hm0
  have hsum :
      (∑ s : SymSlot n,
        algebraMap ℝ L (1 / 2 : ℝ) *
          ((if m = s.out.2 then axis L i s.out.1 else 0) +
           (if m = s.out.1 then axis L i s.out.2 else 0)) * e s) =
      (if m = i then (1 : L) else algebraMap ℝ L (1 / 2 : ℝ)) * e t := by
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    · have hout : s(t.out.1, t.out.2) = s(i, m) := (Sym2.mk_fst_out_snd_out t).trans hm
      rw [Sym2.eq_iff] at hout
      by_cases hmi : m = i
      · subst hmi
        rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        · simp only [h1, h2, ↓reduceIte, axis, Pi.single_eq_same]
          have : algebraMap ℝ L (1 / 2 : ℝ) * ((1 : L) + 1) = 1 := by
            rw [← map_one (algebraMap ℝ L), ← map_add, ← map_mul]; norm_num
          rw [this]
      · rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2, hmi, axis]
        · simp [h1, h2, hmi, axis]
    · intro s _ hst
      have hcoef :
          (if m = s.out.2 then axis L i s.out.1 else 0) +
          (if m = s.out.1 then axis L i s.out.2 else 0) = 0 := by
        have h1 : (if m = s.out.2 then axis L i s.out.1 else 0) = 0 := by
          split_ifs with hms
          · by_cases hsi : s.out.1 = i
            · exfalso; apply hst
              rw [← Sym2.mk_fst_out_snd_out s, hm, hsi, ← hms]
            · simp [axis, hsi]
          · rfl
        have h2 : (if m = s.out.1 then axis L i s.out.2 else 0) = 0 := by
          split_ifs with hms
          · by_cases hsi : s.out.2 = i
            · exfalso; apply hst
              rw [← Sym2.mk_fst_out_snd_out s, hm, hsi, ← hms, Sym2.eq_swap]
            · simp [axis, hsi]
          · rfl
        rw [h1, h2, add_zero]
      rw [hcoef, mul_zero, zero_mul]
  rw [hsum] at hm0
  have hne : (if m = i then (1 : L) else algebraMap ℝ L (1 / 2 : ℝ)) ≠ 0 := by
    split_ifs
    · exact one_ne_zero
    · exact (map_ne_zero (algebraMap ℝ L)).mpr (by norm_num)
  exact (mul_eq_zero.mp hm0).resolve_left hne

lemma vkStack_axis_inj {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    {Z : Matrix (Fin k) (SymSlot n) L} {i : Fin n}
    (hi : ∀ e : SymSlot n → L, (∀ t, t ∉ vkKeep i → e t = 0) → Z.mulVec e = 0 → e = 0)
    (e : SymSlot n → L) (he : (vkStack Z (axis L i)).mulVec e = 0) : e = 0 := by
  have htop : Z.mulVec e = 0 := funext fun a => congrFun he (.inl a)
  have hbot : (vkDivMat (axis L i)).mulVec e = 0 := funext fun m => congrFun he (.inr m)
  exact hi e (vkDivMat_axis_kills i hbot) htop

def vkDegree : Fin k ⊕ Fin n → ℕ
  | .inl _ => 0
  | .inr _ => 1

lemma lead_vkStack {L : Type} [Field L] [Algebra ℝ L]
    {δ : Derivation ℝ L L} {Z : Matrix (Fin k) (SymSlot n) L}
    {ξ : Fin n → L} {i : Fin n}
    (hz : ∀ a t, δ (Z a t) = 0) (he : ∀ m, δ (ξ m) = axis L i m) :
    ∀ r t, Leading δ (vkDegree r) (vkStack Z ξ r t) (vkStack Z (axis L i) r t) := by
  have hh (m : Fin n) : Leading δ 1 (ξ m) (axis L i m) := by
    refine ⟨by simpa using he m, ?_⟩
    simp only [axis, Pi.single_apply]
    split_ifs
    · exact δ.map_one_eq_zero
    · exact map_zero δ
  rintro (a | m) t
  · exact lead_const (hz a t)
  · simp only [vkDegree, vkStack, vkDivMat, Matrix.of_apply]
    have hc : Leading δ 0 (algebraMap ℝ L (1 / 2 : ℝ)) (algebraMap ℝ L (1 / 2 : ℝ)) :=
      lead_const (δ.map_algebraMap (1 / 2 : ℝ))
    have h1 : Leading δ 1
        (if m = t.out.2 then ξ t.out.1 else 0)
        (if m = t.out.2 then axis L i t.out.1 else 0) := by
      split_ifs
      · exact hh t.out.1
      · exact lead_zero δ 1
    have h2 : Leading δ 1
        (if m = t.out.1 then ξ t.out.2 else 0)
        (if m = t.out.1 then axis L i t.out.2 else 0) := by
      split_ifs
      · exact hh t.out.2
      · exact lead_zero δ 1
    simpa only [zero_add] using hc.mul (h1.add h2)

/-- Moving minor for Monge–Ampère (`n ≥ 2`, `k > kThreshold n`). -/
theorem vk_moving_minor {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn2 : 2 ≤ n) (hk : kThreshold n < k)
    (p : Point n (k + n) L) (hP : RingHom.ker p.toRingHom ∈ (idealVK n k).minimalPrimes)
    {B : Finset (Index n (k + n))} (hb : B.card ≤ n) (ho : Omit p B) :
    ∃ (f : RingX n (k + n)), p f = 0 ∧
      ∃ s : SymSlot n → Fin k ⊕ Fin n,
        (((vkConstrain f).map p.toRingHom).submatrix s id).det ≠ 0 := by
  obtain ⟨i, hi⟩ := vk_frozen_axis hn2 hk hb ho
  obtain ⟨f, hf, hm⟩ := move_fixing_twoJets_vk hk p hP ho
  obtain ⟨δ, hfix2, hgrad⟩ := hm (axis L i)
  have hZ0 : ∀ a t, δ (vkHessian p a t) = 0 := fun a t =>
    hfix2 (vkVar n k (a, t)) (included.mpr (by rw [vkVar, deg_slotMI]))
  refine ⟨f, hf, ?_⟩
  rw [map_vkStack]
  exact leading_minor (lead_vkStack hZ0 hgrad) (vkStack_axis_inj hi)

private lemma vk_cancel_nat {S : Submodule (RingX n (k + n)) (RowT n (k + n) (SymSlot n))}
    {c : ℕ} (hc : 0 < c) {w : RowT n (k + n) (SymSlot n)}
    (h : (c : RingX n (k + n)) • w ∈ S) : w ∈ S := by
  have hh := S.smul_mem (MvPolynomial.C ((c : ℝ)⁻¹)) h
  rw [smul_smul, ← map_natCast (MvPolynomial.C : ℝ →+* RingX n (k + n)), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hc.ne'), map_one, one_smul] at hh
  exact hh

private lemma vkSystem (n k : ℕ) :
    System (rationalTotal (n := n) (k + n)) (nextT (T := SymSlot n) (k + n))
      (equationsT (F_VK n k)) :=
  ⟨nextT_product (k + n), equationsT_closed (F_VK n k)⟩

/-- Prime exclusion for Monge–Ampère (`n ≥ 2`, `k > kThreshold n`). -/
theorem vk_exclusion_ge2 {L : Type} [Field L] [Algebra ℝ L] [CharZero L]
    (hn2 : 2 ≤ n) (hk : kThreshold n < k)
    (p : Point n (k + n) L) (hP : RingHom.ker p.toRingHom ∈ (idealVK n k).minimalPrimes)
    {B : Finset (Index n (k + n))} (hb : B.card ≤ n) (ho : Omit p B) : False := by
  obtain ⟨f, hf, hr⟩ := vk_moving_minor hn2 hk p hP hb ho
  have hfP : f ∈ RingHom.ker p.toRingHom := hf
  obtain ⟨c, hc, m, hm⟩ := separate_component hP hfP
  have hstart : ∀ t : SymSlot n,
      f ^ m • valueRowT (k + n) t ∈ sat (equationsT (F_VK n k)) hP.1.1 := fun t => by
    have e := hm t
    rw [mul_pow, mul_smul, smul_comm] at e
    have : (RingHom.ker p.toRingHom).IsPrime := hP.1.1
    exact ⟨c ^ m, (RingHom.ker p.toRingHom).primeCompl.pow_mem hc m, e⟩
  have hs : System (rationalTotal (n := n) (k + n)) (nextT (T := SymSlot n) (k + n))
      (sat (equationsT (F_VK n k)) hP.1.1) := (vkSystem n k).saturate hP.1.1
  have hstep (r : ℕ)
      (h : ∀ t : SymSlot n, f ^ (r + 1) • valueRowT (k + n) t ∈
        sat (equationsT (F_VK n k)) hP.1.1) :
      ∀ t : SymSlot n, f ^ r • valueRowT (k + n) t ∈
        sat (equationsT (F_VK n k)) hP.1.1 := by
    apply eliminate hP.1.1 (A := vkConstrain f) _ hr
    rintro (a | j)
    · change ∑ t : SymSlot n, (X (vkVar n k (a, t)) : RingX n (k + n)) • (f ^ r • valueRowT (k + n) t) ∈
        sat (equationsT (F_VK n k)) hP.1.1
      have hrew : (∑ t : SymSlot n, (X (vkVar n k (a, t)) : RingX n (k + n)) • (f ^ r • valueRowT (k + n) t)) =
          f ^ r • H_VK n k a := by
        rw [H_VK_eq a, Finset.smul_sum]
        refine Finset.sum_congr rfl fun t _ => smul_comm _ _ _
      rw [hrew]
      exact (sat _ hP.1.1).smul_mem _ (le_sat _ hP.1.1 (H_VK_mem a))
    · apply vk_cancel_nat (Nat.succ_pos r)
      have hterm (t : SymSlot n) (i : Fin n) :
          f ^ (r + 1) • nextT (k + n) i (Finsupp.single (t, 0) (1 : RingX n (k + n))) +
            ((↑(r + 1 : ℕ) : RingX n (k + n)) * rationalTotal (k + n) i f) •
              (f ^ r • valueRowT (k + n) t) ∈
            sat (equationsT (F_VK n k)) hP.1.1 := by
        have h1 := hs.closed i _ (h t)
        rw [hs.product, valueRowT, Derivation.leibniz_pow, nsmul_eq_mul, smul_eq_mul,
          Nat.add_sub_cancel] at h1
        have h2 : (↑(r + 1 : ℕ) : RingX n (k + n)) * (f ^ r * rationalTotal (k + n) i f) =
            ((↑(r + 1 : ℕ) : RingX n (k + n)) * rationalTotal (k + n) i f) * f ^ r := by ring
        rw [h2, mul_smul] at h1
        convert h1 using 1
        exact add_comm _ _
      have hsum :
          f ^ (r + 1) • F_VK_w n k j +
            (↑(r + 1 : ℕ) : RingX n (k + n)) •
              (∑ t : SymSlot n, vkConstrain f (.inr j) t • (f ^ r • valueRowT (k + n) t)) ∈
            sat (equationsT (F_VK n k)) hP.1.1 := by
        have haux :
            (C (1 / 2 : ℝ) : RingX n (k + n)) •
              ∑ t : SymSlot n,
                ((if j = t.out.2 then
                    f ^ (r + 1) • nextT (k + n) t.out.1 (Finsupp.single (t, 0) (1 : RingX n (k + n))) +
                      ((↑(r + 1 : ℕ) : RingX n (k + n)) * rationalTotal (k + n) t.out.1 f) •
                        (f ^ r • valueRowT (k + n) t)
                  else 0) +
                 (if j = t.out.1 then
                    f ^ (r + 1) • nextT (k + n) t.out.2 (Finsupp.single (t, 0) (1 : RingX n (k + n))) +
                      ((↑(r + 1 : ℕ) : RingX n (k + n)) * rationalTotal (k + n) t.out.2 f) •
                        (f ^ r • valueRowT (k + n) t)
                  else 0)) ∈ sat (equationsT (F_VK n k)) hP.1.1 := by
          refine (sat _ hP.1.1).smul_mem _ ((sat _ hP.1.1).sum_mem fun t _ =>
            (sat _ hP.1.1).add_mem ?_ ?_) <;> (split_ifs <;> [exact hterm t _; exact zero_mem _])
        convert haux using 1
        unfold F_VK_w vkConstrain vkStack vkDivMat
        simp only [Matrix.of_apply, MvPolynomial.algebraMap_eq]
        rw [smul_comm (f ^ (r + 1)) (C (1 / 2 : ℝ)), Finset.smul_sum, Finset.smul_sum,
          Finset.smul_sum]
        have h2 : (∑ t : SymSlot n,
            (↑(r + 1 : ℕ) : RingX n (k + n)) •
              ((C (1 / 2 : ℝ) : RingX n (k + n)) *
                ((if j = t.out.2 then rationalTotal (k + n) t.out.1 f else 0) +
                 (if j = t.out.1 then rationalTotal (k + n) t.out.2 f else 0))) •
                (f ^ r • valueRowT (n := n) (k + n) t)) =
            (C (1 / 2 : ℝ) : RingX n (k + n)) •
              ∑ t : SymSlot n,
                ((↑(r + 1 : ℕ) : RingX n (k + n)) *
                  ((if j = t.out.2 then rationalTotal (k + n) t.out.1 f else 0) +
                   (if j = t.out.1 then rationalTotal (k + n) t.out.2 f else 0))) •
                  (f ^ r • valueRowT (n := n) (k + n) t) := by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [smul_smul]
          congr 1
          ring
        rw [h2, ← Finset.smul_sum, ← smul_add, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> simp only [smul_add, smul_zero, add_zero, zero_add, mul_zero, zero_smul,
          mul_add, add_smul]
        abel
      have hFw : f ^ (r + 1) • F_VK_w n k j ∈ sat (equationsT (F_VK n k)) hP.1.1 :=
        (sat _ hP.1.1).smul_mem _ (le_sat _ hP.1.1
          (Submodule.subset_span ⟨Fin.natAdd k j, [], by simp [wordDT, F_VK]⟩))
      exact (Submodule.add_mem_iff_right _ hFw).mp hsum
  have hzero : ∀ t : SymSlot n, f ^ 0 • valueRowT (k + n) t ∈
      sat (equationsT (F_VK n k)) hP.1.1 := by
    suffices ∀ r : ℕ,
        (∀ t : SymSlot n, f ^ r • valueRowT (k + n) t ∈ sat (equationsT (F_VK n k)) hP.1.1) →
        ∀ t : SymSlot n, f ^ 0 • valueRowT (k + n) t ∈ sat (equationsT (F_VK n k)) hP.1.1 by
      exact this m hstart
    intro r
    induction r with
    | zero => exact id
    | succ r ih => intro hr; exact ih (hstep r hr)
  exact annihilator_le (S := equationsT (F_VK n k)) (e := valueRowT (k + n)) hP.1.1
    (fun t => by simpa only [pow_zero, one_smul] using hzero t) hP.1.2

/-- Direct `n = 1` avoidance for `idealVK 1 k` (`k ≥ 1`): every pure derivative
`X (Fin.castAdd 1 ⟨0, hk⟩, fun _ => d)` with `d ≥ 2` lies in `idealVK 1 k`! -/
lemma vk_one_var_mem {k : ℕ} (hk : 0 < k) (d : ℕ) (hd : 2 ≤ d) :
    (X (Fin.castAdd 1 ⟨0, hk⟩, fun _ : Fin 1 => d) : RingX 1 (k + 1)) ∈ idealVK 1 k := by
  let a0 : Fin k := ⟨0, hk⟩
  let s0 : SymSlot 1 := s(0, 0)
  have hrow : ∀ m : ℕ, 2 ≤ m →
      (X (Fin.castAdd 1 a0, fun _ : Fin 1 => m) : RingX 1 (k + 1)) • valueRowT (k + 1) s0 ∈
        equationsT (F_VK 1 k) := by
    intro m hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction r with
    | zero =>
      have hH := H_VK_mem (n := 1) (k := k) a0
      rw [H_VK_eq] at hH
      have huniv : (Finset.univ : Finset (SymSlot 1)) = {s0} := by
        ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        induction t using Sym2.ind with
        | _ i j => rw [Fin.eq_zero i, Fin.eq_zero j]
      rw [huniv, Finset.sum_singleton] at hH
      have hmi : slotMI s0 = (fun _ : Fin 1 => 2) := by
        funext i; rw [Fin.eq_zero i]
        simp [slotMI, unitMI, s0]
      rwa [hmi] at hH
    | succ r ih =>
      have hnext := equationsT_closed (F_VK 1 k) (0 : Fin 1) _ ih
      rw [nextT_product] at hnext
      have htot : rationalTotal (k + 1) (0 : Fin 1) (X (Fin.castAdd 1 a0, fun _ : Fin 1 => 2 + r)) =
          X (Fin.castAdd 1 a0, (fun _ : Fin 1 => 2 + r) + unitMI (0 : Fin 1)) :=
        total_X (q := k + 1) (0 : Fin 1) (Fin.castAdd 1 a0) (fun _ : Fin 1 => 2 + r)
      rw [htot] at hnext
      have hmi : (fun _ : Fin 1 => 2 + r) + unitMI (0 : Fin 1) = fun _ : Fin 1 => 2 + (r + 1) := by
        funext i; rw [Fin.eq_zero i]; simp [unitMI]; omega
      rw [hmi] at hnext
      have hFw : F_VK_w 1 k 0 = nextT (k + 1) 0 (valueRowT (k + 1) s0) := by
        unfold F_VK_w valueRowT
        have huniv : (Finset.univ : Finset (SymSlot 1)) = {s0} := by
          ext t; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          induction t using Sym2.ind with
          | _ i j => rw [Fin.eq_zero i, Fin.eq_zero j]
        rw [huniv, Finset.sum_singleton]
        have ho1 : s0.out.1 = 0 := Fin.eq_zero _
        have ho2 : s0.out.2 = 0 := Fin.eq_zero _
        rw [ho1, ho2]
        simp only [↓reduceIte, ← two_smul (RingX 1 (k + 1)), smul_smul]
        rw [show (C (1 / 2 : ℝ) : RingX 1 (k + 1)) * 2 = 1 by
          rw [show (2 : RingX 1 (k + 1)) = C (2 : ℝ) from (map_ofNat C 2).symm, ← map_mul]; norm_num, one_smul]
      have hsub : (X (Fin.castAdd 1 a0, fun _ : Fin 1 => 2 + r) : RingX 1 (k + 1)) •
          nextT (k + 1) 0 (valueRowT (k + 1) s0) ∈ equationsT (F_VK 1 k) := by
        rw [← hFw]
        exact (equationsT (F_VK 1 k)).smul_mem _
          (Submodule.subset_span ⟨Fin.natAdd k 0, [], by simp [wordDT, F_VK]⟩)
      exact (Submodule.add_mem_iff_left _ hsub).mp hnext
  intro t
  have ht : t = s0 := by
    induction t using Sym2.ind with
    | _ i j => rw [Fin.eq_zero i, Fin.eq_zero j]
  rw [ht]
  exact hrow d hd

/-- Algebraic avoidance of every set `B` of at most `n` jet coordinates by `idealVK n k`,
valid for ALL `n ≥ 1` and ALL `k > kThreshold n`. -/
theorem vk_avoids_small_sets (hn : 0 < n) (hk : kThreshold n < k) :
    ∀ B : Finset (Index n (k + n)), B.card ≤ n →
      ∃ f ∈ idealVK n k, f ≠ 0 ∧ Disjoint f.vars B := by
  by_cases hn1 : n = 1
  · subst hn1
    intro B _
    let d : ℕ := (B.sup fun t => t.2 0) + 2
    let v : Index 1 (k + 1) := (Fin.castAdd 1 ⟨0, by unfold kThreshold at hk; omega⟩, fun _ => d)
    refine ⟨X v, vk_one_var_mem (by unfold kThreshold at hk; omega) d (by omega),
      MvPolynomial.X_ne_zero v, ?_⟩
    rw [MvPolynomial.vars_X, Finset.disjoint_singleton_left]
    intro hvB
    have hle : d ≤ B.sup fun t => t.2 0 := Finset.le_sup (f := fun t : Index 1 (k + 1) => t.2 0) hvB
    omega
  · have hn2 : 2 ≤ n := by omega
    intro B hc
    let A := supported ℝ (↑B : Set (Index n (k + n)))ᶜ
    let T : Submonoid (RingX n (k + n)) :=
      { carrier := {u | u ∈ A ∧ u ≠ 0}
        one_mem' := ⟨one_mem _, one_ne_zero⟩
        mul_mem' := fun {u v} hu hv => ⟨mul_mem hu.1 hv.1, mul_ne_zero hu.2 hv.2⟩ }
    have nd : ¬ Disjoint (idealVK n k : Set (RingX n (k + n))) T := by
      intro dis
      obtain ⟨Q, _, hcQ, hdis⟩ := Ideal.exists_le_prime_disjoint (idealVK n k) T dis
      obtain ⟨P, hP, hPQ⟩ := Ideal.exists_minimalPrimes_le hcQ
      have := hP.1.1
      let D := RingX n (k + n) ⧸ P
      let F := FractionRing D
      let p : Point n (k + n) F :=
        (IsScalarTower.toAlgHom ℝ D F).comp (Ideal.Quotient.mkₐ ℝ P)
      have : CharZero F := charZero_of_injective_algebraMap (algebraMap ℝ F).injective
      have he : RingHom.ker p.toRingHom = P := by
        ext f
        exact (map_eq_zero_iff _ (IsFractionRing.injective D F)
          (x := Ideal.Quotient.mk P f)).trans Ideal.Quotient.eq_zero_iff_mem
      apply vk_exclusion_ge2 hn2 hk p (he.symm ▸ hP) hc
      intro S hs f hf hz
      by_contra hne
      have hp : f ∈ P := by rw [← he]; exact hz
      have hm : f ∈ A := mem_supported.mpr fun _ ht =>
        Finset.disjoint_left.mp hs (mem_supported.mp hf ht)
      exact Set.disjoint_left.mp hdis (hPQ hp) ⟨hm, hne⟩
    obtain ⟨f, hf, hm⟩ := Set.not_disjoint_iff.mp nd
    exact ⟨f, hf, hm.2, Finset.disjoint_left.mpr fun _ ht => mem_supported.mp hm.1 ht⟩

/-- **Finite regular codimension-`(n + 1)` cover for `idealVK n k`** (ALL `n ≥ 1`, `k > kThreshold n`). -/
theorem vk_regular_cover (hn : 0 < n) (hk : kThreshold n < k) :
    ∃ (b : RingX n (k + n)) (S : Finset (Index n (k + n))) (G : Finset (RingX n (k + n))),
      S.Nonempty ∧ b ∈ idealVK n k ∧ b ∈ subringOf S ∧ Gromov.Curved.Poly.Cover S G b := by
  obtain ⟨b, hb, S, G, hne, hbs, hcov⟩ :=
    Gromov.Curved.Poly.certificate_of (by omega : 0 < k + n) (idealVK n k)
      (vk_avoids_small_sets hn hk)
  exact ⟨b, S, G, hne, hb, hbs, hcov⟩

/-- **All-Points Global Strong Whitney Openness for Monge–Ampère / Von Kármán Systems**
(ALL `n ≥ 1`, ALL `k > kThreshold n = n(n - 1) / 2`):
There exist ONE finite jet order `d`, ONE smooth right-inverse machine `S : GenMachine (vkOp n k) d`,
and ONE strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^{k+n})` such that for EVERY `(v, w)` with
`packVK v w ∈ U`:
1. `jet d (packVK v w) x ∈ S.domain` at EVERY point `x ∈ ℝ^n` simultaneously, and
2. for EVERY compact pair `K ⊆ interior L` anywhere in `ℝ^n`:
   - `VKPacked` is uniformly compactly open around `(v, w)` on `(K, L)`, and
   - every sufficiently small smooth compactly supported compatible curvature perturbation
     `δR = -C₂(e)` (`Off K e`, `IsSymMat (e x)`) is realized EXACTLY as
     `DetHess (v + vt) = DetHess v - C₂ e` with `Off L vt`! -/
theorem monge_ampere_all_points_openness {n k : ℕ} (hn : 0 < n) (hk : kThreshold n < k) :
    ∃ (d : ℕ) (S : GenMachine (vkOp n k) d) (U : Set (R n → R (k + n))),
      StrongGeneric n (k + n) U ∧
      ∀ v : R n → R k, ∀ w : R n → R n,
        packVK v w ∈ U →
        (∀ x : R n, jet d (packVK v w) x ∈ S.domain) ∧
        ∀ K L : Set (R n), IsCompact K → IsCompact L → K ⊆ interior L →
          UniformCompactOpen (VKPacked (n := n) (k := k)) IsSymMat (packVK v w) K L ∧
          ∀ (m : ℕ) (r : ℝ), 0 < r →
            ∃ (s : ℕ) (ε : ℝ), 0 < ε ∧
              ∀ {e : R n → Mat n}, ContDiff ℝ ∞ e → (∀ x, IsSymMat (e x)) →
                Off K e → Gromov.Nash.Small s e ε →
                ∃ (vt : R n → R k) (wt : R n → R n),
                  ContDiff ℝ ∞ vt ∧ ContDiff ℝ ∞ wt ∧
                  Off L vt ∧ Off L wt ∧
                  Gromov.Nash.Small m vt r ∧ Gromov.Nash.Small m wt r ∧
                  VK (v + vt) (w + wt) = VK v w + e ∧
                  DetHess (v + vt) = DetHess v - C2 e := by
  obtain ⟨b, Sset, G, hne, hb_mem, _, hcov⟩ := vk_regular_cover hn hk
  obtain ⟨d, M, hd_w, hdom_eq⟩ := vk_machine_of_multiplier hb_mem
  let U : Set (R n → R (k + n)) :=
    {X | ContDiff ℝ ∞ X ∧ ∀ x : R n, denom b d (jet d X x) ≠ 0}
  refine ⟨d, M, U, strongGeneric_of_cover hne hcov hd_w, ?_⟩
  intro v w ⟨hsm, hne_all⟩
  have hdom : ∀ x : R n, jet d (packVK v w) x ∈ M.domain := fun x => by
    rw [hdom_eq]; exact hne_all x
  have hv : ContDiff ℝ ∞ v := by
    have : v = (splitVK (packVK v w)).1 := (congrArg Prod.fst (splitVK_packVK v w)).symm
    rw [this]; exact contDiff_pi.mpr fun a => contDiff_pi.mp hsm (Fin.castAdd n a)
  have hw : ContDiff ℝ ∞ w := by
    have : w = (splitVK (packVK v w)).2 := (congrArg Prod.snd (splitVK_packVK v w)).symm
    rw [this]; exact contDiff_pi.mpr fun j => contDiff_pi.mp hsm (Fin.natAdd k j)
  exact ⟨hdom, fun K L hK hL hKL =>
    monge_ampere_sufficiency_of_machine M hK hL hKL hv hw fun x _ => hdom x⟩

end Exclusion

end HigherOrderPDE.MongeAmpere
end
