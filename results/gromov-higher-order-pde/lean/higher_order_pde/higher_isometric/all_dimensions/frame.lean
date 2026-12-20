module

public import higher_order_pde.higher_isometric.all_dimensions.statement
public import gromov.selection
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

/-!
Localized differential submodule `InLoc`, exact symmetric-tensor rewrite of `F_Psi2`,
division-free `g^s` product-rule expansion, and normal/tangential frame algebra
`(i₀, A, C, E2f, E4f, Uf, Hf, X3f, X4f)` for the Gromov 73–74 (`l = 2`) system.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Matrix
open Gromov Gromov.Jets Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric
open HigherOrderPDE.Waring (repT symOfTuple_repT exists_perm_of_symOfTuple_eq total_comm_ringX)

namespace HigherOrderPDE.HigherIsometric.AllDimensions

/-! ### 1. Localized Differential Submodule `InLoc` -/

section InLoc

variable {n q : ℕ} {L : Type*} [Field L] [Algebra ℝ L]
variable {W : Type*} [AddCommGroup W] [Module (RingX n q) W]

/-- Elements of `W` cleared into `S` by some polynomial scalar `b ∈ RingX n q` with `p b ≠ 0`. -/
def InLoc (p : Point n q L) (S : Submodule (RingX n q) W) : Submodule (RingX n q) W where
  carrier := {w | ∃ b : RingX n q, p b ≠ 0 ∧ b • w ∈ S}
  zero_mem' := ⟨1, by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨b₁, hb₁, hx⟩ ⟨b₂, hb₂, hy⟩
    refine ⟨b₁ * b₂, by rw [map_mul]; exact mul_ne_zero hb₁ hb₂, ?_⟩
    rw [smul_add]
    exact S.add_mem
      (by rw [mul_comm, mul_smul]; exact S.smul_mem b₂ hx)
      (by rw [mul_smul]; exact S.smul_mem b₁ hy)
  smul_mem' := by
    rintro c x ⟨b, hb, hx⟩
    exact ⟨b, hb, by rw [smul_comm]; exact S.smul_mem c hx⟩

lemma mem_inLoc {p : Point n q L} {S : Submodule (RingX n q) W} {w : W} :
    w ∈ InLoc p S ↔ ∃ b : RingX n q, p b ≠ 0 ∧ b • w ∈ S := Iff.rfl

lemma subset_inLoc {p : Point n q L} {S : Submodule (RingX n q) W} {w : W} (hw : w ∈ S) :
    w ∈ InLoc p S :=
  ⟨1, by simp, by simpa using hw⟩

lemma inLoc_cancel {p : Point n q L} {S : Submodule (RingX n q) W}
    {u : RingX n q} {w : W} (hu : p u ≠ 0) (hw : u • w ∈ InLoc p S) :
    w ∈ InLoc p S := by
  obtain ⟨b, hb, hbw⟩ := hw
  refine ⟨b * u, by rw [map_mul]; exact mul_ne_zero hb hu, ?_⟩
  rwa [mul_smul]

lemma inLoc_cancel_const {p : Point n q L} {S : Submodule (RingX n q) W}
    {c : ℝ} {w : W} (hc : c ≠ 0) (hw : (MvPolynomial.C c : RingX n q) • w ∈ InLoc p S) :
    w ∈ InLoc p S := by
  refine inLoc_cancel ?_ hw
  have h : p (MvPolynomial.C c) = algebraMap ℝ L c := p.commutes c
  rw [h]
  exact (map_ne_zero_iff (algebraMap ℝ L) (algebraMap ℝ L).injective).mpr hc

lemma inLoc_cancel_nat {p : Point n q L} {S : Submodule (RingX n q) W}
    {m : ℕ} {w : W} (hm : m ≠ 0) (hw : (m : RingX n q) • w ∈ InLoc p S) :
    w ∈ InLoc p S := by
  have hc : (m : RingX n q) = MvPolynomial.C (m : ℝ) := by simp
  rw [hc] at hw
  exact inLoc_cancel_const (Nat.cast_ne_zero.mpr hm) hw

/-- Matrix column extraction in `InLoc`: if `(M.map p).mulVec` is injective over `L`
and every row combination `∑ j, M r j • w j` lies in `InLoc p S`, then every `w j ∈ InLoc p S`. -/
theorem inLoc_extract_cols {J : Type*} [Fintype J] [DecidableEq J]
    (p : Point n q L) (S : Submodule (RingX n q) W)
    (M : Matrix (Fin q) J (RingX n q))
    (hinj : Function.Injective (M.map p).mulVec)
    (w : J → W)
    (h : ∀ r : Fin q, (∑ j : J, M r j • w j) ∈ InLoc p S) :
    ∀ j : J, w j ∈ InLoc p S := by
  obtain ⟨rows, hdet⟩ := Gromov.select_rows (M.map p) hinj
  let B : Matrix J J (RingX n q) := M.submatrix rows id
  have hBdet : p B.det ≠ 0 := by
    have hmap : p.toRingHom.mapMatrix B = (M.map p).submatrix rows id := rfl
    change p.toRingHom B.det ≠ 0
    rw [RingHom.map_det, hmap]
    exact hdet
  intro j
  refine inLoc_cancel hBdet ?_
  have hsum : (∑ i : J, B.adjugate j i • (∑ k : J, B i k • w k)) ∈ InLoc p S :=
    (InLoc p S).sum_mem fun i _ => (InLoc p S).smul_mem _ (h (rows i))
  have hcalc : (∑ i : J, B.adjugate j i • (∑ k : J, B i k • w k)) = B.det • w j := by
    simp only [Finset.smul_sum, ← mul_smul]
    rw [Finset.sum_comm]
    have hmul (k : J) : (∑ i : J, (B.adjugate j i * B i k) • w k) =
        (B.adjugate * B) j k • w k := by
      rw [← Finset.sum_smul, Matrix.mul_apply]
    simp_rw [hmul, Matrix.adjugate_mul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
    simp
  rwa [hcalc] at hsum

/-- `InLoc p (equationsT F)` is closed under `nextT q i`. -/
lemma inLoc_nextT_closed {T : Type} {F : Fin q → RowT n q T}
    (p : Point n q L) (i : Fin n) {w : RowT n q T}
    (hw : w ∈ InLoc p (equationsT F)) :
    nextT q i w ∈ InLoc p (equationsT F) := by
  obtain ⟨b, hb, hbw⟩ := hw
  refine ⟨b ^ 2, by rw [map_pow]; exact pow_ne_zero 2 hb, ?_⟩
  have h1 : nextT q i (b • w) ∈ equationsT F := equationsT_closed F i _ hbw
  rw [nextT_product] at h1
  have h2 := (equationsT F).smul_mem b h1
  rw [smul_add, ← mul_smul, ← mul_smul, ← pow_two] at h2
  have h3 : (b * rationalTotal q i b) • w ∈ equationsT F := by
    rw [mul_comm, mul_smul]
    exact (equationsT F).smul_mem _ hbw
  exact ((equationsT F).add_mem_iff_right h3).mp h2

/-- If every `valueRowT q s` lies in `InLoc p (equationsT (F_Psi2 n q))`, then some
multiplier in `idealPsi2 n q` is nonzero at `p`. -/
lemma inLoc_contradict (p : Point n q L)
    (hle : idealPsi2 n q ≤ RingHom.ker p.toRingHom)
    (hall : ∀ s : Slot2 n, valueRowT q s ∈ InLoc p (equationsT (F_Psi2 n q))) :
    False := by
  choose b hb hbw using hall
  let B : RingX n q := ∏ s : Slot2 n, b s
  have hBne : p B ≠ 0 := by
    simp only [B, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun s _ => hb s
  have hBmem : B ∈ idealPsi2 n q := by
    intro s
    have hdiv : B = (∏ t ∈ Finset.univ.erase s, b t) * b s := by
      dsimp only [B]
      rw [← Finset.mul_prod_erase Finset.univ b (Finset.mem_univ s), mul_comm]
    rw [hdiv, mul_smul]
    exact (equationsT (F_Psi2 n q)).smul_mem _ (hbw s)
  exact hBne (hle hBmem)

end InLoc

/-! ### 2. Exact Symmetric-Tensor Rewrite of `F_Psi2` -/

section TensorRewrite

variable {n q : ℕ}

/-- Shorthand for second-order jet variable `X (r, e_k + e_l)`. -/
def H (r : Fin q) (k l : Fin n) : RingX n q :=
  MvPolynomial.X (r, unitMI k + unitMI l)

/-- Shorthand for third-order jet variable `X (r, e_i + e_j + e_k)`. -/
def X3 (r : Fin q) (i j k : Fin n) : RingX n q :=
  MvPolynomial.X (r, unitMI i + unitMI j + unitMI k)

/-- Shorthand for fourth-order jet variable `X (r, e_i + e_j + e_k + e_l)`. -/
def X4 (r : Fin q) (i j k l : Fin n) : RingX n q :=
  MvPolynomial.X (r, unitMI i + unitMI j + unitMI k + unitMI l)

lemma H_symm (r : Fin q) (k l : Fin n) : H r k l = H r l k := by
  simp only [H, add_comm]

lemma total_U (r : Fin q) (i j : Fin n) : total q i (U r j) = H r i j := by
  simp only [U, H, total_X, add_comm]

lemma total_H (r : Fin q) (i j k : Fin n) : total q i (H r j k) = X3 r i j k := by
  simp only [H, X3, total_X]
  congr 2; abel

lemma total_X3 (r : Fin q) (i j k l : Fin n) : total q i (X3 r j k l) = X4 r i j k l := by
  simp only [X3, X4, total_X]
  congr 2; abel

lemma X3_symm_12 (r : Fin q) (i j k : Fin n) : X3 r i j k = X3 r j i k := by
  simp only [X3]; congr 2; abel

lemma X3_symm_23 (r : Fin q) (i j k : Fin n) : X3 r i j k = X3 r i k j := by
  simp only [X3]; congr 2; abel

lemma X3_symm_13 (r : Fin q) (i j k : Fin n) : X3 r i j k = X3 r k j i := by
  simp only [X3]; congr 2; abel

lemma X4_perm (r : Fin q) (I : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    X4 r (I (σ 0)) (I (σ 1)) (I (σ 2)) (I (σ 3)) = X4 r (I 0) (I 1) (I 2) (I 3) := by
  simp only [X4]
  congr 2
  have h1 : unitMI (I (σ 0)) + unitMI (I (σ 1)) + unitMI (I (σ 2)) + unitMI (I (σ 3)) =
      ∑ t : Fin 4, unitMI (I (σ t)) := by
    simp [Fin.sum_univ_four]
  have h2 : unitMI (I 0) + unitMI (I 1) + unitMI (I 2) + unitMI (I 3) =
      ∑ t : Fin 4, unitMI (I t) := by
    simp [Fin.sum_univ_four]
  rw [h1, h2]
  exact Equiv.sum_comp σ (fun t => unitMI (I t))

lemma nextT_comm {T : Type} (i j : Fin n) (w : RowT n q T) :
    nextT q i (nextT q j w) = nextT q j (nextT q i w) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single s f =>
    simp only [nextT_single, map_add, total_comm_ringX i j f]
    have hinc : incT i (incT j s) = incT j (incT i s) := by
      simp only [incT, Prod.mk.injEq, true_and]
      abel
    rw [hinc]
    abel

lemma nextT_const_smul {T : Type} (i : Fin n) (c : ℝ) (w : RowT n q T) :
    nextT q i ((MvPolynomial.C c : RingX n q) • w) = (MvPolynomial.C c : RingX n q) • nextT q i w := by
  rw [nextT_product]
  have hz : rationalTotal q i (MvPolynomial.C c : RingX n q) = 0 := by
    change total q i (MvPolynomial.C c : RingX n q) = 0
    simp
  rw [hz, zero_smul, zero_add]

lemma symOfTuple_perm {p : ℕ} (I : Fin p → Fin n) (σ : Equiv.Perm (Fin p)) :
    symOfTuple (I ∘ σ) = symOfTuple I := by
  apply Subtype.ext
  apply Multiset.ext.mpr
  intro x
  simp only [symOfTuple, Multiset.coe_count, List.count_ofFn]
  refine Finset.card_bij (fun k _ => σ k) ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  · intro k₁ _ k₂ _ h; exact σ.injective h
  · intro k hk
    exact ⟨σ.symm k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hk).2⟩, by simp⟩

/-- Fiber size of ordered `p`-tuples with symmetric slot `t`. -/
def orbitCard {p : ℕ} (t : SymSlotP n p) : ℕ :=
  (Finset.univ.filter fun I : Fin p → Fin n => symOfTuple I = t).card

lemma orbitCard_pos {p : ℕ} (t : SymSlotP n p) : 0 < orbitCard t :=
  Finset.card_pos.mpr ⟨repT t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, symOfTuple_repT t⟩⟩

lemma orbitCard_ne_zero {p : ℕ} (t : SymSlotP n p) : (orbitCard t : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (orbitCard_pos t).ne'

/-- Uniform-fiber summation over `Equiv.Perm (Fin p)` for a symmetric slot `t`. -/
lemma sum_perm_eq_stab_mul_fiber {p : ℕ} {M : Type*} [AddCommGroup M]
    (t : SymSlotP n p) (F : (Fin p → Fin n) → M) :
    let stab := (Finset.univ.filter fun ρ : Equiv.Perm (Fin p) => repT t ∘ ρ = repT t).card
    (∑ σ : Equiv.Perm (Fin p), F (repT t ∘ σ)) =
      stab • ∑ J ∈ Finset.univ.filter (fun J : Fin p → Fin n => symOfTuple J = t), F J ∧
    Fintype.card (Equiv.Perm (Fin p)) = stab * orbitCard t := by
  intro stab
  let fib := Finset.univ.filter (fun J : Fin p → Fin n => symOfTuple J = t)
  have hmem (σ : Equiv.Perm (Fin p)) : repT t ∘ σ ∈ fib :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (symOfTuple_perm (repT t) σ).trans (symOfTuple_repT t)⟩
  have hcard_fiber (J : Fin p → Fin n) (hJ : J ∈ fib) :
      (Finset.univ.filter fun σ : Equiv.Perm (Fin p) => repT t ∘ σ = J).card = stab := by
    have hJt : symOfTuple (repT t) = symOfTuple J :=
      (symOfTuple_repT t).trans (Finset.mem_filter.mp hJ).2.symm
    obtain ⟨τ, hτ⟩ := exists_perm_of_symOfTuple_eq hJt
    refine Finset.card_bij (fun σ _ => σ * τ.symm) ?_ ?_ ?_
    · intro σ hσ
      have heq : repT t ∘ σ = J := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      funext k
      change repT t (σ (τ.symm k)) = repT t k
      have h1 : repT t (σ (τ.symm k)) = J (τ.symm k) := congrFun heq (τ.symm k)
      have h2 : repT t (τ (τ.symm k)) = J (τ.symm k) := congrFun hτ (τ.symm k)
      rw [h1, ← h2, Equiv.apply_symm_apply]
    · intro σ₁ _ σ₂ _ h; exact mul_right_cancel h
    · intro ρ hρ
      have heq : repT t ∘ ρ = repT t := (Finset.mem_filter.mp hρ).2
      refine ⟨ρ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, mul_inv_cancel_right ρ τ⟩
      funext k
      have h1 : repT t (ρ (τ k)) = repT t (τ k) := congrFun heq (τ k)
      have h2 : repT t (τ k) = J k := congrFun hτ k
      exact h1.trans h2
  constructor
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := fib)
      (g := fun σ : Equiv.Perm (Fin p) => repT t ∘ σ) (f := fun σ => F (repT t ∘ σ))
      (fun σ _ => hmem σ)
    rw [← hpart, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hcongr : ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) => repT t ∘ σ = J),
        F (repT t ∘ σ) =
        ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin p) => repT t ∘ σ = J), F J :=
      Finset.sum_congr rfl fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2]
    rw [hcongr, Finset.sum_const, hcard_fiber J hJ]
  · have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := fib)
      (g := fun σ : Equiv.Perm (Fin p) => repT t ∘ σ) (f := fun _ => (1 : ℕ))
      (fun σ _ => hmem σ)
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ] at hpart
    rw [← hpart]
    have hc : ∑ J ∈ fib, (Finset.univ.filter fun σ : Equiv.Perm (Fin p) => repT t ∘ σ = J).card =
        ∑ _J ∈ fib, stab := Finset.sum_congr rfl fun J hJ => hcard_fiber J hJ
    rw [hc, Finset.sum_const, smul_eq_mul, mul_comm]
    rfl

/-- Generic `S₄` sum identity for any pair-symmetric map `B : (Fin 4 → Fin n) → M` into an
arbitrary `AddCommGroup M` (fast, independent of `RowT`). -/
private lemma sum_perm_four_pair_sym {M : Type*} [AddCommGroup M] (B : (Fin 4 → Fin n) → M)
    (hc : ∀ a b c d, B ![a, b, c, d] = B ![b, a, c, d])
    (hd : ∀ a b c d, B ![a, b, c, d] = B ![a, b, d, c])
    (hp : ∀ a b c d, B ![a, b, c, d] = B ![c, d, a, b])
    (I : Fin 4 → Fin n) :
    (∑ σ : Equiv.Perm (Fin 4), B (I ∘ σ)) =
      8 • (B ![I 0, I 1, I 2, I 3] + B ![I 0, I 2, I 1, I 3] + B ![I 0, I 3, I 1, I 2]) := by
  let g0 := B ![I 0, I 1, I 2, I 3]
  let g1 := B ![I 0, I 2, I 1, I 3]
  let g2 := B ![I 0, I 3, I 1, I 2]
  let cls (σ : Equiv.Perm (Fin 4)) : Fin 3 :=
    if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then 0
    else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then 1
    else 2
  have hperm (σ : Equiv.Perm (Fin 4)) :
      B (I ∘ σ) = if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2 := by
    have hval : B (I ∘ σ) = B ![I (σ 0), I (σ 1), I (σ 2), I (σ 3)] := by
      congr 1; ext t; fin_cases t <;> rfl
    rw [hval]
    have h01 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 1)
    have h02 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 2)
    have h03 := σ.injective.ne (by decide : (0 : Fin 4) ≠ 3)
    have h12 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 2)
    have h13 := σ.injective.ne (by decide : (1 : Fin 4) ≠ 3)
    have h23 := σ.injective.ne (by decide : (2 : Fin 4) ≠ 3)
    have hall : ∀ (a b c d : Fin 4), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        B ![I a, I b, I c, I d] =
          if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then g0
          else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then g1
          else g2 := by
      intro a b c d hab hac had hbc hbd hcd
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        first
        | contradiction
        | (dsimp only [g0, g1, g2]
           try (rw [ite_eq_left (by decide)])
           try (rw [ite_eq_right (by decide), ite_eq_left (by decide)])
           try (rw [ite_eq_right (by decide), ite_eq_right (by decide)])
           first
           | rfl
           | exact hc _ _ _ _
           | exact hd _ _ _ _
           | exact hp _ _ _ _
           | exact (hc _ _ _ _).trans (hd _ _ _ _)
           | exact (hp _ _ _ _).trans (hc _ _ _ _)
           | exact (hp _ _ _ _).trans (hd _ _ _ _)
           | exact ((hp _ _ _ _).trans (hc _ _ _ _)).trans (hd _ _ _ _))
    have hcls : (if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
        if (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2) then g0
        else if (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1) then g1
        else g2 := by
      by_cases h1 : (σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 1 ∧ σ 1 = 0) ∨ (σ 0 = 2 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 2)
      · simp [cls, h1]
      · by_cases h2 : (σ 0 = 0 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 0) ∨ (σ 0 = 1 ∧ σ 1 = 3) ∨ (σ 0 = 3 ∧ σ 1 = 1)
        · simp [cls, h1, h2]
        · simp [cls, h1, h2]
    rw [hcls]
    exact hall (σ 0) (σ 1) (σ 2) (σ 3) h01 h02 h03 h12 h13 h23
  simp_rw [hperm]
  have hsplit (σ : Equiv.Perm (Fin 4)) :
      (if cls σ = 0 then g0 else if cls σ = 1 then g1 else g2) =
      (if cls σ = 0 then g0 else 0) + (if cls σ = 1 then g1 else 0) +
      (if cls σ = 2 then g2 else 0) := by
    generalize cls σ = c
    fin_cases c <;> simp [Fin.ext_iff]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const, smul_zero, add_zero]
  have c0 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 0).card = 8 := by decide
  have c1 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 1).card = 8 := by decide
  have c2 : (Finset.univ.filter fun σ : Equiv.Perm (Fin 4) => cls σ = 2).card = 8 := by decide
  rw [c0, c1, c2, smul_add, smul_add]

/-- Normalized symmetric metric value row `E2 n q i j`. -/
def E2 (n q : ℕ) (i j : Fin n) : RowT n q (Slot2 n) :=
  (MvPolynomial.C (2 / (orbitCard (symOfTuple ![i, j]) : ℝ)) : RingX n q) •
    valueRowT q (Sum.inl (symOfTuple ![i, j]))

/-- Normalized symmetric quartic value row `E4 n q i j k l`. -/
def E4 (n q : ℕ) (i j k l : Fin n) : RowT n q (Slot2 n) :=
  (MvPolynomial.C (2 / (orbitCard (symOfTuple ![i, j, k, l]) : ℝ)) : RingX n q) •
    valueRowT q (Sum.inr (symOfTuple ![i, j, k, l]))

lemma E2_symm (i j : Fin n) : E2 n q i j = E2 n q j i := by
  have h : symOfTuple ![i, j] = symOfTuple ![j, i] := by
    have heq : (![i, j] : Fin 2 → Fin n) ∘ Equiv.swap (0 : Fin 2) 1 = ![j, i] := by
      ext k; fin_cases k <;> rfl
    rw [← heq]
    exact (symOfTuple_perm ![i, j] (Equiv.swap 0 1)).symm
  simp only [E2, h]

lemma E4_perm (I : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    E4 n q (I (σ 0)) (I (σ 1)) (I (σ 2)) (I (σ 3)) = E4 n q (I 0) (I 1) (I 2) (I 3) := by
  have h1 : ![I (σ 0), I (σ 1), I (σ 2), I (σ 3)] = I ∘ σ := by
    ext k; fin_cases k <;> rfl
  have h2 : ![I 0, I 1, I 2, I 3] = I := by
    ext k; fin_cases k <;> rfl
  simp only [E4, h1, h2, symOfTuple_perm]

lemma E4_swap_01 (i j k l : Fin n) : E4 n q j i k l = E4 n q i j k l := by
  have h := E4_perm (q := q) ![i, j, k, l] (Equiv.swap (0 : Fin 4) 1)
  have h0 : (Equiv.swap (0 : Fin 4) 1) 0 = 1 := by decide
  have h1 : (Equiv.swap (0 : Fin 4) 1) 1 = 0 := by decide
  have h2 : (Equiv.swap (0 : Fin 4) 1) 2 = 2 := by decide
  have h3 : (Equiv.swap (0 : Fin 4) 1) 3 = 3 := by decide
  simpa [h0, h1, h2, h3] using h

private lemma metric_slot_rewrite (r : Fin q) (t2 : SymSlotP n 2) :
    nextT q (repT t2 1) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 0))) +
    nextT q (repT t2 0) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 1))) =
      ∑ J ∈ Finset.univ.filter (fun J : Fin 2 → Fin n => symOfTuple J = t2),
        nextT q (J 0) (U r (J 1) • E2 n q (J 0) (J 1)) := by
  have hsingle (a : Fin n) :
      Finsupp.single ((Sum.inl t2 : Slot2 n), (0 : MI n)) (U r a) =
        U r a • valueRowT q (Sum.inl t2) := by
    rw [valueRowT, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, hsingle]
  let F : (Fin 2 → Fin n) → RowT n q (Slot2 n) :=
    fun J => nextT q (J 0) (U r (J 1) • valueRowT q (Sum.inl t2))
  obtain ⟨hsum, hcard⟩ := sum_perm_eq_stab_mul_fiber t2 F
  have hperm2 : ∑ σ : Equiv.Perm (Fin 2), F (repT t2 ∘ σ) =
      F (repT t2) + F ![repT t2 1, repT t2 0] := by
    let e0 : Equiv.Perm (Fin 2) := 1
    let e1 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {e0, e1} := by decide
    rw [huniv, Finset.sum_pair (by decide : e0 ≠ e1)]
    rfl
  have hcard2 : 2 = (Finset.univ.filter fun ρ : Equiv.Perm (Fin 2) => repT t2 ∘ ρ = repT t2).card *
      orbitCard t2 := by
    simpa [Fintype.card_perm] using hcard
  have hstab_eq : ((Finset.univ.filter fun ρ : Equiv.Perm (Fin 2) => repT t2 ∘ ρ = repT t2).card : ℝ) =
      2 / (orbitCard t2 : ℝ) := by
    have hc : (2 : ℝ) = ((Finset.univ.filter fun ρ : Equiv.Perm (Fin 2) => repT t2 ∘ ρ = repT t2).card : ℝ) *
        (orbitCard t2 : ℝ) := by exact_mod_cast hcard2
    field_simp [orbitCard_ne_zero t2]
    exact hc.symm
  have hLHS : nextT q (repT t2 1) (U r (repT t2 0) • valueRowT q (Sum.inl t2)) +
      nextT q (repT t2 0) (U r (repT t2 1) • valueRowT q (Sum.inl t2)) =
      ∑ σ : Equiv.Perm (Fin 2), F (repT t2 ∘ σ) := by
    rw [hperm2, add_comm]; rfl
  rw [hLHS, hsum]
  set stab := (Finset.univ.filter fun ρ : Equiv.Perm (Fin 2) => repT t2 ∘ ρ = repT t2).card
  have hnsmul (w : RowT n q (Slot2 n)) : stab • w = (MvPolynomial.C (stab : ℝ) : RingX n q) • w := by
    rw [← Nat.cast_smul_eq_nsmul (RingX n q) stab w]
    simp
  rw [hnsmul, hstab_eq, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJt : symOfTuple ![J 0, J 1] = t2 := by
    have hvec : ![J 0, J 1] = J := by ext k; fin_cases k <;> rfl
    rw [hvec]; exact (Finset.mem_filter.mp hJ).2
  dsimp only [F]
  rw [← nextT_const_smul, E2, hJt, smul_comm]

private lemma quartic_slot_rewrite (r : Fin q) (t4 : SymSlotP n 4) :
    (MvPolynomial.C (1 / 3 : ℝ) : RingX n q) •
      (gramRow t4 r (repT t4) +
       gramRow t4 r ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] +
       gramRow t4 r ![repT t4 0, repT t4 3, repT t4 1, repT t4 2]) =
      ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Fin n => symOfTuple J = t4),
        nextT q (J 0) (nextT q (J 1) (H r (J 2) (J 3) • E4 n q (J 0) (J 1) (J 2) (J 3))) := by
  let e : RowT n q (Slot2 n) := valueRowT q (Sum.inr t4)
  let gTerm : (Fin 4 → Fin n) → RowT n q (Slot2 n) :=
    fun J => nextT q (J 0) (nextT q (J 1) (H r (J 2) (J 3) • e))
  let B : (Fin 4 → Fin n) → RowT n q (Slot2 n) :=
    fun J => gTerm ![J 2, J 3, J 0, J 1] + gTerm J
  have hgram (J : Fin 4 → Fin n) : gramRow t4 r J = B J := by
    unfold gramRow B gTerm H
    have h1 : Finsupp.single ((Sum.inr t4 : Slot2 n), (0 : MI n))
        (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1)) : RingX n q) =
        (MvPolynomial.X (r, unitMI (J 0) + unitMI (J 1)) : RingX n q) • e := by
      simp only [e, valueRowT, Finsupp.smul_single, smul_eq_mul, mul_one]
    have h2 : Finsupp.single ((Sum.inr t4 : Slot2 n), (0 : MI n))
        (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3)) : RingX n q) =
        (MvPolynomial.X (r, unitMI (J 2) + unitMI (J 3)) : RingX n q) • e := by
      simp only [e, valueRowT, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h1, h2]; rfl
  have hc (a b c d : Fin n) : B ![a, b, c, d] = B ![b, a, c, d] := by
    simp only [B, gTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [H_symm r a b, nextT_comm a b]
  have hd (a b c d : Fin n) : B ![a, b, c, d] = B ![a, b, d, c] := by
    simp only [B, gTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [H_symm r c d, nextT_comm c d]
  have hp (a b c d : Fin n) : B ![a, b, c, d] = B ![c, d, a, b] := by
    simp only [B, gTerm, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact add_comm _ _
  let I := repT t4
  have hsumB := sum_perm_four_pair_sym B hc hd hp I
  have hsumB2 : (∑ σ : Equiv.Perm (Fin 4), B (I ∘ σ)) =
      2 • ∑ σ : Equiv.Perm (Fin 4), gTerm (I ∘ σ) := by
    simp only [B, Finset.sum_add_distrib, two_smul]
    refine congrArg (· + ∑ σ : Equiv.Perm (Fin 4), gTerm (I ∘ σ)) ?_
    let sw : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
    refine Fintype.sum_equiv (Equiv.mulRight sw) _ _ fun σ => ?_
    refine congrArg gTerm ?_
    ext k; fin_cases k <;> rfl
  obtain ⟨hfib, hcard⟩ := sum_perm_eq_stab_mul_fiber t4 gTerm
  set stab := (Finset.univ.filter fun ρ : Equiv.Perm (Fin 4) => repT t4 ∘ ρ = repT t4).card
  have hcard24 : 24 = stab * orbitCard t4 := by
    simpa [Fintype.card_perm, Nat.factorial] using hcard
  have h8 : (MvPolynomial.C (8 : ℝ) : RingX n q) •
        (B ![I 0, I 1, I 2, I 3] + B ![I 0, I 2, I 1, I 3] + B ![I 0, I 3, I 1, I 2]) =
      (MvPolynomial.C (2 * (stab : ℝ)) : RingX n q) •
        ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Fin n => symOfTuple J = t4), gTerm J := by
    have hEq : 8 • (B ![I 0, I 1, I 2, I 3] + B ![I 0, I 2, I 1, I 3] + B ![I 0, I 3, I 1, I 2]) =
        (2 * stab) •
        ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Fin n => symOfTuple J = t4), gTerm J := by
      rw [← hsumB, hsumB2, hfib, mul_smul]
    have hns (k : ℕ) (w : RowT n q (Slot2 n)) :
        k • w = (MvPolynomial.C (k : ℝ) : RingX n q) • w := by
      rw [← Nat.cast_smul_eq_nsmul (RingX n q) k w]; simp
    rw [hns 8, hns (2 * stab)] at hEq
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hEq
  have h13 : (MvPolynomial.C (1 / 3 : ℝ) : RingX n q) •
        (B ![I 0, I 1, I 2, I 3] + B ![I 0, I 2, I 1, I 3] + B ![I 0, I 3, I 1, I 2]) =
      (MvPolynomial.C (2 / (orbitCard t4 : ℝ)) : RingX n q) •
        ∑ J ∈ Finset.univ.filter (fun J : Fin 4 → Fin n => symOfTuple J = t4), gTerm J := by
    have hmul := congrArg ((MvPolynomial.C (1 / 24 : ℝ) : RingX n q) • ·) h8
    simp only [smul_smul, ← map_mul] at hmul
    have hc1 : (1 / 24 : ℝ) * 8 = 1 / 3 := by norm_num
    have hc2 : (1 / 24 : ℝ) * (2 * (stab : ℝ)) = 2 / (orbitCard t4 : ℝ) := by
      have h24 : (24 : ℝ) = (stab : ℝ) * (orbitCard t4 : ℝ) := by exact_mod_cast hcard24
      field_simp [orbitCard_ne_zero t4]
      linarith
    rw [hc1, hc2] at hmul
    exact hmul
  have hg0 : B I = B ![I 0, I 1, I 2, I 3] := by
    congr 1; ext k; fin_cases k <;> rfl
  rw [hgram, hgram, hgram, hg0, h13, Finset.smul_sum]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hJt : symOfTuple ![J 0, J 1, J 2, J 3] = t4 := by
    have hvec : ![J 0, J 1, J 2, J 3] = J := by ext k; fin_cases k <;> rfl
    rw [hvec]; exact (Finset.mem_filter.mp hJ).2
  dsimp only [gTerm]
  rw [← nextT_const_smul, ← nextT_const_smul, E4, hJt, smul_comm]

/-- Exact symmetric-tensor rewrite of `F_Psi2 n q r` for arbitrary `n, q`:
`F_Psi2 n q r = ∑ i j, nextT i (U r j • E2 i j) - ∑ i j k l, nextT i (nextT j (H r k l • E4 i j k l))`. -/
theorem F_Psi2_eq_tensor_sub (r : Fin q) :
    F_Psi2 n q r =
      (∑ i : Fin n, ∑ j : Fin n, nextT q i (U r j • E2 n q i j)) -
      (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        nextT q i (nextT q j (H r k l • E4 n q i j k l))) := by
  have h1 : (∑ t2 : SymSlotP n 2,
      (nextT q (repT t2 1) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 0))) +
       nextT q (repT t2 0) (Finsupp.single (Sum.inl t2, 0) (U r (repT t2 1))))) =
      ∑ i : Fin n, ∑ j : Fin n, nextT q i (U r j • E2 n q i j) := by
    simp_rw [metric_slot_rewrite]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun J : Fin 2 → Fin n => symOfTuple J)
      (f := fun J : Fin 2 → Fin n => nextT q (J 0) (U r (J 1) • E2 n q (J 0) (J 1)))
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    let e : (Fin 2 → Fin n) ≃ Fin n × Fin n :=
      { toFun := fun J => (J 0, J 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun J => by ext k; fin_cases k <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hprod : (∑ p : Fin n × Fin n, nextT q p.1 (U r p.2 • E2 n q p.1 p.2)) =
        ∑ i : Fin n, ∑ j : Fin n, nextT q i (U r j • E2 n q i j) :=
      Fintype.sum_prod_type _
    rw [← hprod]
    exact Fintype.sum_equiv e _ (fun p => nextT q p.1 (U r p.2 • E2 n q p.1 p.2)) (fun _ => rfl)
  have h2 : (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) •
      (∑ t4 : SymSlotP n 4,
        let I := repT t4
        gramRow t4 r I +
        gramRow t4 r ![I 0, I 2, I 1, I 3] +
        gramRow t4 r ![I 0, I 3, I 1, I 2]) =
      -(∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        nextT q i (nextT q j (H r k l • E4 n q i j k l))) := by
    have hneg : (MvPolynomial.C (-(1 / 3 : ℝ)) : RingX n q) = -(MvPolynomial.C (1 / 3 : ℝ)) := by
      simp
    rw [hneg, neg_smul, Finset.smul_sum]
    congr 1
    simp_rw [quartic_slot_rewrite]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := fun J : Fin 4 → Fin n => symOfTuple J)
      (f := fun J : Fin 4 → Fin n =>
        nextT q (J 0) (nextT q (J 1) (H r (J 2) (J 3) • E4 n q (J 0) (J 1) (J 2) (J 3))))
      (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    let e : (Fin 4 → Fin n) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) :=
      { toFun := fun J => ((J 0, J 1), (J 2, J 3))
        invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
        left_inv := fun J => by ext k; fin_cases k <;> rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
    have hprod : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        nextT q p.1.1 (nextT q p.1.2 (H r p.2.1 p.2.2 • E4 n q p.1.1 p.1.2 p.2.1 p.2.2))) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          nextT q i (nextT q j (H r k l • E4 n q i j k l)) := by
      simp only [Fintype.sum_prod_type]
    rw [← hprod]
    exact Fintype.sum_equiv e _ (fun p => nextT q p.1.1 (nextT q p.1.2
      (H r p.2.1 p.2.2 • E4 n q p.1.1 p.1.2 p.2.1 p.2.2))) (fun _ => rfl)
  rw [F_Psi2, h1, h2, sub_eq_add_neg]

end TensorRewrite

/-! ### 3. Division-Free `g^s` Product-Rule Expansion -/

section PowerExpansion

variable {n q : ℕ}

lemma rationalTotal_pow (i : Fin n) (g : RingX n q) (s : ℕ) :
    rationalTotal q i (g ^ s) = (s : RingX n q) * g ^ (s - 1) * total q i g := by
  cases s with
  | zero => simp [rationalTotal]
  | succ k =>
    rw [Derivation.leibniz_pow]
    simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one,
      rationalTotal, Derivation.restrictScalars_apply]
    ring

lemma pow_smul_nextT {T : Type} (i : Fin n) (g : RingX n q) (s : ℕ) (v : RowT n q T) :
    g ^ s • nextT q i v =
      nextT q i (g ^ s • v) - ((s : RingX n q) * total q i g * g ^ (s - 1)) • v := by
  have h := nextT_product q i (g ^ s) v
  rw [rationalTotal_pow] at h
  have hmul : (s : RingX n q) * g ^ (s - 1) * total q i g =
      (s : RingX n q) * total q i g * g ^ (s - 1) := by ring
  rw [hmul] at h
  rw [h, add_sub_cancel_left]

lemma pow_smul_nextT2 {T : Type} (i j : Fin n) (g : RingX n q) (s : ℕ) (v : RowT n q T) :
    g ^ s • nextT q i (nextT q j v) =
      nextT q i (nextT q j (g ^ s • v))
      - ((s : RingX n q) * total q i g) • nextT q j (g ^ (s - 1) • v)
      - ((s : RingX n q) * total q j g) • nextT q i (g ^ (s - 1) • v)
      + (((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2)) • v
      - ((s : RingX n q) * total q i (total q j g) * g ^ (s - 1)) • v := by
  have h1 : nextT q i (nextT q j (g ^ s • v)) =
      nextT q i (((s : RingX n q) * total q j g * g ^ (s - 1)) • v) +
      nextT q i (g ^ s • nextT q j v) := by
    rw [nextT_product, rationalTotal_pow, map_add]
    congr 3; ring
  have h2 : nextT q i (g ^ s • nextT q j v) =
      ((s : RingX n q) * total q i g * g ^ (s - 1)) • nextT q j v +
      g ^ s • nextT q i (nextT q j v) := by
    rw [nextT_product, rationalTotal_pow]
    congr 2; ring
  have hcoeff_deriv :
      rationalTotal q i ((s : RingX n q) * total q j g * g ^ (s - 1)) =
        (s : RingX n q) * total q i (total q j g) * g ^ (s - 1) +
        ((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2) := by
    rw [Derivation.leibniz, Derivation.leibniz, rationalTotal_pow]
    have hnat : rationalTotal q i (s : RingX n q) = 0 := by
      change total q i (MvPolynomial.C (s : ℝ) : RingX n q) = 0
      simp
    rw [hnat]
    simp only [smul_eq_mul, mul_zero, add_zero, Nat.cast_mul, rationalTotal,
      Derivation.restrictScalars_apply]
    cases s with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ m =>
        have hsub : m + 1 + 1 - 2 = m := by omega
        have hsub1 : m + 1 + 1 - 1 = m + 1 := by omega
        have hsub2 : m + 1 - 1 = m := by omega
        rw [hsub, hsub1, hsub2]
        simp only [Nat.cast_add, Nat.cast_one]
        ring
  have h3 : nextT q i (((s : RingX n q) * total q j g * g ^ (s - 1)) • v) =
      ((s : RingX n q) * total q i (total q j g) * g ^ (s - 1) +
       ((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2)) • v +
      ((s : RingX n q) * total q j g) • (g ^ (s - 1) • nextT q i v) := by
    rw [nextT_product, hcoeff_deriv, mul_smul]
  have hscal (a b : RingX n q) :
      (s : RingX n q) * a * ((s - 1 : ℕ) : RingX n q) * b * g ^ (s - 1 - 1) =
        ((s * (s - 1) : ℕ) : RingX n q) * a * b * g ^ (s - 2) := by
    have hsub : s - 1 - 1 = s - 2 := by omega
    rw [hsub, Nat.cast_mul]
    ring
  have h4 : ((s : RingX n q) * total q i g * g ^ (s - 1)) • nextT q j v =
      ((s : RingX n q) * total q i g) • nextT q j (g ^ (s - 1) • v) -
      (((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2)) • v := by
    rw [mul_smul, pow_smul_nextT, smul_sub, ← mul_smul]
    congr 2
    rw [← hscal (total q i g) (total q j g)]
    ring
  have h5 : ((s : RingX n q) * total q j g) • (g ^ (s - 1) • nextT q i v) =
      ((s : RingX n q) * total q j g) • nextT q i (g ^ (s - 1) • v) -
      (((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2)) • v := by
    rw [pow_smul_nextT, smul_sub, ← mul_smul]
    congr 2
    rw [← hscal (total q i g) (total q j g)]
    ring
  rw [h1, h2, h3, h4, h5, add_smul]
  abel

/-- The six terms of `g ^ s • F_Psi2 n q r`. -/
def termI (g : RingX n q) (s : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, nextT q i ((g ^ s * U r j) • E2 n q i j)

def termII (g : RingX n q) (s : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, ((s : RingX n q) * total q i g * g ^ (s - 1) * U r j) • E2 n q i j

def termIII (g : RingX n q) (s : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    nextT q i (nextT q j ((g ^ s * H r k l) • E4 n q i j k l))

def termIV (g : RingX n q) (s : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    ((2 * s : ℕ) : RingX n q) • (total q i g • nextT q j ((g ^ (s - 1) * H r k l) • E4 n q i j k l))

def termV (g : RingX n q) (s : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    (((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2) * H r k l) •
      E4 n q i j k l

def termVI (g : RingX n q) (s : ℕ) (r : Fin q) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    ((s : RingX n q) * total q i (total q j g) * g ^ (s - 1) * H r k l) • E4 n q i j k l

/-- Exact division-free identity for `g ^ s • F_Psi2 n q r` for EVERY `g : RingX n q` and `s : ℕ`. -/
theorem pow_smul_F_Psi2 (g : RingX n q) (s : ℕ) (r : Fin q) :
    g ^ s • F_Psi2 n q r =
      termI g s r - termII g s r - termIII g s r + termIV g s r - termV g s r + termVI g s r := by
  rw [F_Psi2_eq_tensor_sub, smul_sub, Finset.smul_sum, Finset.smul_sum]
  have hM : (∑ i : Fin n, g ^ s • ∑ j : Fin n, nextT q i (U r j • E2 n q i j)) =
      termI g s r - termII g s r := by
    simp_rw [Finset.smul_sum, pow_smul_nextT, ← mul_smul, Finset.sum_sub_distrib]
    rfl
  have hQ : (∑ i : Fin n, g ^ s • ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      nextT q i (nextT q j (H r k l • E4 n q i j k l))) =
      termIII g s r - termIV g s r + termV g s r - termVI g s r := by
    simp_rw [Finset.smul_sum, pow_smul_nextT2, ← mul_smul]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hswap :
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ((s : RingX n q) * total q j g) • nextT q i ((g ^ (s - 1) * H r k l) • E4 n q i j k l)) =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ((s : RingX n q) * total q i g) • nextT q j ((g ^ (s - 1) * H r k l) • E4 n q i j k l)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [E4_swap_01]
    have hIV : termIV g s r =
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ((s : RingX n q) * total q i g) • nextT q j ((g ^ (s - 1) * H r k l) • E4 n q i j k l)) +
        (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
          ((s : RingX n q) * total q i g) • nextT q j ((g ^ (s - 1) * H r k l) • E4 n q i j k l)) := by
      unfold termIV
      simp only [Nat.cast_mul, Nat.cast_ofNat, ← Finset.sum_add_distrib, ← mul_smul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      rw [two_mul, add_mul, add_smul]
    have hV : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        (((s * (s - 1) : ℕ) : RingX n q) * total q i g * total q j g * g ^ (s - 2) * H r k l) •
          E4 n q i j k l) = termV g s r := rfl
    have hVI : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        ((s : RingX n q) * total q i (total q j g) * g ^ (s - 1) * H r k l) •
          E4 n q i j k l) = termVI g s r := rfl
    have hIII : (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        nextT q i (nextT q j ((g ^ s * H r k l) • E4 n q i j k l))) = termIII g s r := rfl
    rw [hswap, hIII, hV, hVI, hIV]
    abel
  rw [hM, hQ]
  abel

end PowerExpansion

/-! ### 4. Normal / Tangential Frame Algebra `(i₀, A, C, E2f, E4f, Uf, Hf, X3f, X4f)` -/

section FrameAlgebra

variable {n q : ℕ} (g : RingX n q) (i₀ : Fin n)

/-- Normal derivative scalar `α = D_{i₀} g`. -/
def alphaG : RingX n q := total q i₀ g

/-- Frame transition matrix `A k i`: row `i₀` is `e_{i₀}`, row `a ≠ i₀` is `α e_a - (D_a g) e_{i₀}`. -/
def frameA (k i : Fin n) : RingX n q :=
  if k = i₀ then (if i = i₀ then 1 else 0)
  else (if i = k then alphaG g i₀ else if i = i₀ then -(total q k g) else 0)

/-- Inverse-up-to-`α` matrix `C i k`: col `i₀` is `∇ g`, col `a ≠ i₀` is `e_a`. -/
def frameC (i k : Fin n) : RingX n q :=
  if k = i₀ then total q i g else if i = k then 1 else 0

lemma frameC_mul_frameA (i j : Fin n) :
    (∑ k : Fin n, frameC g i₀ i k * frameA g i₀ k j) = if i = j then alphaG g i₀ else 0 := by
  by_cases hi : i = i₀
  · rw [hi]
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
    · by_cases hj : i₀ = j
      · rw [hj]; simp [frameC, frameA, alphaG]
      · simp [frameC, frameA, hj, Ne.symm hj]
    · intro k _ hk; simp [frameC, hk, Ne.symm hk]
  · have hsum : (∑ k : Fin n, frameC g i₀ i k * frameA g i₀ k j) =
        frameC g i₀ i i₀ * frameA g i₀ i₀ j + frameC g i₀ i i * frameA g i₀ i j := by
      have hsub : ∀ k : Fin n, k ≠ i₀ → k ≠ i → frameC g i₀ i k * frameA g i₀ k j = 0 := by
        intro k hk0 hki; simp [frameC, hk0, Ne.symm hki]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)]
      intro k hk hki
      exact hsub k (Finset.mem_erase.mp hk).1 hki
    rw [hsum]
    by_cases hj0 : j = i₀
    · rw [hj0]; simp [frameC, frameA, hi, Ne.symm hi]
    · by_cases hji : j = i
      · rw [hji]; simp [frameC, frameA, hi]
      · simp [frameC, frameA, hi, hj0, hji, Ne.symm hji]

lemma frameA_mul_frameC (k l : Fin n) :
    (∑ i : Fin n, frameA g i₀ k i * frameC g i₀ i l) = if k = l then alphaG g i₀ else 0 := by
  by_cases hk : k = i₀
  · rw [hk]
    rw [Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
    · by_cases hl : i₀ = l
      · rw [hl]; simp [frameA, frameC, alphaG]
      · simp [frameA, frameC, hl, Ne.symm hl]
    · intro i _ hi; simp [frameA, hi]
  · have hsum : (∑ i : Fin n, frameA g i₀ k i * frameC g i₀ i l) =
        frameA g i₀ k i₀ * frameC g i₀ i₀ l + frameA g i₀ k k * frameC g i₀ k l := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      congr 1
      rw [Finset.sum_eq_single_of_mem k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ _⟩)]
      intro i hi hik
      have hi0 : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [frameA, hk, hik, hi0]
    rw [hsum]
    by_cases hl0 : l = i₀
    · rw [hl0]
      simp [frameA, frameC, hk, Ne.symm hk, alphaG]
      ring
    · by_cases hlk : k = l
      · rw [hlk]
        simp [frameA, frameC, hl0, Ne.symm hl0]
      · simp [frameA, frameC, hk, Ne.symm hk, hl0, Ne.symm hl0, hlk]

/-- Frame-transformed metric density rows `E2f k l`. -/
def E2f (k l : Fin n) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, (frameC g i₀ i k * frameC g i₀ j l) • E2 n q i j

/-- Frame-transformed quartic density rows `E4f k l r' s'`. -/
def E4f (k l r' s' : Fin n) : RowT n q (Slot2 n) :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
    (frameC g i₀ i k * frameC g i₀ j l * frameC g i₀ p' r' * frameC g i₀ q' s') • E4 n q i j p' q'

/-- Frame-transformed jet columns `Uf`, `Hf`, `X3f`, `X4f`. -/
def Uf (r : Fin q) (k : Fin n) : RingX n q :=
  ∑ i : Fin n, frameA g i₀ k i * U r i

def Hf (r : Fin q) (k l : Fin n) : RingX n q :=
  ∑ i : Fin n, ∑ j : Fin n, frameA g i₀ k i * frameA g i₀ l j * H r i j

def X3f (r : Fin q) (k l m : Fin n) : RingX n q :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
    frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ m t * X3 r i j t

def X4f (r : Fin q) (k l m s : Fin n) : RingX n q :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
    frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ m t * frameA g i₀ s u * X4 r i j t u

lemma E2f_symm (k l : Fin n) : E2f g i₀ k l = E2f g i₀ l k := by
  unfold E2f
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [E2_symm i j, mul_comm]

lemma E4f_perm (K : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    E4f g i₀ (K (σ 0)) (K (σ 1)) (K (σ 2)) (K (σ 3)) = E4f g i₀ (K 0) (K 1) (K 2) (K 3) := by
  unfold E4f
  let e : (Fin 4 → Fin n) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) :=
    { toFun := fun J => ((J 0, J 1), (J 2, J 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun J => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hrew (L : Fin 4 → Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
        (frameC g i₀ i (L 0) * frameC g i₀ j (L 1) * frameC g i₀ p' (L 2) * frameC g i₀ q' (L 3)) •
          E4 n q i j p' q') =
      ∑ J : Fin 4 → Fin n, (∏ t : Fin 4, frameC g i₀ (J t) (L t)) •
        E4 n q (J 0) (J 1) (J 2) (J 3) := by
    have hprod : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        (frameC g i₀ p.1.1 (L 0) * frameC g i₀ p.1.2 (L 1) *
          frameC g i₀ p.2.1 (L 2) * frameC g i₀ p.2.2 (L 3)) • E4 n q p.1.1 p.1.2 p.2.1 p.2.2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ p' : Fin n, ∑ q' : Fin n,
          (frameC g i₀ i (L 0) * frameC g i₀ j (L 1) * frameC g i₀ p' (L 2) * frameC g i₀ q' (L 3)) •
            E4 n q i j p' q' := by
      simp only [Fintype.sum_prod_type]
    rw [← hprod]
    exact (Fintype.sum_equiv e _ _ fun J => by
      simp only [e, Equiv.coe_fn_mk]; congr 1; simp [Fin.prod_univ_four, mul_assoc]).symm
  refine (hrew (K ∘ σ)).trans (Eq.trans ?_ (hrew K).symm)
  let act : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun J => J ∘ σ
      invFun := fun J => J ∘ σ.symm
      left_inv := fun J => by ext t; simp
      right_inv := fun J => by ext t; simp }
  refine Fintype.sum_equiv act.symm _ _ fun J => ?_
  have hE : E4 n q ((J ∘ σ.symm) 0) ((J ∘ σ.symm) 1) ((J ∘ σ.symm) 2) ((J ∘ σ.symm) 3) =
      E4 n q (J 0) (J 1) (J 2) (J 3) := E4_perm J σ.symm
  dsimp only [act, Equiv.coe_fn_symm_mk, Function.comp_apply] at hE ⊢
  rw [hE]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun t => by simp

lemma Hf_symm (r : Fin q) (k l : Fin n) : Hf g i₀ r k l = Hf g i₀ r l k := by
  unfold Hf
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [H_symm r i j]; ring

lemma X3f_symm_12 (r : Fin q) (k l m : Fin n) : X3f g i₀ r k l m = X3f g i₀ r l k m := by
  unfold X3f
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun t _ => ?_
  rw [X3_symm_12 r i j t]; ring

lemma X3f_symm_23 (r : Fin q) (k l m : Fin n) : X3f g i₀ r k l m = X3f g i₀ r k m l := by
  unfold X3f
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun t _ => ?_
  rw [X3_symm_23 r i j t]; ring

lemma X4f_perm (r : Fin q) (K : Fin 4 → Fin n) (σ : Equiv.Perm (Fin 4)) :
    X4f g i₀ r (K (σ 0)) (K (σ 1)) (K (σ 2)) (K (σ 3)) = X4f g i₀ r (K 0) (K 1) (K 2) (K 3) := by
  unfold X4f
  let e : (Fin 4 → Fin n) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) :=
    { toFun := fun J => ((J 0, J 1), (J 2, J 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun J => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  have hrew (L : Fin 4 → Fin n) :
      (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
        frameA g i₀ (L 0) i * frameA g i₀ (L 1) j * frameA g i₀ (L 2) t * frameA g i₀ (L 3) u *
          X4 r i j t u) =
      ∑ J : Fin 4 → Fin n, (∏ m : Fin 4, frameA g i₀ (L m) (J m)) *
        X4 r (J 0) (J 1) (J 2) (J 3) := by
    have hprod : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        frameA g i₀ (L 0) p.1.1 * frameA g i₀ (L 1) p.1.2 *
          frameA g i₀ (L 2) p.2.1 * frameA g i₀ (L 3) p.2.2 * X4 r p.1.1 p.1.2 p.2.1 p.2.2) =
        ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
          frameA g i₀ (L 0) i * frameA g i₀ (L 1) j * frameA g i₀ (L 2) t * frameA g i₀ (L 3) u *
            X4 r i j t u := by
      simp only [Fintype.sum_prod_type]
    rw [← hprod]
    exact (Fintype.sum_equiv e _ _ fun J => by
      simp only [e, Equiv.coe_fn_mk]; congr 1; simp [Fin.prod_univ_four, mul_assoc]).symm
  refine (hrew (K ∘ σ)).trans (Eq.trans ?_ (hrew K).symm)
  let act : (Fin 4 → Fin n) ≃ (Fin 4 → Fin n) :=
    { toFun := fun J => J ∘ σ
      invFun := fun J => J ∘ σ.symm
      left_inv := fun J => by ext t; simp
      right_inv := fun J => by ext t; simp }
  refine Fintype.sum_equiv act.symm _ _ fun J => ?_
  have hX : X4 r ((J ∘ σ.symm) 0) ((J ∘ σ.symm) 1) ((J ∘ σ.symm) 2) ((J ∘ σ.symm) 3) =
      X4 r (J 0) (J 1) (J 2) (J 3) := X4_perm r J σ.symm
  dsimp only [act, Equiv.coe_fn_symm_mk, Function.comp_apply] at hX ⊢
  rw [hX]
  congr 1
  exact Fintype.prod_equiv σ _ _ fun m => by simp

/-- Inverse formulas recovering `U, H, X3, X4, E2, E4` from their frame versions up to powers of `α`. -/
lemma alpha_mul_U (r : Fin q) (j : Fin n) :
    alphaG g i₀ * U r j = ∑ l : Fin n, frameC g i₀ j l * Uf g i₀ r l := by
  unfold Uf
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  have h (i : Fin n) : (∑ l : Fin n, frameC g i₀ j l * frameA g i₀ l i * U r i) =
      (if j = i then alphaG g i₀ else 0) * U r i := by
    rw [← Finset.sum_mul, frameC_mul_frameA]
  simp_rw [h, ite_mul, zero_mul]
  simp

lemma alpha2_mul_H (r : Fin q) (p' q' : Fin n) :
    alphaG g i₀ ^ 2 * H r p' q' =
      ∑ r' : Fin n, ∑ s' : Fin n, frameC g i₀ p' r' * frameC g i₀ q' s' * Hf g i₀ r r' s' := by
  unfold Hf
  simp_rw [Finset.mul_sum]
  have hswap : (∑ r' : Fin n, ∑ s' : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      frameC g i₀ p' r' * frameC g i₀ q' s' * (frameA g i₀ r' i * frameA g i₀ s' j * H r i j)) =
      ∑ i : Fin n, ∑ j : Fin n,
        ((∑ r' : Fin n, frameC g i₀ p' r' * frameA g i₀ r' i) *
         (∑ s' : Fin n, frameC g i₀ q' s' * frameA g i₀ s' j)) * H r i j := by
    conv_lhs =>
      arg 2; ext r'; rw [Finset.sum_comm]
      arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s' _ => by ring
  rw [hswap]
  simp_rw [frameC_mul_frameA]
  simp [pow_two]

lemma alpha3_mul_X3 (r : Fin q) (a b c : Fin n) :
    alphaG g i₀ ^ 3 * X3 r a b c =
      ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
        frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c m * X3f g i₀ r k l m := by
  unfold X3f
  let e3 : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
    { toFun := fun J => (J 0, J 1, J 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun J => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let I : Fin 3 → Fin n := ![a, b, c]
  have hRHS : (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
      frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c m *
        ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
          frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ m t * X3 r i j t) =
      ∑ K : Fin 3 → Fin n, ∑ J : Fin 3 → Fin n,
        (∏ u : Fin 3, frameC g i₀ (I u) (K u) * frameA g i₀ (K u) (J u)) *
          X3 r (J 0) (J 1) (J 2) := by
    have hinner (K : Fin 3 → Fin n) :
        frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) *
          (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
            frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) t * X3 r i j t) =
        ∑ J : Fin 3 → Fin n,
          (∏ u : Fin 3, frameC g i₀ (I u) (K u) * frameA g i₀ (K u) (J u)) *
            X3 r (J 0) (J 1) (J 2) := by
      have hprod : (∑ p : Fin n × Fin n × Fin n,
          frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) *
            (frameA g i₀ (K 0) p.1 * frameA g i₀ (K 1) p.2.1 * frameA g i₀ (K 2) p.2.2 *
              X3 r p.1 p.2.1 p.2.2)) =
          frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) *
            (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
              frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) t * X3 r i j t) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
      rw [← hprod]
      exact (Fintype.sum_equiv e3 _ _ fun J => by
        simp only [e3, I, Equiv.coe_fn_mk, Fin.prod_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring).symm
    have houter : (∑ p : Fin n × Fin n × Fin n,
        frameC g i₀ a p.1 * frameC g i₀ b p.2.1 * frameC g i₀ c p.2.2 *
          ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
            frameA g i₀ p.1 i * frameA g i₀ p.2.1 j * frameA g i₀ p.2.2 t * X3 r i j t) =
        ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
          frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c m *
            ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n,
              frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ m t * X3 r i j t := by
      simp only [Fintype.sum_prod_type]
    rw [← houter]
    exact (Fintype.sum_equiv e3 _ _ fun K => (hinner K).symm).symm
  rw [hRHS, Finset.sum_comm]
  have hprod_sum (J : Fin 3 → Fin n) :
      (∑ K : Fin 3 → Fin n, ∏ u : Fin 3, frameC g i₀ (I u) (K u) * frameA g i₀ (K u) (J u)) =
        ∏ u : Fin 3, if I u = J u then alphaG g i₀ else 0 := by
    rw [← Fintype.prod_sum (fun u k => frameC g i₀ (I u) k * frameA g i₀ k (J u))]
    refine Finset.prod_congr rfl fun u _ => frameC_mul_frameA g i₀ (I u) (J u)
  simp_rw [← Finset.sum_mul, hprod_sum]
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _)]
  · simp [I, pow_succ]
  · intro J _ hJI
    have hex : ∃ u : Fin 3, I u ≠ J u := by
      by_contra hall; push Not at hall; exact hJI (funext fun u => (hall u).symm)
    obtain ⟨u, hu⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu]), zero_mul]

lemma alpha4_mul_X4 (r : Fin q) (a b c d : Fin n) :
    alphaG g i₀ ^ 4 * X4 r a b c d =
      ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, ∑ s : Fin n,
        frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c m * frameC g i₀ d s *
          X4f g i₀ r k l m s := by
  unfold X4f
  let e4 : (Fin 4 → Fin n) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) :=
    { toFun := fun J => ((J 0, J 1), (J 2, J 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun J => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let I : Fin 4 → Fin n := ![a, b, c, d]
  have hRHS : (∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, ∑ s : Fin n,
      frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c m * frameC g i₀ d s *
        ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
          frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ m t * frameA g i₀ s u * X4 r i j t u) =
      ∑ K : Fin 4 → Fin n, ∑ J : Fin 4 → Fin n,
        (∏ v : Fin 4, frameC g i₀ (I v) (K v) * frameA g i₀ (K v) (J v)) *
          X4 r (J 0) (J 1) (J 2) (J 3) := by
    have hinner (K : Fin 4 → Fin n) :
        frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) * frameC g i₀ d (K 3) *
          (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
            frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) t * frameA g i₀ (K 3) u *
              X4 r i j t u) =
        ∑ J : Fin 4 → Fin n,
          (∏ v : Fin 4, frameC g i₀ (I v) (K v) * frameA g i₀ (K v) (J v)) *
            X4 r (J 0) (J 1) (J 2) (J 3) := by
      have hprod : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
          frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) * frameC g i₀ d (K 3) *
            (frameA g i₀ (K 0) p.1.1 * frameA g i₀ (K 1) p.1.2 *
              frameA g i₀ (K 2) p.2.1 * frameA g i₀ (K 3) p.2.2 * X4 r p.1.1 p.1.2 p.2.1 p.2.2)) =
          frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) * frameC g i₀ d (K 3) *
            (∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
              frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) t * frameA g i₀ (K 3) u *
                X4 r i j t u) := by
        simp only [Fintype.sum_prod_type, Finset.mul_sum]
      rw [← hprod]
      exact (Fintype.sum_equiv e4 _ _ fun J => by
        simp only [e4, I, Equiv.coe_fn_mk, Fin.prod_univ_four, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]; ring).symm
    have houter : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        frameC g i₀ a p.1.1 * frameC g i₀ b p.1.2 * frameC g i₀ c p.2.1 * frameC g i₀ d p.2.2 *
          ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
            frameA g i₀ p.1.1 i * frameA g i₀ p.1.2 j * frameA g i₀ p.2.1 t * frameA g i₀ p.2.2 u *
              X4 r i j t u) =
        ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n, ∑ s : Fin n,
          frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c m * frameC g i₀ d s *
            ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin n, ∑ u : Fin n,
              frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ m t * frameA g i₀ s u *
                X4 r i j t u := by
      simp only [Fintype.sum_prod_type]
    rw [← houter]
    exact (Fintype.sum_equiv e4 _ _ fun K => (hinner K).symm).symm
  rw [hRHS, Finset.sum_comm]
  have hprod_sum (J : Fin 4 → Fin n) :
      (∑ K : Fin 4 → Fin n, ∏ v : Fin 4, frameC g i₀ (I v) (K v) * frameA g i₀ (K v) (J v)) =
        ∏ v : Fin 4, if I v = J v then alphaG g i₀ else 0 := by
    rw [← Fintype.prod_sum (fun v k => frameC g i₀ (I v) k * frameA g i₀ k (J v))]
    refine Finset.prod_congr rfl fun v _ => frameC_mul_frameA g i₀ (I v) (J v)
  simp_rw [← Finset.sum_mul, hprod_sum]
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _)]
  · simp [I, pow_succ]
  · intro J _ hJI
    have hex : ∃ v : Fin 4, I v ≠ J v := by
      by_contra hall; push Not at hall; exact hJI (funext fun v => (hall v).symm)
    obtain ⟨v, hv⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv]), zero_mul]

lemma alpha2_smul_E2 (i j : Fin n) :
    alphaG g i₀ ^ 2 • E2 n q i j =
      ∑ k : Fin n, ∑ l : Fin n, (frameA g i₀ k i * frameA g i₀ l j) • E2f g i₀ k l := by
  unfold E2f
  simp_rw [Finset.smul_sum, ← mul_smul]
  have hswap : (∑ k : Fin n, ∑ l : Fin n, ∑ a : Fin n, ∑ b : Fin n,
      (frameA g i₀ k i * frameA g i₀ l j * (frameC g i₀ a k * frameC g i₀ b l)) • E2 n q a b) =
      ∑ a : Fin n, ∑ b : Fin n,
        ((∑ k : Fin n, frameC g i₀ a k * frameA g i₀ k i) *
         (∑ l : Fin n, frameC g i₀ b l * frameA g i₀ l j)) • E2 n q a b := by
    conv_lhs =>
      arg 2; ext k; rw [Finset.sum_comm]
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1; ring
  rw [hswap]
  simp_rw [frameC_mul_frameA]
  simp [pow_two]

lemma alpha4_smul_E4 (i j p' q' : Fin n) :
    alphaG g i₀ ^ 4 • E4 n q i j p' q' =
      ∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        (frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ r' p' * frameA g i₀ s' q') •
          E4f g i₀ k l r' s' := by
  unfold E4f
  let e : (Fin 4 → Fin n) ≃ ((Fin n × Fin n) × (Fin n × Fin n)) :=
    { toFun := fun J => ((J 0, J 1), (J 2, J 3))
      invFun := fun p => ![p.1.1, p.1.2, p.2.1, p.2.2]
      left_inv := fun J => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
  let I : Fin 4 → Fin n := ![i, j, p', q']
  have hRHS : (∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
      (frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ r' p' * frameA g i₀ s' q') •
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c r' * frameC g i₀ d s') •
            E4 n q a b c d) =
      ∑ K : Fin 4 → Fin n, ∑ A : Fin 4 → Fin n,
        (∏ t : Fin 4, frameC g i₀ (A t) (K t) * frameA g i₀ (K t) (I t)) •
          E4 n q (A 0) (A 1) (A 2) (A 3) := by
    have h1 (K : Fin 4 → Fin n) :
        (frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) p' * frameA g i₀ (K 3) q') •
          (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) * frameC g i₀ d (K 3)) •
              E4 n q a b c d) =
        ∑ A : Fin 4 → Fin n,
          (∏ t : Fin 4, frameC g i₀ (A t) (K t) * frameA g i₀ (K t) (I t)) •
            E4 n q (A 0) (A 1) (A 2) (A 3) := by
      have hprod : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
          (frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) p' * frameA g i₀ (K 3) q' *
            (frameC g i₀ p.1.1 (K 0) * frameC g i₀ p.1.2 (K 1) *
              frameC g i₀ p.2.1 (K 2) * frameC g i₀ p.2.2 (K 3))) •
            E4 n q p.1.1 p.1.2 p.2.1 p.2.2) =
          (frameA g i₀ (K 0) i * frameA g i₀ (K 1) j * frameA g i₀ (K 2) p' * frameA g i₀ (K 3) q') •
            (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              (frameC g i₀ a (K 0) * frameC g i₀ b (K 1) * frameC g i₀ c (K 2) * frameC g i₀ d (K 3)) •
                E4 n q a b c d) := by
        simp only [Fintype.sum_prod_type, Finset.smul_sum, ← mul_smul]
      rw [← hprod]
      exact (Fintype.sum_equiv e _ _ fun A => by
        simp only [e, I, Equiv.coe_fn_mk]; congr 1
        simp only [Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        ring).symm
    have houter : (∑ p : (Fin n × Fin n) × (Fin n × Fin n),
        (frameA g i₀ p.1.1 i * frameA g i₀ p.1.2 j * frameA g i₀ p.2.1 p' * frameA g i₀ p.2.2 q') •
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (frameC g i₀ a p.1.1 * frameC g i₀ b p.1.2 * frameC g i₀ c p.2.1 * frameC g i₀ d p.2.2) •
              E4 n q a b c d) =
        ∑ k : Fin n, ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          (frameA g i₀ k i * frameA g i₀ l j * frameA g i₀ r' p' * frameA g i₀ s' q') •
            ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              (frameC g i₀ a k * frameC g i₀ b l * frameC g i₀ c r' * frameC g i₀ d s') •
                E4 n q a b c d := by
      simp only [Fintype.sum_prod_type]
    rw [← houter]
    exact (Fintype.sum_equiv e _ _ fun K => (h1 K).symm).symm
  rw [hRHS, Finset.sum_comm]
  have hinner (A : Fin 4 → Fin n) :
      (∑ K : Fin 4 → Fin n, (∏ t : Fin 4, frameC g i₀ (A t) (K t) * frameA g i₀ (K t) (I t))) =
        ∏ t : Fin 4, if A t = I t then alphaG g i₀ else 0 := by
    rw [← Fintype.prod_sum (fun t k => frameC g i₀ (A t) k * frameA g i₀ k (I t))]
    refine Finset.prod_congr rfl fun t _ => frameC_mul_frameA g i₀ (A t) (I t)
  simp_rw [← Finset.sum_smul, hinner]
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _)]
  · simp [I, pow_succ]
  · intro A _ hAI
    have hex : ∃ t : Fin 4, A t ≠ I t := by
      by_contra hall; push Not at hall; exact hAI (funext hall)
    obtain ⟨t, ht⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (by simp [ht]), zero_smul]

/-- Recovering single-contraction `∑ i, D_i g • E4 i j p' q'` from `E4f i₀ l r' s'`. -/
lemma alpha3_smul_contract1_E4 (j p' q' : Fin n) :
    alphaG g i₀ ^ 3 • (∑ i : Fin n, total q i g • E4 n q i j p' q') =
      ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
        (frameA g i₀ l j * frameA g i₀ r' p' * frameA g i₀ s' q') • E4f g i₀ i₀ l r' s' := by
  unfold E4f
  let e3 : (Fin 3 → Fin n) ≃ (Fin n × Fin n × Fin n) :=
    { toFun := fun J => (J 0, J 1, J 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun J => by ext t; fin_cases t <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  let I : Fin 3 → Fin n := ![j, p', q']
  have hRHS : (∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
      (frameA g i₀ l j * frameA g i₀ r' p' * frameA g i₀ s' q') •
        ∑ i : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
          (frameC g i₀ i i₀ * frameC g i₀ b l * frameC g i₀ c r' * frameC g i₀ d s') •
            E4 n q i b c d) =
      ∑ i : Fin n, ∑ B : Fin 3 → Fin n, ∑ K : Fin 3 → Fin n,
        (total q i g * ∏ u : Fin 3, frameC g i₀ (B u) (K u) * frameA g i₀ (K u) (I u)) •
          E4 n q i (B 0) (B 1) (B 2) := by
    have h1 (K : Fin 3 → Fin n) :
        (frameA g i₀ (K 0) j * frameA g i₀ (K 1) p' * frameA g i₀ (K 2) q') •
          (∑ i : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (frameC g i₀ i i₀ * frameC g i₀ b (K 0) * frameC g i₀ c (K 1) * frameC g i₀ d (K 2)) •
              E4 n q i b c d) =
        ∑ i : Fin n, ∑ B : Fin 3 → Fin n,
          (total q i g * ∏ u : Fin 3, frameC g i₀ (B u) (K u) * frameA g i₀ (K u) (I u)) •
            E4 n q i (B 0) (B 1) (B 2) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hprod : (∑ p : Fin n × Fin n × Fin n,
          (frameA g i₀ (K 0) j * frameA g i₀ (K 1) p' * frameA g i₀ (K 2) q' *
            (frameC g i₀ i i₀ * frameC g i₀ p.1 (K 0) * frameC g i₀ p.2.1 (K 1) * frameC g i₀ p.2.2 (K 2))) •
            E4 n q i p.1 p.2.1 p.2.2) =
          (frameA g i₀ (K 0) j * frameA g i₀ (K 1) p' * frameA g i₀ (K 2) q') •
            ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              (frameC g i₀ i i₀ * frameC g i₀ b (K 0) * frameC g i₀ c (K 1) * frameC g i₀ d (K 2)) •
                E4 n q i b c d := by
        simp only [Fintype.sum_prod_type, Finset.smul_sum, ← mul_smul]
      rw [← hprod]
      exact (Fintype.sum_equiv e3 _ _ fun B => by
        simp only [e3, I, Equiv.coe_fn_mk]; congr 1
        simp only [frameC, ↓reduceIte, Fin.prod_univ_three, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]
        ring).symm
    have houter : (∑ p : Fin n × Fin n × Fin n,
        (frameA g i₀ p.1 j * frameA g i₀ p.2.1 p' * frameA g i₀ p.2.2 q') •
          ∑ i : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
            (frameC g i₀ i i₀ * frameC g i₀ b p.1 * frameC g i₀ c p.2.1 * frameC g i₀ d p.2.2) •
              E4 n q i b c d) =
        ∑ l : Fin n, ∑ r' : Fin n, ∑ s' : Fin n,
          (frameA g i₀ l j * frameA g i₀ r' p' * frameA g i₀ s' q') •
            ∑ i : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n,
              (frameC g i₀ i i₀ * frameC g i₀ b l * frameC g i₀ c r' * frameC g i₀ d s') •
                E4 n q i b c d := by
      simp only [Fintype.sum_prod_type]
    rw [← houter, (Fintype.sum_equiv e3 _ _ fun K => (h1 K).symm).symm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hRHS, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hinner (B : Fin 3 → Fin n) :
      (∑ K : Fin 3 → Fin n,
        total q i g * ∏ u : Fin 3, frameC g i₀ (B u) (K u) * frameA g i₀ (K u) (I u)) =
      total q i g * ∏ u : Fin 3, if B u = I u then alphaG g i₀ else 0 := by
    rw [← Finset.mul_sum, ← Fintype.prod_sum (fun u k => frameC g i₀ (B u) k * frameA g i₀ k (I u))]
    congr 1
    refine Finset.prod_congr rfl fun u _ => frameC_mul_frameA g i₀ (B u) (I u)
  simp_rw [← Finset.sum_smul, hinner]
  rw [Finset.sum_eq_single_of_mem I (Finset.mem_univ _)]
  · simp only [I, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_smul]
    rw [smul_comm]
  · intro B _ hBI
    have hex : ∃ u : Fin 3, B u ≠ I u := by
      by_contra hall; push Not at hall; exact hBI (funext hall)
    obtain ⟨u, hu⟩ := hex
    rw [Finset.prod_eq_zero (Finset.mem_univ u) (by simp [hu]), mul_zero, zero_smul]

end FrameAlgebra

end HigherOrderPDE.HigherIsometric.AllDimensions
end
