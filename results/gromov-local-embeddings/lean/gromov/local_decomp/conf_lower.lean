module

public import gromov.local_decomp.statement
public import gromov.lower

@[expose] public section

/-!
Sharp lower bound (`q ≥ n * (n + 1) / 2`) for conformal infinitesimal invertibility:
no smooth map `X : O → ℝ^q` on any nonempty open set `O ⊆ ℝ^n` (`n > 0`) admits a
finite-order linear differential right inverse `(V, σ) = R(h)` for the conformal
linearized operator `L_X(V) - 2 σ Φ(X) = h` when `q < n * (n + 1) / 2`.

Uses `Gromov.Jets.extra_copy` and `Gromov.box_gap` on `S = Option (Fin q)` (`q + 1`
unknowns: `(V_0, ..., V_{q-1}, σ)`) and `T = SymSlot n` (`s_n` equations). Zero
immersion or genericity assumptions are required.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Metric Set Topology Gromov Gromov.Jets Gromov.Jets.RealChart
open Gromov.Targets Gromov.Nash

namespace Gromov.LocalDecomp.ConfLower

-- ============================================================================
-- Section 1: Chartwise Conformal Differential Right Inverse & Sharp Lower Bound
-- ============================================================================

/-- Existence of a finite-order smooth linear differential right inverse `(R, Rσ)`
for the conformal linearized metric operator `conformalLinearChart` on `O`. -/
def HasConformalInverse {n q : ℕ} {O : Set (Space n)} (p : O)
    (X : Fin q → O → ℝ) : Prop :=
  ∃ (R : Fin q → List (Term p)) (Rσ : List (Term p)),
    ∀ h : SymSlot n → O → ℝ, (∀ t, Smooth p (h t)) → ∀ x i j,
      conformalLinearChart p X (fun r => row p (R r) h) (row p Rσ h) x i j =
        h (Sym2.mk i j) x

/-- Pointwise conformal variation on formal jets `Z : Jet n (Option (Fin q)) ℝ`,
where `some r` stores the variation `V_r` and `none` stores the conformal weight `σ`. -/
def confVariation {n q : ℕ} (X : Jet n (Fin q) ℝ) (Z : Jet n (Option (Fin q)) ℝ)
    (i j : Fin n) : ℝ :=
  (∑ r : Fin q, (X r (unitMI i) * Z (some r) (unitMI j) +
                 X r (unitMI j) * Z (some r) (unitMI i))) -
    2 * Z none 0 * ∑ r : Fin q, X r (unitMI i) * X r (unitMI j)

lemma smooth_const_real {n : ℕ} {O : Set (Space n)} {p : O} (c : ℝ) :
    Smooth p (fun _ : O => c) :=
  fun _ => contDiffAt_const

lemma smooth_add_real {n : ℕ} {O : Set (Space n)} {p : O} {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) : Smooth p (fun x => f x + g x) :=
  fun x => (hf x).add (hg x)

lemma smooth_mul_real {n : ℕ} {O : Set (Space n)} {p : O} {f g : O → ℝ}
    (hf : Smooth p f) (hg : Smooth p g) : Smooth p (fun x => f x * g x) :=
  fun x => (hf x).mul (hg x)

lemma smooth_sum_real {n : ℕ} {O : Set (Space n)} {p : O} {ι : Type*}
    (s : Finset ι) (f : ι → O → ℝ) (hf : ∀ i ∈ s, Smooth p (f i)) :
    Smooth p (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smooth_const_real (0 : ℝ)
  | @insert a s ha ih =>
    have heq : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [heq]
    exact smooth_add_real (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Build a `Formula (calculus p) (Option (Fin q))` realizing `confVariation`
for `(i, j)` along a smooth map `X : Fin q → O → ℝ`. -/
lemma confMetric_row {n q : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r)) (i j : Fin n) :
    ∃ F : Formula (calculus p) (Option (Fin q)), ∀ (x : O) (z : Jet n (Option (Fin q)) ℝ),
      F.value x z = confVariation (liftAll p X x) z i j := by
  have hX_hol : Holonomic (calculus p) (liftAll p X) := lift_holonomic hO hX
  have hsum : ∀ s : Finset (Fin q), ∃ P : Formula (calculus p) (Option (Fin q)),
      ∀ (x : O) (z : Jet n (Option (Fin q)) ℝ),
        P.value x z = ∑ r ∈ s, (liftAll p X x r (unitMI i) * z (some r) (unitMI j) +
                                liftAll p X x r (unitMI j) * z (some r) (unitMI i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨.zero, by simp [Formula.value]⟩
    | @insert r s hr ih =>
      obtain ⟨P, hP⟩ := ih
      refine ⟨.add (.add (.term (some r) (unitMI j) _ (coefficient_field hX_hol r i))
          (.term (some r) (unitMI i) _ (coefficient_field hX_hol r j))) P, ?_⟩
      intro x z
      rw [Finset.sum_insert hr, ← hP]
      simp [Formula.value, delta]
  obtain ⟨P, hP⟩ := hsum Finset.univ
  let g : O → ℝ := fun x => -2 * ∑ r : Fin q, partialD p i (X r) x * partialD p j (X r) x
  have hg : Smooth p g :=
    smooth_mul_real (smooth_const_real (-2))
      (smooth_sum_real Finset.univ _ fun r _ =>
        smooth_mul_real ((hX r).partial hO i) ((hX r).partial hO j))
  refine ⟨.add P (.term none 0 (lift p g) (lift_regular hg hO)), ?_⟩
  intro x z
  simp only [Formula.value, hP, lift_zero hg hO, confVariation, g]
  have ex (r : Fin q) (l : Fin n) :
      liftAll p X x r (unitMI l) = partialD p l (X r) x := lift_first hO (hX r) l x
  simp only [ex]
  ring

/-- Build the full prolonged conformal linearized operator `D : Op n O (Option (Fin q)) (SymSlot n) ℝ`. -/
lemma confMetric_system {n q : ℕ} {O : Set (Space n)} (hO : IsOpen O) (p : O)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r)) :
    ∃ d : SymSlot n → Formula (calculus p) (Option (Fin q)),
      ∀ (x : O) (z : Jet n (Option (Fin q)) ℝ) (i j : Fin n),
        Formula.system d x z (Sym2.mk i j) 0 = confVariation (liftAll p X x) z i j := by
  have hex : ∀ t : SymSlot n, ∃ F : Formula (calculus p) (Option (Fin q)),
      ∀ x z, F.value x z = confVariation (liftAll p X x) z t.out.1 t.out.2 :=
    fun t => confMetric_row hO p X hX t.out.1 t.out.2
  choose d hd using hex
  refine ⟨d, fun x z i j => ?_⟩
  rw [Formula.system_value, hd]
  have h := Sym2.mk_fst_out_snd_out (Sym2.mk i j)
  rcases Sym2.eq_iff.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂]
    unfold confVariation
    congr 1
    · exact Finset.sum_congr rfl fun _ _ => add_comm _ _
    · congr 1
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Sharp necessary dimension for a conformal differential right inverse on a real open chart:
every smooth finite-order differential right inverse forces `n * (n + 1) / 2 ≤ q`.
Zero immersion or genericity assumptions are required. -/
theorem conformal_necessary_dimension {n q : ℕ} {O : Set (Space n)}
    (hO : IsOpen O) (p : O) (hn : 0 < n)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r))
    (hinv : HasConformalInverse p X) :
    n * (n + 1) / 2 ≤ q := by
  obtain ⟨R, Rσ, hright⟩ := hinv
  by_cases hq0 : q = 0
  · subst hq0
    let i0 : Fin n := ⟨0, hn⟩
    have h1 := hright (fun _ _ => (1 : ℝ)) (fun _ => smooth_const_real 1) p i0 i0
    simp only [conformalLinearChart, linearMetric, Finset.univ_eq_empty, Finset.sum_empty,
      mul_zero, sub_self] at h1
    norm_num at h1
  · have hqpos : 0 < q := Nat.pos_of_ne_zero hq0
    let r0 : Fin q := ⟨0, hqpos⟩
    have : Nonempty O := ⟨p⟩
    let E := frame hO p
    obtain ⟨d, hd⟩ := confMetric_system hO p X hX
    let D : Op n O (Option (Fin q)) (SymSlot n) ℝ := Formula.system d
    have hD : Prolonged (calculus p) D := Formula.system_prolonged E d
    let Rall : Option (Fin q) → Formula (calculus p) (SymSlot n)
      | some r => translate hO (R r)
      | none => translate hO Rσ
    let Rop : Op n O (SymSlot n) (Option (Fin q)) ℝ := Formula.system Rall
    have hR : Prolonged (calculus p) Rop := Formula.system_prolonged E Rall
    have hinv_op : ∀ x y, D x (Rop x y) = y := by
      have hP : Prolonged (calculus p) (fun x => LinearMap.id - (D x).comp (Rop x)) :=
        (hD.comp hR).complement
      have hzero := zero_on_tests E hP (by
        intro z hz x t
        refine Quot.inductionOn t ?_
        rintro ⟨i, j⟩
        change z x (Sym2.mk i j) 0 - D x (Rop x (z x)) (Sym2.mk i j) 0 = 0
        rw [hd x (Rop x (z x)) i j]
        let h : SymSlot n → O → ℝ := fun s y => z y s 0
        have hV (r : Fin q) (l : Fin n) :
            Rop x (z x) (some r) (unitMI l) = partialD p l (row p (R r) h) x := by
          have e := (hR.holonomic hz).deriv l (some r) 0 x
          simp only [Rop, Formula.system_value, zero_add] at e
          have heq : (fun y => (Rall (some r)).value y (z y)) = row p (R r) h :=
            funext (translate_row hO (R r) hz)
          rw [heq] at e
          exact e.symm
        have hσ : Rop x (z x) none 0 = row p Rσ h x := by
          simp only [Rop, Formula.system_value, Rall]
          exact translate_row hO Rσ hz x
        have ex (r : Fin q) (l : Fin n) :
            liftAll p X x r (unitMI l) = partialD p l (X r) x := lift_first hO (hX r) l x
        have hcv : confVariation (liftAll p X x) (Rop x (z x)) i j =
            conformalLinearChart p X (fun r => row p (R r) h) (row p Rσ h) x i j := by
          unfold confVariation conformalLinearChart linearMetric
          simp only [hV, hσ, ex]
        rw [hcv, hright h (fun s => hz.regular s 0) x i j, sub_self])
      intro x y
      exact (sub_eq_zero.mp (hzero x y)).symm
    have hloss : Loss D 1 := by
      refine hD.loss_of_value 1 ?_
      intro x z t h
      refine Quot.inductionOn t ?_
      rintro ⟨i, j⟩
      rw [hd x z i j]
      have hV (r : Fin q) (l : Fin n) : z (some r) (unitMI l) = 0 :=
        h (some r) _ (fun k => by unfold unitMI; split <;> omega)
      have hσ : z none 0 = 0 := h none 0 (fun _ => by simp)
      simp [confVariation, hV, hσ]
    have htrans : ∀ x, D x (spike (some r0) 0) = 0 := by
      refine hD.translation (some r0) ?_
      intro x t
      refine Quot.inductionOn t ?_
      rintro ⟨i, j⟩
      rw [hd x _ i j]
      have hne (l : Fin n) : unitMI l ≠ 0 :=
        fun h => (unitMI_pos l).ne (congrArg toLex h.symm)
      simp [confVariation, spike, hne]
    let k := (slots n + 1) * n * 1 + 1
    obtain ⟨f, hf⟩ := extra_copy hD hR hloss hinv_op (some r0) htrans k
    have bd := LinearMap.finrank_le_finrank_of_injective hf
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Box,
      Fintype.card_option, Fintype.card_fun, Fintype.card_fin, symSlot_card] at bd
    by_contra! hlt
    have hle : q + 1 ≤ slots n := hlt
    have eq := bd.trans (Nat.mul_le_mul_right ((k + 1) ^ n) hle)
    exact (not_le_of_gt (Gromov.box_gap (slots n) 1 n k (by unfold k; omega))) eq

/-- Lower half of conformal sharpness on any nonempty open chart:
below `s_n = n * (n + 1) / 2`, NO smooth map admits a conformal differential right inverse. -/
theorem conformal_impossible_below {n q : ℕ} {O : Set (Space n)}
    (hO : IsOpen O) (p : O) (hn : 0 < n) (hq : q < n * (n + 1) / 2)
    (X : Fin q → O → ℝ) (hX : ∀ r, Smooth p (X r)) :
    ¬ HasConformalInverse p X :=
  fun h => (not_le_of_gt hq) (conformal_necessary_dimension hO p hn X hX h)

-- ============================================================================
-- Section 2: Bridge from Global `ConformalInfinitesimal` on `R n` to Lower Bound
-- ============================================================================

/-- Subtype of the full Euclidean chart `Set.univ ⊆ Space n`. -/
abbrev UnivSpace (n : ℕ) := ↥(Set.univ : Set (Space n))

/-- Every continuous linear functional `L : Tower n b (Mat n) →L[ℝ] ℝ` applied to
`jet b h x` equals a finite linear combination of iterated directional partial derivatives
`iterD p l (h_sym s) x`. -/
lemma smooth_iterD_eq_iteratedFDeriv {n : ℕ} {p : UnivSpace n}
    {f : R n → ℝ} (hf : ContDiff ℝ ∞ f) (l : List (Fin n)) (x : R n) :
    iterD p l (fun y : UnivSpace n => f y.val) ⟨x, trivial⟩ =
      iteratedFDeriv ℝ l.length f x (fun a => basisVector (l.get a)) := by
  induction l generalizing x with
  | nil =>
    simp [iterD, iteratedFDeriv_zero_apply]
  | cons i l ih =>
    have hret : (fun w : R n => iterD p l (fun y : UnivSpace n => f y.val)
        (retract p w)) = fun w => iteratedFDeriv ℝ l.length f w (fun a => basisVector (l.get a)) := by
      funext w
      have hr : retract p w = ⟨w, trivial⟩ := by
        apply Subtype.ext; simp [retract]
      rw [hr]
      exact ih w
    change fderiv ℝ (fun w : R n => iterD p l (fun y : UnivSpace n => f y.val)
        (retract p w)) x (Pi.single i 1) = _
    rw [hret]
    have hsm : ContDiffAt ℝ ∞ (iteratedFDeriv ℝ l.length f) x :=
      (hf.iteratedFDeriv_right (by simp)).contDiffAt
    have hfd := (hsm.differentiableAt (by simp)).hasFDerivAt
    let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin l.length => R n) ℝ
        (fun a => basisVector (l.get a))
    have happ := ev.hasFDerivAt.comp x hfd
    change fderiv ℝ (ev ∘ iteratedFDeriv ℝ l.length f) x (Pi.single i 1) = _
    rw [happ.fderiv]
    change fderiv ℝ (iteratedFDeriv ℝ l.length f) x (Pi.single i 1) (fun a => basisVector (l.get a)) =
      iteratedFDeriv ℝ (l.length + 1) f x (fun a : Fin (l.length + 1) => basisVector ((i :: l).get a))
    rw [iteratedFDeriv_succ_apply_left]
    rfl

/-- Coordinate basis element of `Tower n b (Mat n)` with `1` at level `k`,
multi-direction `dirs : Fin k → Fin n`, and matrix entry `(i, j)`. -/
def towerBasisElem (n b : ℕ) (k : Fin (b + 1)) (dirs : Fin k.val → Fin n)
    (i j : Fin n) : Tower n b (Mat n) :=
  fun k' =>
    if hk : k = k' then
      hk ▸ ((ContinuousMultilinearMap.mkPiRing ℝ (Fin k.val)
        (fun a b' => if a = i ∧ b' = j then (1 : ℝ) else 0)).compContinuousLinearMap
        (fun m => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (dirs m)))
    else 0

lemma tower_expand_jet {n b : ℕ} (h : R n → Mat n) (x : R n) :
    jet b h x = ∑ k : Fin (b + 1), ∑ dirs : Fin k.val → Fin n, ∑ i : Fin n, ∑ j : Fin n,
      (iteratedFDeriv ℝ k.val h x (fun m => basisVector (dirs m)) i j) •
        towerBasisElem n b k dirs i j := by
  funext k'
  ext v a c
  simp only [Finset.sum_apply]
  rw [Finset.sum_eq_single k']
  · simp only [sum_apply, smul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      towerBasisElem, ↓reduceDIte, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.mkPiRing_apply, ContinuousLinearMap.proj_apply]
    have hv : ∀ m : Fin k'.val, v m = ∑ d : Fin n, v m d • basisVector d := fun m => by
      funext l; simp [basisVector, Finset.sum_apply, Pi.single_apply]
    have hml : iteratedFDeriv ℝ k'.val h x v =
        ∑ dirs : Fin k'.val → Fin n, (∏ m : Fin k'.val, v m (dirs m)) •
          iteratedFDeriv ℝ k'.val h x (fun m => basisVector (dirs m)) := by
      have h1 : iteratedFDeriv ℝ k'.val h x v =
          iteratedFDeriv ℝ k'.val h x (fun m => ∑ d : Fin n, v m d • basisVector d) := by
        congr 1; funext m; exact hv m
      rw [h1, ContinuousMultilinearMap.map_sum_finset]
      refine Finset.sum_congr rfl fun dirs _ => ?_
      rw [ContinuousMultilinearMap.map_smul_univ]
    rw [show jet b h x k' v a c = iteratedFDeriv ℝ k'.val h x v a c from rfl, hml]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun dirs _ => ?_
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single c]
      · simp [mul_comm]
      · intro j _ hjc; simp [Ne.symm hjc]
      · intro hc; exact (hc (Finset.mem_univ _)).elim
    · intro i _ hia; exact Finset.sum_eq_zero fun j _ => by simp [Ne.symm hia]
    · intro ha; exact (ha (Finset.mem_univ _)).elim
  · intro k _ hkk'
    simp [towerBasisElem, hkk']
  · intro hk'; exact (hk' (Finset.mem_univ _)).elim

lemma iteratedFDeriv_mat_entry {n : ℕ} {h : R n → Mat n} (hh : ContDiff ℝ ∞ h)
    (k : ℕ) (x : R n) (v : Fin k → R n) (i j : Fin n) :
    iteratedFDeriv ℝ k h x v i j = iteratedFDeriv ℝ k (fun y => h y i j) x v := by
  let ev : Mat n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => R n) i)
  have hev : (fun y => h y i j) = ev ∘ h := rfl
  rw [hev, ev.iteratedFDeriv_comp_left hh.contDiffAt (by simp)]
  rfl

/-- Converting a smooth linear jet-evaluation family `L : R n → (Tower n b (Mat n) →L[ℝ] ℝ)`
into an explicit `List (Term p)` on `O = Set.univ` (`p = ⟨0, trivial⟩`). -/
lemma rule_to_terms {n b : ℕ} (p : UnivSpace n)
    (L : R n → (Tower n b (Mat n) →L[ℝ] ℝ)) (hL : ContDiff ℝ ∞ L) :
    ∃ terms : List (Term p), ∀ (h : SymSlot n → UnivSpace n → ℝ),
      (∀ t, Smooth p (h t)) → ∀ x : UnivSpace n,
        row p terms h x =
          L x.val (jet b (fun y i j => h (Sym2.mk i j) ⟨y, trivial⟩) x.val) := by
  let I := (k : Fin (b + 1)) × (Fin k.val → Fin n) × Fin n × Fin n
  let mkTerm : I → Term p := fun ⟨k, dirs, i, j⟩ =>
    { coeff := fun y => L y.val (towerBasisElem n b k dirs i j)
      regular := fun y => by
        have hret : (fun w : R n => L (retract p w).val (towerBasisElem n b k dirs i j)) =
            fun w => L w (towerBasisElem n b k dirs i j) := by
          funext w; simp [retract]
        change ContDiffAt ℝ ∞ _ y.val
        rw [hret]
        exact (hL.contDiffAt).clm_apply contDiffAt_const
      indices := List.ofFn dirs
      component := Sym2.mk i j }
  refine ⟨(Finset.univ : Finset I).toList.map mkTerm, fun h hh x => ?_⟩
  let hMat : R n → Mat n := fun y i j => h (Sym2.mk i j) ⟨y, trivial⟩
  have hh_smooth (s : SymSlot n) : ContDiff ℝ ∞ (fun y : R n => h s ⟨y, trivial⟩) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have h1 := hh s ⟨y, trivial⟩
    have hret : (fun w : R n => h s (retract p w)) = fun w => h s ⟨w, trivial⟩ := by
      funext w; simp [retract]
    rw [hret] at h1
    exact h1
  have hhMat : ContDiff ℝ ∞ hMat :=
    contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => hh_smooth (Sym2.mk i j)
  have hlist : row p ((Finset.univ : Finset I).toList.map mkTerm) h x =
      ∑ t : I, (mkTerm t).coeff x * iterD p (mkTerm t).indices (h (mkTerm t).component) x := by
    rw [row, List.map_map]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hlist, tower_expand_jet hMat x.val]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun dirs _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [mkTerm]
  rw [mul_comm]
  congr 1
  have h1 := smooth_iterD_eq_iteratedFDeriv (p := p) (hh_smooth (Sym2.mk i j)) (List.ofFn dirs) x.val
  rw [show (⟨x.val, trivial⟩ : UnivSpace n) = x from Subtype.ext rfl] at h1
  rw [h1, iteratedFDeriv_mat_entry hhMat k.val x.val]
  have hlen : (List.ofFn dirs).length = k.val := List.length_ofFn
  have heq_fderiv :
      iteratedFDeriv ℝ (List.ofFn dirs).length (fun y => h (Sym2.mk i j) ⟨y, trivial⟩) x.val
        (fun a => basisVector ((List.ofFn dirs).get a)) =
      iteratedFDeriv ℝ k.val (fun y => h (Sym2.mk i j) ⟨y, trivial⟩) x.val
        (fun m => basisVector (dirs m)) := by
    have hcast : ∀ (m : ℕ) (hm : m = k.val) (v : Fin m → R n),
        (∀ a : Fin m, v a = basisVector (dirs ⟨a.val, hm ▸ a.isLt⟩)) →
        iteratedFDeriv ℝ m (fun y => h (Sym2.mk i j) ⟨y, trivial⟩) x.val v =
        iteratedFDeriv ℝ k.val (fun y => h (Sym2.mk i j) ⟨y, trivial⟩) x.val
          (fun a => basisVector (dirs a)) := by
      rintro m rfl v hv
      congr 1; funext a; exact hv a
    exact hcast (List.ofFn dirs).length hlen _ fun a => by
      simp
  exact heq_fderiv

/-- On `M = R n` (`0 < n`), ANY nonempty family `U ⊆ (R n → R q)` of smooth maps admitting a
uniform conformal infinitesimal right inverse (`ConformalInfinitesimal n U`) forces
`n * (n + 1) / 2 ≤ q`. -/
theorem conformalInfinitesimal_nonempty_necessary {n q : ℕ} (hn : 0 < n)
    {U : Set (R n → R q)} (hU : U.Nonempty) (hsm : ∀ X ∈ U, SmoothMap n X)
    (hinf : ConformalInfinitesimal n U) :
    n * (n + 1) / 2 ≤ q := by
  obtain ⟨X, hXU⟩ := hU
  obtain ⟨a, b, Ω, r, hr, hΩ, H⟩ := hinf
  let c0 : Chart n (R n) := ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩
  let p0 : UnivSpace n := ⟨0, trivial⟩
  have hX : ContDiff ℝ ∞ X := by
    have h1 := hsm X hXU c0
    simpa [c0, localMap, contDiffOn_univ] using h1
  have hjetX : ContDiff ℝ ∞ (fun x : R n => (x, jet a X x)) := by
    refine contDiff_id.prodMk (contDiff_pi.mpr fun j => ?_)
    exact hX.iteratedFDeriv_right (by simp)
  have hLall : ContDiff ℝ ∞ (fun x : R n => r c0 (x, jet a X x)) := by
    rw [contDiff_iff_contDiffAt]
    intro x
    have hmem : (x, jet a X x) ∈ Ω c0 := hΩ X hXU c0 x trivial
    exact ((hr c0).2.contDiffAt ((hr c0).1.mem_nhds hmem)).comp x hjetX.contDiffAt
  have hLr : ∀ idx : Fin q, ∃ terms : List (Term p0),
      ∀ (h : SymSlot n → UnivSpace n → ℝ),
        (∀ t, Smooth p0 (h t)) → ∀ x : UnivSpace n,
          row p0 terms h x =
            (r c0 (x.val, jet a X x.val)
              (jet b (fun y i j => h (Sym2.mk i j) ⟨y, trivial⟩) x.val)).1 idx := by
    intro idx
    let pr : (R q × ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) idx).comp
        (ContinuousLinearMap.fst ℝ (R q) ℝ)
    let L : R n → (Tower n b (Mat n) →L[ℝ] ℝ) := fun x => pr.comp (r c0 (x, jet a X x))
    have hL : ContDiff ℝ ∞ L := contDiff_const.clm_comp hLall
    exact rule_to_terms p0 L hL
  choose Rv hRv using hLr
  have hLσ_ex : ∃ terms : List (Term p0),
      ∀ (h : SymSlot n → UnivSpace n → ℝ),
        (∀ t, Smooth p0 (h t)) → ∀ x : UnivSpace n,
          row p0 terms h x =
            (r c0 (x.val, jet a X x.val)
              (jet b (fun y i j => h (Sym2.mk i j) ⟨y, trivial⟩) x.val)).2 := by
    let ps : (R q × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ (R q) ℝ
    let L : R n → (Tower n b (Mat n) →L[ℝ] ℝ) := fun x => ps.comp (r c0 (x, jet a X x))
    have hL : ContDiff ℝ ∞ L := contDiff_const.clm_comp hLall
    exact rule_to_terms p0 L hL
  obtain ⟨Rσ, hRσ⟩ := hLσ_ex
  have hchart_eq : ∀ c : Chart n (R n), c = c0 := fun c =>
    Subtype.ext (Set.mem_singleton_iff.mp c.property)
  have hXsmooth : ∀ idx : Fin q, Smooth p0 (fun y : UnivSpace n => X y.val idx) := by
    intro idx y
    have hret : (fun w : R n => X (retract p0 w).val idx) = fun w => X w idx := by
      funext w; simp [retract]
    change ContDiffAt ℝ ∞ _ y.val
    rw [hret]
    exact ((contDiff_pi.mp hX) idx).contDiffAt
  have hpartial_eq : ∀ (F : R n → R q) (hF : ContDiff ℝ ∞ F) (idx : Fin q) (l : Fin n)
      (x : UnivSpace n),
      partialD p0 l (fun y : UnivSpace n => F y.val idx) x =
        partialMap F c0 x.val l idx := by
    intro F hF idx l x
    have hret : (fun w : R n => F (retract p0 w).val idx) =
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) idx) ∘ F := by
      funext w; simp [retract]
    change fderiv ℝ (fun w : R n => F (retract p0 w).val idx) x.val (basisVector l) =
      fderiv ℝ F x.val (basisVector l) idx
    rw [hret]
    have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) idx).hasFDerivAt.comp
      x.val (hF.differentiable (by simp) x.val).hasFDerivAt).fderiv
    rw [hfd]
    rfl
  refine conformal_necessary_dimension isOpen_univ p0 hn (fun idx y => X y.val idx) hXsmooth ?_
  refine ⟨Rv, Rσ, fun h hh x i j => ?_⟩
  let hT : Tensors n (R n) := fun _ y a b => h (Sym2.mk a b) ⟨y, trivial⟩
  have hh_sm (s : SymSlot n) : ContDiff ℝ ∞ (fun y : R n => h s ⟨y, trivial⟩) := by
    rw [contDiff_iff_contDiffAt]
    intro y
    have h1 := hh s ⟨y, trivial⟩
    have hret : (fun w : R n => h s (retract p0 w)) = fun w => h s ⟨w, trivial⟩ := by
      funext w; simp [retract]
    rw [hret] at h1
    exact h1
  have hhT : SmoothTensor hT := by
    refine ⟨?_, ?_, ?_⟩
    · intro c
      rw [hchart_eq c]
      exact (contDiff_pi.mpr fun a => contDiff_pi.mpr fun b => hh_sm (Sym2.mk a b)).contDiffOn
    · intro c y _ a b
      simp [hT, Sym2.eq_swap]
    · intro c d y _ _ a b
      rw [hchart_eq c, hchart_eq d]
      have hJ : ∀ u v : Fin n, J c0 c0 y u v = if u = v then 1 else 0 := by
        intro u v
        have hid : (c0.val ∘ c0.val.symm : R n → R n) = id := rfl
        simp [J, hid, fderiv_id, basisVector, Pi.single_apply, eq_comm]
      simp only [hJ, c0, OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hvb; simp [Ne.symm hvb]
        · intro hb; exact (hb (Finset.mem_univ _)).elim
      · intro u _ hua; exact Finset.sum_eq_zero fun v _ => by simp [Ne.symm hua]
      · intro ha; exact (ha (Finset.mem_univ _)).elim
  obtain ⟨V, σ, hVsm, _, hsame, hrule⟩ := H X hXU hT hhT
  have hV : ContDiff ℝ ∞ V := by
    have h1 := hVsm c0
    simpa [c0, localMap, contDiffOn_univ] using h1
  have hV_eq : ∀ idx : Fin q, row p0 (Rv idx) h = fun y => V y.val idx := by
    intro idx; funext y
    rw [hRv idx h hh y]
    have hr := hrule c0 y.val trivial
    exact (congrArg (fun p => p.1 idx) hr).symm
  have hσ_eq : row p0 Rσ h = fun y => σ y.val := by
    funext y
    rw [hRσ h hh y]
    have hr := hrule c0 y.val trivial
    exact (congrArg Prod.snd hr).symm
  have hlin := hsame c0 (x := x.val) trivial
  have hlin_ij : conformalLinearized X V (fun _ => 0) σ c0 x.val i j =
      h (Sym2.mk i j) x := by
    have h1 := congrArg (fun M : Mat n => M i j) hlin
    simpa [hT] using h1
  rw [← hlin_ij]
  unfold conformalLinearChart linearMetric conformalLinearized linearized metric
  simp only [hV_eq, hσ_eq, mul_zero, Real.exp_zero, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, one_mul, hpartial_eq X hX, hpartial_eq V hV]
  rfl

/-- For every `n > 0` and every `q < n * (n + 1) / 2`, NO nonempty family of smooth maps
`U ⊆ (R n → R q)` admits a uniform conformal differential right inverse. -/
theorem not_conformal_nonempty_below {n q : ℕ} (hn : 0 < n) (hq : q < n * (n + 1) / 2)
    {U : Set (R n → R q)} (hU : U.Nonempty) (hsm : ∀ X ∈ U, SmoothMap n X) :
    ¬ ConformalInfinitesimal n U :=
  fun hinf => (not_le_of_gt hq) (conformalInfinitesimal_nonempty_necessary hn hU hsm hinf)

/-- For every `n > 0` and every `n ≤ q < n * (n + 1) / 2`, `GenericConformalInversionAndOpenness n q`
fails (specifically on `M = R n`, where `Immersion n` is nonempty so `RelativeGeneric` forces
`U.Nonempty`). -/
theorem not_conformal_generic_below {n q : ℕ} (hn : 0 < n) (hnq : n ≤ q)
    (hq : q < n * (n + 1) / 2) :
    ¬ GenericConformalInversionAndOpenness n q := by
  intro hgen
  obtain ⟨U, hrel, hinf, _⟩ := hgen (R n)
  let X0 : R n → R q := fun x r => if h : r.val < n then x ⟨r.val, h⟩ else 0
  let L0 : R n →L[ℝ] R q :=
    ContinuousLinearMap.pi fun r =>
      if h : r.val < n then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) ⟨r.val, h⟩
      else 0
  have hX0_eq : X0 = fun x => L0 x := by
    funext x r
    simp only [X0, L0, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have hX0_imm : Immersion n X0 := by
    have hchart_eq : ∀ c : Chart n (R n), c = ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩ :=
      fun c => Subtype.ext (Set.mem_singleton_iff.mp c.property)
    refine ⟨fun c => ?_, fun c x _ => ?_⟩
    · rw [hchart_eq c]
      change ContDiffOn ℝ ∞ X0 Set.univ
      rw [hX0_eq]
      exact L0.contDiff.contDiffOn
    · rw [hchart_eq c]
      change Function.Injective (fderiv ℝ X0 x)
      rw [hX0_eq, L0.fderiv]
      intro u v huv
      funext i
      have h1 := congrArg (fun w : R q => w ⟨i.val, lt_of_lt_of_le i.isLt hnq⟩) huv
      simpa [L0, i.isLt] using h1
  let w0 : Window n (R n) :=
    { order := 0
      chart := fun _ => ⟨OpenPartialHomeomorph.refl (R n), Set.mem_singleton _⟩
      K := fun _ => ∅
      compact := fun _ => isCompact_empty
      inside := fun _ => Set.empty_subset _
      localFinite := fun _ => ⟨Set.univ, Filter.univ_mem, by simp⟩
      eps := fun _ => 1
      pos := fun _ => zero_lt_one }
  obtain ⟨Y, hYU, _⟩ := hrel.2.2 X0 hX0_imm w0
  exact not_conformal_nonempty_below hn hq ⟨Y, hYU⟩ (fun Z hZ => (hrel.1 Z hZ).1) hinf

end Gromov.LocalDecomp.ConfLower
end
