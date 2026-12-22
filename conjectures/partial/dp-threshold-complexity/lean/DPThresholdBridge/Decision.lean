import DPThresholdBridge.Search
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.Index

namespace DPThresholdBridge

open DPUndecidability
open scoped Classical
noncomputable section

section Lengths
variable {k : ℕ}

lemma reduceStack_length : ∀ w acc : List (Lit k),
    (reduceStack w acc).length ≤ w.length + acc.length
  | [], acc => by simp [reduceStack]
  | l :: w, [] => by
    have := reduceStack_length w [l]
    simp only [reduceStack, List.length_cons, List.length_nil] at this ⊢
    omega
  | l :: w, a :: acc => by
    have h1 := reduceStack_length w acc
    have h2 := reduceStack_length w (l :: a :: acc)
    simp only [reduceStack]
    split_ifs <;> simp only [List.length_cons] at h1 h2 ⊢ <;> omega

lemma peelEnds_length : ∀ w : List (Lit k), (peelEnds w).length ≤ w.length
  | [] => by simp [peelEnds]
  | [_] => by simp [peelEnds]
  | a :: b :: w => by
    unfold peelEnds
    split_ifs
    · refine (peelEnds_length (b :: w).dropLast).trans ?_
      simp only [List.length_dropLast, List.length_cons]
      omega
    · exact le_rfl
termination_by w => w.length
decreasing_by
  simp only [List.length_dropLast, List.length_cons]
  omega

lemma cycReduce_length (w : List (Lit k)) : (cycReduce w).length ≤ w.length := by
  have h1 := reduceStack_length w []
  have h2 := peelEnds_length (freeReduce w)
  unfold cycReduce freeReduce at *
  simp only [List.length_nil, add_zero] at h1
  exact h2.trans h1

lemma wordWalk_length : ∀ w : List (Lit k), (wordWalk w).length ≤ 7 * w.length
  | [] => by simp [wordWalk]
  | l :: w => by
    have h : (letterWalk l).length ≤ 7 := by
      rcases l with ⟨_ | i, b⟩ <;> cases b <;> simp [letterWalk]
    have := wordWalk_length w
    simp only [wordWalk, List.flatMap_cons, List.length_append, List.length_cons] at this ⊢
    omega

end Lengths

def Code.word (c : Code) : ℕ := c.2.2.flatten.length

abbrev Code.ext (c : Code) : MarkedPres := extendPres c.pres c.mark

lemma walks_le (c : Code) : ∑ r : Fin c.ext.numRels, c.ext.walkLen r ≤ 49 + 7 * c.word := by
  have h : ∑ r : Fin c.ext.numRels, c.ext.walkLen r =
      ((extendRelList c.pres c.mark).map fun w => (wordWalk w).length).sum := by
    rw [← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map]
      rfl
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map]
      rfl
  rw [h]
  refine (List.sum_le_sum (g := fun w => 7 * w.length) fun w _ => wordWalk_length w).trans ?_
  rw [List.sum_map_mul_left]
  have hf (l : List (List (Lit (c.pres.numGens + 1)))) :
      ((l.filter fun w => !w.isEmpty).map List.length).sum ≤ (l.map List.length).sum :=
    ((List.filter_sublist).map _).sum_le_sum fun _ _ => Nat.zero_le _
  have hr : ((List.ofFn fun r : Fin c.pres.numRels =>
      cycReduce (liftRawWord (c.pres.rels r))).map List.length).sum ≤ c.word := by
    rw [List.map_ofFn, Code.word, List.length_flatten]
    have e : c.2.2.map List.length = List.ofFn fun r : Fin c.pres.numRels =>
        (c.pres.rels r).length := by
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map]
        rfl
      · intro i h1 h2
        simp [Code.pres]
    rw [e, List.sum_ofFn, List.sum_ofFn]
    refine Finset.sum_le_sum fun r _ => (cycReduce_length _).trans ?_
    simp [liftRawWord]
  have ht := (hf _).trans hr
  simp only [extendRelList, List.map_cons, List.sum_cons]
  have h1 : (zSqWord c.pres.numGens).length = 2 := rfl
  have h2 : (commWord c.mark).length = 5 := rfl
  omega

lemma rels_le (c : Code) : c.ext.numRels ≤ 2 + c.2.2.length := by
  change (extendRelList c.pres c.mark).length ≤ _
  simp only [extendRelList, List.length_cons]
  have := List.length_filter_le (fun w : List (Lit (c.pres.numGens + 1)) => !w.isEmpty)
    (List.ofFn fun r : Fin c.pres.numRels => cycReduce (liftRawWord (c.pres.rels r)))
  rw [List.length_ofFn] at this
  change _ ≤ c.2.2.length at this
  omega

def Code.vertices (c : Code) : ℕ := Fintype.card (PresV c.ext)

def size (c : Code) : ℕ :=
  4 + 6 * (c.1 + 2) + 3 * (49 + 7 * c.word) + (2 + c.2.2.length)

lemma vertices_le (c : Code) : c.vertices ≤ size c := by
  rw [Code.vertices, card_presV, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  have h1 := walks_le c
  have h2 := rels_le c
  have h3 : c.ext.numLong = c.1 + 2 := rfl
  unfold size
  omega

def cap (c : Code) : ℕ :=
  3 * 2 ^ (size c * size c) + 2 ^ (size c * size c) *
    (size c * size c * (2 * size c + 1) * (50 + 7 * c.word)) + 1

lemma bound_le (c : Code) : branch2Bound c.pres c.mark ≤ cap c := by
  have hn := vertices_le c
  have hw := walks_le c
  have hE : (edges (presGraph c.ext)).card ≤ size c * size c := by
    calc (edges (presGraph c.ext)).card ≤ Fintype.card (PresV c.ext × PresV c.ext) :=
          Finset.card_le_univ _
      _ = c.vertices * c.vertices := Fintype.card_prod _ _
      _ ≤ _ := Nat.mul_le_mul hn hn
  have hp : 2 ^ (edges (presGraph c.ext)).card ≤ 2 ^ (size c * size c) :=
    Nat.pow_le_pow_right two_pos hE
  have h1 : 3 * 2 ^ (edges (presGraph c.ext)).card ≤ 3 * 2 ^ (size c * size c) :=
    Nat.mul_le_mul_left 3 hp
  have h2 : 2 ^ (edges (presGraph c.ext)).card * ((edges (presGraph c.ext)).card *
      (2 * c.vertices + 1) * (1 + ∑ r : Fin c.ext.numRels, c.ext.walkLen r)) ≤
      2 ^ (size c * size c) * (size c * size c * (2 * size c + 1) * (50 + 7 * c.word)) :=
    Nat.mul_le_mul hp (Nat.mul_le_mul (Nat.mul_le_mul hE (by omega)) (by omega))
  change max _ _ + 1 ≤ _
  unfold cap
  have := max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))
  exact Nat.succ_le_succ this

lemma commutator_trivial {G : Type*} [Group G] {z a b : G} (h : z = a⁻¹ * b⁻¹ * a * b)
    (hb : b = 1) : z = 1 := by
  rw [h, hb]
  simp

theorem drop_action (R : RawPres) (g : Fin R.numGens) {q : ℕ} (hq : branch2Bound R g ≤ q)
    (h : dpMin (presGraph (extendPres R g)) q < chromCount (presGraph (extendPres R g)) q) :
    ∃ ρ : Fin R.numGens → Equiv.Perm (Lab q), IsRawAction R ρ ∧ ρ g ≠ 1 := by
  let P := extendPres R g
  obtain ⟨σ, hσ⟩ := exists_minimizer (presGraph P) q
  rw [← hσ] at h
  have hn : 10 ≤ Fintype.card (PresV P) := by
    rw [card_presV]
    have : 1 ≤ P.numLong := by simp [P, extendPres]
    omega
  have hb : max (3 * 2 ^ (edges (presGraph P)).card) (2 ^ (edges (presGraph P)).card *
      ((edges (presGraph P)).card * (2 * Fintype.card (PresV P) + 1) *
        (1 + ∑ r : Fin P.numRels, P.walkLen r))) + 1 ≤ q := hq
  by_cases hf : IsFlat (presGraph P) σ
  · obtain ⟨ha, _⟩ := gauge_eq_coverOfAction P σ hf
    let ρ := actionOfCover P σ
    by_cases hz : ρ none = 1
    · exfalso
      rw [dpCount_eq_coverOfAction P σ hf] at h
      by_cases hall : ∀ i : Fin P.numLong, ρ (some i) = 1
      · have e : ρ = fun _ => 1 := by
          funext s
          cases s with
          | none => exact hz
          | some i => exact hall i
        change dpCount (coverOfAction P ρ) < chromCount (presGraph P) q at h
        rw [e, coverOfAction_one_eq_canonical] at h
        exact lt_irrefl _ h
      · push Not at hall
        exact absurd h (branch2_of_rho_z_one P (by omega) ha hz hall
          (by have := le_max_right (3 * 2 ^ (edges (presGraph P)).card)
                (2 ^ (edges (presGraph P)).card * ((edges (presGraph P)).card *
                  (2 * Fintype.card (PresV P) + 1) * (1 + ∑ r : Fin P.numRels, P.walkLen r)))
              omega)).le.not_gt
    · obtain ⟨hr, _, hc⟩ := (isAction_extendPres_iff R g ρ).mp ha
      refine ⟨fun i => ρ (some (Fin.castSucc i)), hr, fun he => hz ?_⟩
      exact commutator_trivial hc he
  · exact absurd h (uniform_nonflat_exclusion (presGraph P) (presGraph_isK4Free P) (by omega)
      (presGraph_chordlessSquares_card_le_one P) σ hf (by omega)).le.not_gt

section Recursive
open Primrec

lemma word_primrec : Primrec Code.word :=
  list_length.comp (list_flatten.comp (snd.comp snd))

lemma size_primrec : Primrec size :=
  nat_add.comp (nat_add.comp (nat_add.comp (const 4)
    (nat_mul.comp (const 6) (nat_add.comp fst (const 2))))
    (nat_mul.comp (const 3) (nat_add.comp (const 49) (nat_mul.comp (const 7) word_primrec))))
    (nat_add.comp (const 2) (list_length.comp (snd.comp snd)))

lemma cap_primrec : Primrec cap := by
  have hs := nat_mul.comp size_primrec size_primrec
  have hp := pow_primrec.comp (const 2) hs
  exact nat_add.comp (nat_add.comp (nat_mul.comp (const 3) hp)
    (nat_mul.comp hp (nat_mul.comp (nat_mul.comp hs
      (nat_add.comp (nat_mul.comp (const 2) size_primrec) (const 1)))
      (nat_add.comp (const 50) (nat_mul.comp (const 7) word_primrec))))) (const 1)

def total (B : ℕ → ℕ) (n : ℕ) : ℕ := Nat.rec (B 0) (fun i s => s + B (i + 1)) n

lemma total_computable {B : ℕ → ℕ} (hB : Computable B) : Computable (total B) := by
  refine Computable.nat_rec (f := fun n => n) (g := fun _ => B 0)
    (h := fun _ p => p.2 + B (p.1 + 1)) Computable.id (Computable.const _) ?_
  refine Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd) (hB.comp ?_)
  exact Computable.succ.comp (Computable.fst.comp Computable.snd)

lemma le_total (B : ℕ → ℕ) {i n : ℕ} (h : i ≤ n) : B i ≤ total B n := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            exact le_rfl
  | succ n ih =>
    change B i ≤ total B n + B (n + 1)
    rcases Nat.lt_or_ge n i with h1 | h1
    · obtain rfl : i = n + 1 := by omega
      exact Nat.le_add_left _ _
    · exact (ih h1).trans (Nat.le_add_right _ _)

theorem search_decides {f : Code → ℕ} (hf : Computable f)
    (h : ∀ c, Visible c → ∃ q ≤ f c, Found c q) : ComputablePred Visible := by
  have hp : PrimrecPred fun a : Code × ℕ => ∃ q ∈ List.range (a.2 + 1), Found a.1 q :=
    some_range (succ.comp snd) (found_primrec.comp (fst.comp snd) fst)
  obtain ⟨_, hd⟩ := hp
  refine ComputablePred.of_eq (p := fun c => ∃ q ∈ List.range (f c + 1), Found c q)
    ⟨fun c => Classical.dec _, ?_⟩ fun c => ⟨?_, fun hc => ?_⟩
  · refine (hd.to_comp.comp (Computable.id.pair hf)).of_eq fun c => ?_
    exact decide_eq_decide.mpr Iff.rfl
  · rintro ⟨q, _, hq⟩
    exact (visible_iff_found c).mpr ⟨q, hq⟩
  · obtain ⟨q, hq, hF⟩ := h c hc
    exact ⟨q, List.mem_range.mpr (by omega), hF⟩

end Recursive

abbrev Code.graph (c : Code) : FinGraph (PresV c.ext) := presGraph c.ext

theorem visible_re : REPred Visible := by
  obtain ⟨_, hd⟩ := found_primrec
  have hp : Partrec fun c : Code => Nat.rfind fun q => (decide (Found c q) : Part Bool) := by
    refine Partrec.rfind ?_
    refine (hd.to_comp.comp (Computable.fst.pair Computable.snd)).partrec.of_eq fun a => ?_
    change Part.some _ = Part.some _
    congr 1
    exact decide_eq_decide.mpr Iff.rfl
  refine (hp.map ((Computable.const ()).to₂)).of_eq fun c => ?_
  apply Part.ext
  intro u
  simp only [Part.mem_map_iff, Part.mem_assert_iff, Part.mem_some_iff, exists_prop, visible_iff_found]
  constructor
  · rintro ⟨q, hq, _⟩
    have := Nat.rfind_spec hq
    exact ⟨⟨q, by simpa using this⟩, trivial⟩
  · rintro ⟨⟨q, hq⟩, _⟩
    have hdom : (Nat.rfind fun q => (decide (Found c q) : Part Bool)).Dom :=
      Nat.rfind_dom.mpr ⟨q, by simpa using hq, fun _ => trivial⟩
    exact ⟨_, Part.get_mem hdom, trivial⟩

theorem threshold_bound_decides {B : ℕ → ℕ} (hB : Computable B)
    (h : ∀ c : Code, ltThreshold c.graph < ⊤ → ltThreshold c.graph ≤ (B c.vertices : ℕ∞)) :
    ComputablePred Visible := by
  refine search_decides (f := fun c => total B (size c) + cap c)
    (Primrec.nat_add.to_comp.comp ((total_computable hB).comp size_primrec.to_comp)
      cap_primrec.to_comp) fun c hc => ?_
  have hl := h c ((ltThreshold_lt_top_iff_seeing_gen c.pres c.mark).mpr hc)
  refine ⟨max (B c.vertices) (branch2Bound c.pres c.mark), ?_, (found_iff c _).mpr ?_⟩
  · have h1 := le_total B (vertices_le c)
    have h2 := bound_le c
    exact max_le (h1.trans (Nat.le_add_right _ _)) (h2.trans (Nat.le_add_left _ _))
  · exact drop_action c.pres c.mark (le_max_right _ _)
      (dpMin_lt_chrom_of_ltThreshold_le _ (hl.trans (by exact_mod_cast le_max_left _ _)))

theorem drop_bound_decides {B : ℕ → ℕ} (hB : Computable B)
    (h : ∀ c : Code, ltThreshold c.graph < ⊤ →
      firstDropAfter c.graph (branch2Bound c.pres c.mark) ≤ (B c.vertices : ℕ∞)) :
    ComputablePred Visible := by
  refine search_decides (f := fun c => total B (size c))
    ((total_computable hB).comp size_primrec.to_comp) fun c hc => ?_
  have hl := h c ((ltThreshold_lt_top_iff_seeing_gen c.pres c.mark).mpr hc)
  unfold firstDropAfter at hl
  split_ifs at hl with hex
  · obtain ⟨h1, h2⟩ := Nat.find_spec hex
    refine ⟨Nat.find hex, ?_, (found_iff c _).mpr (drop_action c.pres c.mark h1 h2)⟩
    exact (Nat.cast_le.mp hl).trans (le_total B (vertices_le c))
  · exact absurd hl (by simp)

theorem finiteness_decides (h : ComputablePred fun c : Code => eqThreshold c.graph < ⊤) :
    ComputablePred Visible :=
  h.not.of_eq fun c => by
    rw [eqThreshold_lt_top_iff_not_seeing_gen, not_not]
    exact Iff.rfl

abbrev Presentation := ℕ × List (List (ℕ × Bool))

def relators (p : Presentation) : Set (FreeGroup (Fin (p.1 + 1))) :=
  {x | ∃ w ∈ p.2, x = FreeGroup.mk (w.map (letter p.1))}

def FiniteQuotient (p : Presentation) : Prop :=
  ∃ N : Subgroup (PresentedGroup (relators p)), N.Normal ∧ N.FiniteIndex ∧ N ≠ ⊤

lemma eval_op {k : ℕ} {G : Type} [Group G] (φ : Fin k → G) : ∀ w : List (Fin k × Bool),
    MulOpposite.op (evalRawWordG φ w) =
      FreeGroup.lift (fun i => MulOpposite.op (φ i)) (FreeGroup.mk w)
  | [] => by
    rw [← FreeGroup.one_eq_mk, map_one]
    rfl
  | l :: w => by
    have e : FreeGroup.mk (l :: w) = FreeGroup.mk [l] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [e, map_mul, ← eval_op φ w, evalRawWordG, MulOpposite.op_mul]
    congr 1
    rcases l with ⟨i, b⟩
    cases b <;> simp [evalRawLitG]

theorem quotient_iff (p : Presentation) :
    FiniteQuotient p ↔ ∃ i ∈ List.range (p.1 + 1), Visible (p.1, i, p.2) := by
  constructor
  · rintro ⟨N, hN, hf, ht⟩
    let H := PresentedGroup (relators p) ⧸ N
    have : Finite H := inferInstance
    let _ : Fintype H := Fintype.ofFinite H
    let ψ : FreeGroup (Fin (p.1 + 1)) →* H :=
      (QuotientGroup.mk' N).comp (PresentedGroup.mk (relators p))
    have hs : Function.Surjective ψ :=
      (QuotientGroup.mk'_surjective N).comp (PresentedGroup.mk_surjective _)
    let φ : Fin (p.1 + 1) → Hᵐᵒᵖ := fun i => MulOpposite.op (ψ (FreeGroup.of i))
    obtain ⟨i, hi⟩ : ∃ i, φ i ≠ 1 := by
      by_contra h
      push Not at h
      apply ht
      have h1 : ψ = 1 := FreeGroup.ext_hom _ _ fun i => MulOpposite.op_injective (h i)
      rw [eq_top_iff]
      intro x _
      obtain ⟨y, rfl⟩ := PresentedGroup.mk_surjective (relators p) x
      exact (QuotientGroup.eq_one_iff _).mp (DFunLike.congr_fun h1 y)
    refine ⟨i.val, List.mem_range.mpr i.isLt, ?_⟩
    have : Finite Hᵐᵒᵖ := Finite.of_equiv H MulOpposite.opEquiv
    refine (hasFinActionSeeingGen_iff_finGroup _ _).mpr
      ⟨Hᵐᵒᵖ, inferInstance, Fintype.ofFinite _, φ, fun r => ?_, ?_⟩
    · apply MulOpposite.op_injective
      refine (eval_op φ _).trans ?_
      have e : FreeGroup.lift (fun i => MulOpposite.op (φ i)) =
          ((MulEquiv.opOp H).toMonoidHom).comp ψ := FreeGroup.ext_hom _ _ fun i => by
        simp [φ]
      rw [e]
      have h0 : ψ (FreeGroup.mk ((p.2[r.val]'r.isLt).map (letter p.1))) = 1 := by
        change QuotientGroup.mk' N _ = 1
        rw [show PresentedGroup.mk (relators p) _ = 1 from
          PresentedGroup.one_of_mem ⟨_, List.getElem_mem r.isLt, rfl⟩, map_one]
      exact (congrArg (MulEquiv.opOp H) h0).trans (map_one _)
    · have hm : Code.mark (p.1, i.val, p.2) = i := Fin.ofNat_val_eq_self i
      rw [hm]
      exact hi
  · rintro ⟨i, _, hv⟩
    obtain ⟨G, _, _, φ, hr, hg⟩ := (hasFinActionSeeingGen_iff_finGroup _ _).mp hv
    let θ : Fin (p.1 + 1) → Gᵐᵒᵖ := fun i => MulOpposite.op (φ i)
    have hθ : ∀ x ∈ relators p, FreeGroup.lift θ x = 1 := by
      rintro x ⟨w, hw, rfl⟩
      obtain ⟨r, hr', rfl⟩ := List.getElem_of_mem hw
      refine (eval_op φ _).symm.trans ?_
      exact congrArg MulOpposite.op (hr ⟨r, hr'⟩)
    let Ψ : PresentedGroup (relators p) →* Gᵐᵒᵖ := PresentedGroup.toGroup hθ
    have : Finite Gᵐᵒᵖ := Finite.of_equiv G MulOpposite.opEquiv
    refine ⟨Ψ.ker, inferInstance, Subgroup.finiteIndex_ker Ψ, fun h => hg ?_⟩
    have h1 : Ψ (PresentedGroup.of (Fin.ofNat (p.1 + 1) i)) = 1 :=
      MonoidHom.mem_ker.mp (h ▸ Subgroup.mem_top _)
    rw [PresentedGroup.toGroup.of] at h1
    exact MulOpposite.op_injective h1

theorem quotient_decides (h : ComputablePred Visible) : ComputablePred FiniteQuotient := by
  obtain ⟨_, hd⟩ := h
  let step : Presentation → ℕ → Bool := fun p n =>
    Nat.rec false (fun i b => b || decide (Visible (p.1, i, p.2))) n
  have hs : Computable fun p : Presentation => step p (p.1 + 1) := by
    refine Computable.nat_rec (f := fun p : Presentation => p.1 + 1) (g := fun _ => false)
      (h := fun p s => s.2 || decide (Visible (p.1, s.1, p.2)))
      (Computable.succ.comp Computable.fst) (Computable.const _) ?_
    refine Primrec.or.to_comp.comp (Computable.snd.comp Computable.snd) (hd.comp ?_)
    exact (Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp Computable.snd).pair (Computable.snd.comp Computable.fst))
  have hm (p : Presentation) (n : ℕ) : step p n = true ↔
      ∃ i ∈ List.range n, Visible (p.1, i, p.2) := by
    induction n with
    | zero => simp [step]
    | succ n ih =>
      change (step p n || decide (Visible (p.1, n, p.2))) = true ↔ _
      rw [Bool.or_eq_true, ih, decide_eq_true_eq, List.range_succ]
      simp [or_and_right, exists_or]
  exact ComputablePred.computable_iff.mpr ⟨_, hs, funext fun p =>
    propext ((quotient_iff p).trans (hm p _).symm)⟩

theorem threshold_bound_decides_quotients {B : ℕ → ℕ} (hB : Computable B)
    (h : ∀ c : Code, ltThreshold c.graph < ⊤ → ltThreshold c.graph ≤ (B c.vertices : ℕ∞)) :
    ComputablePred FiniteQuotient :=
  quotient_decides (threshold_bound_decides hB h)

theorem drop_bound_decides_quotients {B : ℕ → ℕ} (hB : Computable B)
    (h : ∀ c : Code, ltThreshold c.graph < ⊤ →
      firstDropAfter c.graph (branch2Bound c.pres c.mark) ≤ (B c.vertices : ℕ∞)) :
    ComputablePred FiniteQuotient :=
  quotient_decides (drop_bound_decides hB h)

theorem finiteness_decides_quotients
    (h : ComputablePred fun c : Code => eqThreshold c.graph < ⊤) :
    ComputablePred FiniteQuotient :=
  quotient_decides (finiteness_decides h)

end
end DPThresholdBridge
