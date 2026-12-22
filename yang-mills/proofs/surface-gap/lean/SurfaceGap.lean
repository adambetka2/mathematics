module

public import PlaquetteGap
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Filter Topology
open YMMassGap YMMassGap.VolumeGap
open YMMassGap.MasterAssembly.SU2SchwingerDyson
open YMMassGap.QuantumRigidity.DobrushinParamagneticShift
open Results.YMLiteral4DSU2 Results.YMPlaquetteGap

namespace Results.YMSurfaceGap

section Locality

variable {E : Type*} [Fintype E] [DecidableEq E]

def haar (F : Fun E) : ℝ := ∫ U, F U ∂piHaar E

def On (F : Fun E) (Y : Finset E) : Prop := ∀ e ∉ Y, ∀ U u, F (Function.update U e u) = F U

lemma integrable (F : Fun E) : Integrable (fun U => F U) (piHaar E) :=
  F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma haar_add (F G : Fun E) : haar (F + G) = haar F + haar G := integral_add (integrable F) (integrable G)

lemma haar_zero : haar (0 : Fun E) = 0 := by simp [haar]

lemma haar_one : haar (1 : Fun E) = 1 := by simp [haar]

lemma haar_sum {I : Type*} (s : Finset I) (F : I → Fun E) : haar (∑ i ∈ s, F i) = ∑ i ∈ s, haar (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using haar_zero
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, haar_add, ih]

lemma haar_pos {F : Fun E} (h : ∀ U, 0 < F U) : 0 < haar F := by
  unfold haar
  rw [integral_pos_iff_support_of_nonneg (fun U => (h U).le) (integrable F)]
  have : Function.support (fun U => F U) = Set.univ := Set.eq_univ_of_forall fun U => (h U).ne'
  rw [this]
  simp

lemma On.mono {F : Fun E} {Y Y' : Finset E} (h : On F Y) (hY : Y ⊆ Y') : On F Y' :=
  fun e he U u => h e (fun hm => he (hY hm)) U u

lemma On.mul {F G : Fun E} {Y : Finset E} (h : On F Y) (h' : On G Y) : On (F * G) Y := fun e he U u => by
  change F _ * G _ = F U * G U
  rw [h e he, h' e he]

lemma On.one (Y : Finset E) : On (1 : Fun E) Y := fun _ _ _ _ => rfl

lemma On.prod {I : Type*} {s : Finset I} {F : I → Fun E} {Y : Finset E} (h : ∀ i ∈ s, On (F i) Y) :
    On (∏ i ∈ s, F i) Y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact On.one Y
  | insert i s hi ih =>
    rw [prod_insert hi]
    exact (h i (mem_insert_self i s)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

lemma On.congr {F : Fun E} {Y : Finset E} (h : On F Y) {U V : E → SU2} (e : ∀ i ∈ Y, U i = V i) : F U = F V := by
  have key : ∀ s : Finset E, Disjoint s Y → F (fun i => if i ∈ s then V i else U i) = F U := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp
    | insert i s hi ih =>
      intro hd
      rw [disjoint_insert_left] at hd
      rw [← ih hd.2, ← h i hd.1 (fun j => if j ∈ s then V j else U j) (V i)]
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
  have h1 := key (univ \ Y) sdiff_disjoint
  rw [← h1]
  congr 1
  funext i
  by_cases hi : i ∈ Y
  · simp [hi, e i hi]
  · simp [hi]

lemma haar_mul {F G : Fun E} {Y Y' : Finset E} (hF : On F Y) (hG : On G Y') (d : Disjoint Y Y') :
    haar (F * G) = haar F * haar G := by
  classical
  have ind : ProbabilityTheory.iIndepFun (fun (i : E) (U : E → SU2) => U i) (piHaar E) := by
    unfold piHaar
    exact ProbabilityTheory.iIndepFun_pi (X := fun _ u => u) fun _ => aemeasurable_id
  have two := ind.indepFun_finset Y Y' d fun i => measurable_pi_apply i
  let lift : (Z : Finset E) → (Z → SU2) → E → SU2 := fun Z u i => if h : i ∈ Z then u ⟨i, h⟩ else 1
  have ml : ∀ Z, Measurable (lift Z) := fun Z => Measurable.of_eval fun i => by
    by_cases h : i ∈ Z
    · simpa [lift, h] using measurable_pi_apply (⟨i, h⟩ : Z)
    · simp [lift, h]
  have eF : ∀ U, F U = (F ∘ lift Y) fun i : Y => U i := fun U => hF.congr fun i hi => by simp [lift, hi]
  have eG : ∀ U, G U = (G ∘ lift Y') fun i : Y' => U i := fun U => hG.congr fun i hi => by simp [lift, hi]
  have three := two.comp ((measurable F).comp (ml Y)) ((measurable G).comp (ml Y'))
  have rm : ∀ Z : Finset E, Measurable fun (U : E → SU2) (i : Z) => U i := fun Z =>
    Measurable.of_eval fun i => measurable_pi_apply i.1
  have := ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral three
    (((measurable F).comp (ml Y)).comp (rm Y)).aestronglyMeasurable
    (((measurable G).comp (ml Y')).comp (rm Y')).aestronglyMeasurable
  unfold haar
  change ∫ U, F U * G U ∂piHaar E = _
  simp_rw [eF, eG]
  exact this

end Locality

structure Gas (E P : Type*) [Fintype E] [DecidableEq E] where
  edges : P → Finset E
  nonempty : ∀ p, (edges p).Nonempty
  f : P → Fun E
  on : ∀ p, On (f p) (edges p)
  pos : ∀ p U, 0 < 1 + f p U

namespace Gas

variable {E P : Type*} [Fintype E] [DecidableEq E] [DecidableEq P] (g : Gas E P)

def span (Y : Finset E) (X : Finset P) : Finset E := Y ∪ X.biUnion g.edges

def Closed (Y : Finset E) (A X : Finset P) : Prop := ∀ q ∈ A \ X, Disjoint (g.edges q) (g.span Y X)

def Linked (Y : Finset E) (X : Finset P) : Prop := ∀ X' ⊆ X, g.Closed Y X X' → X' = X

def near (Y : Finset E) (X A : Finset P) : Finset P :=
  A.filter fun q => ¬ Disjoint (g.edges q) (g.span Y X)

def all (A : Finset P) : Fun E := ∏ p ∈ A, (1 + g.f p)

def Z (A : Finset P) : ℝ := haar (g.all A)

def term (G : Fun E) (X : Finset P) : ℝ := haar (G * ∏ p ∈ X, g.f p)

def mean (G : Fun E) (A : Finset P) : ℝ := haar (G * g.all A) / g.Z A

open Classical in
def surfaces (Y : Finset E) (A : Finset P) : Finset (Finset P) := A.powerset.filter (g.Linked Y)

lemma mem_surfaces {Y : Finset E} {A X : Finset P} : X ∈ g.surfaces Y A ↔ X ⊆ A ∧ g.Linked Y X := by
  classical
  simp [surfaces]

lemma surfaces_mono (Y : Finset E) {A B : Finset P} (h : A ⊆ B) : g.surfaces Y A ⊆ g.surfaces Y B :=
  fun _ hX => g.mem_surfaces.mpr ⟨(g.mem_surfaces.mp hX).1.trans h, (g.mem_surfaces.mp hX).2⟩

lemma span_mono (Y : Finset E) {X X' : Finset P} (h : X ⊆ X') : g.span Y X ⊆ g.span Y X' :=
  union_subset_union_right (biUnion_subset_biUnion_of_subset_left _ h)

lemma edges_subset_span (Y : Finset E) {X : Finset P} {q : P} (hq : q ∈ X) : g.edges q ⊆ g.span Y X :=
  (subset_biUnion_of_mem g.edges hq).trans subset_union_right

lemma Z_pos (A : Finset P) : 0 < g.Z A := haar_pos fun U => by
  have : g.all A U = ∏ p ∈ A, (1 + g.f p U) := by simp [all]
  rw [this]
  exact prod_pos fun p _ => g.pos p U

open Classical in
def cluster (Y : Finset E) (A : Finset P) : Finset P :=
  A.filter fun q => ∀ X ⊆ A, g.Closed Y A X → q ∈ X

lemma cluster_subset (Y : Finset E) (A : Finset P) : g.cluster Y A ⊆ A := by
  classical exact filter_subset _ _

lemma cluster_le {Y : Finset E} {A X : Finset P} (hX : X ⊆ A) (h : g.Closed Y A X) : g.cluster Y A ⊆ X := by
  classical exact fun q hq => (mem_filter.mp hq).2 X hX h

lemma cluster_closed (Y : Finset E) (A : Finset P) : g.Closed Y A (g.cluster Y A) := by
  classical
  intro q hq
  obtain ⟨hA, hn⟩ := mem_sdiff.mp hq
  have : ¬ ∀ X ⊆ A, g.Closed Y A X → q ∈ X := fun h => hn (mem_filter.mpr ⟨hA, h⟩)
  push Not at this
  obtain ⟨X, hX, hc, hqX⟩ := this
  exact (hc q (mem_sdiff.mpr ⟨hA, hqX⟩)).mono_right (g.span_mono Y (g.cluster_le hX hc))

lemma cluster_linked (Y : Finset E) (A : Finset P) : g.Linked Y (g.cluster Y A) := by
  intro X hX hc
  refine subset_antisymm hX (g.cluster_le (hX.trans (g.cluster_subset Y A)) fun q hq => ?_)
  obtain ⟨hA, hn⟩ := mem_sdiff.mp hq
  by_cases h : q ∈ g.cluster Y A
  · exact hc q (mem_sdiff.mpr ⟨h, hn⟩)
  · exact (g.cluster_closed Y A q (mem_sdiff.mpr ⟨hA, h⟩)).mono_right (g.span_mono Y hX)

lemma cluster_eq {Y : Finset E} {A X : Finset P} (hX : X ⊆ A) (hl : g.Linked Y X) (h : g.Closed Y A X) :
    g.cluster Y A = X :=
  hl _ (g.cluster_le hX h) fun q hq =>
    g.cluster_closed Y A q (mem_sdiff.mpr ⟨hX (mem_sdiff.mp hq).1, (mem_sdiff.mp hq).2⟩)

lemma on_prod (X : Finset P) (Y : Finset E) : On (∏ p ∈ X, g.f p) (g.span Y X) :=
  On.prod fun p hp => (g.on p).mono (g.edges_subset_span Y hp)

lemma haar_all (G : Fun E) (A : Finset P) : haar (G * g.all A) = ∑ X ∈ A.powerset, g.term G X := by
  unfold all term
  rw [prod_one_add, mul_sum, haar_sum]

lemma Z_eq (A : Finset P) : g.Z A = ∑ X ∈ A.powerset, g.term 1 X := by
  rw [← haar_all, one_mul]; rfl

theorem expansion {G : Fun E} {Y : Finset E} (hG : On G Y) (A : Finset P) :
    haar (G * g.all A) = ∑ X ∈ g.surfaces Y A, g.term G X * g.Z (A \ g.near Y X A) := by
  classical
  rw [haar_all, ← sum_fiberwise_of_maps_to (g := g.cluster Y) (t := g.surfaces Y A)
    fun B hB => g.mem_surfaces.mpr ⟨(g.cluster_subset Y B).trans (mem_powerset.mp hB), g.cluster_linked Y B⟩]
  refine sum_congr rfl fun X hX => ?_
  obtain ⟨hXA, hl⟩ := g.mem_surfaces.mp hX
  rw [Z_eq, mul_sum]
  have far : ∀ {q}, q ∈ A \ g.near Y X A → Disjoint (g.edges q) (g.span Y X) := fun {q} hq => by
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
    by_contra h
    exact h2 (mem_filter.mpr ⟨h1, h⟩)
  have out : ∀ {q}, q ∈ A \ g.near Y X A → q ∉ X := fun {q} hq hqX => by
    obtain ⟨e, he⟩ := g.nonempty q
    exact disjoint_left.mp (far hq) he (g.edges_subset_span Y hqX he)
  refine sum_nbij' (fun B => B \ X) (fun B => X ∪ B) ?_ ?_ ?_ ?_ ?_
  · intro B hB
    obtain ⟨hBA, hc⟩ := mem_filter.mp hB
    refine mem_powerset.mpr fun q hq => ?_
    have hqA := mem_powerset.mp hBA (mem_sdiff.mp hq).1
    refine mem_sdiff.mpr ⟨hqA, fun h => (mem_filter.mp h).2 ?_⟩
    have := g.cluster_closed Y B q
    rw [hc] at this
    exact this hq
  · intro B hB
    have hB := mem_powerset.mp hB
    refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset hXA (hB.trans sdiff_subset)), ?_⟩
    refine g.cluster_eq subset_union_left hl fun q hq => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.mp hq
    exact far (hB ((mem_union.mp h1).resolve_left h2))
  · intro B hB
    have : X ⊆ B := by rw [← (mem_filter.mp hB).2]; exact g.cluster_subset Y B
    exact union_sdiff_of_subset this
  · intro B hB
    have hd : Disjoint X B := disjoint_right.mpr fun q hq => out (mem_powerset.mp hB hq)
    simp [sdiff_eq_self_of_disjoint hd.symm]
  · intro B hB
    obtain ⟨hBA, hc⟩ := mem_filter.mp hB
    have hXB : X ⊆ B := by rw [← hc]; exact g.cluster_subset Y B
    have hd : ∀ q ∈ B \ X, Disjoint (g.edges q) (g.span Y X) := by
      have := g.cluster_closed Y B
      rwa [hc] at this
    unfold term
    rw [one_mul, ← prod_sdiff hXB, mul_comm (∏ p ∈ B \ X, g.f p), ← mul_assoc]
    refine haar_mul (Y := g.span Y X) (Y' := (B \ X).biUnion g.edges)
      ((hG.mono subset_union_left).mul (g.on_prod X Y))
      (On.prod fun p hp => (g.on p).mono (subset_biUnion_of_mem g.edges hp)) ?_
    exact (disjoint_biUnion_left _ _ _).mpr hd |>.symm

lemma all_insert {A : Finset P} {q : P} (hq : q ∉ A) : g.all (insert q A) = (1 + g.f q) * g.all A :=
  prod_insert hq

lemma Z_insert {A : Finset P} {q : P} (hq : q ∉ A) : g.Z (insert q A) = g.Z A * (1 + g.mean (g.f q) A) := by
  have h : g.Z (insert q A) = g.Z A + haar (g.f q * g.all A) := by
    unfold Z
    rw [all_insert _ hq, add_mul, one_mul, haar_add]
  rw [h, mean, mul_add, mul_one, mul_div_cancel₀ _ (g.Z_pos A).ne']

lemma mean_eq {G : Fun E} {Y : Finset E} (hG : On G Y) (A : Finset P) :
    g.mean G A = ∑ X ∈ g.surfaces Y A, g.term G X * (g.Z (A \ g.near Y X A) / g.Z A) := by
  rw [mean, g.expansion hG, sum_div]
  exact sum_congr rfl fun X _ => mul_div_assoc _ _ _

lemma ratio_le {ε : ℝ} (hε : ε < 1) {A : Finset P}
    (h : ∀ B ⊂ A, ∀ q ∈ A, q ∉ B → |g.mean (g.f q) B| ≤ ε) :
    ∀ S ⊆ A, g.Z (A \ S) / g.Z A ≤ (1 - ε)⁻¹ ^ S.card := by
  intro S
  have h0 : 0 < 1 - ε := by linarith
  induction S using Finset.induction_on with
  | empty => intro _; simp [(g.Z_pos A).ne']
  | insert q S hq ih =>
    intro hS
    have hqA := hS (mem_insert_self q S)
    have hn : q ∉ A \ insert q S := by simp
    have e : A \ S = insert q (A \ insert q S) := by
      ext r
      by_cases hr : r = q
      · subst hr; simp [hqA, hq]
      · simp [hr]
    have sub : A \ insert q S ⊂ A := by
      refine ⟨sdiff_subset, fun hh => ?_⟩
      exact hn (hh hqA)
    have m := (abs_le.mp (h _ sub q hqA hn)).1
    have ih := ih fun r hr => hS (mem_insert_of_mem hr)
    rw [e, Z_insert _ hn] at ih
    have zp := g.Z_pos (A \ insert q S)
    have za := g.Z_pos A
    rw [div_le_iff₀ za] at ih ⊢
    rw [card_insert_of_notMem hq, pow_succ, mul_right_comm]
    rw [← div_eq_mul_inv, le_div_iff₀ h0]
    refine le_trans ?_ ih
    exact mul_le_mul_of_nonneg_left (by linarith) zp.le

lemma ratio_nonneg (A B : Finset P) : 0 ≤ g.Z A / g.Z B := (div_pos (g.Z_pos A) (g.Z_pos B)).le

lemma near_mono (Y : Finset E) (X : Finset P) {A B : Finset P} (h : A ⊆ B) : g.near Y X A ⊆ g.near Y X B :=
  filter_subset_filter _ h

structure Sparse (W : Finset P) (ε a : ℝ) : Prop where
  nonneg : 0 ≤ ε
  lt : ε < 1
  growth : 1 < a
  small : ∀ p ∈ W, ∑ X ∈ g.surfaces (g.edges p) (W.erase p),
    |g.term (g.f p) X| * (1 - ε)⁻¹ ^ (g.near (g.edges p) X W).card ≤ ε
  decay : ∀ p ∈ W, ∑ X ∈ g.surfaces (g.edges p) (W.erase p), |g.term (g.f p) X| *
    ((g.near (g.edges p) X W).card * (1 - ε)⁻¹ ^ ((g.near (g.edges p) X W).card + 1) * a ^ (X.card + 1)) ≤ 1

variable {g}

lemma one_le_inv {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1) : 1 ≤ (1 - ε)⁻¹ :=
  (one_le_inv₀ (by linarith)).mpr (by linarith)

theorem mean_le {W : Finset P} {ε a : ℝ} (s : g.Sparse W ε a) :
    ∀ n : ℕ, ∀ A ⊆ W, A.card = n → ∀ p ∈ W, p ∉ A → |g.mean (g.f p) A| ≤ ε := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA hn p hp hpA
    have hsub : A ⊆ W.erase p := fun q hq => mem_erase.mpr ⟨fun h => hpA (h ▸ hq), hA hq⟩
    rw [g.mean_eq (g.on p)]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (s.small p hp))
    refine le_trans (sum_le_sum fun X _ => ?_)
      (sum_le_sum_of_subset_of_nonneg (g.surfaces_mono _ hsub) fun X _ _ => mul_nonneg (abs_nonneg _)
        (pow_nonneg (by linarith [one_le_inv s.nonneg s.lt]) _))
    rw [abs_mul, abs_of_nonneg (g.ratio_nonneg _ _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    refine (g.ratio_le s.lt (fun B hB q hq hqB => ih B.card (hn ▸ card_lt_card hB) B (hB.1.trans hA) rfl q (hA hq) hqB)
      _ (filter_subset _ _)).trans ?_
    exact pow_le_pow_right₀ (one_le_inv s.nonneg s.lt) (card_le_card (g.near_mono _ _ hA))

lemma linked_reach {W X : Finset P} {Y : Finset E} {h : P → ℕ} {k : ℕ} (hl : g.Linked Y X) (hX : X ⊆ W)
    (root : ∀ q ∈ W, ¬ Disjoint (g.edges q) Y → k ≤ h q + 1)
    (lip : ∀ q ∈ W, ∀ r ∈ W, ¬ Disjoint (g.edges q) (g.edges r) → h r ≤ h q + 1) :
    ∀ q ∈ W, ¬ Disjoint (g.edges q) (g.span Y X) → k ≤ h q + X.card + 1 := by
  classical
  have grow : ∀ j : ℕ, X.filter (fun q => k ≤ h q + j) = X ∨ j ≤ (X.filter fun q => k ≤ h q + j).card := by
    intro j
    induction j with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ j ih =>
      have mono : X.filter (fun q => k ≤ h q + j) ⊆ X.filter fun q => k ≤ h q + (j + 1) := fun q hq => by
        obtain ⟨h1, h2⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨h1, by omega⟩
      rcases ih with ih | ih
      · left
        exact subset_antisymm (filter_subset _ _) (by rwa [ih] at mono)
      · by_cases e : X.filter (fun q => k ≤ h q + j) = X
        · left
          exact subset_antisymm (filter_subset _ _) (by rwa [e] at mono)
        · right
          have : ¬ g.Closed Y X (X.filter fun q => k ≤ h q + j) := fun hc => e (hl _ (filter_subset _ _) hc)
          unfold Closed at this
          push Not at this
          obtain ⟨q, hq, hd⟩ := this
          obtain ⟨hqX, hqn⟩ := mem_sdiff.mp hq
          have new : q ∈ X.filter fun q => k ≤ h q + (j + 1) := by
            refine mem_filter.mpr ⟨hqX, ?_⟩
            obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
            rcases mem_union.mp he' with hY | hU
            · have := root q (hX hqX) (not_disjoint_iff.mpr ⟨e, he, hY⟩)
              omega
            · obtain ⟨r, hr, her⟩ := mem_biUnion.mp hU
              obtain ⟨hrX, hrk⟩ := mem_filter.mp hr
              have := lip q (hX hqX) r (hX hrX) (not_disjoint_iff.mpr ⟨e, he, her⟩)
              omega
          have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mono, fun hh => hqn (hh ▸ new)⟩)
          omega
  have full : ∀ q ∈ X, k ≤ h q + X.card := by
    intro q hq
    have : X.filter (fun q => k ≤ h q + X.card) = X := by
      rcases grow X.card with h1 | h1
      · exact h1
      · exact eq_of_subset_of_card_le (filter_subset _ _) h1
    rw [← this] at hq
    exact (mem_filter.mp hq).2
  intro q hq hd
  obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
  rcases mem_union.mp he' with hY | hU
  · have := root q hq (not_disjoint_iff.mpr ⟨e, he, hY⟩)
    omega
  · obtain ⟨r, hr, her⟩ := mem_biUnion.mp hU
    have h1 := lip q hq r (hX hr) (not_disjoint_iff.mpr ⟨e, he, her⟩)
    have h2 := full r hr
    omega

def Agree (h : P → ℕ) (A B : Finset P) : Prop := ∀ q, 0 < h q → (q ∈ A ↔ q ∈ B)

lemma ratio_diff {W : Finset P} {ε a : ℝ} (s : g.Sparse W ε a) {h : P → ℕ} {N : ℕ}
    (ih : ∀ A ⊆ W, ∀ B ⊆ W, A.card + B.card < N → Agree h A B → ∀ q ∈ W, q ∉ A → q ∉ B →
      |g.mean (g.f q) A - g.mean (g.f q) B| ≤ 2 * a⁻¹ ^ h q) {δ : ℝ} (hδ : 0 ≤ δ) (S : Finset P) :
    ∀ A ⊆ W, ∀ B ⊆ W, A.card + B.card ≤ N → Agree h A B → S ⊆ A → S ⊆ B →
      (∀ q ∈ S, 2 * a⁻¹ ^ h q ≤ δ) →
      |g.Z (A \ S) / g.Z A - g.Z (B \ S) / g.Z B| ≤ S.card * (1 - ε)⁻¹ ^ (S.card + 1) * δ := by
  have h0 : 0 < 1 - ε := by linarith [s.lt]
  have t0 : 0 ≤ (1 - ε)⁻¹ := (inv_pos.mpr h0).le
  induction S using Finset.induction_on with
  | empty => intro A _ B _ _ _ _ _ _; simp [(g.Z_pos A).ne', (g.Z_pos B).ne']
  | insert q S hq ihS =>
    intro A hA B hB hN hAB hSA hSB hd
    have hqA := hSA (mem_insert_self q S)
    have hqB := hSB (mem_insert_self q S)
    have cA := card_erase_lt_of_mem hqA
    have cB := card_erase_lt_of_mem hqB
    have eA := (erase_subset q A).trans hA
    have eB := (erase_subset q B).trans hB
    have ag : Agree h (A.erase q) (B.erase q) := fun r hr => by
      simp only [mem_erase, hAB r hr]
    have sub : ∀ {D : Finset P}, insert q S ⊆ D → S ⊆ D.erase q := fun {D} hD r hr =>
      mem_erase.mpr ⟨fun e => hq (e ▸ hr), hD (mem_insert_of_mem hr)⟩
    have one := ihS (A.erase q) eA (B.erase q) eB (by omega) ag (sub hSA) (sub hSB)
      fun r hr => hd r (mem_insert_of_mem hr)
    have two := (ih _ eA _ eB (by omega) ag q (hA hqA) (notMem_erase q A) (notMem_erase q B)).trans
      (hd q (mem_insert_self q S))
    have form : ∀ {D : Finset P}, D ⊆ W → q ∈ D → g.Z (D \ insert q S) / g.Z D =
        g.Z (D.erase q \ S) / g.Z (D.erase q) * (1 + g.mean (g.f q) (D.erase q))⁻¹ := by
      intro D _ hqD
      have e1 : D \ insert q S = D.erase q \ S := by
        ext r
        by_cases hr : r = q <;> simp [hr]
      have e2 : g.Z D = g.Z (D.erase q) * (1 + g.mean (g.f q) (D.erase q)) := by
        rw [← Z_insert _ (notMem_erase q D), insert_erase hqD]
      rw [e1, e2, div_mul_eq_div_div, div_eq_mul_inv (_ / _)]
    have low : ∀ {D : Finset P}, D ⊆ W → q ∈ D → 1 - ε ≤ 1 + g.mean (g.f q) (D.erase q) := by
      intro D hD hqD
      have := (abs_le.mp (mean_le s _ _ ((erase_subset q D).trans hD) rfl q (hD hqD) (notMem_erase q D))).1
      linarith
    rw [form hA hqA, form hB hqB]
    set x := g.Z (A.erase q \ S) / g.Z (A.erase q)
    set x' := g.Z (B.erase q \ S) / g.Z (B.erase q)
    set m := g.mean (g.f q) (A.erase q)
    set m' := g.mean (g.f q) (B.erase q)
    have lm : 1 - ε ≤ 1 + m := low hA hqA
    have lm' : 1 - ε ≤ 1 + m' := low hB hqB
    have y1 : (1 + m)⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ h0 lm
    have y1' : (1 + m')⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ h0 lm'
    have y0 : 0 ≤ (1 + m)⁻¹ := inv_nonneg.mpr (by linarith)
    have y0' : 0 ≤ (1 + m')⁻¹ := inv_nonneg.mpr (by linarith)
    have x0' : 0 ≤ x' := g.ratio_nonneg _ _
    have x1' : x' ≤ (1 - ε)⁻¹ ^ S.card := g.ratio_le s.lt (fun D hD r hr hrD =>
      mean_le s _ D (hD.1.trans eB) rfl r (eB hr) hrD) S (sub hSB)
    have yd : |(1 + m)⁻¹ - (1 + m')⁻¹| ≤ (1 - ε)⁻¹ * (1 - ε)⁻¹ * δ := by
      have : (1 + m)⁻¹ - (1 + m')⁻¹ = (1 + m)⁻¹ * (1 + m')⁻¹ * (m' - m) := by
        have a1 : 1 + m ≠ 0 := by linarith
        have a2 : 1 + m' ≠ 0 := by linarith
        field_simp; ring
      rw [this, abs_mul, abs_of_nonneg (mul_nonneg y0 y0'), abs_sub_comm]
      exact mul_le_mul (mul_le_mul y1 y1' y0' t0) two (abs_nonneg _) (mul_nonneg t0 t0)
    have split : x * (1 + m)⁻¹ - x' * (1 + m')⁻¹ =
        (x - x') * (1 + m)⁻¹ + x' * ((1 + m)⁻¹ - (1 + m')⁻¹) := by ring
    rw [split, card_insert_of_notMem hq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg y0, abs_of_nonneg x0']
    calc |x - x'| * (1 + m)⁻¹ + x' * |(1 + m)⁻¹ - (1 + m')⁻¹|
        ≤ S.card * (1 - ε)⁻¹ ^ (S.card + 1) * δ * (1 - ε)⁻¹ +
          (1 - ε)⁻¹ ^ S.card * ((1 - ε)⁻¹ * (1 - ε)⁻¹ * δ) :=
          add_le_add (mul_le_mul one y1 y0 (by positivity)) (mul_le_mul x1' yd (abs_nonneg _) (by positivity))
      _ = ((S.card + 1 : ℕ) : ℝ) * (1 - ε)⁻¹ ^ (S.card + 1 + 1) * δ := by push_cast; ring

open Classical in
lemma mean_eq_on {G : Fun E} {Y : Finset E} (hG : On G Y) {A R : Finset P} (hA : A ⊆ R) :
    g.mean G A = ∑ X ∈ g.surfaces Y R,
      if X ⊆ A then g.term G X * (g.Z (A \ g.near Y X A) / g.Z A) else 0 := by
  rw [g.mean_eq hG, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext X
  simp only [mem_filter, mem_surfaces]
  exact ⟨fun h => ⟨⟨h.1.trans hA, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem mean_diff_of {W : Finset P} {ε a : ℝ} (s : g.Sparse W ε a) {h : P → ℕ}
    (lip : ∀ q ∈ W, ∀ r ∈ W, ¬ Disjoint (g.edges q) (g.edges r) → h r ≤ h q + 1)
    {A B R : Finset P} (hAR : A ⊆ R) (hBR : B ⊆ R) (hR : R ⊆ W) (hAB : Agree h A B)
    (ih : ∀ A' ⊆ W, ∀ B' ⊆ W, A'.card + B'.card < A.card + B.card → Agree h A' B' → ∀ q ∈ W, q ∉ A' →
      q ∉ B' → |g.mean (g.f q) A' - g.mean (g.f q) B'| ≤ 2 * a⁻¹ ^ h q)
    {G : Fun E} {Y : Finset E} (hG : On G Y) (hY : ∃ p ∈ W, ¬ Disjoint (g.edges p) Y) {k : ℕ}
    (root : ∀ q ∈ W, ¬ Disjoint (g.edges q) Y → k ≤ h q + 1) :
    |g.mean G A - g.mean G B| ≤ 2 * (∑ X ∈ g.surfaces Y R, |g.term G X| *
      ((g.near Y X W).card * (1 - ε)⁻¹ ^ ((g.near Y X W).card + 1) * a ^ (X.card + 1))) * a⁻¹ ^ k := by
  classical
  have t1 := one_le_inv s.nonneg s.lt
  have t0 : 0 ≤ (1 - ε)⁻¹ := by linarith
  have a1 := s.growth
  have a0 : 0 < a := by linarith
  have i0 : 0 ≤ a⁻¹ := (inv_pos.mpr a0).le
  have i1 : a⁻¹ ≤ 1 := inv_le_one_of_one_le₀ a1.le
  rw [mean_eq_on hG hAR, mean_eq_on hG hBR, ← sum_sub_distrib, mul_sum, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun X hX => ?_)
  obtain ⟨hXR, hl⟩ := g.mem_surfaces.mp hX
  have hXW := hXR.trans hR
  set n := (g.near Y X W).card
  have n1 : 1 ≤ n := by
    obtain ⟨p, hp, hd⟩ := hY
    exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hp, fun hh => hd (hh.mono_right subset_union_left)⟩⟩
  have n1' : (1 : ℝ) ≤ n := by exact_mod_cast n1
  have up : ∀ {D : Finset P}, D ⊆ W → g.Z (D \ g.near Y X D) / g.Z D ≤ (1 - ε)⁻¹ ^ n := fun {D} hD =>
    (g.ratio_le s.lt (fun B hB q hq hqB => mean_le s _ B (hB.1.trans hD) rfl q (hD hq) hqB)
      _ (filter_subset _ _)).trans (pow_le_pow_right₀ t1 (card_le_card (g.near_mono _ _ hD)))
  have hAW := hAR.trans hR
  have hBW := hBR.trans hR
  by_cases hk : k ≤ X.card + 1
  · have big : 1 ≤ a ^ (X.card + 1) * a⁻¹ ^ k := by
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos a0 k)]
      exact pow_le_pow_right₀ a1.le hk
    have one : ∀ {D : Finset P}, D ⊆ W →
        |if X ⊆ D then g.term G X * (g.Z (D \ g.near Y X D) / g.Z D) else 0| ≤
          |g.term G X| * (n * (1 - ε)⁻¹ ^ (n + 1) * a ^ (X.card + 1)) * a⁻¹ ^ k := by
      intro D hD
      have : (1 - ε)⁻¹ ^ n ≤ n * (1 - ε)⁻¹ ^ (n + 1) * a ^ (X.card + 1) * a⁻¹ ^ k := by
        calc (1 - ε)⁻¹ ^ n = 1 * (1 - ε)⁻¹ ^ n * 1 := by ring
          _ ≤ n * (1 - ε)⁻¹ ^ (n + 1) * (a ^ (X.card + 1) * a⁻¹ ^ k) := by
              refine mul_le_mul (mul_le_mul n1' (pow_le_pow_right₀ t1 (Nat.le_succ n)) (by positivity) (by positivity))
                big zero_le_one (by positivity)
          _ = _ := by ring
      split_ifs
      · rw [abs_mul, abs_of_nonneg (g.ratio_nonneg _ _), mul_assoc]
        exact mul_le_mul_of_nonneg_left ((up hD).trans this) (abs_nonneg _)
      · rw [abs_zero]; positivity
    calc _ ≤ _ := (abs_sub _ _).trans (add_le_add (one hAW) (one hBW))
      _ = _ := by ring
  · push Not at hk
    have deep : ∀ q ∈ W, ¬ Disjoint (g.edges q) (g.span Y X) → k - (X.card + 1) ≤ h q := fun q hq hd => by
      have := linked_reach hl hXW root lip q hq hd
      omega
    have pos : ∀ q ∈ W, ¬ Disjoint (g.edges q) (g.span Y X) → (q ∈ A ↔ q ∈ B) := fun q hq hd =>
      hAB q (by have := deep q hq hd; omega)
    have iff : X ⊆ A ↔ X ⊆ B := by
      have : ∀ q ∈ X, (q ∈ A ↔ q ∈ B) := fun q hq => pos q (hXW hq) fun hd => by
        obtain ⟨e, he⟩ := g.nonempty q
        exact disjoint_left.mp hd he (g.edges_subset_span Y hq he)
      exact ⟨fun hh q hq => (this q hq).mp (hh hq), fun hh q hq => (this q hq).mpr (hh hq)⟩
    have same : g.near Y X A = g.near Y X B := by
      ext q
      simp only [near, mem_filter]
      exact ⟨fun hh => ⟨(pos q (hAW hh.1) hh.2).mp hh.1, hh.2⟩, fun hh => ⟨(pos q (hBW hh.1) hh.2).mpr hh.1, hh.2⟩⟩
    have shift : a⁻¹ ^ (k - (X.card + 1)) = a ^ (X.card + 1) * a⁻¹ ^ k := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hk.le
      rw [hj, Nat.add_sub_cancel_left, pow_add a⁻¹, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ a0.ne', one_pow, one_mul]
    by_cases hXA : X ⊆ A
    · rw [ite_eq_left hXA, ite_eq_left (iff.mp hXA), ← mul_sub, abs_mul, ← same]
      have d := ratio_diff s ih (δ := 2 * a⁻¹ ^ (k - (X.card + 1))) (by positivity) (g.near Y X A) A hAW B hBW
        le_rfl hAB (filter_subset _ _) (by rw [same]; exact filter_subset _ _) fun q hq => by
          obtain ⟨h1, h2⟩ := mem_filter.mp hq
          exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one i0 i1 (deep q (hAW h1) h2)) (by norm_num)
      have cn : (g.near Y X A).card ≤ n := card_le_card (g.near_mono _ _ hAW)
      have cn' : ((g.near Y X A).card : ℝ) ≤ n := by exact_mod_cast cn
      have d' : ((g.near Y X A).card : ℝ) * (1 - ε)⁻¹ ^ ((g.near Y X A).card + 1) ≤ n * (1 - ε)⁻¹ ^ (n + 1) :=
        mul_le_mul cn' (pow_le_pow_right₀ t1 (by omega)) (by positivity) (by positivity)
      rw [shift] at d
      calc |g.term G X| * _ ≤ |g.term G X| * (n * (1 - ε)⁻¹ ^ (n + 1) * (2 * (a ^ (X.card + 1) * a⁻¹ ^ k))) :=
            mul_le_mul_of_nonneg_left (d.trans (mul_le_mul_of_nonneg_right d' (by positivity))) (abs_nonneg _)
        _ = _ := by ring
    · rw [ite_eq_right hXA, ite_eq_right (fun hh => hXA (iff.mpr hh)), sub_zero, abs_zero]
      positivity

theorem mean_diff {W : Finset P} {ε a : ℝ} (s : g.Sparse W ε a) {h : P → ℕ}
    (lip : ∀ q ∈ W, ∀ r ∈ W, ¬ Disjoint (g.edges q) (g.edges r) → h r ≤ h q + 1) :
    ∀ n : ℕ, ∀ A ⊆ W, ∀ B ⊆ W, A.card + B.card = n → Agree h A B → ∀ p ∈ W, p ∉ A → p ∉ B →
      |g.mean (g.f p) A - g.mean (g.f p) B| ≤ 2 * a⁻¹ ^ h p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hA B hB hn hAB p hp hpA hpB
    have sub : ∀ {D : Finset P}, D ⊆ W → p ∉ D → D ⊆ W.erase p := fun hD hpD q hq =>
      mem_erase.mpr ⟨fun e => hpD (e ▸ hq), hD hq⟩
    have key := mean_diff_of s lip (sub hA hpA) (sub hB hpB) (erase_subset p W) hAB
      (fun A' hA' B' hB' hc hag q hq h1 h2 => ih _ (hn ▸ hc) A' hA' B' hB' rfl hag q hq h1 h2)
      (g.on p) ⟨p, hp, fun hd => (g.nonempty p).ne_empty (disjoint_self.mp hd)⟩ (k := h p)
      fun q hq hd => lip q hq p hp hd
    refine key.trans ?_
    have := s.decay p hp
    have i0 : 0 ≤ a⁻¹ ^ h p := pow_nonneg (inv_nonneg.mpr (by linarith [s.growth])) _
    calc _ ≤ 2 * 1 * a⁻¹ ^ h p := by gcongr
      _ = _ := by ring

lemma mean_add (g : Gas E P) (F G : Fun E) (A : Finset P) : g.mean (F + G) A = g.mean F A + g.mean G A := by
  unfold mean
  rw [add_mul, haar_add, add_div]

lemma mean_smul (g : Gas E P) (c : ℝ) (F : Fun E) (A : Finset P) : g.mean (c • F) A = c * g.mean F A := by
  have : haar (c • F * g.all A) = c * haar (F * g.all A) := by
    unfold haar
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U => mul_assoc c (F U) (g.all A U))
  unfold mean
  rw [this, mul_div_assoc]

lemma mean_sum (g : Gas E P) {I : Type*} (s : Finset I) (F : I → Fun E) (A : Finset P) :
    g.mean (∑ i ∈ s, F i) A = ∑ i ∈ s, g.mean (F i) A := by
  unfold mean
  rw [sum_mul, haar_sum, sum_div]

end Gas

section Wilson

variable {L T : ℕ} [NeZero L] [NeZero T]

def scale (x : ℝ) : ℝ := ∫ u : SU2, Real.exp (x * SU2.normTrace u) ∂su2Haar

lemma scale_pos (x : ℝ) : 0 < scale x := by
  have c : Continuous fun u : SU2 => Real.exp (x * SU2.normTrace u) :=
    (continuous_const.mul SU2.continuous_normTrace).rexp
  unfold scale
  rw [integral_pos_iff_support_of_nonneg (fun u => (Real.exp_pos _).le) (integrable_haar c)]
  have : Function.support (fun u : SU2 => Real.exp (x * SU2.normTrace u)) = Set.univ :=
    Set.eq_univ_of_forall fun u => (Real.exp_pos _).ne'
  rw [this]
  simp

def traceFun (q : Plaq L T) : Fun (Link4 L T) := ⟨trace q, continuous_trace q⟩

def excess (x : ℝ) (q : Plaq L T) : Fun (Link4 L T) :=
  ⟨fun U => Real.exp (x * trace q U) / scale x - 1,
    ((continuous_const.mul (continuous_trace q)).rexp.div_const _).sub continuous_const⟩

lemma trace_update {q : Plaq L T} {e : Link4 L T} (he : e ∉ edges q) (U : Config4 L T) (u : SU2) :
    trace q (Function.update U e u) = trace q U :=
  trace_congr fun i hi => Function.update_of_ne (fun h : i = e => he (by rwa [← h])) _ _

lemma traceFun_on (q : Plaq L T) : On (traceFun q) (edges q) := fun _ he U u => trace_update he U u

def plaquettes (L T : ℕ) [NeZero L] [NeZero T] (x : ℝ) : Gas (Link4 L T) (Plaq L T) where
  edges := edges
  nonempty q := ⟨(q.1, q.2.1), by simp [edges, plaqLinks4]⟩
  f := excess x
  on q _ he U u := by
    change Real.exp (x * trace q _) / scale x - 1 = Real.exp (x * trace q U) / scale x - 1
    rw [trace_update he]
  pos q U := by
    change 0 < 1 + (Real.exp (x * trace q U) / scale x - 1)
    have := div_pos (Real.exp_pos (x * trace q U)) (scale_pos x)
    linarith

def SurfaceBound (β ε a C : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → x ≤ β → ∀ (L T : ℕ) [NeZero L] [NeZero T], 3 ≤ L → 3 ≤ T →
    (plaquettes L T x).Sparse (plaqs L T) ε a ∧
    ∀ p ∈ plaqs L T, ∑ X ∈ (plaquettes L T x).surfaces (edges p) (plaqs L T),
      |(plaquettes L T x).term (traceFun p) X| *
        (((plaquettes L T x).near (edges p) X (plaqs L T)).card *
          (1 - ε)⁻¹ ^ (((plaquettes L T x).near (edges p) X (plaqs L T)).card + 1) * a ^ (X.card + 1)) ≤ C

lemma weight_eq (x : ℝ) {w : Plaq L T → ℝ} {A : Finset (Plaq L T)} (hA : A ⊆ plaqs L T)
    (h1 : ∀ q ∈ A, w q = x) (h0 : ∀ q ∈ plaqs L T, q ∉ A → w q = 0) (U : Config4 L T) :
    gibbsWeight (action w) U = scale x ^ A.card * (plaquettes L T x).all A U := by
  have e1 : action w U = ∑ q ∈ A, x * trace q U := by
    rw [action_apply, ← sum_subset hA fun q hq hn => by rw [h0 q hq hn, zero_mul]]
    exact sum_congr rfl fun q hq => by rw [h1 q hq]
  have e2 : (plaquettes L T x).all A U = ∏ q ∈ A, Real.exp (x * trace q U) / scale x := by
    have : (plaquettes L T x).all A U = ∏ q ∈ A, (1 + excess x q U) := by
      simp [Gas.all, plaquettes]
    rw [this]
    refine prod_congr rfl fun q _ => ?_
    change 1 + (Real.exp (x * trace q U) / scale x - 1) = _
    ring
  unfold gibbsWeight
  rw [e1, Real.exp_sum, e2, prod_div_distrib, prod_const, mul_div_cancel₀ _ (pow_pos (scale_pos x) _).ne']

lemma expect_eq (x : ℝ) {w : Plaq L T → ℝ} {A : Finset (Plaq L T)} (hA : A ⊆ plaqs L T)
    (h1 : ∀ q ∈ A, w q = x) (h0 : ∀ q ∈ plaqs L T, q ∉ A → w q = 0) (F : Fun (Link4 L T)) :
    gibbsExpect (action w) F = (plaquettes L T x).mean F A := by
  have hs : scale x ^ A.card ≠ 0 := (pow_pos (scale_pos x) _).ne'
  have e1 : gibbsPartition (action w) = scale x ^ A.card * (plaquettes L T x).Z A := by
    unfold gibbsPartition Gas.Z haar
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall (weight_eq x hA h1 h0))
  have e2 : ∫ U, F U * gibbsWeight (action w) U ∂piHaar (Link4 L T) =
      scale x ^ A.card * haar (F * (plaquettes L T x).all A) := by
    unfold haar
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    change F U * gibbsWeight (action w) U = scale x ^ A.card * (F U * (plaquettes L T x).all A U)
    rw [weight_eq x hA h1 h0]
    ring
  unfold gibbsExpect Gas.mean
  rw [e1, e2, ← div_eq_inv_mul, mul_div_mul_left _ _ hs]

def reach (q : Plaq L T) : ℕ := (edges q).sup fun e => siteDist4 (base L T) e.1

lemma reach_near {q : Plaq L T} (hq : q ∈ plaqs L T) {e : Link4 L T} (he : e ∈ edges q) :
    reach q ≤ siteDist4 (base L T) e.1 + 1 :=
  Finset.sup_le fun _ he' => (siteDist4_triangle _ e.1 _).trans (Nat.add_le_add_left
    (siteDist4_le_one_of_mem_plaqLinks4 (ne_of_lt (mem_filter.mp (mem_plaqs.mp hq)).2) he he') _)

lemma origin_eq : origin L T = (1 / 6 : ℝ) • ∑ p ∈ plaqPairs4, traceFun (base L T, p) := by
  ext U
  change (1 / 6 : ℝ) * ∑ p ∈ plaqPairs4, trace (base L T, p) U = _
  simp [traceFun]

lemma plaqs_nonempty (L T : ℕ) [NeZero L] [NeZero T] : (plaqs L T).Nonempty :=
  univ_nonempty.product ⟨(0, 1), by decide⟩

lemma bound_nonneg {x ε a C : ℝ} (s : (plaquettes L T x).Sparse (plaqs L T) ε a)
    (b : ∀ p ∈ plaqs L T, ∑ X ∈ (plaquettes L T x).surfaces (edges p) (plaqs L T),
      |(plaquettes L T x).term (traceFun p) X| *
        (((plaquettes L T x).near (edges p) X (plaqs L T)).card *
          (1 - ε)⁻¹ ^ (((plaquettes L T x).near (edges p) X (plaqs L T)).card + 1) * a ^ (X.card + 1)) ≤ C) :
    0 ≤ C := by
  obtain ⟨q, hq⟩ := plaqs_nonempty L T
  have t0 : 0 ≤ (1 - ε)⁻¹ := (inv_pos.mpr (by linarith [s.lt])).le
  have a0 : 0 ≤ a := by linarith [s.growth]
  exact (sum_nonneg fun X _ => mul_nonneg (abs_nonneg _) (by positivity)).trans (b q hq)

theorem near_cube_of_surface {β ε a C : ℝ} (s : SurfaceBound β ε a C) (hβ : 0 ≤ β) : NearCube β := by
  classical
  have ha : 1 < a := (s 0 le_rfl hβ 3 3 le_rfl le_rfl).1.growth
  have hC : 0 ≤ C := by
    have h := s 0 le_rfl hβ 3 3 le_rfl le_rfl
    exact bound_nonneg h.1 h.2
  have a0 : 0 < a := by linarith
  refine ⟨a, 2 * C * a, ha, by positivity, ?_⟩
  intro L T K _ _ hK hKL hKT x hx0 hx1
  obtain ⟨sp, ob⟩ := s x hx0 hx1 L T (by omega) (by omega)
  set g := plaquettes L T x
  set B := (plaqs L T).filter fun q => cubeWeight L T K x q = x
  have full : meanRect L L L T x = g.mean (origin L T) (plaqs L T) := by
    rw [← full_expect (w := fun _ => x) fun _ _ => rfl]
    exact expect_eq x subset_rfl (fun _ _ => rfl) (fun q hq hn => absurd hq hn) _
  have cube : wilsonCubeExpect K x originPlaqAvg = g.mean (origin L T) B := by
    rw [← cube_expect hK hKL hKT]
    exact expect_eq x (filter_subset _ _) (fun q hq => (mem_filter.mp hq).2) (fun q hq hn =>
      (cubeWeight_cases K x q).resolve_left fun h => hn (mem_filter.mpr ⟨hq, h⟩)) _
  set h : Plaq L T → ℕ := fun q => K - 1 - reach q
  have lip : ∀ q ∈ plaqs L T, ∀ r ∈ plaqs L T, ¬ Disjoint (g.edges q) (g.edges r) → h r ≤ h q + 1 := by
    intro q hq r _ hd
    obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
    have h1 := reach_near hq (e := e) he
    have h2 : siteDist4 (base L T) e.1 ≤ reach r := le_sup (f := fun e => siteDist4 (base L T) e.1) he'
    change K - 1 - reach r ≤ K - 1 - reach q + 1
    omega
  have ag : Gas.Agree h (plaqs L T) B := by
    intro q hq
    refine ⟨fun hm => mem_filter.mpr ⟨hm, ?_⟩, fun hm => filter_subset _ _ hm⟩
    by_contra hne
    have he : ((q.1, q.2.1) : Link4 L T) ∈ edges q := by simp [edges, plaqLinks4]
    have h1 := cubeWeight_far hm hne he
    have h2 : siteDist4 (base L T) q.1 ≤ reach q := le_sup (f := fun e => siteDist4 (base L T) e.1) he
    change 0 < K - 1 - reach q at hq
    dsimp only at h1
    omega
  have one : ∀ p ∈ plaqPairs4, |g.mean (traceFun (base L T, p)) (plaqs L T) -
      g.mean (traceFun (base L T, p)) B| ≤ 2 * C * a⁻¹ ^ (K - 2) := by
    intro p hp
    have hm : ((base L T, p) : Plaq L T) ∈ plaqs L T := mem_plaqs.mpr hp
    have key := Gas.mean_diff_of sp lip subset_rfl (filter_subset _ _) subset_rfl ag
      (fun A' hA' B' hB' _ hag q hq h1 h2 => Gas.mean_diff sp lip _ A' hA' B' hB' rfl hag q hq h1 h2)
      (traceFun_on (base L T, p)) ⟨_, hm, fun hd => (g.nonempty (base L T, p)).ne_empty (disjoint_self.mp hd)⟩
      (k := K - 2) fun q hq hd => by
        obtain ⟨e, he, he'⟩ := not_disjoint_iff.mp hd
        have h1 := reach_near hq (e := e) he
        have h2 : siteDist4 (base L T) e.1 ≤ 1 :=
          siteDist4_le_one_of_mem_plaqLinks4 (e₁ := (base L T, p.1)) (ne_of_lt (mem_filter.mp hp).2)
            (by simp [plaqLinks4]) he'
        change K - 2 ≤ K - 1 - reach q + 1
        omega
    refine key.trans ?_
    have := ob _ hm
    gcongr
  have pw : a⁻¹ ^ (K - 2) ≤ a * a⁻¹ ^ (K - 1) := by
    rcases Nat.lt_or_ge K 2 with h2 | h2
    · have : K = 1 := by omega
      subst this
      simpa using ha.le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
      have e1 : 2 + j - 2 = j := by omega
      have e2 : 2 + j - 1 = j + 1 := by omega
      rw [e1, e2, pow_succ', ← mul_assoc, mul_inv_cancel₀ a0.ne', one_mul]
  rw [full, cube, origin_eq, Gas.mean_smul, Gas.mean_smul, Gas.mean_sum, Gas.mean_sum, ← mul_sub,
    ← sum_sub_distrib, abs_mul]
  have six : (plaqPairs4).card = 6 := by decide
  have sm := (abs_sum_le_sum_abs _ _).trans (sum_le_sum one)
  rw [sum_const, six, nsmul_eq_mul] at sm
  have V : (1 : ℝ) ≤ (L : ℝ) ^ 3 * T := by
    have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
    have h2 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1) h2
  have q0 : 0 ≤ a⁻¹ ^ (K - 1) := pow_nonneg (inv_pos.mpr a0).le _
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 6)]
  calc (1 / 6 : ℝ) * _ ≤ 1 / 6 * ((6 : ℕ) * (2 * C * a⁻¹ ^ (K - 2))) :=
        mul_le_mul_of_nonneg_left sm (by norm_num)
    _ = 2 * C * a⁻¹ ^ (K - 2) := by push_cast; ring
    _ ≤ 2 * C * (a * a⁻¹ ^ (K - 1)) := mul_le_mul_of_nonneg_left pw (by positivity)
    _ = 2 * C * a * 1 * a⁻¹ ^ (K - 1) := by ring
    _ ≤ 2 * C * a * ((L : ℝ) ^ 3 * T) * a⁻¹ ^ (K - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left V (by positivity)) q0

theorem volume_gap_of_surface_bound {β ε a C a_time : ℝ} (hβ : 0 ≤ β) (s : SurfaceBound β ε a C)
    (ha : 0 < a_time) :
    ∃ (n₀ : ℕ) (hn₀ : 3 ≤ n₀) (m : ℝ), 0 < m ∧
      ∀ (n : ℕ) (hn : n₀ ≤ n),
        have : NeZero n := ⟨by omega⟩
        TransferGap (wilsonPhysTransfer n n n β) (wilsonPhysVac n n n β)
          (wilsonTopEig n n n β) a_time m :=
  volume_gap_of_near_cube hβ (near_cube_of_surface s hβ) ha

end Wilson

end Results.YMSurfaceGap
