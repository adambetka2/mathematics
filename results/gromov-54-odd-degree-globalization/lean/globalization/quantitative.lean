module
public import globalization.proof
@[expose] public section
noncomputable section

/-!
# Quantitative Uniform Dimension Bounds, Noncompact Realizations, and Global Scaling/Bending
# (Gromov Question 54)

Extending `globalization/proof.lean` (`gromov54_compact`) in all directions noted in the README:

1. **Explicit dimension-tracked realization & embedding (`Realizes`, `EmbeddedBound`)**:
   - Exact polarization identity in `2^p` terms (`polarization_finset`):
     `∑_{S ⊆ Fin p} (-1)^{p - |S|} (∑_{k ∈ S} u k)^p = p! * ∏_{k : Fin p} u k`.
   - Quantitative monomial decomposition in `2^p` exact odd `p`-th powers (`realizes_monomial`),
     weighted `p`-th power `a(x) (dz)^p` in `2 * 2^p` powers (`realizes_weighted`), and
     weighted monomial `a(x) ∏ d(z_k)` in `2 * 4^p` powers (`realizes_weighted_monomial`).
2. **Uniform Dimension Bounds for Embedded (Including Noncompact!) Manifolds
   (`gromov54_uniform_embedded`)**:
   - On ANY smooth manifold `M` (compact OR **noncompact**!) equipped with an `N`-dimensional
     smooth embedding `e : M → ℝ^N` with injective differential, EVERY smooth odd-degree
     symmetric `p`-form (`p ≥ 3` odd) represented in the ambient frame `d(e_i)` embeds in the
     **explicit uniform dimension `2 * N + N^p * (2 * 4^p)`** — depending ONLY on `(N, p)`!
   - Corollary **`gromov54_compact_uniform_ambient`**: Every compact smooth manifold `M` admits
     a single uniform dimension `Q(M, p)` independent of the tensor `g`.
3. **Global Scaling, Bending, Zero-Form Embedding, and Fixed-Dimension Homotopy Lifting**:
   - **`embeddedBound_scale_ne_zero`**: Global scaling `g ↦ c · g` (`c ≠ 0`) with **zero**
     dimension increase (`q` unchanged).
   - **`embeddedBound_zero`**: Global zero-pullback embedding `∑ (d f_i)^p = 0` on any
     embedded (or compact) manifold.
   - **`embeddedBound_bend`** & **`embeddedBound_bend_compact`**: Global additive bending
     `g ↦ g + h` preserving both global embedding and injective differential.
   - **`embeddedBound_homotopy`**: Any two realized odd-degree forms `g₀, g₁` (`q₀, q₁`) are
     connected by an explicit global linear homotopy `(1 - t) g₀ + t g₁` (`∀ t : ℝ`) inside
     the single fixed dimension `q₀ + q₁`.
-/

namespace Wave3.Global
open scoped ContDiff Manifold
open Topology

/-! ### 1. Explicit combinatorial polarization identity in `2^p` terms -/

section Polarization

private lemma sum_pow_expand {p : ℕ} (S : Finset (Fin p)) (u : Fin p → ℝ) :
    (∑ k ∈ S, u k) ^ p =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin p => S), ∏ j : Fin p, u (f j) := by
  have h := Fintype.sum_pow (f := fun k : S => u k.1) p
  rw [Finset.sum_coe_sort] at h
  rw [h]
  refine Finset.sum_bij (fun (g : Fin p → S) _ => fun j => (g j).1) ?_ ?_ ?_ ?_
  · intro g _
    rw [Fintype.mem_piFinset]
    intro j; exact (g j).2
  · intro g₁ _ g₂ _ heq
    funext j; exact Subtype.ext (congrFun heq j)
  · intro f hf
    rw [Fintype.mem_piFinset] at hf
    exact ⟨fun j => ⟨f j, hf j⟩, Finset.mem_univ _, rfl⟩
  · intro g _; rfl

private lemma finset_alt_sum_supset {p : ℕ} (R : Finset (Fin p)) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) => R ⊆ S),
      (-1 : ℝ) ^ (p - S.card) = if R = Finset.univ then 1 else 0 := by
  by_cases hR : R = Finset.univ
  · subst hR
    have hfilt : Finset.univ.filter (fun S : Finset (Fin p) => Finset.univ ⊆ S) = {Finset.univ} := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => Finset.Subset.antisymm (Finset.subset_univ S) h, fun h => h ▸ Finset.Subset.rfl⟩
    rw [hfilt, Finset.sum_singleton, Finset.card_univ, Fintype.card_fin, Nat.sub_self, pow_zero]
    simp
  · simp only [hR, ↓reduceIte]
    let C : Finset (Fin p) := Finset.univ \ R
    have hCne : C.Nonempty := by
      apply Finset.ne_empty_iff_nonempty.mp
      intro h0
      apply hR
      ext x
      simp only [Finset.mem_univ, iff_true]
      by_contra hx
      have : x ∈ C := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
      rw [h0] at this; exact Finset.notMem_empty x this
    have hbij : ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin p) => R ⊆ S), (-1 : ℝ) ^ (p - S.card) =
        ∑ T ∈ C.powerset, (-1 : ℝ) ^ (C.card - T.card) := by
      refine Finset.sum_bij (fun S _ => S \ R) ?_ ?_ ?_ ?_
      · intro S _
        rw [Finset.mem_powerset]
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        have h1 : R ⊆ S₁ := (Finset.mem_filter.mp hS₁).2
        have h2 : R ⊆ S₂ := (Finset.mem_filter.mp hS₂).2
        have hu1 : S₁ = (S₁ \ R) ∪ R := (Finset.sdiff_union_of_subset h1).symm
        have hu2 : S₂ = (S₂ \ R) ∪ R := (Finset.sdiff_union_of_subset h2).symm
        rw [hu1, hu2, heq]
      · intro T hT
        rw [Finset.mem_powerset] at hT
        refine ⟨T ∪ R, ?_, ?_⟩
        · simp
        · ext x
          simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨h1 | h1, h2⟩
            · exact h1
            · exact (h2 h1).elim
          · intro hx
            exact ⟨Or.inl hx, (Finset.mem_sdiff.mp (hT hx)).2⟩
      · intro S hS
        have hRS : R ⊆ S := (Finset.mem_filter.mp hS).2
        have hcardC : C.card = p - R.card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ R), Finset.card_univ, Fintype.card_fin]
        have hcardSR : (S \ R).card = S.card - R.card := Finset.card_sdiff_of_subset hRS
        have hle1 : R.card ≤ S.card := Finset.card_le_card hRS
        have hle2 : S.card ≤ p := by
          simpa [Fintype.card_fin] using Finset.card_le_univ S
        congr 1
        omega
    rw [hbij]
    have hpow : ∑ T ∈ C.powerset, (-1 : ℝ) ^ (C.card - T.card) =
        ∑ T ∈ C.powerset, (-1 : ℝ) ^ T.card := by
      refine Finset.sum_bij (fun T _ => C \ T) ?_ ?_ ?_ ?_
      · intro T _; exact Finset.mem_powerset.mpr Finset.sdiff_subset
      · intro T₁ hT₁ T₂ hT₂ heq
        have h1 := Finset.mem_powerset.mp hT₁
        have h2 := Finset.mem_powerset.mp hT₂
        rw [← Finset.sdiff_sdiff_eq_self h1, ← Finset.sdiff_sdiff_eq_self h2, heq]
      · intro U hU
        have hUC := Finset.mem_powerset.mp hU
        exact ⟨C \ U, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hUC⟩
      · intro T hT
        rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
    rw [hpow]
    have hbin : ∑ T ∈ C.powerset, (-1 : ℝ) ^ T.card = ((-1 : ℝ) + 1) ^ C.card := by
      have := Finset.sum_powerset_apply_card (x := C) (f := fun k => (-1 : ℝ) ^ k)
      rw [this, add_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp [mul_comm]
    rw [hbin, neg_add_cancel, zero_pow hCne.card_pos.ne']

/-- **Classical Polarization Identity in `2^p` terms**:
`∑_{S ⊆ Fin p} (-1)^{p - |S|} (∑_{k ∈ S} u k)^p = p! * ∏_{k : Fin p} u k`. -/
theorem polarization_finset {p : ℕ} (u : Fin p → ℝ) :
    ∑ S : Finset (Fin p), (-1 : ℝ) ^ (p - S.card) * (∑ k ∈ S, u k) ^ p =
      (Nat.factorial p : ℝ) * ∏ k : Fin p, u k := by
  simp_rw [sum_pow_expand, Finset.mul_sum]
  have hfilt : ∀ S : Finset (Fin p),
      ∑ f ∈ Fintype.piFinset (fun _ : Fin p => S), (-1 : ℝ) ^ (p - S.card) * ∏ j : Fin p, u (f j) =
      ∑ f : Fin p → Fin p,
        if Finset.univ.image f ⊆ S then (-1 : ℝ) ^ (p - S.card) * ∏ j : Fin p, u (f j) else 0 := by
    intro S
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext f
    simp only [Fintype.mem_piFinset, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.image_subset_iff]
    exact ⟨fun h j _ => h j, fun h j => h j trivial⟩
  simp_rw [hfilt]
  rw [Finset.sum_comm]
  have hinner : ∀ f : Fin p → Fin p,
      (∑ S : Finset (Fin p),
        if Finset.univ.image f ⊆ S then (-1 : ℝ) ^ (p - S.card) * ∏ j : Fin p, u (f j) else 0) =
      if Function.Bijective f then ∏ k : Fin p, u k else 0 := by
    intro f
    rw [← Finset.sum_filter, ← Finset.sum_mul, finset_alt_sum_supset]
    have hbij_iff : Finset.univ.image f = Finset.univ ↔ Function.Bijective f := by
      constructor
      · intro h
        have hsurj : Function.Surjective f := fun y => by
          have : y ∈ Finset.univ.image f := by rw [h]; exact Finset.mem_univ y
          obtain ⟨x, _, hx⟩ := Finset.mem_image.mp this
          exact ⟨x, hx⟩
        exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
      · intro h
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
        exact h.2 y
    by_cases hf : Function.Bijective f
    · have him : Finset.univ.image f = Finset.univ := hbij_iff.mpr hf
      simp only [him, hf, ↓reduceIte, one_mul]
      let e : Equiv.Perm (Fin p) := Equiv.ofBijective f hf
      exact Equiv.prod_comp e u
    · have him : Finset.univ.image f ≠ Finset.univ := fun h => hf (hbij_iff.mp h)
      simp only [him, hf, ↓reduceIte, zero_mul]
  simp_rw [hinner]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard : (Finset.univ.filter (fun f : Fin p → Fin p => Function.Bijective f)).card =
      Fintype.card (Equiv.Perm (Fin p)) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun f hf => Equiv.ofBijective f (Finset.mem_filter.mp hf).2)
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro f₁ _ f₂ _ h
      funext x; exact congrArg (fun e : Equiv.Perm (Fin p) => e x) h
    · intro e _
      exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.bijective⟩, Equiv.ext fun _ => rfl⟩
  rw [hcard, Fintype.card_perm, Fintype.card_fin]

end Polarization

/-! ### 2. Dimension-tracked odd-degree realization, scaling, bending, and uniform bounds -/

section Quantitative

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Sign-preserving real `p`-th root for odd `p`. -/
def oddRoot (p : ℕ) (a : ℝ) : ℝ :=
  if 0 ≤ a then a ^ ((p : ℝ)⁻¹) else -((-a) ^ ((p : ℝ)⁻¹))

lemma oddRoot_pow {p : ℕ} (ho : Odd p) (a : ℝ) : oddRoot p a ^ p = a := by
  have hn : p ≠ 0 := by rcases ho with ⟨k, rfl⟩; omega
  unfold oddRoot
  split_ifs with ha
  · exact Real.rpow_inv_natCast_pow ha hn
  · rw [ho.neg_pow, Real.rpow_inv_natCast_pow (neg_nonneg.mpr (le_of_not_ge ha)) hn, neg_neg]

lemma oddRoot_ne_zero {p : ℕ} (ho : Odd p) {a : ℝ} (ha : a ≠ 0) : oddRoot p a ≠ 0 := by
  intro h0
  have h := oddRoot_pow ho a
  rw [h0, zero_pow (by rcases ho with ⟨k, rfl⟩; omega)] at h
  exact ha h.symm

/-- Dimension-tracked exact `p`-th power realization (no embedding requirement). -/
def Realizes (I : ModelWithCorners ℝ E H) (p q : ℕ) (g : TM I M → ℝ) : Prop :=
  ∃ f : Fin q → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
    ∀ w, (∑ i, d I (f i) w ^ p) = g w

/-- Dimension-tracked global smooth embedding realizing the odd-degree tensor `g`. -/
def EmbeddedBound (I : ModelWithCorners ℝ E H) (p q : ℕ) (g : TM I M → ℝ) : Prop :=
  ∃ f : Fin q → M → ℝ, (∀ i, ContMDiff I 𝓘(ℝ) ∞ (f i)) ∧
    IsEmbedding (fun x => fun i => f i x) ∧
    (∀ x, Function.Injective (fun v : TangentSpace I x => fun i => d I (f i) ⟨x, v⟩)) ∧
    ∀ w, (∑ i, d I (f i) w ^ p) = g w

lemma realizes_add {p q₁ q₂ : ℕ} {g₁ g₂ : TM I M → ℝ}
    (h₁ : Realizes I p q₁ g₁) (h₂ : Realizes I p q₂ g₂) :
    Realizes I p (q₁ + q₂) (fun w => g₁ w + g₂ w) := by
  obtain ⟨f₁, hf₁, he₁⟩ := h₁
  obtain ⟨f₂, hf₂, he₂⟩ := h₂
  refine ⟨Fin.append f₁ f₂, fun i => Fin.addCases (fun j => by simpa using hf₁ j)
    (fun j => by simpa using hf₂ j) i, fun w => ?_⟩
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  exact congrArg₂ (· + ·) (he₁ w) (he₂ w)

lemma realizes_smul {p q : ℕ} (ho : Odd p) {g : TM I M → ℝ} (c : ℝ)
    (hg : Realizes I p q g) : Realizes I p q (fun w => c * g w) := by
  obtain ⟨f, hf, he⟩ := hg
  let r := oddRoot p c
  refine ⟨fun i x => r * f i x,
    fun i => (show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul (hf i),
    fun w => ?_⟩
  have hd : ∀ i, d I (fun x => r * f i x) w = r * d I (f i) w := fun i => by
    change mvfderiv I (r • f i) w.1 w.2 = r * mvfderiv I (f i) w.1 w.2
    rw [mvfderiv_const_smul]; rfl
  simp_rw [hd, mul_pow, ← Finset.mul_sum, he w]
  dsimp only [r]
  rw [oddRoot_pow ho c]

lemma realizes_finset_sum {p K q : ℕ} {g : Fin K → TM I M → ℝ}
    (hg : ∀ α : Fin K, Realizes I p q (g α)) :
    Realizes I p (K * q) (fun w => ∑ α : Fin K, g α w) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨Fin.elim0, fun i => Fin.elim0 i, fun _ => by simp⟩
  | succ K ih =>
    have hmul : (K + 1) * q = K * q + q := by ring
    rw [hmul]
    have hfun : (fun w => ∑ α : Fin (K + 1), g α w) =
        fun w => (∑ α : Fin K, g α.castSucc w) + g (Fin.last K) w := by
      funext w; exact Fin.sum_univ_castSucc _
    rw [hfun]
    exact realizes_add (ih fun α => hg α.castSucc) (hg (Fin.last K))

/-- Every `p`-fold product of differentials `∏_{k : Fin p} d(z_k)` is realized by
**exactly `2^p`** global odd `p`-th powers via `polarization_finset`. -/
theorem realizes_monomial {p : ℕ} (ho : Odd p)
    (z : Fin p → M → ℝ) (hz : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (z k)) :
    Realizes I p (2 ^ p) (fun w => ∏ k : Fin p, d I (z k) w) := by
  let e : Fin (2 ^ p) ≃ Finset (Fin p) :=
    (Equiv.cast (congrArg Fin (by simp))).trans (Fintype.equivFin (Finset (Fin p))).symm
  let c (S : Finset (Fin p)) : ℝ := (-1 : ℝ) ^ (p - S.card) / (Nat.factorial p : ℝ)
  let f : Fin (2 ^ p) → M → ℝ := fun idx x =>
    oddRoot p (c (e idx)) * ∑ k ∈ e idx, z k x
  have hsum_cd : ∀ S : Finset (Fin p), ContMDiff I 𝓘(ℝ) ∞ (fun x => ∑ k ∈ S, z k x) := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => simp [contMDiff_const]
    | insert a s ha ih =>
      have hfun : (fun x => ∑ k ∈ insert a s, z k x) = fun x => z a x + ∑ k ∈ s, z k x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun]; exact (hz a).add ih
  have hsum_d : ∀ (S : Finset (Fin p)) (w : TM I M),
      d I (fun x => ∑ k ∈ S, z k x) w = ∑ k ∈ S, d I (z k) w := by
    intro S w
    classical
    induction S using Finset.induction_on with
    | empty => simp [d, mvfderiv_const]
    | insert a s ha ih =>
      have hfun : (fun x => ∑ k ∈ insert a s, z k x) = fun x => z a x + ∑ k ∈ s, z k x := by
        funext x; exact Finset.sum_insert ha
      rw [hfun, Finset.sum_insert ha, ← ih]
      change mvfderiv I (z a + fun x => ∑ k ∈ s, z k x) w.1 w.2 = _
      exact congrArg (fun L => L w.2)
        (mvfderiv_add ((hz a).mdifferentiable (by simp) w.1)
          ((hsum_cd s).mdifferentiable (by simp) w.1))
  refine ⟨f, fun idx =>
    (show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => oddRoot p (c (e idx))) from contMDiff_const).smul
      (hsum_cd (e idx)), fun w => ?_⟩
  have hterm : ∀ idx : Fin (2 ^ p),
      d I (f idx) w ^ p = c (e idx) * (∑ k ∈ e idx, d I (z k) w) ^ p := by
    intro idx
    have hd : d I (f idx) w = oddRoot p (c (e idx)) * d I (fun x => ∑ k ∈ e idx, z k x) w := by
      change mvfderiv I (oddRoot p (c (e idx)) • fun x => ∑ k ∈ e idx, z k x) w.1 w.2 = _
      rw [mvfderiv_const_smul]; rfl
    rw [hd, hsum_d, mul_pow, oddRoot_pow ho]
  simp_rw [hterm]
  rw [Equiv.sum_comp e (fun S => c S * (∑ k ∈ S, d I (z k) w) ^ p)]
  have hfac : (Nat.factorial p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
  have hpol := polarization_finset (fun k : Fin p => d I (z k) w)
  have hlhs : ∑ S : Finset (Fin p), c S * (∑ k ∈ S, d I (z k) w) ^ p =
      (∑ S : Finset (Fin p), (-1 : ℝ) ^ (p - S.card) * (∑ k ∈ S, d I (z k) w) ^ p) /
        (Nat.factorial p : ℝ) := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun S _ => by simp only [c]; ring
  rw [hlhs, hpol, mul_div_cancel_left₀ _ hfac]

/-- Every weighted exact power `a(x) * (d z)^p` (`p ≥ 3` odd) is realized by
**`2 * 2^p`** global odd `p`-th powers via the product rule + `realizes_monomial`. -/
theorem realizes_weighted {p : ℕ} (hp : 2 ≤ p) (ho : Odd p)
    {a z : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a) (hz : ContMDiff I 𝓘(ℝ) ∞ z) :
    Realizes I p (2 * 2 ^ p) (fun w => a w.1 * d I z w ^ p) := by
  let z1 : Fin p → M → ℝ := fun k => if k.1 = 0 then fun x => a x * z x else z
  let z2 : Fin p → M → ℝ := fun k =>
    if k.1 = 0 then a else if k.1 = 1 then fun x => z x * z x else z
  have hz1 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (z1 k) := fun k => by
    dsimp only [z1]; split_ifs
    · exact ha.smul hz
    · exact hz
  have hz2 : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (z2 k) := fun k => by
    dsimp only [z2]; split_ifs
    · exact ha
    · exact hz.smul hz
    · exact hz
  have h1 := realizes_monomial ho z1 hz1
  have h2 := realizes_smul ho (-(2 : ℝ)⁻¹) (realizes_monomial ho z2 hz2)
  have hcomb := realizes_add h1 h2
  rw [show 2 ^ p + 2 ^ p = 2 * 2 ^ p by ring] at hcomb
  convert hcomb using 1
  funext w
  have da := ha.mdifferentiable (by simp) w.1
  have dz := hz.mdifferentiable (by simp) w.1
  have hp1 : ∏ k : Fin p, d I (z1 k) w = d I (fun x => a x * z x) w * d I z w ^ (p - 1) := by
    let k0 : Fin p := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
    have hk0 : d I (z1 k0) w = d I (fun x => a x * z x) w := by simp [z1, k0]
    have hrest : ∏ k ∈ Finset.univ.erase k0, d I (z1 k) w = d I z w ^ (p - 1) := by
      have heq : ∀ k ∈ Finset.univ.erase k0, d I (z1 k) w = d I z w := fun k hk => by
        have hne : k.1 ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        simp [z1, hne]
      rw [Finset.prod_congr rfl heq, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
    rw [hk0, hrest]
  have hp2 : ∏ k : Fin p, d I (z2 k) w =
      d I a w * d I (fun x => z x * z x) w * d I z w ^ (p - 2) := by
    let k0 : Fin p := ⟨0, by omega⟩
    let k1 : Fin p := ⟨1, by omega⟩
    have h10 : k1 ≠ k0 := fun h => by have := congrArg Fin.val h; simp [k0, k1] at this
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k0)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase k0) _ (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ k1⟩)]
    have hk0 : d I (z2 k0) w = d I a w := by simp [z2, k0]
    have hk1 : d I (z2 k1) w = d I (fun x => z x * z x) w := by simp [z2, k1]
    have hrest : ∏ k ∈ (Finset.univ.erase k0).erase k1, d I (z2 k) w = d I z w ^ (p - 2) := by
      have heq : ∀ k ∈ (Finset.univ.erase k0).erase k1, d I (z2 k) w = d I z w := fun k hk => by
        have hne1 : k.1 ≠ 1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
        have hne0 : k.1 ≠ 0 := fun h =>
          (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1 (Fin.ext h)
        simp [z2, hne0, hne1]
      rw [Finset.prod_congr rfl heq, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ k1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin,
        Nat.sub_sub]
    rw [hk0, hk1, hrest, mul_assoc]
  rw [hp1, hp2]
  have hmul1 : d I (fun x => a x * z x) w = a w.1 * d I z w + z w.1 * d I a w := by
    change mvfderiv I (a * z) w.1 w.2 = _
    simp [d, mvfderiv_mul da dz]
  have hmul2 : d I (fun x => z x * z x) w = 2 * z w.1 * d I z w := by
    change mvfderiv I (z * z) w.1 w.2 = _
    simp [d, mvfderiv_mul dz dz]
    ring
  rw [hmul1, hmul2]
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  have hsub1 : r + 2 - 1 = r + 1 := by omega
  have hsub2 : r + 2 - 2 = r := by omega
  rw [hsub1, hsub2]
  ring

/-- Every weighted monomial `a(x) * ∏_{k : Fin p} d(z_k)` (`p ≥ 3` odd) is realized by
**`2 * 4^p`** global odd `p`-th powers. -/
theorem realizes_weighted_monomial {p : ℕ} (hp : 2 ≤ p) (ho : Odd p)
    {a : M → ℝ} (ha : ContMDiff I 𝓘(ℝ) ∞ a)
    (z : Fin p → M → ℝ) (hz : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (z k)) :
    Realizes I p (2 * 4 ^ p) (fun w => a w.1 * ∏ k : Fin p, d I (z k) w) := by
  obtain ⟨h, hh, he⟩ := realizes_monomial ho z hz
  have hsum := realizes_finset_sum (fun i : Fin (2 ^ p) => realizes_weighted hp ho ha (hh i))
  have hdim : 2 ^ p * (2 * 2 ^ p) = 2 * 4 ^ p := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_pow]; ring
  rw [hdim] at hsum
  convert hsum using 1
  funext w
  rw [← Finset.mul_sum, he w]

/-- **Global Scaling (Exact Same Dimension `q`)**: For ANY nonzero scalar `c ≠ 0` and odd `p`,
scaling an odd-degree embedding `g ↦ c · g` preserves global embedding, injective
differential, and the exact target dimension `q`. -/
theorem embeddedBound_scale_ne_zero {p q : ℕ} (ho : Odd p) {g : TM I M → ℝ}
    {c : ℝ} (hc : c ≠ 0) (hg : EmbeddedBound I p q g) :
    EmbeddedBound I p q (fun w => c * g w) := by
  obtain ⟨f, hf, hemb, hinj, hpull⟩ := hg
  let r := oddRoot p c
  have hr : r ≠ 0 := oddRoot_ne_zero ho hc
  let F : Fin q → M → ℝ := fun i x => r * f i x
  have hF : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (F i) := fun i =>
    (show ContMDiff I 𝓘(ℝ) ∞ (fun _ : M => r) from contMDiff_const).smul (hf i)
  let hscale_homeo : Homeomorph (Fin q → ℝ) (Fin q → ℝ) :=
    { toFun := fun v i => r * v i
      invFun := fun v i => r⁻¹ * v i
      left_inv := fun v => funext fun i => by simp [hr]
      right_inv := fun v => funext fun i => by simp [hr]
      continuous_toFun := continuous_pi fun i => continuous_const.mul (continuous_apply i)
      continuous_invFun := continuous_pi fun i => continuous_const.mul (continuous_apply i) }
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · have hcomp : (fun x i => F i x) = hscale_homeo ∘ fun x i => f i x := by funext x i; rfl
    rw [hcomp]
    exact hscale_homeo.isEmbedding.comp hemb
  · intro x v w heq
    apply hinj x
    funext i
    have hi : r * d I (f i) ⟨x, v⟩ = r * d I (f i) ⟨x, w⟩ := by
      have := congrFun heq i
      change mvfderiv I (r • f i) x v = mvfderiv I (r • f i) x w at this
      simpa [d, mvfderiv_const_smul] using this
    exact mul_left_cancel₀ hr hi
  · intro w
    have hd : ∀ i, d I (F i) w = r * d I (f i) w := fun i => by
      change mvfderiv I (r • f i) w.1 w.2 = _
      rw [mvfderiv_const_smul]; rfl
    simp_rw [hd, mul_pow, ← Finset.mul_sum, hpull w]
    dsimp only [r]
    rw [oddRoot_pow ho c]

/-- **Global Additive Bending**: Appending any `q₂`-component realization of `h` to an
existing `q₁`-component embedding realizing `g` produces a `(q₁ + q₂)`-component global
embedding with injective differential realizing `g + h`. -/
theorem embeddedBound_bend {p q₁ q₂ : ℕ} {g h : TM I M → ℝ}
    (hg : EmbeddedBound I p q₁ g) (hh : Realizes I p q₂ h) :
    EmbeddedBound I p (q₁ + q₂) (fun w => g w + h w) := by
  obtain ⟨f₁, hf₁, hemb₁, hinj₁, hpull₁⟩ := hg
  obtain ⟨f₂, hf₂, hpull₂⟩ := hh
  let F : Fin (q₁ + q₂) → M → ℝ := Fin.append f₁ f₂
  have hF : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (F i) := fun i =>
    Fin.addCases (fun j => by simpa [F] using hf₁ j) (fun j => by simpa [F] using hf₂ j) i
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · -- Global topological embedding via projection onto the first `q₁` coordinates
    let proj : (Fin (q₁ + q₂) → ℝ) → (Fin q₁ → ℝ) := fun v j => v (Fin.castAdd q₂ j)
    have hproj_cont : Continuous proj := continuous_pi fun j => continuous_apply _
    have hF_cont : Continuous (fun x i => F i x) := continuous_pi fun i => (hF i).continuous
    have hcomp : proj ∘ (fun x i => F i x) = fun x j => f₁ j x := by
      funext x j; simp [proj, F]
    have hcomp_emb : IsEmbedding (proj ∘ fun x i => F i x) := by rw [hcomp]; exact hemb₁
    exact hcomp_emb.of_comp hF_cont hproj_cont
  · intro x v w heq
    apply hinj₁ x
    funext j
    have := congrFun heq (Fin.castAdd q₂ j)
    simpa [F] using this
  · intro w
    rw [Fin.sum_univ_add]
    simp only [F, Fin.append_left, Fin.append_right]
    exact congrArg₂ (· + ·) (hpull₁ w) (hpull₂ w)

/-- **Fixed-Dimension Global Linear Homotopy**: Any two realized odd-degree forms
`g₀, g₁` (`EmbeddedBound I p q₀ g₀`, `EmbeddedBound I p q₁ g₁`) are joined by an explicit
global linear deformation `(1 - t) g₀ + t g₁` for **every** `t : ℝ`, staying inside the
single fixed dimension `q₀ + q₁` with global embedding and injective differential at every `t`! -/
theorem embeddedBound_homotopy {p q₀ q₁ : ℕ} (ho : Odd p) {g₀ g₁ : TM I M → ℝ}
    (h₀ : EmbeddedBound I p q₀ g₀) (h₁ : EmbeddedBound I p q₁ g₁) (t : ℝ) :
    EmbeddedBound I p (q₀ + q₁) (fun w => (1 - t) * g₀ w + t * g₁ w) := by
  by_cases ht : t = 0
  · subst ht
    have hp0 : p ≠ 0 := by rcases ho with ⟨k, rfl⟩; omega
    have h0_real : Realizes I p q₁ (fun _ : TM I M => (0 : ℝ)) :=
      ⟨fun _ _ => 0, fun _ => contMDiff_const, fun w => by
        simp [d, mvfderiv_const, zero_pow hp0]⟩
    simpa using embeddedBound_bend h₀ h0_real
  · have h1_sc := embeddedBound_scale_ne_zero ho ht h₁
    have h0_sc : Realizes I p q₀ (fun w => (1 - t) * g₀ w) := by
      obtain ⟨f₀, hf₀, _, _, hp₀⟩ := h₀
      exact realizes_smul ho (1 - t) ⟨f₀, hf₀, hp₀⟩
    have hbend := embeddedBound_bend h1_sc h0_sc
    obtain ⟨F, hF, hemb, hinj, hpull⟩ := hbend
    let swap : Fin (q₀ + q₁) ≃ Fin (q₁ + q₀) := Equiv.cast (congrArg Fin (Nat.add_comm q₀ q₁))
    let swapSpace : (Fin (q₁ + q₀) → ℝ) ≃ₜ (Fin (q₀ + q₁) → ℝ) :=
      { toFun := fun v i => v (swap i)
        invFun := fun v j => v (swap.symm j)
        left_inv := fun v => funext fun j => by simp
        right_inv := fun v => funext fun i => by simp
        continuous_toFun := continuous_pi fun i => continuous_apply (swap i)
        continuous_invFun := continuous_pi fun j => continuous_apply (swap.symm j) }
    refine ⟨fun i => F (swap i), fun i => hF (swap i), ?_, ?_, ?_⟩
    · have hfun : (fun x i => F (swap i) x) = swapSpace ∘ (fun x i => F i x) := rfl
      rw [hfun]
      exact swapSpace.isEmbedding.comp hemb
    · intro x v w heq
      apply hinj x
      funext j
      have := congrFun heq (swap.symm j)
      simpa using this
    · intro w
      rw [Equiv.sum_comp swap (fun j => d I (F j) w ^ p), hpull w]
      dsimp only
      rw [add_comm]

/-- **Global Zero-Form Embedding** on any manifold (compact OR **noncompact**!) equipped
with an `N`-dimensional smooth embedding `e : M → EuclideanSpace ℝ (Fin N)` with
injective differential: `e` paired with `-e` embeds `M` into `ℝ^{2N}` with zero odd-`p`
pullback. -/
theorem embeddedBound_zero_of_embedding {p N : ℕ} (ho : Odd p)
    (e : M → EuclideanSpace ℝ (Fin N))
    (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hei : IsEmbedding e)
    (hed : ∀ x, Function.Injective (mvfderiv I e x)) :
    EmbeddedBound I p (2 * N) (fun _ : TM I M => (0 : ℝ)) := by
  let Z : Fin N → M → ℝ := fun i => EuclideanSpace.proj i ∘ e
  have hZ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (Z i) := fun i =>
    (EuclideanSpace.proj i).contDiff.contMDiff.comp he
  have dZ : ∀ i (w : TM I M), d I (Z i) w = mvfderiv I e w.1 w.2 i := fun i w => by
    let P : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ := EuclideanSpace.proj i
    have hP : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ) ∞ P := P.contDiff.contMDiff
    change mvfderiv I (P ∘ e) w.1 w.2 = _
    rw [mvfderiv_comp_apply w.1 (hP.mdifferentiable (by simp) _) (he.mdifferentiable (by simp) _),
      mvfderiv_eq_fderiv, P.fderiv]
    rfl
  let F : Fin (N + N) → M → ℝ := Fin.append Z (-Z)
  have hF : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (F i) := fun i =>
    Fin.addCases (fun j => by simpa [F] using hZ j)
      (fun j => by simp only [F, Fin.append_right, Pi.neg_apply]; exact (hZ j).neg) i
  have h2N : N + N = 2 * N := by ring
  rw [← h2N]
  refine ⟨F, hF, ?_, ?_, ?_⟩
  · let proj : (Fin (N + N) → ℝ) → EuclideanSpace ℝ (Fin N) :=
      fun v => WithLp.toLp 2 (fun j => v (Fin.castAdd N j))
    have hproj_cont : Continuous proj :=
      (PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp (continuous_pi fun j => continuous_apply _)
    have hF_cont : Continuous (fun x i => F i x) := continuous_pi fun i => (hF i).continuous
    have hcomp : proj ∘ (fun x i => F i x) = e := by
      funext x; ext j; simp [proj, F, Z]
    have hcomp_emb : IsEmbedding (proj ∘ fun x i => F i x) := by rw [hcomp]; exact hei
    exact hcomp_emb.of_comp hF_cont hproj_cont
  · intro x v w heq
    apply hed x
    ext j
    have := congrFun heq (Fin.castAdd N j)
    simp only [F, Fin.append_left, dZ] at this
    exact this
  · intro w
    have hneg : ∀ j : Fin N, d I (-Z j) w = -d I (Z j) w := fun j => by
      change mvfderiv I (-Z j) w.1 w.2 = _
      simp [d, mvfderiv_neg]
    rw [Fin.sum_univ_add]
    simp only [F, Fin.append_left, Fin.append_right, Pi.neg_apply, hneg, ho.neg_pow,
      Finset.sum_neg_distrib, add_neg_cancel]

/-- **Uniform Quantitative Dimension Bound for Embedded (Including Noncompact!) Manifolds**:
On ANY smooth manifold `M` (compact OR noncompact!) equipped with a smooth embedding
`e : M → EuclideanSpace ℝ (Fin N)` with injective differential, EVERY smooth odd-degree
`p`-form (`p ≥ 3` odd) represented in the global ambient frame `d(e_i)` embeds in the
**explicit uniform dimension `2 * N + N ^ p * (2 * 4 ^ p)`** (independent of `g`!). -/
theorem gromov54_uniform_embedded {p N : ℕ} (hp : 2 ≤ p) (ho : Odd p)
    (e : M → EuclideanSpace ℝ (Fin N))
    (he : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hei : IsEmbedding e)
    (hed : ∀ x, Function.Injective (mvfderiv I e x))
    (a : (Fin p → Fin N) → M → ℝ) (ha : ∀ σ, ContMDiff I 𝓘(ℝ) ∞ (a σ)) :
    EmbeddedBound I p (2 * N + N ^ p * (2 * 4 ^ p))
      (fun w => ∑ σ : Fin p → Fin N,
        a σ w.1 * ∏ k : Fin p, d I (EuclideanSpace.proj (σ k) ∘ e) w) := by
  let Z : Fin N → M → ℝ := fun i => EuclideanSpace.proj i ∘ e
  have hZ : ∀ i, ContMDiff I 𝓘(ℝ) ∞ (Z i) := fun i =>
    (EuclideanSpace.proj i).contDiff.contMDiff.comp he
  have h0 := embeddedBound_zero_of_embedding ho e he hei hed
  let idxEquiv : Fin (N ^ p) ≃ (Fin p → Fin N) :=
    (Equiv.cast (congrArg Fin (by simp))).trans (Fintype.equivFin (Fin p → Fin N)).symm
  have hterms : ∀ idx : Fin (N ^ p),
      Realizes I p (2 * 4 ^ p)
        (fun w => a (idxEquiv idx) w.1 * ∏ k : Fin p, d I (Z (idxEquiv idx k)) w) :=
    fun idx => realizes_weighted_monomial hp ho (ha (idxEquiv idx))
      (fun k => Z (idxEquiv idx k)) (fun k => hZ (idxEquiv idx k))
  have hsum := realizes_finset_sum hterms
  have hsum_eq : (fun w : TM I M => ∑ idx : Fin (N ^ p),
        a (idxEquiv idx) w.1 * ∏ k : Fin p, d I (Z (idxEquiv idx k)) w) =
      fun w => ∑ σ : Fin p → Fin N, a σ w.1 * ∏ k : Fin p, d I (Z (σ k)) w := by
    funext w
    exact Equiv.sum_comp idxEquiv (fun σ => a σ w.1 * ∏ k : Fin p, d I (Z (σ k)) w)
  rw [hsum_eq] at hsum
  simpa only [zero_add] using embeddedBound_bend h0 hsum

/-- **Compact Manifold Uniform-Dimension Corollary**: Every compact smooth manifold `M`
admits a single ambient Whitney embedding `e : M → ℝ^N` such that EVERY odd-degree
`p`-form represented in the Whitney frame embeds into the single uniform dimension
`2 * N + N ^ p * (2 * 4 ^ p)` (independent of the tensor coefficients `a`). -/
theorem gromov54_compact_uniform_ambient [FiniteDimensional ℝ E] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] {p : ℕ} (hp : 2 ≤ p) (ho : Odd p) :
    ∃ (N : ℕ) (e : M → EuclideanSpace ℝ (Fin N)),
      ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧
      IsEmbedding e ∧
      (∀ x, Function.Injective (mvfderiv I e x)) ∧
      ∀ (a : (Fin p → Fin N) → M → ℝ), (∀ σ, ContMDiff I 𝓘(ℝ) ∞ (a σ)) →
        EmbeddedBound I p (2 * N + N ^ p * (2 * 4 ^ p))
          (fun w => ∑ σ : Fin p → Fin N,
            a σ w.1 * ∏ k : Fin p, d I (EuclideanSpace.proj (σ k) ∘ e) w) := by
  obtain ⟨N, e, he, hei, hed⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  exact ⟨N, e, he, hei.isEmbedding, hed,
    fun a ha => gromov54_uniform_embedded hp ho e he hei.isEmbedding hed a ha⟩

end Quantitative
end Wave3.Global
