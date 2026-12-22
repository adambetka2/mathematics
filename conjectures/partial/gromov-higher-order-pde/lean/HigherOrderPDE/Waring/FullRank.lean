module

public import HigherOrderPDE.Waring.Algebra
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped BigOperators
open MvPolynomial Module HigherOrderPDE

namespace HigherOrderPDE.Waring.Rank

section Words

variable {R : Type} [CommRing R] {n d : ℕ}

def lin (w : Fin n → R) : MvPolynomial (Fin n) R := ∑ i, C (w i) * X i

def quad (H : Fin n → Fin n → R) : MvPolynomial (Fin n) R :=
  ∑ i, ∑ j, C (H i j) * (X i * X j)

def word (R : Type) [CommRing R] (I : Fin d → Fin n) : MvPolynomial (Fin n) R :=
  ∏ l, X (I l)

lemma lin_homogeneous (w : Fin n → R) : (lin w).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (isHomogeneous_C (Fin n) (w i)).mul (isHomogeneous_X R i)

lemma quad_homogeneous (H : Fin n → Fin n → R) : (quad H).IsHomogeneous 2 := by
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (isHomogeneous_C (Fin n) (H i j)).mul ((isHomogeneous_X R i).mul (isHomogeneous_X R j))

lemma word_homogeneous (I : Fin d → Fin n) : (word R I).IsHomogeneous d := by
  have h := IsHomogeneous.prod Finset.univ (fun l => (X (I l) : MvPolynomial (Fin n) R))
    (fun _ => 1) fun l _ => isHomogeneous_X R (I l)
  simpa [word] using h

lemma exists_word (α : Fin n →₀ ℕ) (hα : α.degree = d) :
    ∃ I : Fin d → Fin n, (monomial α (1 : R)) = word R I := by
  classical
  let l := (Finsupp.toMultiset α).toList
  have hl : l.length = d := by
    rw [Multiset.length_toList, Finsupp.card_toMultiset, ← hα, Finsupp.degree_eq_sum]
    exact Finsupp.sum_fintype _ _ (by simp)
  subst hl
  refine ⟨fun i => l.get i, ?_⟩
  have h1 : word R (fun i => l.get i) = (l.map X).prod := by
    unfold word
    rw [← List.prod_ofFn]
    congr 1
    exact List.ofFn_comp' _ _ |>.trans (by simp)
  rw [h1]
  have h2 : (l.map (X : Fin n → MvPolynomial (Fin n) R)).prod =
      ((Finsupp.toMultiset α).map X).prod := by
    rw [← Multiset.prod_coe, ← Multiset.map_coe, Multiset.coe_toList]
  rw [h2, Finsupp.toMultiset_map, Finsupp.prod_toMultiset, monomial_eq]
  simp [Finsupp.prod_mapDomain_index, pow_add]

theorem span_words {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) :
    f ∈ Submodule.span R (Set.range (word R (n := n) (d := d))) := by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun α hα => ?_
  have hd : α.degree = d := by
    have h := hf (mem_support_iff.mp hα)
    rwa [Finsupp.degree_eq_weight_one]
  obtain ⟨I, hI⟩ := exists_word (R := R) α hd
  have he : monomial α (f.coeff α) = f.coeff α • word R I := by
    rw [← hI, smul_monomial, smul_eq_mul, mul_one]
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

lemma lin_pow (w : Fin n → R) :
    lin w ^ d = ∑ I : Fin d → Fin n, C (∏ l, w (I l)) * word R I := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin d => (Finset.univ : Finset (Fin n)))
    fun _ i => (C (w i) * X i : MvPolynomial (Fin n) R)
  rw [Finset.prod_const, Finset.card_fin, Fintype.piFinset_univ] at h
  unfold lin word
  rw [h]
  exact Finset.sum_congr rfl fun I _ => by rw [Finset.prod_mul_distrib, map_prod]

end Words

section Powers

variable {n : ℕ}

theorem exists_powers (n d : ℕ) :
    ∃ w : Fin (symDim n d) → Fin n → ℝ, ∀ I : Fin d → Fin n,
      word ℝ I ∈ Submodule.span ℝ (Set.range fun b => lin (w b) ^ d) := by
  classical
  obtain ⟨w, hw⟩ := veronese_basis_exists (n := n) d
  refine ⟨w, fun I => ?_⟩
  let Φ : (SymSlotP n d → ℝ) →ₗ[ℝ] MvPolynomial (Fin n) ℝ :=
    { toFun := fun u => ∑ J : Fin d → Fin n, C (u (symOfTuple J)) * word ℝ J
      map_add' := fun u v => by
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by
        simp only [Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply, Finset.smul_sum,
          MvPolynomial.smul_eq_C_mul, mul_assoc] }
  have hprod (v : Fin n → ℝ) (J : Fin d → Fin n) :
      veronese d v (symOfTuple J) = ∏ l, v (J l) := by
    have h : (Multiset.ofList (List.ofFn (repT (symOfTuple J)))) =
        Multiset.ofList (List.ofFn J) := congrArg Subtype.val (symOfTuple_repT (symOfTuple J))
    have h' := congrArg (fun s : Multiset (Fin n) => (s.map v).prod) h
    simpa [veronese, List.prod_ofFn, List.map_ofFn] using h'
  have hΦ (b) : Φ (veronese d (w b)) = lin (w b) ^ d := by
    rw [lin_pow]
    exact Finset.sum_congr rfl fun J _ => by rw [hprod]
  have htop : Submodule.span ℝ (Set.range fun b => veronese d (w b)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hw, Fintype.card_fin, Module.finrank_pi, symSlotP_card]
  have hmap : Submodule.map Φ ⊤ = Submodule.span ℝ (Set.range fun b => lin (w b) ^ d) := by
    rw [← htop, Submodule.map_span, ← Set.range_comp]
    congr 2
    funext b
    exact hΦ b
  rw [← hmap]
  let t := symOfTuple I
  let S := Finset.univ.filter fun J : Fin d → Fin n => symOfTuple J = t
  have hword : ∀ J ∈ S, word ℝ J = word ℝ I := fun J hJ => by
    have h : Multiset.ofList (List.ofFn J) = Multiset.ofList (List.ofFn I) :=
      congrArg Subtype.val (Finset.mem_filter.mp hJ).2
    have h' := congrArg (fun s : Multiset (Fin n) =>
      (s.map (X : Fin n → MvPolynomial (Fin n) ℝ)).prod) h
    simpa [word, List.prod_ofFn, List.map_ofFn] using h'
  have hS : (S.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨I, by simp [S, t]⟩).ne'
  have hsingle : Φ (Pi.single t 1) = (S.card : ℝ) • word ℝ I := by
    change ∑ J : Fin d → Fin n,
      C ((Pi.single t (1 : ℝ) : SymSlotP n d → ℝ) (symOfTuple J)) * word ℝ J = _
    have e : ∀ J : Fin d → Fin n,
        C ((Pi.single t (1 : ℝ) : SymSlotP n d → ℝ) (symOfTuple J)) * word ℝ J =
        if symOfTuple J = t then word ℝ J else 0 := fun J => by
      rw [Pi.single_apply]; split_ifs <;> simp
    simp_rw [e]
    rw [← Finset.sum_filter, Finset.sum_congr rfl hword, Finset.sum_const, Nat.cast_smul_eq_nsmul]
  refine ⟨(S.card : ℝ)⁻¹ • Pi.single t 1, trivial, ?_⟩
  rw [map_smul, hsingle, inv_smul_smul₀ hS]

end Powers

section Mixed

variable {R : Type} [CommRing R] {n d : ℕ}

def mixed (R : Type) [CommRing R] (n d : ℕ) : Submodule R (MvPolynomial (Fin n) R) :=
  Submodule.span R {f | ∃ I : Fin d → Fin n, (∃ l l', I l ≠ I l') ∧ f = word R I}

def corner (i : Fin n) : MvPolynomial (Fin n) R →ₐ[R] R :=
  aeval (Pi.single i 1)

lemma corner_word (i : Fin n) (I : Fin d → Fin n) :
    corner (R := R) i (word R I) = if ∀ l, I l = i then 1 else 0 := by
  unfold corner word
  rw [map_prod]
  simp only [aeval_X, Pi.single_apply]
  split_ifs with h
  · exact Finset.prod_eq_one fun l _ => by simp [h l]
  · push Not at h
    obtain ⟨l, hl⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])

lemma corner_quad (i : Fin n) (H : Fin n → Fin n → R) : corner i (quad H) = H i i := by
  unfold corner quad
  simp only [map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => Finset.sum_eq_zero fun l _ => by simp [Pi.single_apply, hj]),
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by simp [Pi.single_apply, hj])]
  simp

lemma corner_lin (i : Fin n) (w : Fin n → R) : corner i (lin w) = w i := by
  unfold corner lin
  simp only [map_sum, map_mul, aeval_C, aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by simp [Pi.single_apply, hj])]
  simp

theorem mixed_decomposition (hd : 0 < d) {f : MvPolynomial (Fin n) R} (hf : f.IsHomogeneous d) :
    f - ∑ i, corner i f • (X i : MvPolynomial (Fin n) R) ^ d ∈ mixed R n d := by
  have h := span_words hf
  induction h using Submodule.span_induction with
  | mem f h =>
    obtain ⟨I, rfl⟩ := h
    by_cases hI : ∃ l l', I l ≠ I l'
    · have hz : ∀ i, corner (R := R) i (word R I) = 0 := fun i => by
        rw [corner_word, ite_eq_right]
        intro h
        obtain ⟨l, l', hne⟩ := hI
        exact hne ((h l).trans (h l').symm)
      simp only [hz, zero_smul, Finset.sum_const_zero, sub_zero]
      exact Submodule.subset_span ⟨I, hI, rfl⟩
    · push Not at hI
      let l₀ : Fin d := ⟨0, hd⟩
      have hw : word R I = X (I l₀) ^ d := by
        unfold word
        rw [Finset.prod_congr rfl fun l _ => by rw [hI l l₀], Finset.prod_const, Finset.card_fin]
      rw [Finset.sum_eq_single_of_mem (I l₀) (Finset.mem_univ _)]
      · rw [corner_word, ite_eq_left fun l => hI l l₀, one_smul, hw, sub_self]
        exact zero_mem _
      · intro i _ hi
        rw [corner_word, ite_eq_right fun h => hi (h l₀).symm, zero_smul]
  | zero => simp
  | add f g _ _ hf hg =>
    have e : f + g - ∑ i, corner i (f + g) • (X i : MvPolynomial (Fin n) R) ^ d =
        (f - ∑ i, corner i f • (X i : MvPolynomial (Fin n) R) ^ d) +
          (g - ∑ i, corner i g • (X i : MvPolynomial (Fin n) R) ^ d) := by
      simp only [map_add, add_smul, Finset.sum_add_distrib]
      abel
    rw [e]
    exact add_mem hf hg
  | smul c f _ hf =>
    have e : c • f - ∑ i, corner i (c • f) • (X i : MvPolynomial (Fin n) R) ^ d =
        c • (f - ∑ i, corner i f • (X i : MvPolynomial (Fin n) R) ^ d) := by
      simp only [map_smul, smul_sub, Finset.smul_sum, smul_eq_mul, mul_smul]
    rw [e]
    exact Submodule.smul_mem _ _ hf

end Mixed

section Constant

variable {m r : ℕ} {ι : Type} [Fintype ι] {c : ι → ℕ}

def Allowed (r : ℕ) (σ : (Σ a, Fin (c a)) → Fin m) (H : Fin m → Fin m → ℝ) (w : Fin m → ℝ) :
    Prop :=
  (∀ i j, H i j = H j i) ∧ ∀ a, ∑ t : Fin (c a), H (σ ⟨a, t⟩) (σ ⟨a, t⟩) * w (σ ⟨a, t⟩) ^ r = 0

def allowedSet (r : ℕ) (σ : (Σ a, Fin (c a)) → Fin m) : Set (MvPolynomial (Fin m) ℝ) :=
  {f | ∃ H w, Allowed r σ H w ∧ f = quad H * lin w ^ r}

def pairForm (i j : Fin m) : Fin m → Fin m → ℝ :=
  fun a b => (if a = i ∧ b = j then 1 / 2 else 0) + (if a = j ∧ b = i then 1 / 2 else 0)

lemma quad_pairForm (i j : Fin m) : quad (pairForm i j) = X i * X j := by
  have h (u v : Fin m) : (∑ a, ∑ b, C (if a = u ∧ b = v then (1 / 2 : ℝ) else 0) * (X a * X b)) =
      (C (1 / 2 : ℝ) * (X u * X v) : MvPolynomial (Fin m) ℝ) := by
    rw [Finset.sum_eq_single_of_mem u (Finset.mem_univ _)
      (fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [ha]),
      Finset.sum_eq_single_of_mem v (Finset.mem_univ _) (fun b _ hb => by simp [hb])]
    simp
  unfold quad pairForm
  simp only [map_add, add_mul, Finset.sum_add_distrib, h]
  rw [mul_comm (X j) (X i), ← add_mul, ← map_add]
  norm_num

lemma lin_single (i : Fin m) : lin (Pi.single i (1 : ℝ)) = X i := by
  unfold lin
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by simp [Pi.single_apply, hj])]
  simp

lemma mixed_le (σ : (Σ a, Fin (c a)) → Fin m) :
    mixed ℝ m (r + 2) ≤ Submodule.span ℝ (allowedSet r σ) := by
  classical
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨I, ⟨l, l', hne⟩, rfl⟩
  have hl : l' ∈ (Finset.univ : Finset (Fin (r + 2))).erase l :=
    Finset.mem_erase.mpr ⟨fun h => hne (by rw [h]), Finset.mem_univ _⟩
  let g : MvPolynomial (Fin m) ℝ :=
    ∏ x ∈ ((Finset.univ : Finset (Fin (r + 2))).erase l).erase l', X (I x)
  have hw : word ℝ I = X (I l) * X (I l') * g := by
    unfold word
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ l), ← Finset.mul_prod_erase _ _ hl, mul_assoc]
  have hg : g.IsHomogeneous r := by
    have h := IsHomogeneous.prod (((Finset.univ : Finset (Fin (r + 2))).erase l).erase l')
      (fun x => (X (I x) : MvPolynomial (Fin m) ℝ)) (fun _ => 1) fun x _ => isHomogeneous_X ℝ (I x)
    rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hl,
      Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_fin] at h
    simpa using h
  obtain ⟨w, hpow⟩ := exists_powers m r
  have hgs : g ∈ Submodule.span ℝ (Set.range fun b => lin (w b) ^ r) := by
    refine Submodule.span_le.mpr ?_ (span_words hg)
    rintro _ ⟨J, rfl⟩
    exact hpow J
  change word ℝ I ∈ _
  rw [hw]
  induction hgs using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨b, rfl⟩ := hf
    refine Submodule.subset_span ⟨pairForm (I l) (I l'), w b, ⟨fun i j => ?_, fun a => ?_⟩, ?_⟩
    · unfold pairForm
      rw [add_comm]
      congr 1 <;> simp [and_comm]
    · refine Finset.sum_eq_zero fun t _ => ?_
      have h0 : pairForm (I l) (I l') (σ ⟨a, t⟩) (σ ⟨a, t⟩) = 0 := by
        unfold pairForm
        rw [ite_eq_right fun h => hne (h.1.symm.trans h.2),
          ite_eq_right fun h => hne (h.2.symm.trans h.1), add_zero]
      rw [h0, zero_mul]
    · rw [quad_pairForm]
  | zero => simp
  | add f g _ _ hf hg => rw [mul_add]; exact add_mem hf hg
  | smul a f _ hf => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hf

end Constant

end HigherOrderPDE.Waring.Rank
end
