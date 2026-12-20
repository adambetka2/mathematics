module

public import gromov.curved.seed
public import gromov.denominator

@[expose] public section

/-! Controlling all derivative orders at once using a finite set of omitted coordinates. The value of the map is included. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Poly
open Gromov.Universal Gromov.Jets Gromov.Curved.Adjoint MvPolynomial

variable {n q k : ℕ}

open Gromov.TwoJet
variable {L : Type} [Field L] [Algebra ℝ L] {a : ℕ} {J : Perturbation n q}

def indices (n q k : ℕ) : Finset (Index n q) :=
  ((Finset.univ : Finset (Fin q × Box n (k+1))).image
    (fun t => (t.1,coord t.2))).filter (fun t => deg t.2 ≤ k)

lemma included {t : Index n q} : t ∈ indices n q k ↔ deg t.2 ≤ k := by
  refine ⟨fun ht => (Finset.mem_filter.mp ht).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  have hb (i : Fin n) : t.2 i ≤ k :=
    (Finset.single_le_sum (f := t.2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  exact Finset.mem_image.mpr ⟨(t.1,fun i => ⟨t.2 i,Nat.lt_succ_of_le (hb i)⟩),
      Finset.mem_univ _,rfl⟩

def ActiveAt (p : Point n q L) (a : ℕ) :=
  ∃ f ∈ subringOf (indices n q a), p f = 0 ∧ ∃ t : Index n q, deg t.2 = a ∧ p (pderiv t f) ≠ 0

def FreeAt (p : Point n q L) (a : ℕ) :=
  ∀ t : Index n q, deg t.2 = a → ∃ δ : Derivation ℝ L L,
    ∀ j ∈ indices n q a, δ (p (X j)) = if j = t then 1 else 0

def Omit (p : Point n q L) (B : Finset (Index n q)) :=
  ∀ S : Finset (Index n q), Disjoint S B → Independent p S

lemma level_ident (n q a : ℕ) : (subringOf (indices n q a)).toSubring = layer n q a := by
  have he : generating n q a = X '' (indices n q a : Set (Index n q)) := by
    ext z
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,included.mpr ht,rfl⟩
    · rintro ⟨t,ht,rfl⟩
      exact ⟨t,included.mp ht,rfl⟩
  rw [layer,he,← supported_eq_adjoin_X]

lemma active (p : Point n q L) (h : ∃ f : RingX n q, p f = 0 ∧ f ≠ 0) :
    ∃ a, ActiveAt p a := by
  classical
  obtain ⟨f,hf,hn⟩ := h
  have hs : ∃ d, ∃ f : RingX n q, p f = 0 ∧ f ≠ 0 ∧ f.totalDegree = d := ⟨_,f,hf,hn,rfl⟩
  obtain ⟨b,hb,hne,hd⟩ := Nat.find_spec hs
  have hm : b.vars.Nonempty := by
    by_contra he
    have hc := vars_eq_empty_iff_eq_C.mp (Finset.not_nonempty_iff_eq_empty.mp he)
    have h₀ : algebraMap ℝ L (b.coeff 0) = 0 := (p.commutes _).symm.trans (hc ▸ hb)
    have hz : b.coeff 0 = 0 := (map_eq_zero_iff _ (algebraMap ℝ L).injective).mp h₀
    exact hne (hc.trans (by rw [hz,map_zero]))
  obtain ⟨t,ht,hmax⟩ := b.vars.exists_max_image (fun u => deg u.2) hm
  refine ⟨_,b,mem_supported.mpr (fun u hu => included.mpr (hmax u hu)),hb,t,rfl,?_⟩
  intro hz
  obtain ⟨hp,hl⟩ := partial_degree ht
  rw [hd] at hl
  exact Nat.find_min hs hl ⟨_,hz,hp,rfl⟩

lemma free_inactive [CharZero L] (p : Point n q L) (h : ¬ ActiveAt p a) :
    FreeAt p a := by
  intro t hd
  let A := subringOf (indices n q a)
  let e : A →ₐ[ℝ] L := p.comp A.val
  let d : A → L := fun f => p (pderiv t f.val)
  have add (f g : A) : d (f+g) = d f + d g := by
    change p (pderiv t (f.val + g.val)) = _
    rw [map_add,map_add]
  have prod (f g : A) : d (f*g) = e f * d g + e g * d f := by
    change p (pderiv t (f.val * g.val)) = _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul]
    rfl
  have base (r : ℝ) : d (algebraMap ℝ A r) = 0 := by
    change p (pderiv t (C r)) = _
    rw [pderiv_C,map_zero]
  have zero (f : A) (hf : e f = 0) : d f = 0 := by
    by_contra hn
    exact h ⟨f.val,f.property,hf,t,hd,hn⟩
  obtain ⟨δ,hδ⟩ := Extension.extend e d add prod base zero
  refine ⟨δ,?_⟩
  intro j hj
  have he : δ (p (X j)) = p (pderiv t (X j)) := hδ ⟨_,subring_X hj⟩
  rw [he,pderiv_X,Pi.single_apply]
  split <;> simp

/-- Minimality of a finite omitted set bounds the orders needed to express
each missing coordinate algebraically in terms of the others. -/
theorem eventual_free [CharZero L] (p : Point n q L) {B : Finset (Index n q)}
    (hb : Omit p B) : ∃ k, ∀ a > k, FreeAt p a := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases h : ∃ t ∈ B, Omit p (B.erase t)
    · obtain ⟨t,ht,he⟩ := h
      exact ih _ (Finset.erase_ssubset ht) he
    push Not at h
    have dep (t : ↥B) : ∃ S : Finset (Index n q), Disjoint S B ∧
        ¬Independent p (insert t.val S) := by
      have hh := h t.val t.property
      unfold Omit at hh
      push Not at hh
      obtain ⟨S,hs,hn⟩ := hh
      refine ⟨S.erase t.val,Finset.disjoint_left.mpr ?_,fun hi => hn (independent_mono p hi ?_)⟩
      · intro u hu hu'
        obtain ⟨he,h₀⟩ := Finset.mem_erase.mp hu
        exact Finset.disjoint_left.mp hs h₀ (Finset.mem_erase.mpr ⟨he,hu'⟩)
      · intro u hu
        by_cases he : u = t.val
        · exact Finset.mem_insert.mpr (.inl he)
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he,hu⟩)
    choose S hs hn using dep
    let D := B ∪ Finset.univ.biUnion S
    refine ⟨D.sup (fun u => deg u.2),fun a ha => ?_⟩
    have hd {t} (ht : t ∈ D) : deg t.2 < a :=
      lt_of_le_of_lt (Finset.le_sup (f := fun u => deg u.2) ht) ha
    intro t ht
    let T := indices n q a \ B
    have hi : Independent p T := hb T Finset.sdiff_disjoint
    obtain ⟨δ,hδ⟩ := prescribe p hi (fun u => if u = t then 1 else 0)
    refine ⟨δ,fun j hj => ?_⟩
    by_cases hmem : j ∈ B
    · let u : ↥B := ⟨j,hmem⟩
      have hne : ∀ b ∈ D, b ≠ t := fun _ h' eq => (hd h').ne (eq ▸ ht)
      rw [ite_eq_right (hne j (Finset.mem_union_left _ hmem))]
      apply fixed_of_dependent p (hb _ (hs u)) _ (hn u) δ
      intro b h'
      have hD : b ∈ D := Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,h'⟩)
      have hT : b ∈ T := Finset.mem_sdiff.mpr ⟨included.mpr (hd hD).le,
        Finset.disjoint_left.mp (hs u) h'⟩
      simpa only [ite_eq_right (hne b hD)] using hδ b hT
    · exact hδ j (Finset.mem_sdiff.mpr ⟨hj,hmem⟩)

lemma free_forces {p : Point n q L} (ha : FreeAt p a) :
    ¬ ActiveAt p a := by
  rintro ⟨f,hf,hz,t,ht,hn⟩
  obtain ⟨δ,hδ⟩ := ha t ht
  have he : δ (p f) = p (pderiv t f) := by
    clear hz hn
    rw [subringOf,supported_eq_adjoin_X] at hf
    induction hf using Algebra.adjoin_induction with
    | mem u hu =>
      obtain ⟨j,hj,rfl⟩ := hu
      rw [hδ j hj,pderiv_X,Pi.single_apply]
      split <;> simp
    | algebraMap r => simp
    | add f g _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
    | mul f g _ _ h₁ h₂ => simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,h₁,h₂]
  rw [hz,map_zero] at he
  exact hn he.symm

theorem last_active [CharZero L] (p : Point n q L) {B : Finset (Index n q)}
    (hb : Omit p B) (h : ∃ f : RingX n q, p f = 0 ∧ f ≠ 0) :
    ∃ a, ActiveAt p a ∧ ∀ j > a, FreeAt p j := by
  classical
  obtain ⟨k,hk⟩ := eventual_free p hb
  obtain ⟨t,ht⟩ := active p h
  have bound (i) (hi : ActiveAt p i) : i ≤ k :=
    le_of_not_gt fun h' => free_forces (hk i h') hi
  let S := (Finset.range (k+1)).filter (ActiveAt p)
  have mem (i) (hi : ActiveAt p i) : i ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (bound i hi)),hi⟩
  obtain ⟨a,ha,hmax⟩ := S.exists_max_image id ⟨t,mem t ht⟩
  exact ⟨a,(Finset.mem_filter.mp ha).2,fun j hj =>
    free_inactive p (fun h' => (not_le_of_gt hj) (hmax j (mem _ h')))⟩

end Gromov.Curved.Poly
end
