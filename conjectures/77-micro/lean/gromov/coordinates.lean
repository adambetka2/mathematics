module

public import gromov.propagation

@[expose] public section

/-! Measure the defect of a prime by the number of coordinates that
have to be discarded before the others become algebraically independent.
All polynomial rings here are subrings of the same ambient jet ring. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.TwoJet MvPolynomial

namespace Gromov.Universal

variable {K : Type*} [Field K] [CharZero K] [Algebra ℝ K] {n q k a : ℕ}

abbrev subringOf (S : Finset (Index n q)) : Subalgebra ℝ (RingX n q) :=
  MvPolynomial.supported ℝ (S : Set (Index n q))

lemma subring_level (n q k : ℕ) : subringOf (level n q k) = coeffs n q k := by
  ext f
  rw [subringOf,mem_supported,coeffs_iff]
  exact ⟨fun h t ht => mem_level.mp (h ht), fun h t ht => mem_level.mpr (h t ht)⟩

lemma subring_mono {S T : Finset (Index n q)} (h : S ⊆ T) : subringOf S ≤ subringOf T :=
  supported_mono (show (S : Set (Index n q)) ⊆ T from h)

lemma subring_X {S : Finset (Index n q)} {t : Index n q} (ht : t ∈ S) :
    X t ∈ subringOf S := X_mem_supported.mpr ht

def Independent (p : Point n q K) (S : Finset (Index n q)) :=
  ∀ f ∈ subringOf S, p f = 0 → f = 0

def Small (p : Point n q K) (k d : ℕ) :=
  ∃ S ⊆ level n q k, Independent p S ∧ (level n q k \ S).card ≤ d

omit [CharZero K] in
lemma independent_mono {S T : Finset (Index n q)} (p : Point n q K)
    (hi : Independent p T) (h : S ⊆ T) : Independent p S :=
  fun f hf => hi f (subring_mono h hf)

theorem prescribe (p : Point n q K) {S : Finset (Index n q)} (hi : Independent p S)
    (b : Index n q → K) : ∃ δ : Derivation ℝ K K, ∀ t ∈ S, δ (p (X t)) = b t := by
  let A := subringOf S
  let e : A →ₐ[ℝ] K := p.comp A.val
  let : Algebra (RingX n q) K := p.toRingHom.toAlgebra
  have : IsScalarTower ℝ (RingX n q) K := IsScalarTower.of_algebraMap_eq fun r =>
    (p.commutes r).symm
  let D := MvPolynomial.mkDerivation ℝ b
  let d : A → K := fun f => D f.val
  have add (f g : A) : d (f+g) = d f + d g := map_add D _ _
  have prod (f g : A) : d (f*g) = e f * d g + e g * d f := by
    change D (f.val * g.val) = _
    rw [Derivation.leibniz, Algebra.smul_def, Algebra.smul_def]
    rfl
  have base (r : ℝ) : d (algebraMap ℝ A r) = 0 :=
    MvPolynomial.derivation_C D _
  have zero (f : A) (hf : e f = 0) : d f = 0 := by
    change D f.val = 0
    rw [hi _ f.property hf,map_zero]
  obtain ⟨δ,hδ⟩ := Extension.extend e d add prod base zero
  refine ⟨δ,?_⟩
  intro t ht
  have he : δ (p (X t)) = D (X t) := hδ ⟨_,subring_X ht⟩
  rw [he]
  exact MvPolynomial.mkDerivation_X _ _ _

lemma pderiv_supported {S : Finset (Index n q)} {f : RingX n q} (hf : f ∈ subringOf S)
    (t : Index n q) : pderiv t f ∈ subringOf S := by
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨v,h,rfl⟩ := hz
    rw [pderiv_X, Pi.single_apply]
    split <;> simp
  | algebraMap r => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | mul x y hx hy dx dy =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact add_mem (mul_mem hx dy) (mul_mem hy dx)

omit [CharZero K] in
lemma single_direction (p : Point n q K) (δ : Derivation ℝ K K) (t : Index n q)
    (S : Finset (Index n q)) (hs : ∀ u ∈ S, δ (p (X u)) = 0)
    {f : RingX n q} (hf : f ∈ subringOf (insert t S)) :
    δ (p f) = p (pderiv t f) * δ (p (X t)) := by
  rw [subringOf,supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨v,h,rfl⟩ := hz
    by_cases he : v = t
    · simp [he]
    · have h' := (Finset.mem_insert.mp h).resolve_left he
      simp [pderiv_X_of_ne he,hs v h']
  | algebraMap r => simp
  | add x y _ _ hx hy => simp only [map_add,hx,hy,add_mul]
  | mul x y _ _ hx hy =>
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,hx,hy,add_mul,mul_assoc]

omit [CharZero K] in
lemma fixed_of_dependent (p : Point n q K) {S : Finset (Index n q)}
    (hi : Independent p S) (t : Index n q) (dep : ¬ Independent p (insert t S))
    (δ : Derivation ℝ K K) (hs : ∀ u ∈ S, δ (p (X u)) = 0) :
    δ (p (X t)) = 0 := by
  classical
  unfold Independent at dep
  push Not at dep
  have hd : ∃ d, ∃ f ∈ subringOf (insert t S), p f = 0 ∧ f ≠ 0 ∧ f.totalDegree = d := by
    obtain ⟨f,hf,hz,hn⟩ := dep
    exact ⟨_,f,hf,hz,hn,rfl⟩
  obtain ⟨f,hf,hz,hn,he⟩ := Nat.find_spec hd
  have hv : t ∈ f.vars := by
    by_contra ht
    apply hn
    apply hi _ _ hz
    apply mem_supported.mpr
    intro u hu
    have hu' : u ∈ insert t S := mem_supported.mp hf hu
    exact (Finset.mem_insert.mp hu').resolve_left (fun h => ht (h ▸ hu))
  have hne : p (pderiv t f) ≠ 0 := by
    obtain ⟨hp,hb⟩ := partial_degree hv
    rw [he] at hb
    intro h
    exact Nat.find_min hd hb ⟨_,pderiv_supported hf t,h,hp,rfl⟩
  have eval := single_direction p δ t S hs hf
  rw [hz,map_zero] at eval
  exact (mul_eq_zero.mp eval.symm).resolve_left hne

end Gromov.Universal
end
