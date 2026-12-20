module

public import gromov.curved.coisotropic.cost
public import gromov.curved.pencil.range

@[expose] public section

/-! The two ways a failure can survive. They share the same low-order lifting obstruction, even for higher multiplicity. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coisotropic

open Ambient Ambient.Adapter Matrix MvPolynomial LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {b c : Sym n K} {t : SymSlot n} {A : Adapter p ν}

open Ambient.Graded
variable {J : Ideal (Symb n q)} {d : ℕ}

lemma relax (hd : d ≤ n) (hm : FixedBudget d A.mat ξ) : FixedBudget n A.mat ξ := by
  obtain ⟨obs,ho⟩ := hm
  let e : (Fin d → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun x j => if h : j.val < d then x ⟨j.val,h⟩ else 0
      map_add' := by intros; ext j; by_cases h : j.val < d <;> simp [h]
      map_smul' := by intros; ext j; by_cases h : j.val < d <;> simp [h] }
  refine ⟨e.comp obs,fun B hB => ho B (funext fun i => ?_)⟩
  have hh := congrFun hB (Fin.castLE hd i)
  simpa [e] using hh

lemma multiple (h : Pairing A.mat ξ b c t) (hc : Adapter.contract ξ c = 0) :
    2 ≤ nullity (A.B ξ) := by
  have he (z) (hz : A.mat *ᵥ z = 0) (hd : Adapter.contract ξ z = 0) : A.B ξ *ᵥ z = 0 := by
    funext j
    rcases j with i|l
    · simp [A.left,hd]
    rw [A.right,hz]; rfl
  have hh := two_loss (A.B ξ).mulVecLin b c h.live h.independent
    (he b h.first h.ker) (he c h.second hc)
  rw [← (A.B ξ).mulVecLin.finrank_range_add_finrank_ker] at hh
  exact Nat.le_of_add_le_add_left hh

def Surviving (A : Adapter p ν) (ξ : Fin n → K) (J : Ideal (Symb n q)) (d : ℕ) :=
  ξ ≠ 0 ∧ Slice.Freedom p ξ d ∧ d ≤ n ∧ Bounded (RingHom.ker p) ∧
  Involutive J ∧ J ≤ RingHom.ker (eval₂Hom p ξ) ∧
  (∀ s, (A.bundle.submatrix s _root_.id).det ∈ J) ∧
  2 ≤ nullity (A.B ξ) ∧ nullity (A.B ξ) * (q - slots n + nullity (A.B ξ)) ≤ d ∧
  ¬Iterated p ξ ∧
  ∀ v : SymSlot n → Symb n q, (∀ s, v s ∈ low n q) →
    (∀ i, (A.bundle *ᵥ v) i ∈ J) → eval₂Hom p ξ ∘ v = 0

theorem survives (hq : slots n < q) (hξ : ξ ≠ 0) (hf : Slice.Freedom p ξ d) (hd : d ≤ n)
    (hp : Bounded (RingHom.ker p)) (hi : Involutive J) (hl : J ≤ RingHom.ker (eval₂Hom p ξ))
    (hs : ∀ s, (A.bundle.submatrix s _root_.id).det ∈ J)
    (hh : 2 ≤ nullity (A.B ξ)) : Surviving A ξ J d := by
  have hm := hf.fixed A
  have hn := relax hd hm
  refine ⟨hξ,hf,hd,hp,hi,hl,hs,hh,cost hq.le hm hξ,?_,
    fun _ => vanishing (hi.compatible hl) hl hp hq hξ hn⟩
  intro hit
  have ht : SingularTests A.bundle (eval₂Hom p ξ) := fun s => hl (hs s)
  obtain ⟨y,hy,hy'⟩ := ht.kernel
  exact exclude hit hp hq hξ (A := A) hy hy' (tangent_full hy) hn

def Moving (n q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν) (Q : Ideal (Pol n q)),
    Q ∈ (Ambient.I n q).minimalPrimes ∧
    Surviving A ξ (Slice.cone (horizontal q) Q) n ∧
    ∃ (L : Type) (_ : Field L) (φ : Symb n q →+* L),
      RingHom.ker φ = Slice.cone (horizontal q) Q ∧
      0 < nullity (A.bundle.map φ) ∧ nullity (A.bundle.map φ) < nullity (A.B ξ)

def Persistent (n q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : Pol n q →+* K) (ξ : Fin n → K)
      (ν : Type) (_ : Fintype ν) (A : Adapter p ν),
    Stable (horizontal q) (RingHom.ker p) ∧ mobile (RingHom.ker p) ∧
    Ambient.I n q ≤ RingHom.ker p ∧ (∃ i, ξ i = 1) ∧ Surviving A ξ (ann n q) (n-1)

end Gromov.Curved.Conormal.Coisotropic
end
