module

public import gromov.curved.coupled.jacobi
public import gromov.curved.mixed.interpolate
public import gromov.curved.many.control

@[expose] public section

/-! A joint observation of the two bracket levels. The last diagonal entry is fixed by Jacobi. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

def tri (z : Quadratic.I → Quadratic.I → Quadratic.I → K) (i j : H) :=
  let f := index k
  let g := index (!k)
  let a := fun x y => z (f j) x y - r * z (g j) x y
  let b := fun y => a (f (nxt i)) y - r * a (g (nxt i)) y
  b (f (prv i)) - r * b (g (prv i))

omit [CharZero K] in
lemma tri_trace (z : Quadratic.I → Quadratic.I → Quadratic.I → K)
    (hz : ∀ a b c, z a b c + z b c a + z c a b = 0) :
    tri k r z 0 0 + tri k r z 1 1 + tri k r z 2 2 = 0 := by
  let f := index k
  let g := index (!k)
  change
    (let a := fun x y => z (f 0) x y - r * z (g 0) x y
     a (f 1) (f 2) - r * a (g 1) (f 2) - r * (a (f 1) (g 2) - r * a (g 1) (g 2))) +
    (let a := fun x y => z (f 1) x y - r * z (g 1) x y
     a (f 2) (f 0) - r * a (g 2) (f 0) - r * (a (f 2) (g 0) - r * a (g 2) (g 0))) +
    (let a := fun x y => z (f 2) x y - r * z (g 2) x y
     a (f 0) (f 1) - r * a (g 0) (f 1) - r * (a (f 0) (g 1) - r * a (g 0) (g 1))) = 0
  dsimp only
  linear_combination hz (f 0) (f 1) (f 2) -
    r * (hz (g 0) (f 1) (f 2) + hz (f 0) (g 1) (f 2) + hz (f 0) (f 1) (g 2)) +
    r^2 * (hz (g 0) (g 1) (f 2) + hz (g 0) (f 1) (g 2) + hz (f 0) (g 1) (g 2)) -
    r^3 * hz (g 0) (g 1) (g 2)

def traceless (T : Block K) := T 0 0 + T 1 1 + T 2 2 = 0

lemma block_trace : traceless (blockT B k r) := by
  let z := fun a b c => eval₂Hom p ξ (nest B a b c)
  have he : blockT B k r = tri k r z := by
    funext i j
    simp only [blockT,atBlock,triple,Mixed.pulse,← view,map_sub,map_mul,send_X,send_C]
    rfl
  rw [he]
  apply tri_trace
  intro a b c
  simp only [z,nest,brackets,← map_add,jacobi commute,map_zero]

def readT : (Pol n q → K) →ₗ[K] Block K where
  toFun := fun v => tri k r (fun a b c => Pencil.atSymbol ξ (nest B a b c) v)
  map_add' := by
    intro x y
    funext i j
    simp only [tri,map_add,Pi.add_apply]
    ring
  map_smul' := by
    intro x y
    funext i j
    simp only [tri,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring

lemma rateT (δ : Derivation ℚ K K) (hr : δ r = 0) {v : Pol n q → K}
    (hn : ∀ a b c, δ (eval₂Hom p ξ (nest B a b c)) =
      Pencil.atSymbol ξ (nest B a b c) v) (i j : H) :
    δ (blockT B k r i j) = readT B k r v i j := by
  have he (a b c) :
      δ (eval₂Hom p ξ (poisson (horizontal q) (B.six a)
        (poisson (horizontal q) (B.six b) (B.six c)))) =
      Pencil.atSymbol ξ (nest B a b c) v := hn a b c
  simp only [blockT,atBlock,triple,Mixed.pulse,← view,map_sub,map_mul,send_X,send_C,
    Derivation.leibniz,smul_eq_mul,hr,mul_zero,add_zero,he]
  rfl

lemma read_trace {v : Pol n q → K} (hv : v ∈ raw A) :
    traceless (readT B k r v) := by
  classical
  have ha (x y) : v (x + y) = v x + v y := by
    obtain ⟨τ,_,u,w,_,hw⟩ := hv.2 ![x+y,x,y]
    have h₀ : v (x+y) = ∑ i, w i * p (Ambient.diff (u i) (x+y)) := hw 0
    have h₁ : v x = ∑ i, w i * p (Ambient.diff (u i) x) := hw 1
    have h₂ : v y = ∑ i, w i * p (Ambient.diff (u i) y) := hw 2
    rw [h₀,h₁,h₂]
    simp only [Ambient.diff,map_add,mul_add,Finset.sum_add_distrib]
  have hz : v 0 = 0 := by simpa using ha 0 0
  let L : RingS n q →+ K := {
    toFun := fun F => Pencil.atSymbol ξ F v
    map_zero' := by simp [Pencil.atSymbol]
    map_add' := by
      intro F G
      let S := F.support ∪ G.support
      have hh (T : RingS n q) (hs : T.support ⊆ S) :
          Pencil.atSymbol ξ T v = ∑ a ∈ S, v (T.coeff a) * ∏ i, ξ i ^ a i := by
        apply Finset.sum_subset hs
        intro a _ ht
        rw [notMem_support_iff.mp ht,hz,zero_mul]
      rw [hh F Finset.subset_union_left,hh G Finset.subset_union_right,
        hh (F+G) MvPolynomial.support_add]
      simp only [AddMonoidAlgebra.coeff_add,add_apply,ha,add_mul,Finset.sum_add_distrib] }
  apply tri_trace k r (fun a b c => L (nest B a b c))
  intro a b c
  simp only [nest,brackets,← map_add,jacobi commute,map_zero]

end Gromov.Curved.Conormal.Coupled
end
