module

public import gromov.exceptional
public import gromov.metric
public import gromov.counts

@[expose] public section

/-! The symmetric two-jet test. The base field for directions can be ℚ
even when the two-jet is over ℝ or a field of rational functions.
The coordinates on the space of two-jets are Z(E,v) = H(E) + U(v).
The coordinate convention absorbs the off-diagonal factor into H. -/

set_option autoImplicit false
noncomputable section

open Gromov.Jets Gromov.Conormal LinearMap Module

namespace Gromov.TwoJet

abbrev Vec (k : Type*) (n : ℕ) := Fin n → k
abbrev Pair (K : Type*) (n : ℕ) := (SymSlot n → K) × Vec K n
abbrev TestIndex (n : ℕ) := Fin n ⊕ Fin n × Fin n

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {n q : ℕ}

def symbol (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) :
    Pair K n →ₗ[K] Vec k n →ₗ[k] Vec K n where
  toFun := fun u => {
    toFun := fun x i => ∑ j, x j • u.1 (Sym2.mk i j)
    map_add' := by intros; ext; simp [add_smul, Finset.sum_add_distrib]
    map_smul' := by intros; ext; simp [mul_smul, Finset.smul_sum] }
  map_add' := by intros; ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro a u
    ext x i
    simp [Finset.mul_sum, Algebra.smul_def, mul_left_comm]

def line (v : Vec k n) : Dual k (Vec k n) where
  toFun := fun x => ∑ j, x j * v j
  map_add' := by intros; simp [add_mul, Finset.sum_add_distrib]
  map_smul' := by intros; simp [Finset.mul_sum, mul_assoc]

def embed (K : Type*) [Field K] [Algebra k K] (v : Vec k n) : Vec K n :=
  fun i => algebraMap k K (v i)

def square (K : Type*) [Field K] [Algebra k K] (v : Vec k n) : Pair K n :=
  (Sym2.lift ⟨fun i j => embed K v i * embed K v j, fun _ _ => mul_comm _ _⟩,0)

lemma square_apply (v x : Vec k n) :
    symbol k K n (square K v) x = algebraMap k K (line v x) • embed K v := by
  ext i
  simp [symbol, square, line, embed, Algebra.smul_def, Finset.mul_sum,
    mul_comm, mul_left_comm]

def dir (k : Type*) [Field k] : TestIndex n → Vec k n
  | .inl i => Pi.single i 1
  | .inr (i,j) => Pi.single i 1 + Pi.single j 1

omit [Algebra k K] in
lemma one_column (b : Dual K (Vec K n)) (hb : b ≠ 0) : ∃ j, b (Pi.single j 1) ≠ 0 := by
  by_contra! h
  apply hb
  apply LinearMap.ext; intro x
  have he : x = ∑ j, x j • (Pi.single j 1 : Vec K n) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum]
  simp [h]

lemma dir_detect (x : Vec k n) (hx : x ≠ 0) (b : Dual K (Vec K n)) (hb : b ≠ 0) :
    ∃ a : TestIndex n, b (symbol k K n (square K (dir k a)) x) ≠ 0 := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  obtain ⟨j,hj⟩ := one_column b hb
  have he (r : Fin n) : embed K (Pi.single r (1 : k)) = Pi.single r 1 := by
    ext l
    simp [embed, Pi.single_apply]
  have hl (r : Fin n) : line (Pi.single r 1) x = x r := by
    simp [line, Pi.single_apply]
  have hs (r : Fin n) (h : x r ≠ 0) (g : b (Pi.single r 1) ≠ 0) :
      b (symbol k K n (square K (dir k (.inl r : TestIndex n))) x) ≠ 0 := by
    rw [square_apply, dir, he, hl, map_smul]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k K).injective).mpr h) g
  by_cases bi : b (Pi.single i 1) = 0
  · by_cases xj : x j = 0
    · refine ⟨.inr (i,j), ?_⟩
      have ha (u v : Vec k n) : embed K (u+v) = embed K u + embed K v := by
        ext; simp [embed]
      have hp (u v : Vec k n) : line (u+v) x = line u x + line v x := by
        simp [line,mul_add, Finset.sum_add_distrib]
      rw [square_apply, dir, ha, he, he, hp, hl, hl, xj, add_zero, map_smul, map_add, bi, zero_add]
      exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k K).injective).mpr hi) hj
    · exact ⟨.inl j,hs j xj hj⟩
  · exact ⟨.inl i,hs i hi bi⟩

def tests (k K : Type*) [Field k] [Field K] [Algebra k K] (n : ℕ) :
    Tests (symbol k K n) (TestIndex n) where
  form := fun a => line (dir k a)
  arg := fun a => square K (dir k a)
  vanish := by
    intro i x h
    rw [square_apply, h, map_zero, zero_smul]
  detect := dir_detect

lemma symbol_zero (u : Pair K n) (h : symbol k K n u = 0) : u.1 = 0 := by
  ext p
  let x : Vec k n := Pi.single p.out.2 1
  have he := congrFun (LinearMap.congr_fun h x) p.out.1
  simpa [symbol,x,Pi.single_apply,ite_smul,Sym2.mk_fst_out_snd_out] using he

/-- Each rank condition is tested at a *fixed* base-field direction.
The hypothesis on T describes the conormals contributed by those conditions. -/
theorem conormal_gap [Infinite k] (hn : 0 < n) (hq : slots n < q)
    (Z : Pair K n →ₗ[K] Vec K q)
    (full : Function.Injective (fun y : Vec K n => Z (0,y)))
    (T : Submodule K (Vec K q →ₗ[K] Pair K n))
    (ht : ContainsNormals Z (symbol k K n) T)
    (bad : ∀ x : Vec k n, x ≠ 0 → fails Z (symbol k K n) x) :
    n < finrank K T := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have hd : finrank K (Pair K n) = slots n + n := by
    simp [Pair, Vec, Module.finrank_prod, symSlot_card]
  have hv : finrank k (Vec k n) = n := by simp [Vec]
  have hq' : finrank K (Vec K q) = q := by simp [Vec]
  have hK : finrank K (Vec K n) = n := by simp [Vec]
  have h : ∀ u, Z u = 0 → symbol k K n u = 0 → u = 0 := by
    rintro ⟨a,y⟩ hz hs
    have ha : a = 0 := symbol_zero _ hs
    subst a
    have he : y = 0 := full (hz.trans (map_zero Z).symm)
    rw [he]; rfl
  simpa only [hv] using exceptional Z (symbol k K n) (tests k K n)
    (hK.trans hv.symm) (by omega) h T ht bad

end Gromov.TwoJet
end
