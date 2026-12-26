module

public import WeightedPowers.Bounds
public import Mathlib.Combinatorics.Nullstellensatz

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

def lattice (i : Fin n → Fin (d+1)) : Point n := fun j => (i j : ℕ)

lemma degree_ext {f g : Point n → ℝ} (hf : Degree d f) (hg : Degree d g)
    (h : ∀ i : Fin n → Fin (d+1), f (lattice i) = g (lattice i)) : f = g := by
  obtain ⟨P,hP,rfl⟩ := hf
  obtain ⟨Q,hQ,rfl⟩ := hg
  let e : Fin (d+1) ↪ ℝ := ⟨fun i => (i : ℕ), fun i j he =>
    Fin.ext (Nat.cast_injective (R := ℝ) he)⟩
  let S : Finset ℝ := Finset.univ.map e
  have hh : P - Q = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
    · intro i
      have ht := (degreeOf_le_totalDegree (P-Q) i).trans
        ((totalDegree_sub P Q).trans (max_le hP hQ))
      simpa [S] using Nat.lt_succ_of_le ht
    intro x hx
    choose i _ hi using fun j => Finset.mem_map.mp (hx j)
    have he : x = lattice i := funext fun j => (hi j).symm
    rw [he,map_sub]
    exact sub_eq_zero.mpr (h i)
  rw [sub_eq_zero.mp hh]

abbrev GridValues (n p d : ℕ) := Grid n p d → ℝ

def restrictGrid (p d : ℕ) (T : Form ℝ n) : GridValues n p d := sample T

lemma bounded_ext {T U : Form ℝ n} (ht : BoundedForm p d T) (hu : BoundedForm p d U)
    (h : restrictGrid p d T = restrictGrid p d U) : T = U := by
  funext w
  refine congrFun (degree_ext (ht.1 w.2) (hu.1 w.2) ?_) w.1
  intro i
  exact congrFun (degree_ext (ht.2 (lattice i)) (hu.2 (lattice i))
    (fun j => congrFun h (i,j))) w.2

lemma zero_bounded : BoundedForm p d (0 : Form ℝ n) :=
  ⟨fun _ => degree_zero,fun _ => degree_zero⟩

def col (p d : ℕ) (P Q : Poly n) : GridValues n p d := restrictGrid p d (atom p P Q)

lemma col_nonzero {P Q : Poly n} (hp : 0 < p) (hs : small p d P Q)
    (ha : P ≠ 0) (hb : 0 < Q.totalDegree) : col p d P Q ≠ 0 :=
  fun h => atom_nonzero p ha hb (bounded_ext (atom_bounded hp hs) zero_bounded h)

lemma col_nonneg (he : Even p) (P Q : Poly n) (i : Grid n p d) : 0 ≤ col p d P Q i :=
  atom_nonneg he _ _ _

lemma col_scale (P Q : Poly n) (c : ℝ) :
    col p d (c • P) Q = c^p • col p d P Q :=
  funext fun _ => atom_scale _ _ _ _ _

lemma test_suffices {a b : Bool} {T : Form ℝ n} (hp : 0 < p) (ht : BoundedForm p d T)
    (h : RestrictedTest a b p d T) : Restricted a b p T := by
  obtain ⟨m,_,P,Q,hh,hw⟩ := h
  have he : (fun w => ∑ i, atom p (P i) (Q i) w) = T := by
    apply bounded_ext (bounded_sum (fun i => atom_bounded hp (hh i).1)) ht
    exact funext hw
  exact ⟨m,P,Q,fun i => (hh i).2,fun x v => congrFun he (x,v)⟩

end Wave3.Weighted.EvenPowers
end
