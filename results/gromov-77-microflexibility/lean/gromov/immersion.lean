module

public import gromov.jet_rule

@[expose] public section

/-! Infinitesimal inversion implies immersion. No additional removal of
rank-deficient strata is needed. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff
open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

namespace Gromov.Targets

variable {n q : ℕ} {O : Set (R n)} {A : Plan.System n q} {b : RingX n q}

def SymmetricOn (O : Set (R n)) (h : R n → Mat n) :=
  ∀ x ∈ O, ∀ i j, h x i j = h x j i

theorem recipe_inverse (hA : Plan.Inverts A b) (hO : IsOpen O)
    {X : R n → R q} {h : R n → Mat n} (hX : OnPatch O X)
    (hf : Fits O X b (Expr.budget A b)) (hh : OnPatch O h) (hs : SymmetricOn O h)
    (x : R n) (hx : x ∈ O) (i j : Fin n) :
    variation X (displacement A b (Expr.budget A b) X h) x i j = h x i j := by
  let k := Expr.budget A b
  let p : O := ⟨x,hx⟩
  let Y := displacement A b k X h
  have hc := (fits_iff hO p hX b (k := k) (le_max_left _ _)).mp hf
  obtain ⟨V,hV,e⟩ := Expr.solve_all (F := Tower n k (Mat n)) hO
    (fields hO p hX) (inputs hO p hh) A b hA hc
  have hy : (fun r y => Y (y : O).val r) = underlying V := by
    funext r y
    exact e y _ _ _ (gather_reads hO p y hX k) (tensor_reads hO p y hh k) r
  have hY := displacement_smooth A b k hX hf hh
  change variation X Y p.val i j = _
  rw [variation_eq hO p p hX hY,hy]
  refine (hV p i j).trans ?_
  change h x (Sym2.mk i j).out.1 (Sym2.mk i j).out.2 = _
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out (Sym2.mk i j)) with ⟨a,d⟩ | ⟨a,d⟩
  · rw [a,d]
  · rw [a,d,hs x hx j i]

lemma basis_sum (v : R n) : ∑ i, v i • basisVector i = v := by
  funext j
  simp [basisVector,Finset.sum_apply,Pi.single_apply]

lemma contraction (X Y : R n → R q) (x v : R n) :
    ∑ i, ∑ j, v i * v j * variation X Y x i j =
      ∑ r, (fderiv ℝ X x v r * fderiv ℝ Y x v r + fderiv ℝ X x v r * fderiv ℝ Y x v r) := by
  have he (f : R n → R q) (r : Fin q) : fderiv ℝ f x v r =
      ∑ i, v i * fderiv ℝ f x (basisVector i) r := by
    conv_lhs => rw [← basis_sum v]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [variation,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i r => ∑ j, v i * v j *
      (fderiv ℝ X x (basisVector i) r * fderiv ℝ Y x (basisVector j) r +
       fderiv ℝ X x (basisVector j) r * fderiv ℝ Y x (basisVector i) r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [he X,he Y]
  simp only [Finset.sum_mul,Finset.mul_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem fits_immersion (hA : Plan.Inverts A b) (hO : IsOpen O)
    {X : R n → R q} (hX : OnPatch O X) (hf : Fits O X b (Expr.budget A b))
    (x : R n) (hx : x ∈ O) : Function.Injective (fderiv ℝ X x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  funext a
  let h : R n → Mat n := fun _ i j => if i = a ∧ j = a then 1 else 0
  have hs : SymmetricOn O h := by intro y hy i j; simp [h,and_comm]
  have hh : OnPatch O h := fun _ => contDiffAt_const
  have he := contraction X (displacement A b (Expr.budget A b) X h) x v
  simp only [recipe_inverse hA hO hX hf hh hs x hx,hv,Pi.zero_apply,zero_mul,add_zero,
    Finset.sum_const_zero] at he
  simpa [h,ite_and,mul_ite] using he

end Gromov.Targets
end
