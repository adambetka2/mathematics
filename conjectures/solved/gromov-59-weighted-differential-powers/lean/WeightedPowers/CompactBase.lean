module

public import WeightedPowers.Parameters

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

lemma col_const (P Q : Poly n) (a : ℝ) :
    col p d P (Q-C a) = col p d P Q := by
  funext i
  simp [col,restrictGrid,sample,atom,direction,directional]

lemma col_scale_right (P Q : Poly n) (a : ℝ) :
    col p d P (a • Q) = a^p • col p d P Q := by
  funext i
  change atom p P (a • Q) (lattice i.1,lattice i.2) =
    a^p * atom p P Q (lattice i.1,lattice i.2)
  have he (v : Point n) : directional (a • Q) v = a • directional Q v := by
    simp [directional,Finset.smul_sum]
  simp only [atom,direction,he]
  simp [smul_eq_C_mul,mul_pow,mul_left_comm]

lemma unit_rep {k : ℕ} (P : Poly n) (h : P.totalDegree ≤ k) (hp : P ≠ 0) :
    ∃ (u : Coord n k) (r : ℝ), u ∈ Metric.sphere 0 1 ∧ 0 < r ∧ toPoly n k u = r • P := by
  obtain ⟨v,rfl⟩ := toPoly_surjective P h
  have hv : v ≠ 0 := by intro e; exact hp (by rw [e,map_zero])
  have hr := norm_pos_iff.mpr hv
  refine ⟨‖v‖⁻¹ • v, ‖v‖⁻¹, ?_, by positivity,map_smul _ _ _⟩
  rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    inv_mul_cancel₀ hr.ne']

def base (n p d : ℕ) : Set (GridValues n p d) :=
  ⋃ k : Fin (d/p+2), parameterMap p d '' parameters n k.val (d/p+1-k.val)

lemma compact_base (n p d : ℕ) : IsCompact (base n p d) :=
  isCompact_iUnion fun _ => (compact_parameters _ _ _).image continuous_parameterMap

lemma base_subset (n p d : ℕ) : base n p d ⊆ columns n p d false false := by
  intro u hu
  obtain ⟨k,v,_,rfl⟩ := Set.mem_iUnion.mp hu
  exact ⟨_,_,parameter_small v (by omega),by simp [SignRule],rfl⟩

lemma base_ne_zero (hp : 0 < p) {u : GridValues n p d} (h : u ∈ base n p d) : u ≠ 0 := by
  obtain ⟨k,v,hv,rfl⟩ := Set.mem_iUnion.mp h
  exact parameter_live hp (by omega) hv

lemma base_rep (hp : 0 < p) {u : GridValues n p d} (hu : u ∈ columns n p d false false)
    (hne : u ≠ 0) : ∃ t : ℝ, 0 < t ∧ t • u ∈ base n p d := by
  obtain ⟨P,Q,hs,_,rfl⟩ := hu
  have ha : P ≠ 0 := by
    rintro rfl
    exact hne (by rw [col,trivial_atom _ hp]; rfl)
  let a := eval 0 Q
  have hb : Q - C a ≠ 0 := by
    intro hh
    have hz : Q.totalDegree = 0 := by rw [sub_eq_zero.mp hh,totalDegree_C]
    exact hne (by rw [col,constant_atom _ _ hp hz]; rfl)
  unfold small at hs
  let k : Fin (d/p+2) := ⟨P.totalDegree,by omega⟩
  have hq : (Q - C a).totalDegree ≤ d/p+1-k.val := by
    apply (totalDegree_sub _ _).trans
    rw [totalDegree_C]
    change max Q.totalDegree 0 ≤ d/p+1-P.totalDegree
    omega
  obtain ⟨v,r,hv,hr,ev⟩ := unit_rep (k := k.val) P le_rfl ha
  obtain ⟨w,s,hw,ht,ew⟩ := unit_rep (Q-C a) hq hb
  refine ⟨r^p*s^p,by positivity,Set.mem_iUnion.mpr ⟨k,(v,w),⟨hv,hw,?_⟩,?_⟩⟩
  · change eval 0 (toPoly n _ w) = 0
    rw [ew,smul_eq_C_mul,map_mul,map_sub,eval_C,eval_C]
    simp [a]
  change col p d (toPoly n _ v) (toPoly n _ w) = _
  rw [ev,ew,col_scale,col_scale_right,col_const,mul_smul]

end Wave3.Weighted.EvenPowers
end
