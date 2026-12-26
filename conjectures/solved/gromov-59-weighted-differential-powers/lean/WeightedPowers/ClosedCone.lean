module

public import WeightedPowers.CompactBase

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Weighted.EvenPowers

open MvPolynomial

variable {n p d : ℕ}

abbrev generators (n p d : ℕ) := columns n p d false false

def mass (u : GridValues n p d) : ℝ := ∑ i, u i

lemma continuous_mass : Continuous (mass (n := n) (p := p) (d := d)) :=
  continuous_finsetSum _ fun i _ => continuous_apply i

lemma mass_smul (t : ℝ) (u : GridValues n p d) : mass (t • u) = t * mass u := by
  simp [mass,Finset.mul_sum]

lemma mass_sum {ι : Type} [Fintype ι] (u : ι → GridValues n p d) :
    mass (∑ i, u i) = ∑ i, mass (u i) := by
  simp only [mass,Finset.sum_apply]
  rw [Finset.sum_comm]

lemma mass_nonneg (he : Even p) {u : GridValues n p d} (h : u ∈ generators n p d) :
    0 ≤ mass u := by
  obtain ⟨P,Q,_,_,rfl⟩ := h
  exact Finset.sum_nonneg fun i _ => col_nonneg he _ _ _

lemma mass_pos (he : Even p) {u : GridValues n p d} (h : u ∈ generators n p d)
    (hu : u ≠ 0) : 0 < mass u := by
  obtain ⟨P,Q,_,_,rfl⟩ := h
  apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => col_nonneg he _ _ _)
  intro e
  apply hu
  funext i
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => col_nonneg he P Q j)).mp e.symm i (Finset.mem_univ _)

def segment (n p d : ℕ) (M : ℝ) : Set (GridValues n p d) :=
  insert 0 ((fun z : ℝ × GridValues n p d => (z.1 / mass z.2) • z.2) ''
    (Set.Icc 0 M ×ˢ base n p d))

lemma compact_segment (hp : 0 < p) (he : Even p) (M : ℝ) : IsCompact (segment n p d M) := by
  apply IsCompact.insert
  apply (isCompact_Icc.prod (compact_base _ _ _)).image_of_continuousOn
  refine (continuous_fst.continuousOn.div (continuous_mass.comp continuous_snd).continuousOn
    ?_).smul continuous_snd.continuousOn
  exact fun z hz => (mass_pos he (base_subset _ _ _ hz.2) (base_ne_zero hp hz.2)).ne'

lemma segment_mem (hp : 0 < p) (he : Even p) {M : ℝ} {u : GridValues n p d}
    (hu : u ∈ generators n p d) (h : mass u ≤ M) : u ∈ segment n p d M := by
  by_cases hz : u = 0
  · rw [hz]; exact Set.mem_insert _ _
  obtain ⟨t,ht,ht'⟩ := base_rep hp hu hz
  have hm := mass_pos he hu hz
  apply Set.mem_insert_of_mem
  refine ⟨(mass u,t • u),⟨⟨hm.le,h⟩,ht'⟩,?_⟩
  change (mass u / mass (t • u)) • t • u = u
  rw [mass_smul,smul_smul,show mass u / (t * mass u) * t = 1 by field_simp,one_smul]

lemma segment_subset (hp : 0 < p) (he : Even p) (M : ℝ) :
    segment n p d M ⊆ sums (generators n p d) := by
  rintro u (rfl | ⟨⟨t,v⟩,⟨ht,hv⟩,rfl⟩)
  · exact sums_zero _
  have h := base_subset _ _ _ hv
  exact sums_smul (scalable_columns _ _ hp _ _) (sums_single h)
    (div_nonneg ht.1 (mass_nonneg he h))

def boundedSums (n p d : ℕ) (M : ℝ) : Set (GridValues n p d) :=
  ⋃ m : Fin (Fintype.card (Grid n p d) + 2),
    (fun u : Fin m.val → GridValues n p d => ∑ i, u i) '' {u | ∀ i, u i ∈ segment n p d M}

lemma compact_boundedSums (hp : 0 < p) (he : Even p) (M : ℝ) :
    IsCompact (boundedSums n p d M) :=
  isCompact_iUnion fun _ => (isCompact_pi_infinite fun _ => compact_segment hp he M).image
    (continuous_finsetSum _ fun i _ => continuous_apply i)

lemma boundedSums_subset (hp : 0 < p) (he : Even p) (M : ℝ) :
    boundedSums n p d M ⊆ sums (generators n p d) := by
  intro u hu
  obtain ⟨m,v,hv,rfl⟩ := Set.mem_iUnion.mp hu
  change ∑ i, v i ∈ sums (generators n p d)
  generalize (Finset.univ : Finset (Fin m.val)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact sums_zero _
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact sums_add (segment_subset hp he M (hv i)) ih

lemma mem_boundedSums (hp : 0 < p) (he : Even p) {M : ℝ} {u : GridValues n p d}
    (hu : u ∈ sums (generators n p d)) (h : mass u ≤ M) : u ∈ boundedSums n p d M := by
  obtain ⟨m,hm,v,hv,rfl⟩ := shorten (scalable_columns _ _ hp _ _) hu
  rw [mass_sum] at h
  refine Set.mem_iUnion.mpr ⟨⟨m,by omega⟩,v,fun i => ?_,rfl⟩
  exact segment_mem hp he (hv i)
    ((Finset.single_le_sum (fun j _ => mass_nonneg he (hv j)) (Finset.mem_univ i)).trans h)

theorem closed_sums (hp : 0 < p) (he : Even p) : IsClosed (sums (generators n p d)) := by
  rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
  intro u hu
  let M := mass u + 1
  refine ⟨{v | mass v < M} ∩ (boundedSums n p d M)ᶜ,?_,
    (isOpen_lt continuous_mass continuous_const).inter
      (compact_boundedSums hp he M).isClosed.isOpen_compl,?_,?_⟩
  · rintro v ⟨h,hv⟩ hv'
    exact hv (mem_boundedSums hp he hv' (le_of_lt h))
  · exact lt_add_one (mass u)
  exact fun hv => hu (boundedSums_subset hp he M hv)

end Wave3.Weighted.EvenPowers
end
