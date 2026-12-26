module

public import MinimumWidth.Powers.Evolution

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

variable {ι : Type} {a : ι → Curve} {F : (Inputs ι → Sheet) → ι → Sheet}

lemma bounded_below {κ : Type} [Finite κ] (r : κ → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ t > 0, ∀ i, t ≤ r i := by
  classical
  by_cases h : Nonempty κ
  · let _ := Fintype.ofFinite κ
    obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
    exact ⟨r i,hr i,fun j => hi j (Finset.mem_univ _)⟩
  exact ⟨1,one_pos,fun i => (h ⟨i⟩).elim⟩

lemma bounded_above {κ : Type} [Finite κ] (r : κ → ℝ) : ∃ t > 0, ∀ i, r i ≤ t := by
  obtain ⟨s,hs⟩ := (Set.finite_range r).bddAbove
  exact ⟨max s 1,lt_max_of_lt_right one_pos,
    fun j => (hs (Set.mem_range_self j)).trans (le_max_left _ _)⟩

lemma first_estimate {u : ι → Sheet} (hu : Same a u) {A B η : ℝ} (ha : 0 ≤ A) (hb : 0 < B)
    (hη : 3*A ≤ η*B) {N : ℕ} (ht : ∀ i, Bound3 A B N (btail (rows (u i)))) :
    Start (firstBase a) (first u) η B N := by
  refine ⟨same_first hu,?_⟩
  rintro ⟨b,i⟩
  cases b
  · exact bound2_mono ((div_le_iff₀ (by positivity : 0 < 4*B)).mpr (by linarith))
      hb.le (bound3_to_bound2 ha hb (ht i))
  change Bound2 η B N (btail (rows (Ds (u i))))
  rw [rows_Ds, btail_bsderiv]
  exact bound2_mono ((div_le_iff₀ hb).mpr hη) hb.le (bound3_sderiv ha hb (ht i))

lemma integrated_bound {u f : Sheet} (h : Dx u = f) {M B : ℝ} (hm : 0 ≤ M) (hb : 0 < B)
    {N : ℕ} (hf : Bound2 M B N (rows f)) : Bound3 (8*M) B (N+1) (btail (rows u)) := by
  refine bound3_integrate hm hb (btail_zero_apply _) ?_ hf
  intro n _
  rw [btail_succ_apply, along_unique u f h, rows_add, Pi.add_apply, rows_C, bconstS,
    ite_eq_right (by omega), zero_add, rows_along]

lemma uniform_control [Finite ι] (hr : ∀ i, Regular (firstBase a) (fun u => F u i)) :
    ∃ M t : ℝ, 0 < M ∧ 0 < t ∧
      ∀ (u : Inputs ι → Sheet) (B : ℝ) (N : ℕ), 0 < B →
      Start (firstBase a) u t B N → ∀ i, Bound2 M B N (rows (F u i)) := by
  choose m c δ h using fun i => (hr i).bound
  obtain ⟨t,ht,hte⟩ := bounded_below δ (fun i => (h i).2.2.1)
  obtain ⟨M,hm,hme⟩ := bounded_above m
  exact ⟨M,t,hm,ht,fun u B N hb hu i => bound2_mono (hme i) hb.le
    ((h i).2.2.2 u t B N ht.le (hte i) hb hu).1⟩

lemma integrated_tail [Finite ι] (hr : ∀ i, Regular (firstBase a) (fun u => F u i))
    {u : ι → Sheet} (hu : Same a u) (hf : ∀ i, Dx (u i) = F (first u) i) (t₀ : ℝ)
    (ht₀ : 0 < t₀) :
    ∃ B > 0, ∀ N, Start (firstBase a) (first u) t₀ B N := by
  obtain ⟨M,t,hm,ht,hh⟩ := uniform_control hr
  let B := 3*(8*M) / min t t₀
  have hb : 0 < B := by unfold B; positivity
  have he : 3*(8*M) = min t t₀ * B := by unfold B; rw [mul_div_cancel₀ _ (by positivity)]
  have he₁ := he.le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le)
  have he₂ := he.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le)
  have htail (N : ℕ) (i : ι) : Bound3 (8*M) B N (btail (rows (u i))) := by
    induction N generalizing i with
    | zero => exact ⟨btail_zero_apply _, fun _ h h' => (by omega)⟩
    | succ k ih =>
      apply integrated_bound (hf i) hm.le hb
      exact hh _ _ k hb (first_estimate hu (by positivity) hb he₁ ih) _
  exact ⟨B,hb,fun N => first_estimate hu (by positivity) hb he₂ (htail N)⟩

def Converges (f : Sheet) (ε : ℝ) := GeoBound (rows f) ((r0+R0)/2) ε

lemma converge_family {κ : Type} [Finite κ] [Finite ι]
    (hr : ∀ i, Regular (firstBase a) (fun u => F u i)) {u : ι → Sheet}
    (hu : Same a u) (hf : ∀ i, Dx (u i) = F (first u) i)
    {G : (Inputs ι → Sheet) → κ → Sheet}
    (hg : ∀ j, Regular (firstBase a) (fun v => G v j)) :
    ∃ ε > 0, ∀ j, Converges (G (first u) j) ε := by
  choose m c δ h using fun i => (hg i).bound
  obtain ⟨t,ht,hte⟩ := bounded_below δ (fun i => (h i).2.2.1)
  obtain ⟨B,hb,hh⟩ := integrated_tail hr hu hf t ht
  refine ⟨(R0-(r0+R0)/2)/B, div_pos (by unfold R0 r0; norm_num) hb, fun j => ?_⟩
  apply geoBound_of_bound2 (h j).1 hb
  intro N
  exact ((h j).2.2.2 _ _ _ _ ht.le (hte j) hb (hh N)).1

theorem solve [Finite ι] (ha : ∀ i, Good (a i))
    (hr : ∀ i, Regular (firstBase a) (fun u => F u i)) :
    ∃ u, Same a u ∧ (∀ i, Dx (u i) = F (first u) i) ∧ ∃ ε > 0, ∀ i, Converges (u i) ε := by
  obtain ⟨u,hu,hf⟩ := formal_solution hr
  refine ⟨u,hu,hf,?_⟩
  exact converge_family hr hu hf (G := fun v i => v (false,i))
    (fun i => Regular.coord (false,i) (ha i))

end Wave3.Width.Powers
end
