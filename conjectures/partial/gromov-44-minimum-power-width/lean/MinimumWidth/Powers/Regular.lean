module

public import MinimumWidth.Powers.Agreement

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Wave3.Width.Powers

open PowerSeries Wave3.Width.CK

variable {ι : Type} {a : ι → Curve}

def Same (a : ι → Curve) (u : ι → Sheet) := ∀ i, initial (u i) = a i
def Start (a : ι → Curve) (u : ι → Sheet) (η B : ℝ) (N : ℕ) :=
  Same a u ∧ ∀ i, Bound2 η B N (btail (rows (u i)))

def Control (a : ι → Curve) (F : (ι → Sheet) → Sheet) (M C₁ t : ℝ) :=
  ∀ (u : ι → Sheet) (η B : ℝ) (N : ℕ), 0 ≤ η → η ≤ t → 0 < B → Start a u η B N →
    SmallPert M C₁ η B N (rows (F u))

structure Regular (a : ι → Curve) (F : (ι → Sheet) → Sheet) : Prop where
  causal : ∀ {u v : ι → Sheet} {N : ℕ}, Same a u → Same a v →
    (∀ i, Agree N (u i) (v i)) → Agree N (F u) (F v)
  bound : ∃ M C₁ t, 0 ≤ M ∧ 0 ≤ C₁ ∧ 0 < t ∧ Control a F M C₁ t

lemma Rpos : 0 < R0 := by unfold R0; norm_num

def Good (f : Curve) := WMem R0 (series f)

namespace Regular

variable {F G : (ι → Sheet) → Sheet}

lemma coord (i : ι) (hi : Good (a i)) : Regular a (fun u => u i) := by
  refine ⟨fun _ _ h => h i, ?_⟩
  let L := wnorm R0 (series (a i))
  have hl : 0 ≤ L := wnorm_nonneg Rpos.le _
  refine ⟨L+1, 1, 1, by linarith, zero_le_one, one_pos, ?_⟩
  intro u η B N hη hη1 hB hu
  constructor
  · have hb := bound2_constS hl hB.le N hi (le_refl L)
    have h : series (a i) = rows (u i) 0 := by
      rw [← hu.1 i, rows, coeff_zero_eq_constantCoeff]
      rfl
    rw [h] at hb
    have hc := bound2_add hb (hu.2 i)
    rw [bconstS_add_btail] at hc
    exact bound2_mono (by linarith) hB.le hc
  rw [one_mul]
  exact hu.2 i

lemma curve {f : Curve} (hf : Good f) : Regular a (fun _ => C f) := by
  have hn := wnorm_nonneg Rpos.le (series f)
  refine ⟨fun _ _ _ => .refl _, _, 0, 1, hn, le_rfl, one_pos, ?_⟩
  intro u η B N _ _ hb _
  rw [rows_C]
  exact smallPert_constS hn hb.le N hf le_rfl

lemma scalar (r : ℝ) : Regular a (fun _ => real r) :=
  curve (f := C r) (by unfold Good; rw [series_C]; exact wmem_sconst _ _)

lemma var : Regular a (fun _ => z) :=
  curve (f := X) (by unfold Good; rw [series_X]; exact wmem_svar _)

lemma zero : Regular a (fun _ => 0) := by simpa using scalar (a := a) 0
lemma one : Regular a (fun _ => 1) := by simpa using scalar (a := a) 1
lemma nat (n : ℕ) : Regular a (fun _ => (n : Sheet)) := by simpa using scalar (a := a) n

lemma add (f : Regular a F) (g : Regular a G) : Regular a (fun u => F u + G u) := by
  refine ⟨fun hu hv h => (f.causal hu hv h).add (g.causal hu hv h), ?_⟩
  obtain ⟨m,c,t,hm,hc,ht,hf⟩ := f.bound
  obtain ⟨m',c',t',hm',hc',ht',hg⟩ := g.bound
  refine ⟨m+m', c+c', min t t', add_nonneg hm hm', add_nonneg hc hc', lt_min ht ht', ?_⟩
  intro u η B N hη hη1 hb hu
  rw [rows_add]
  exact smallPert_add (hf u η B N hη (le_min_iff.mp hη1).1 hb hu)
    (hg u η B N hη (le_min_iff.mp hη1).2 hb hu)

lemma neg (f : Regular a F) : Regular a (fun u => -F u) := by
  refine ⟨fun hu hv h => (f.causal hu hv h).neg, ?_⟩
  obtain ⟨m,c,t,hm,hc,ht,hf⟩ := f.bound
  refine ⟨m,c,t,hm,hc,ht,?_⟩
  intro u η B N hη ht' hb hu
  rw [rows_neg]
  exact smallPert_neg (hf u η B N hη ht' hb hu)

lemma sub (f : Regular a F) (g : Regular a G) : Regular a (fun u => F u - G u) := by
  simp only [sub_eq_add_neg]
  exact f.add g.neg

lemma mul (f : Regular a F) (g : Regular a G) : Regular a (fun u => F u * G u) := by
  refine ⟨fun hu hv h => (f.causal hu hv h).mul (g.causal hu hv h), ?_⟩
  obtain ⟨m,c,t,hm,hc,ht,hf⟩ := f.bound
  obtain ⟨m',c',t',hm',hc',ht',hg⟩ := g.bound
  refine ⟨16*m*m', 16*(m*c'+c*m'), min t t', by positivity, by positivity, lt_min ht ht', ?_⟩
  intro u η B N hη hη1 hb hu
  rw [rows_mul]
  exact smallPert_mul hm hm' hc hc' hη hb.le (hf u η B N hη (le_min_iff.mp hη1).1 hb hu)
    (hg u η B N hη (le_min_iff.mp hη1).2 hb hu)

lemma pow (f : Regular a F) (k : ℕ) : Regular a (fun u => F u ^ k) := by
  induction k with
  | zero => simpa only [pow_zero] using one (a := a)
  | succ k ih => simpa only [pow_succ] using ih.mul f

lemma flat (f : Regular a F) : Regular a (fun u => flat (F u)) := by
  refine ⟨fun hu hv h => (f.causal hu hv h).flat, ?_⟩
  obtain ⟨m,c,t,hm,hc,ht,hf⟩ := f.bound
  refine ⟨m,c,t,hm,hc,ht,?_⟩
  intro u η B N hη ht' hb hu
  rw [rows_flat]
  exact smallPert_sev0 (hf u η B N hη ht' hb hu)

lemma shift (f : Regular a F) : Regular a (fun u => shift (F u)) := by
  refine ⟨fun hu hv h => (f.causal hu hv h).shift, ?_⟩
  obtain ⟨m,c,t,hm,hc,ht,hf⟩ := f.bound
  refine ⟨m,c,t,hm,hc,ht,?_⟩
  intro u η B N hη ht' hb hu
  rw [rows_shift]
  exact smallPert_sshift (hf u η B N hη ht' hb hu)

lemma sum {κ : Type} [Fintype κ] {f : (ι → Sheet) → κ → Sheet}
    (h : ∀ i, Regular a (fun u => f u i)) : Regular a (fun u => ∑ i, f u i) := by
  classical
  suffices hh : ∀ s : Finset κ, Regular a (fun u => ∑ i ∈ s, f u i) from hh _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using zero (a := a)
  | @insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

end Regular

end Wave3.Width.Powers
end
