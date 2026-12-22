module

public import MassGap.ContinuumTarget.Target
public import MassGap.ContinuumTarget.WordBands
public import MassGap.ContinuumTarget.ReferenceCheck

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Topology
open YMMassGap.ContinuumTarget

namespace YMMassGap.Final

variable {g : Gauge} {R : Reference g} (Q : Theory R) {m : ℝ}

def AtMass (m : ℝ) : Prop :=
  0 < m ∧
  (∀ x : Q.H, Q.sector.law x {p | 0 < p 0 ∧ p 0 < m} = 0) ∧
  ∀ ε : ℝ, 0 < ε → ∃ x : Q.H, 0 < Q.sector.law x {p | m ≤ p 0 ∧ p 0 < m + ε}

def Problem (tables : (g : Gauge) → Reference g) : Prop :=
  Nonempty Gauge ∧ ∀ g : Gauge, ∃ Q : Theory (tables g), ∃! m : ℝ, AtMass Q m

theorem at_supremum (hm : 0 < m)
    (hs : IsLUB {a | Q.sector.OpenGap a} m) : Q.sector.OpenGap m := by
  refine ⟨hm,fun x => ?_⟩
  have aux (n : ℕ) : ∃ a : ℝ, Q.sector.OpenGap a ∧
      m - 1/((n:ℝ)+1) < a ∧ a ≤ m :=
    hs.exists_between (sub_lt_self _ (by positivity))
  choose a ha using aux
  refine measure_mono_null (t := ⋃ n : ℕ, {p : X | 0 < p 0 ∧ p 0 < a n}) ?_
    (measure_iUnion_null fun n => (ha n).1.2 x)
  intro p hp
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hp.2)
  exact mem_iUnion.mpr ⟨n,hp.1,by linarith only [hn,(ha n).2.1]⟩

theorem sharp_iff :
    AtMass Q m ↔ 0 < m ∧ IsLUB {a | Q.sector.OpenGap a} m := by
  constructor
  · rintro ⟨hm,h,near⟩
    refine ⟨hm,IsGreatest.isLUB ⟨⟨hm,h⟩,?_⟩⟩
    intro a ha
    by_contra! hma
    obtain ⟨x,hx⟩ := near (a-m) (sub_pos.mpr hma)
    have hv : Q.sector.OpenGap a := ha
    apply hx.ne'
    refine measure_mono_null ?_ (hv.2 x)
    intro p hp
    exact ⟨hm.trans_le hp.1,by linarith only [hp.2]⟩
  · rintro ⟨hm,hs⟩
    have hu := at_supremum Q hm hs
    refine ⟨hm,hu.2,fun ε he => ?_⟩
    by_contra! hn
    have hh : Q.sector.OpenGap (m+ε) := by
      refine ⟨add_pos hm he,fun x => ?_⟩
      have hz : Q.sector.law x {p | m ≤ p 0 ∧ p 0 < m+ε} = 0 :=
        le_antisymm (hn x) bot_le
      refine measure_mono_null ?_ (measure_union_null (hu.2 x) hz)
      intro p hp
      exact (lt_or_ge (p 0) m).imp (fun h => ⟨hp.1,h⟩) (fun h => ⟨h,hp.2⟩)
    exact (lt_add_of_pos_right m he).not_ge (hs.1 hh)

theorem unique_mass : Q.Massive ↔ ∃! m : ℝ, AtMass Q m := by
  constructor
  · rintro ⟨_,m,hm,hs⟩
    refine ⟨m,(sharp_iff Q).mpr ⟨hm,hs⟩,?_⟩
    exact fun a h => ((sharp_iff Q).mp h).2.unique hs
  · rintro ⟨m,h,_⟩
    exact ⟨⟨m,h.1,h.2.1⟩,m,(sharp_iff Q).mp h⟩

theorem exact_target (tables : (g : Gauge) → Reference g) :
    Problem tables ↔ AllGroups tables := by
  simp only [Problem, AllGroups, YangMills4D, unique_mass]

theorem lower_bound {δ : ℝ} (h : Q.sector.OpenGap δ) :
    ∃ m : ℝ, AtMass Q m ∧ δ ≤ m := by
  obtain ⟨a,ha,_⟩ := (unique_mass Q).mp
    (Q.massive_iff.mpr ⟨δ,Q.sector.gap_iff_open.mpr h⟩)
  exact ⟨a,ha,((sharp_iff Q).mp ha).2.1 h⟩

theorem word_test :
    (∃! m : ℝ, AtMass Q m) ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ n B f k,
      Q.sector.law (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)
        (energyBand δ k) = 0 :=
  (unique_mass Q).symm.trans Q.massive_iff_word_bands

theorem word_near (h : AtMass Q m) {ε : ℝ} (he : 0 < ε) :
    ∃ n B f, 0 < Q.sector.law (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)
      {p | m ≤ p 0 ∧ p 0 < m + ε} := by
  by_contra! hz
  have hn : Q.sector.OpenGap (m+ε) := by
    refine (Q.sector.openGap_iff_word_bands Q.fields).mpr
      ⟨add_pos h.1 he,fun n B f k => ?_⟩
    let x := (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)
    have hm : Q.sector.law x {p | m ≤ p 0 ∧ p 0 < m+ε} = 0 :=
      le_antisymm (hz n B f) bot_le
    refine measure_mono_null ?_ (measure_union_null (h.2.1 x) hm)
    intro p hp
    have hu : 0 < (k+1 : ℝ)⁻¹ := by positivity
    rcases lt_or_ge (p 0) m with ht|ht
    · exact Or.inl ⟨hu.trans_le hp.1,ht⟩
    · exact Or.inr ⟨ht,lt_of_le_of_lt hp.2 (sub_lt_self _ hu)⟩
  exact (lt_add_of_pos_right m he).not_ge (((sharp_iff Q).mp h).2.1 hn)

theorem problem_iff_correlations (tables : (g : Gauge) → Reference g) :
    Problem tables ↔ Nonempty Gauge ∧ ∀ g : Gauge, ∃ Q : Theory (tables g),
      ∃ δ : ℝ, 0 < δ ∧ ∀ n B f,
        Q.sector.Sparse (Q.sector.center (word Q.fields.Φ n B f Q.fields.vacuum : Q.H)) δ := by
  simp_rw [Problem, ← unique_mass, Theory.massive_iff_words]

theorem detected {n : ℕ} (B : Fin (n+1) → g.Label) (f : Fin (n+1) → Test)
    (hf : ∀ i, HasCompactSupport (f i))
    (h : ¬(R.correlation (n+1) B f).Matches g (fun _ => 0)) :
    ∃ (t : Test) (v : Q.fields.D), Q.fields.Φ (B 0) t v ≠ 0 := by
  by_contra! hz
  have hw := Q.ultraviolet (n+1) B f hf
  apply h
  have he (r : ℝ) :
      Q.fields.W (n+1) B (fun i => shrink 0 r (f i)) = 0 := by
    simp only [Fields.W, word, hz, Submodule.coe_zero, inner_zero_right]
  simpa only [he, mul_zero] using hw

theorem impossible_tables (tables : (g : Gauge) → Reference g) :
    ¬ Problem (fun g => (tables g).badNormalization) := by
  rintro ⟨⟨a⟩,h⟩
  obtain ⟨V,_⟩ := h a
  exact (tables a).no_bad_normalization.false V

end YMMassGap.Final
