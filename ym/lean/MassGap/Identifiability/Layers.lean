module

public import MassGap.Bending.Square
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section
set_option autoImplicit false
open MeasureTheory Set Real Filter Topology YMMassGap.Bending
namespace YMMassGap.Identifiability

def Ref (a t : ℝ) := exp (-t*a)/t
def Cell (a h t : ℝ) := Ref a t - Ref (a+h) t

def Realizes (a : ℝ) (F : ℝ → ℝ) :=
  ∃ S : Spectrum, S.cut = 0 ∧ S.edge = a ∧ S.Excited ∧ ∀ t, 0 < t → S.D t = F t

variable {a b h w t : ℝ}

theorem thick (hab : a < b) : 0 < volume (Ioc a b) := by
  rw [Real.volume_Ioc,ENNReal.ofReal_pos]
  exact sub_pos.mpr hab

theorem base (ha : 0 ≤ a) : Realizes a (Ref a) := by
  let μ : Measure ℝ := volume.restrict (Ioi a)
  have he : ∀ᵐ E ∂μ, a < E := ae_restrict_mem measurableSet_Ioi
  have hh (B : ℝ) (hb : a < B) : 0 < μ (Iic B) := by
    unfold μ
    rw [Measure.restrict_apply measurableSet_Iic]
    exact (thick hb).trans_le (measure_mono fun _ hx => ⟨hx.2,hx.1⟩)
  let S : Spectrum := ⟨μ,a,0,le_rfl,ha,he.mono (fun _ hx => hx.le),hh,fun t ht =>
    integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) a⟩
  refine ⟨S,rfl,rfl,he.mono (fun _ hx => ha.trans_lt hx),?_⟩
  intro t ht
  change (∫ x in Ioi a, exp (-t*x)) = _
  rw [integral_exp_mul_Ioi (neg_neg_of_pos ht),Ref]
  ring

theorem window (hab : a < b) (ht : 0 < t) :
    (∫ x in Ioc a b, exp (-t*x)) = Ref a t - Ref b t := by
  have hh : Ioc a b ∪ Ioi b = Ioi a := by
    ext x
    simp only [mem_union,mem_Ioc,mem_Ioi]
    grind
  have hd : Disjoint (Ioc a b) (Ioi b) :=
    Set.disjoint_left.mpr fun _ h h' => (show b < _ from h').not_ge h.2
  have hi := integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) a
  have he := setIntegral_union hd measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) b)
  rw [hh,integral_exp_mul_Ioi (neg_neg_of_pos ht),integral_exp_mul_Ioi (neg_neg_of_pos ht)] at he
  unfold Ref
  simp only [neg_div_neg_eq] at he
  linarith only [he]

theorem prepend {F : ℝ → ℝ} (ha : 0 ≤ a) (hab : a < b) (hw : 0 < w)
    (H : Realizes b F) :
    Realizes a (fun t => w*(Ref a t-Ref b t)+F t) := by
  obtain ⟨S,hc,he,hx,hs⟩ := H
  let ν : Measure ℝ := volume.restrict (Ioc a b)
  let μ := ENNReal.ofReal w • ν
  have hl : ∀ᵐ E ∂μ, a < E := Measure.ae_smul_measure
    ((ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=a) (b:=b))).mono fun _ hv => hv.1) _
  have hn : ∀ᵐ E ∂(μ+S.μ), a < E := ae_add_measure_iff.mpr ⟨hl,
    S.lower.mono fun _ hu => hab.trans_le (he.symm.trans_le hu)⟩
  have hp (B : ℝ) (hB : a < B) : 0 < (μ+S.μ) (Iic B) := by
    rw [add_apply]
    apply lt_of_lt_of_le _ le_self_add
    unfold μ ν
    rw [smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic]
    have hpos : 0 < volume (Iic B ∩ Ioc a b) :=
      (thick (lt_min hab hB)).trans_le (measure_mono fun _ h =>
        ⟨(le_min_iff.mp h.2).2,h.1,(le_min_iff.mp h.2).1⟩)
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hw).ne' hpos.ne'
  have hi (t : ℝ) (ht : 0 < t) : Integrable (fun x => exp (-t*x)) μ :=
    ((integrableOn_exp_mul_Ioi (neg_neg_of_pos ht) a).mono_set Ioc_subset_Ioi_self :
      Integrable (fun x => exp (-t*x)) ν).smul_measure ENNReal.ofReal_ne_top
  let R : Spectrum := ⟨μ+S.μ,a,0,le_rfl,ha,hn.mono (fun _ hv => hv.le),hp,fun t ht =>
    (hi t ht).add_measure (S.finite _ (hc.trans_lt ht))⟩
  refine ⟨R,rfl,rfl,hn.mono (fun _ hv => ha.trans_lt hv),?_⟩
  intro t ht
  change (∫ x, exp (-t*x) ∂(μ+S.μ)) = w*(Ref a t-Ref b t)+F t
  rw [integral_add_measure (hi _ ht) (S.finite t (hc.trans_lt ht)),← hs t ht]
  congr 1
  unfold μ ν
  rw [integral_smul_measure,ENNReal.toReal_ofReal hw.le,smul_eq_mul,window hab ht]

theorem translate (a h t : ℝ) :
    Cell (a+h) h t = Cell a h t*exp (-t*h) := by
  simp only [Cell,Ref,mul_add,exp_add]
  ring

theorem layers (ha : 0 ≤ a) (hh : 0 < h) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i < n, 0 < 1+c i) :
    Realizes a (fun t => Ref a t + Cell a h t *
      ∑ i ∈ Finset.range n, c i * exp (-t*h)^i) := by
  induction n generalizing a c with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty,mul_zero,add_zero] using base ha
  | succ n ih =>
    have hu := prepend ha (show a < a+h by linarith) (hc 0 (by omega))
      (ih (a:=a+h) (by linarith) (fun i => c (i+1)) (fun i hi => hc _ (by omega)))
    apply Eq.mp _ hu
    congr 1
    funext t
    rw [Finset.sum_range_succ']
    simp only [pow_succ,← mul_assoc,← Finset.sum_mul,translate]
    unfold Cell
    ring

end YMMassGap.Identifiability
