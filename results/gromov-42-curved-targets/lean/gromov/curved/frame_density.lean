module

public import gromov.curved.two_frame

@[expose] public section

/-! Use a fixed family of polynomial perturbations to obtain full rank of the covariant two-jet throughout a chart. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

variable {ι : Type} [Fintype ι] {O : Set (R n)} {p : O} {G : Correction q}

lemma distinguished {c : Coords (Tag n)} (hc : c ≠ 0) :
    ∃ a : Tag n, c a ≠ 0 ∧ (∀ i, a ≠ .inl i) ∨
      c a ≠ 0 ∧ ∀ s, c (.inr s) = 0 := by
  by_cases h : ∀ s, c (.inr s) = 0
  · obtain ⟨i,hi⟩ : ∃ i, c (.inl i) ≠ 0 := by
      by_contra! h'
      apply hc
      funext a
      exact Sum.rec h' h a
    exact ⟨.inl i,.inr ⟨hi,h⟩⟩
  push Not at h
  obtain ⟨s,hs⟩ := h
  exact ⟨.inr s,.inl ⟨hs,by simp⟩⟩

lemma direction (G : Correction q) {c : Coords (Tag n)} (hc : c ≠ 0) (w : R q) :
    ∃ a : Tag n, ∀ (z z' : Packet n q) (t : ℝ),
      (∀ j, z' j = z j + t • (if j = some a then (c a)⁻¹ • w else 0)) →
        columns _ _ (frame G z') c = columns _ _ (frame G z) c + t • w := by
  obtain ⟨a,ha⟩ := distinguished hc
  have hn := ha.elim And.left And.left
  refine ⟨a,fun z z' t he => ?_⟩
  have hp (b : Tag n) : c b • frame G z' b =
      c b • frame G z b + if b = a then t • w else 0 := by
    have e : c a • t • (c a)⁻¹ • w = t • w := by
      rw [smul_comm (c a),smul_inv_smul₀ hn]
    cases b with
    | inl i =>
      by_cases h : Sum.inl i = a
      · subst a
        simp [frame,he,smul_add,e]
      · simp [frame,he,h]
    | inr s =>
      rcases ha with ⟨_,hl⟩ | ⟨_,hr⟩
      · have hl' (i) := (hl i).symm
        by_cases h : Sum.inr s = a
        · subst a
          simp [frame,he,smul_add,e,add_right_comm]
        · simp [frame,he,h,hl']
      · have h : Sum.inr s ≠ a := by intro e; exact hn (e ▸ hr s)
        simp [h,hr]
  simp only [columns_apply,hp,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

def family (hO : IsOpen O) (G : Correction q) (Z : Fields p q) (Y : ι → Fields p q)
    (u : Params ι × R n) :=
  frame G (pack hO (Z + vary Y u.1) (retract p u.2))

lemma family_smooth (hO : IsOpen O) (hg : Regular G) (Z : Fields p q) (Y : ι → Fields p q)
    (u : Params ι) (x : R n) (hx : x ∈ O) : ContDiffAt ℝ ∞ (family hO G Z Y) (u,x) := by
  apply (smooth_frame hg).contDiffAt.comp (f := fun w : Params ι × R n =>
    pack hO (Z + vary Y w.1) (retract p w.2)) (u,x)
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_pi.mpr
  intro r
  have he : (fun w : Params ι × R n => pack hO (Z + vary Y w.1) (retract p w.2) i r) =
      scan Z Y (MvPolynomial.X (r,code i)) := by
    funext w
    rw [scan,raw_X hO]
    rfl
  rw [he]
  exact scan_smooth hO Z Y _ u ⟨x,hx⟩

def Rich2 (hO : IsOpen O) (Y : ι → Fields p q) :=
  ∀ (x : O) (z : Index n q → ℝ), ∃ v : Params ι,
    ∀ t ∈ Poly.indices n q 2, sample hO p x t (vary Y v) = z t

lemma family_dirs (hO : IsOpen O) (G : Correction q) (Z : Fields p q) {Y : ι → Fields p q}
    (hy : Rich2 hO Y) : Directions O (family hO G Z Y) := by
  intro u x _ c hc w
  obtain ⟨a,ha⟩ := direction G hc w
  let z : Index n q → ℝ :=
    fun t => if t.2 = code (some a) then ((c a)⁻¹ • w) t.1 else 0
  obtain ⟨v,hv⟩ := hy (retract p x) z
  refine ⟨v,fun t => ha _ _ _ (fun j => ?_)⟩
  ext r
  have he := hv (r,code j) (Poly.included.mpr (code_deg j))
  simp only [pack,map_add,map_smul,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_assoc]
  by_cases ej : j = some a <;> simp [z,code_inj.eq_iff,ej]

abbrev Parameter (n q : ℕ) := ↥(Poly.indices n q 2)

theorem dense_patch (hq : slots n + 2*n ≤ q) (hq' : 0 < q)
    (hg : Regular G) (hO : IsOpen O) (p : O) :
    ∃ Y : Parameter n q → R n → R q, (∀ i, OnPatch O (Y i)) ∧
      ∀ X : R n → R q, OnPatch O X →
        Dense {u : Params (Parameter n q) | Whitney.Meets (test G) (addFamily X Y u) O} := by
  obtain ⟨B,hB⟩ := Poly.prescribe_family hO p (Poly.indices n q 2)
  have hp : 0 < Module.finrank ℝ (Params (Parameter n q)) := by
    rw [Module.finrank_pi]
    exact Fintype.card_pos_iff.mpr ⟨⟨(⟨0,hq'⟩,0),Poly.included.mpr (by simp [deg])⟩⟩
  have hdim : n + Fintype.card (Tag n) ≤ q := by
    rw [Fintype.card_sum,Fintype.card_fin,symSlot_card]
    omega
  let Y : Parameter n q → R n → R q := fun i x r => (B i r).val (retract p x)
  have hy : ∀ i, OnPatch O (Y i) :=
    fun i x => contDiffAt_pi.mpr fun r => (show RealChart.Smooth p _ from (B i r).property) x
  refine ⟨Y,hy,?_⟩
  intro X hX
  let Z := fields hO p hX
  apply (independent_dense hdim hp (family_smooth hO hg Z B)
    (family_dirs hO G Z hB)).mono
  intro u hu x hx
  have he : fields hO p (addFamily_onPatch hX hy u) = Z + vary B u := by
    funext r
    apply Subtype.ext
    funext y
    change (X y.val + ∑ i, u i • Y i y.val) r =
      X y.val r + (smoothRing p).val (vary B u r) y
    simp [vary,Fintype.linearCombination_apply,Finset.sum_apply,map_sum,Y]
  change independent (frame G (read n q (jet 2 (addFamily X Y u) x)))
  rw [present hO p ⟨x,hx⟩ (addFamily_onPatch hX hy u),he]
  have e : retract p x = ⟨x,hx⟩ := by simp [retract,hx]
  simpa only [family,e] using hu x hx

end Gromov.Curved.FreeMap
end
