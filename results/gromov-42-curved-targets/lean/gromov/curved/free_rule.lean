module

public import gromov.curved.free_identity

@[expose] public section

/-! The free inverse in signature-independent coordinates. The two orders are 2 and 0. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.FreeMap

variable {n q : ℕ}

open Gromov.Jets Gromov.Jets.RealChart Gromov.Universal

open Gromov.Compare

variable {h : R q → Mat q} {X : R n → R q} {g : R n → Mat n} {O : Set (R n)}

def data (n : ℕ) : Mat n →L[ℝ] Coords (Tag n) :=
  ContinuousLinearMap.pi fun i =>
    match i with
    | .inl _ => 0
    | .inr s => (-1/2 : ℝ) • slot s

lemma data_symm {a : Mat n} (hs : ∀ i j, a i j = a j i) (i j : Fin n) :
    data n a (.inr (Sym2.mk i j)) = (-1/2 : ℝ) * a i j := by
  let s := Sym2.mk i j
  change (-1/2 : ℝ) * a s.out.1 s.out.2 = _
  rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out s) with ⟨e,d⟩ | ⟨e,d⟩
  · rw [e,d]
  · rw [e,d,hs j i]

def response (h : R q → Mat q) (z : Tower n 2 (R q)) : Mat n →L[ℝ] R q :=
  (solve (frame (kappa h) (read n q z))).comp (data n)

lemma response_smooth (m : Metric h) {z : Tower n 2 (R q)} (hz : z ∈ test (kappa h)) :
    ContDiffAt ℝ ∞ (response h) z :=
  ((solve_smooth hz).comp (f := frame (kappa h) ∘ read n q) z
    ((smooth_frame (kappa_smooth m)).comp (read n q).contDiff).contDiffAt).clm_comp
    contDiffAt_const

def output (h : R q → Mat q) (X : R n → R q) (g : R n → Mat n) (x : R n) :=
  response h (jet 2 X x) (g x)

def rule (n : ℕ) (h : R q → Mat q) : Rule n q 2 0 := fun z =>
  (sharp h (value n 2 (R q) z.2)).comp ((response h z.2).comp (value n 0 (Mat n)))

def region (n : ℕ) (h : R q → Mat q) : Set (Inputs n q 2) := Prod.snd ⁻¹' test (kappa h)

lemma smooth_rule (n : ℕ) (m : Metric h) :
    IsOpen (region n h) ∧ ContDiffOn ℝ ∞ (rule n h) (region n h) := by
  refine ⟨(open_test (kappa_smooth m)).preimage continuous_snd,fun z hz => ?_⟩
  apply ContDiffAt.contDiffWithinAt
  exact ((m.raise.comp ((value n 2 (R q)).contDiff.comp contDiff_snd)).contDiffAt.clm_comp
    (((response_smooth (z := z.2) m hz).comp (f := Prod.snd) z contDiffAt_snd).clm_comp
      contDiffAt_const))

lemma output_smooth (m : Metric h) (hx : OnPatch O X) (hg : OnPatch O g)
    (ht : Whitney.Meets (test (kappa h)) X O) :
    OnPatch O (output h X g) :=
  fun x => ((response_smooth m (ht x.val x.property)).comp (f := jet 2 X)
    x.val (jet_smooth (hx x) 2)).clm_apply (hg x)

lemma output_spec (m : Metric h) (ho : IsOpen O) (hx : OnPatch O X) (hg : OnPatch O g)
    (hs : SymmetricOn O g) (ht : Whitney.Meets (test (kappa h)) X O) (x : O) :
    change h X (raised h X (output h X g)) x.val = g x.val := by
  have hn (y) (hy : y ∈ O) (i) : dot (D i X y) (output h X g y) = 0 := by
    rw [← first_row ho hx ⟨y,hy⟩ h i]
    exact solve_spec (ht y hy) (data n (g y)) (.inl i)
  funext i j
  rw [identity m ho hx (output_smooth m hx hg ht) hn x i j]
  have he := solve_spec (ht x.val x.property) (data n (g x.val)) (.inr (Sym2.mk i j))
  rw [data_symm (hs x.val x.property)] at he
  unfold output response
  rw [ContinuousLinearMap.comp_apply,he]
  ring

lemma read_rule (h : R q → Mat q) (X : R n → R q) (g : R n → Mat n) (x : R n) :
    raised h X (output h X g) x = rule n h (x,jet 2 X x) (jet 0 g x) := by
  simp only [rule,ContinuousLinearMap.comp_apply,value_jet]
  rfl

theorem inverts {a : Tensors q (R q)} (ha : PseudoMetric a) :
    Inverts n a (Whitney.family (test (n := n) (kappa (a (std q))))) := by
  let m := Curve.chart_metric ha
  let h := a (std q)
  refine ⟨2,0,fun _ _ => region n h,fun _ _ => rule n h,fun _ _ => smooth_rule n m,?_,?_⟩
  · intro X hx c t x _
    rw [only c,only t]
    exact hx.2 x (mem_univ _)
  intro X hx g hg
  have hX := Poly.whole.mpr hx.1
  have hG : OnPatch univ (g (std n)) :=
    fun _ => (contDiffOn_univ.mp (hg.1 (std n))).contDiffAt
  have hw := output_smooth m hX hG hx.2
  let V := raised h X (output h X (g (std n)))
  have hv : OnPatch univ V := fun x => (m.raise.contDiffAt.comp _ (hX x)).clm_apply (hw x)
  refine ⟨fun _ => V,along_std X (Poly.whole.mp hv),?_⟩
  intro c d x _
  rw [only c,only d]
  exact ⟨output_spec m isOpen_univ hX hG (hg.2.1 (std n)) hx.2 ⟨x,mem_univ _⟩,read_rule _ _ _ _⟩

theorem coordinate (hn : 0 < n) (hq : slots n + 2*n ≤ q)
    {a : Tensors q (R q)} (ha : PseudoMetric a) :
    ∃ U : Set (R n → R q), Generic n q U ∧ Inverts n a U := by
  have m := kappa_smooth (Curve.chart_metric ha)
  obtain ⟨Y,hy,hd⟩ := dense_patch hq (by omega) m isOpen_univ (center n)
  exact ⟨_,Whitney.generic (Y := Y) (open_test m) (fun i => Poly.whole.mp (hy i))
    (fun X hx => hd X (Poly.whole.mpr hx)),inverts ha⟩

end Gromov.Curved.FreeMap
end
