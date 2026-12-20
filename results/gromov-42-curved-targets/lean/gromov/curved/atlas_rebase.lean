module

public import gromov.curved.atlas_target
public import gromov.curved.substitute_linear

@[expose] public section

/-! Translate a map jet on the intersection of two source and two target charts. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Atlas

variable {n q : ℕ}

variable {k b : ℕ} {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace (R n) M] [ChartedSpace (R q) N]
    {C : Cover n M} {D : Cover q N} {f g : M → N}
    {c : Chart n M} {d : Chart q N} {x : M}
    {O : ℕ → Set (Tower n k (R q))}

variable {a : Chart n M} {e : Chart q N} {u : R n}
    {ρ : Partition n M} {σ : Partition q N} {i j : ℕ}
    {h : Tensors q N} {t : Tensors n M} {z : Inputs n q k}

def pos (z : Inputs n q k) := value n k (R q) z.2
def input (k : ℕ) (f : M → N) (c : Chart n M) (d : Chart q N) (u : R n) : Inputs n q k :=
  (u, jet k (inCharts f c d) u)

lemma pos_input : pos (input k f c d u) = inCharts f c d u := value_jet _ _ _

lemma to_target (hu : u ∈ domain f c d) (he : f (c.val.symm u) ∈ e.val.source) :
    inCharts f c d u ∈ overlap d e := by
  refine ⟨d.val.map_source hu.2,?_⟩
  change d.val.symm (d.val (f (c.val.symm u))) ∈ e.val.source
  rw [d.val.left_inv hu.2]
  exact he

lemma reg (hf : Smooth n q f) (hu : u ∈ domain f c d) : Nash.Reg (inCharts f c d) u :=
  ((dom_open hf c d).eventually_mem hu).mono fun _ hy =>
    (hf.2 c d).contDiffAt ((dom_open hf c d).mem_nhds hy)

lemma reg_tensor (ht : SmoothTensor t) (hu : u ∈ c.val.target) : Nash.Reg (t c) u :=
  (c.val.open_target.eventually_mem hu).mono fun _ hy =>
    (ht.1 c).contDiffAt (c.val.open_target.mem_nhds hy)

lemma jet_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A B : R n → F} (he : A =ᶠ[𝓝 u] B) : jet k A u = jet k B u :=
  funext fun l => (he.iteratedFDeriv ℝ l.val).eq_of_nhds

def rebase (c a : Chart n M) (d e : Chart q N) (z : Inputs n q k) : Tower n k (R q) :=
  Substitute.lift (changeCoord a c) (fun w : R n × R q × R q => changeCoord d e w.2.1) k
    (changeCoord c a z.1,z.2,z.2)

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

omit [IsManifold 𝓘(ℝ,R q) ∞ N] in
lemma reg_chart (hu : u ∈ overlap c a) : Nash.Reg (changeCoord c a) u :=
  ((overlap_open c a).eventually_mem hu).mono fun _ hy => change_smooth hy

lemma rebase_smooth (hs : z.1 ∈ overlap c a) (ht : pos z ∈ overlap d e) :
    ContDiffAt ℝ ∞ (rebase c a d e) z := by
  have hp := (change_smooth hs).comp (f := Prod.fst) z contDiffAt_fst
  let L := fun w : Inputs n q k => (changeCoord c a w.1,w.2,w.2)
  have hl : ContDiffAt ℝ ∞ L z := hp.prodMk (contDiffAt_snd.prodMk contDiffAt_snd)
  exact (Substitute.smooth (z := L z) (change_smooth (switched hs))
    (a := fun w : R n × R q × R q => changeCoord d e w.2.1)
    ((change_smooth ht).comp (f := fun w : R n × R q × R q => w.2.1) (Substitute.base (L z))
      (contDiffAt_fst.comp (f := Prod.snd) _ contDiffAt_snd))).comp
      (f := L) z hl

lemma rebase_eq (hf : Smooth n q f) (hu : u ∈ domain f c d) (hs : u ∈ overlap c a)
    (ht : f (c.val.symm u) ∈ e.val.source) :
    rebase c a d e (input k f c d u) = atPoint k f a e (c.val.symm u) := by
  let w := changeCoord c a u
  let φ := changeCoord a c
  let X := inCharts f c d
  let L := fun y : R n × R q × R q => changeCoord d e y.2.1
  have hp : Nash.Reg φ w := reg_chart (switched hs)
  have he : φ w = u := change_left hs
  have hx : Nash.Reg X (φ w) := he.symm ▸ reg hf hu
  have ha : Nash.Reg L (w,X (φ w),X (φ w)) := by
    have hh : X (φ w) ∈ overlap d e := by rw [he]; exact to_target hu ht
    filter_upwards [((overlap_open d e).preimage (continuous_fst.comp continuous_snd)).eventually_mem
      (show (w,X (φ w),X (φ w)) ∈ _ from hh)] with y hy
    exact (change_smooth (show y.2.1 ∈ overlap d e from hy)).comp (f := Prod.fst ∘ Prod.snd) y
      (contDiffAt_fst.comp _ contDiffAt_snd)
  have hh := Substitute.read hp hx hx ha k
  rw [Substitute.atMap,he] at hh
  refine hh.trans (jet_eq ?_)
  have hd : w ∈ domain f a d := at_dom hs.2 hu.2
  filter_upwards [(overlap_open a c).eventually_mem (switched hs),
    (dom_open hf a d).eventually_mem hd] with y hy hyd
  change e.val (d.val.symm (d.val (f (c.val.symm (c.val (a.val.symm y)))))) =
    e.val (f (a.val.symm y))
  rw [c.val.left_inv hy.2,d.val.left_inv hyd.2]

end Gromov.Curved.Atlas
end
