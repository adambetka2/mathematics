module

public import gromov.curved.atlas_rebase

@[expose] public section

/-! Weight the tensor before applying a differential rule. This includes derivatives of both partitions. -/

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

def datum (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    (a : Chart n M) (f : M → N) (t : Tensors n M) (u : R n) : Mat n :=
  (ρ i (a.val.symm u) * σ j (f (a.val.symm u))) • t a u

def operation (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    (c a : Chart n M) (d : Chart q N) (w : R n × R q × Mat n) : Mat n :=
  (ρ i (a.val.symm w.1) * σ j (d.val.symm w.2.1)) • fun l r =>
    ∑ m, ∑ s, J a c w.1 l m * J a c w.1 r s * w.2.2 m s

lemma scale (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    (c a : Chart n M) (d : Chart q N) (r : ℝ) (u : R n) (y : R q) (v : Mat n) :
    operation ρ σ i j c a d (u,y,r • v) = r • operation ρ σ i j c a d (u,y,v) := by
  ext l s
  simp only [operation,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def data (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    (c a : Chart n M) (d : Chart q N) (z : Inputs n q k) :=
  Substitute.lin (changeCoord a c) (operation ρ σ i j c a d) k (changeCoord c a z.1,z.2)

lemma data_zero (hs : z.1 ∈ overlap c a) (ht : pos z ∈ d.val.target)
    (hz : i ∉ ρ.fintsupport (c.val.symm z.1) ∨ j ∉ σ.fintsupport (d.val.symm (pos z))) :
    data ρ σ i j c a d z = 0 := by
  apply Substitute.zero_lin
  let w : R n × R q × Mat n := (changeCoord c a z.1,pos z,0)
  have hc : ContinuousAt (fun y : R n × R q × Mat n => a.val.symm y.1) w :=
    (a.val.symm.continuousAt (switched hs).1).comp (f := Prod.fst) continuousAt_fst
  have hd : ContinuousAt (fun y : R n × R q × Mat n => d.val.symm y.2.1) w :=
    (d.val.symm.continuousAt ht).comp (f := Prod.fst ∘ Prod.snd)
      (continuousAt_fst.comp continuousAt_snd)
  rcases hz with h | h
  · have hm : i ∉ ρ.fintsupport (a.val.symm w.1) := by
      rwa [show a.val.symm w.1 = c.val.symm z.1 from a.val.left_inv hs.2]
    filter_upwards [hc.eventually (absent hm)] with y hy
    simp [operation,hy]
  · filter_upwards [hd.eventually (absent h)] with y hy
    simp [operation,hy]

variable [IsManifold 𝓘(ℝ,R n) ∞ M] [IsManifold 𝓘(ℝ,R q) ∞ N]

lemma op_smooth (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    {w : R n × R q × Mat n} (hs : w.1 ∈ overlap a c) (ht : w.2.1 ∈ d.val.target) :
    ContDiffAt ℝ ∞ (operation ρ σ i j c a d) w := by
  have hr := (scalar_of_smooth (ρ i).contMDiff a ⟨_,hs.1⟩).comp (f := Prod.fst) w contDiffAt_fst
  have hm := (scalar_of_smooth (σ j).contMDiff d ⟨_,ht⟩).comp (f := Prod.fst ∘ Prod.snd)
    w (contDiffAt_fst.comp _ contDiffAt_snd)
  refine (hr.mul hm).smul (contDiffAt_pi.mpr fun l => contDiffAt_pi.mpr fun r => ?_)
  exact ContDiffAt.sum fun m _ => ContDiffAt.sum fun s _ =>
    (((jac_smooth hs l m).comp (f := Prod.fst) w contDiffAt_fst).mul
      ((jac_smooth hs r s).comp (f := Prod.fst) w contDiffAt_fst)).mul
      ((cell m s).contDiff.contDiffAt.comp (f := Prod.snd ∘ Prod.snd) w
        (contDiffAt_snd.comp _ contDiffAt_snd))

lemma data_smooth (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    (hs : z.1 ∈ overlap c a) (ht : pos z ∈ d.val.target) :
    ContDiffAt ℝ ∞ (data ρ σ i j c a d) z := by
  let L := fun w : Inputs n q k => (changeCoord c a w.1,w.2)
  have hl : ContDiffAt ℝ ∞ L z :=
    ((change_smooth hs).comp (f := Prod.fst) z contDiffAt_fst).prodMk contDiffAt_snd
  exact (Substitute.smooth_lin (z := L z) (change_smooth (switched hs))
    (op_smooth ρ σ i j (w := (changeCoord c a z.1,pos z,0)) (switched hs) ht)).comp
      (f := L) z hl

lemma data_eq (ρ : Partition n M) (σ : Partition q N) (i j : ℕ)
    (hf : Smooth n q f) (ht : SmoothTensor t) (hu : u ∈ domain f c d) (hs : u ∈ overlap c a) :
    data ρ σ i j c a d (input k f c d u) (jet k (t c) u) =
      jet k (datum ρ σ i j a f t) (changeCoord c a u) := by
  let w := changeCoord c a u
  let φ := changeCoord a c
  let X := inCharts f c d
  let A := operation ρ σ i j c a d
  have he : φ w = u := change_left hs
  have hm : ∀ v, Nash.Reg A (w,X (φ w),v) := by
    intro v
    have hh : X (φ w) ∈ d.val.target := by rw [he]; exact d.val.map_source hu.2
    let W := (overlap a c) ×ˢ (d.val.target ×ˢ (univ : Set (Mat n)))
    have hw : IsOpen W := (overlap_open a c).prod (d.val.open_target.prod isOpen_univ)
    filter_upwards [hw.eventually_mem (show (w,X (φ w),v) ∈ W from
      ⟨switched hs,hh,mem_univ _⟩)] with y hy
    exact op_smooth ρ σ i j hy.1 hy.2.1
  have hh := Substitute.read_lin (φ := φ) (x := w) (f := X) (g := t c)
    (reg_chart (switched hs)) (by rw [he]; exact reg hf hu)
    (by rw [he]; exact reg_tensor ht hu.1) hm (scale ρ σ i j c a d) k
  rw [he] at hh
  refine hh.trans (jet_eq ?_)
  have hd : w ∈ domain f a d := at_dom hs.2 hu.2
  filter_upwards [(overlap_open a c).eventually_mem (switched hs),
    (dom_open hf a d).eventually_mem hd] with y hy hyd
  have eq : d.val.symm (X (φ y)) = f (a.val.symm y) := by
    change d.val.symm (d.val (f (c.val.symm (c.val (a.val.symm y))))) = _
    rw [c.val.left_inv hy.2,d.val.left_inv hyd.2]
  ext l r
  simp only [A,operation,datum,eq,Pi.smul_apply]
  rw [ht.2.2 a c y hy.1 hy.2]
  rfl

end Gromov.Curved.Atlas
end
