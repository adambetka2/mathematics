module

public import gromov.partition

@[expose] public section

/-! Feed the cutoff tensor to the rule before taking any derivatives. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Universal

namespace Gromov.Targets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {C : Cover n M} {ρ : Partition n M} {i : ℕ} {A : Plan.System n q} {b : RingX n q}
    {X : M → R q} {h : Tensors n M}

def weighted (ρ : Partition n M) (i : ℕ) (h : Tensors n M) (d : Chart n M) (x : R n) : Mat n :=
  ρ i (d.val.symm x) • h d x

open Classical in
def piece (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) (h : Tensors n M) (i : ℕ) (p : M) : R q :=
  let d := C.chart i
  if p ∈ d.val.source then
    displacement A b (Expr.budget A b) (localMap X d) (weighted ρ i h d) (d.val p)
  else 0

lemma piece_on (C : Cover n M) (ρ : Partition n M) (A : Plan.System n q) (b : RingX n q)
    (X : M → R q) (h : Tensors n M) (i : ℕ) {x : R n}
    (hx : x ∈ (C.chart i).val.target) :
    localMap (piece C ρ A b X h i) (C.chart i) =ᶠ[𝓝 x]
      displacement A b (Expr.budget A b) (localMap X (C.chart i)) (weighted ρ i h (C.chart i)) := by
  filter_upwards [(C.chart i).val.open_target.eventually_mem hx] with y hy
  simp [localMap,piece,(C.chart i).val.map_target hy,(C.chart i).val.right_inv hy]

lemma weighted_zero {p : M} (hρ : i ∉ ρ.fintsupport p) (h : Tensors n M) (c : Chart n M)
    (hp : p ∈ c.val.source) (k : ℕ) : jet k (weighted ρ i h c) (c.val p) = 0 := by
  have he : weighted ρ i h c =ᶠ[𝓝 (c.val p)] 0 := by
    filter_upwards [(absent hρ).comp_tendsto (c.val.tendsto_symm hp)] with y hy
    change ρ i (c.val.symm y) = 0 at hy
    simp [weighted,hy]
  funext j
  exact ((he.iteratedFDeriv ℝ j.val).eq_of_nhds).trans (by rw [iteratedFDeriv_zero]; rfl)

lemma piece_zero {p : M} (hρ : i ∉ ρ.fintsupport p) :
    piece C ρ A b X h i p = 0 := by
  unfold piece
  dsimp only
  split
  · rename_i hp
    rw [displacement,weighted_zero hρ h _ hp,map_zero]
  · rfl

lemma piece_off {p : M} (hρ : i ∉ ρ.fintsupport p) :
    piece C ρ A b X h i =ᶠ[𝓝 p] 0 := by
  filter_upwards [ρ.eventually_fintsupport_subset p] with y hy
  exact piece_zero (fun e => hρ (hy e))

def Cover.core (C : Cover n M) (i : ℕ) := (C.chart i).val '' interior (C.K i)

lemma Cover.core_open (C : Cover n M) (i : ℕ) : IsOpen (C.core i) :=
  (C.chart i).val.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans (C.small_inside i))

lemma Cover.core_in (C : Cover n M) (i : ℕ) :
    C.core i ⊆ (C.chart i).val.target := by
  rintro _ ⟨p,hp,rfl⟩
  exact (C.chart i).val.map_source (C.small_inside i (interior_subset hp))

lemma Cover.core_fits {k : ℕ} (hX : X ∈ C.admissible b k) (i : ℕ) :
    Fits (C.core i) (localMap X (C.chart i)) b k :=
  fun x hx => hX.2 i x (image_mono interior_subset hx)

lemma core_map (C : Cover n M) (i : ℕ) (hX : SmoothMap n X) :
    OnPatch (C.core i) (localMap X (C.chart i)) :=
  fun x => patch_of_map hX _ ⟨_,C.core_in i x.property⟩

lemma core_symm (C : Cover n M) (ρ : Partition n M) (i : ℕ) (hh : SmoothTensor h) :
    SymmetricOn (C.core i) (weighted ρ i h (C.chart i)) := by
  intro x hx a d
  exact congrArg (ρ i ((C.chart i).val.symm x) * ·) (hh.2.1 _ _ (C.core_in i hx) a d)

variable [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma core_weighted (C : Cover n M) (ρ : Partition n M) (i : ℕ) (hh : SmoothTensor h) :
    OnPatch (C.core i) (weighted ρ i h (C.chart i)) := by
  intro x
  have hx := C.core_in i x.property
  exact ((scalar_of_smooth (ρ i).contMDiff _ ⟨_,hx⟩).fun_smul
    ((hh.1 _).contDiffAt ((C.chart i).val.open_target.mem_nhds hx)))

theorem piece_smooth [T2Space M] (hρ : Inside ρ C)
    (hX : X ∈ C.admissible b (Expr.budget A b)) (hh : SmoothTensor h) (i : ℕ) :
    SmoothMap n (piece C ρ A b X h i) := by
  let d := C.chart i
  apply extend_local d (C.compact i).isClosed (C.small_inside i)
  · intro p hp
    exact piece_zero (fun h => hp (interior_subset (hρ.mem h)))
  intro x
  by_cases hi : i ∈ ρ.fintsupport (d.val.symm x.val)
  · have hc : x.val ∈ C.core i := ⟨_,hρ.mem hi,d.val.right_inv x.property⟩
    exact (displacement_smooth A b _ (core_map C i hX.1) (Cover.core_fits hX i)
      (core_weighted C ρ i hh) ⟨_,hc⟩).congr_of_eventuallyEq
        (piece_on C ρ A b X h i x.property)
  · exact (contDiffAt_const (c := (0 : R q))).congr_of_eventuallyEq
      ((piece_off hi).comp_tendsto (d.val.symm.continuousAt x.property))

theorem piece_inverse [T2Space M] (hρ : Inside ρ C) (hA : Plan.Inverts A b)
    (hX : X ∈ C.admissible b (Expr.budget A b)) (hh : SmoothTensor h)
    (c : Chart n M) (x : R n) (hx : x ∈ c.val.target)
    (hi : i ∈ ρ.fintsupport (c.val.symm x)) (a d : Fin n) :
    linearized X (piece C ρ A b X h i) c x a d = ρ i (c.val.symm x) * h c x a d := by
  have ho := hρ.overlap hx hi
  refine linearized_weight ho hX.1 (piece_smooth hρ hX hh i) hh ?_ a d
  intro u v
  let y := changeCoord c (C.chart i) x
  have hy : y ∈ C.core i := ⟨_,hρ.mem hi,rfl⟩
  have he := recipe_inverse hA (C.core_open i) (core_map C i hX.1)
    (Cover.core_fits hX i) (core_weighted C ρ i hh) (core_symm C ρ i hh) y hy u v
  have hg := (piece_on C ρ A b X h i (C.core_in i hy)).fderiv_eq (𝕜 := ℝ)
  change variation (localMap X (C.chart i)) (localMap (piece C ρ A b X h i) (C.chart i)) y u v = _
  unfold variation
  rw [hg]
  refine he.trans ?_
  unfold weighted
  rw [show (C.chart i).val.symm y = c.val.symm x from (C.chart i).val.left_inv ho.2]
  rfl

end Gromov.Targets
end
