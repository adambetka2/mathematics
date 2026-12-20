module

public import gromov.expand

@[expose] public section

/-! Test the manifold conclusion on the actual self atlas of Euclidean space. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.Compare

variable {n q k : ℕ}

def std (n : ℕ) : Chart n (R n) := ⟨OpenPartialHomeomorph.refl _,rfl⟩

lemma only (c : Chart n (R n)) : c = std n :=
  Subtype.ext (chartedSpaceSelf_atlas.mp c.property)

def center (n : ℕ) : (univ : Set (R n)) := ⟨0,mem_univ _⟩

lemma jac_id (x : R n) (i a : Fin n) : J (std n) (std n) x i a = if i = a then 1 else 0 := by
  change fderiv ℝ (id : R n → R n) x (basisVector i) a = _
  rw [fderiv_id]
  simp [basisVector,Pi.single_apply,eq_comm]

def flat (h : SymSlot n → ↥(univ : Set (R n)) → ℝ) : Tensors n (R n) :=
  fun _ => matrix (center n) h

lemma flat_smooth {h : SymSlot n → ↥(univ : Set (R n)) → ℝ}
    (hh : ∀ t, Smooth (center n) (h t)) : SmoothTensor (flat h) := by
  refine ⟨fun c => ?_,fun c x _ i j => ?_,fun c d x _ _ i j => ?_⟩
  · rw [only c]
    exact (onPatch_iff isOpen_univ _).mp (matrix_regular hh)
  · simp only [flat,matrix,Sym2.eq_swap (a := i) (b := j)]
  · rw [only c,only d]
    simp only [jac_id]
    simp [flat,std,ite_mul,mul_ite]

theorem necessary (hn : 0 < n) {U : Set (R n → R q)} (hU : GoodSet n U)
    (hi : Infinitesimal n U) : slots n < q := by
  obtain ⟨C⟩ := Cover.exists_cover n (R n)
  obtain ⟨X,hX,_⟩ := hU.2.2 (fun _ => 0) (fun _ => contDiffOn_const)
    (C.window 0 (fun _ => 1) (fun _ => zero_lt_one))
  have hs : OnPatch univ X := patch_of_map (hU.1 X hX).1 (std n)
  obtain ⟨a,b,Ω,r,hr,hΩ,H⟩ := hi
  let L : R n → Nash.Coef n q b := fun x => r (std n) (x,jet a X x)
  have hL : OnPatch univ L := by
    intro x
    have hu := (hr (std n)).2.contDiffAt
      ((hr (std n)).1.mem_nhds (hΩ X hX (std n) x.val x.property))
    exact hu.comp (f := fun z => (z,jet a X z)) x.val
      (contDiffAt_id.prodMk (jet_smooth (hs x) a))
  refine threshold_of_rule isOpen_univ (center n) hn hs hL ?_
  intro h hh x hx
  obtain ⟨Y,_,he,hY⟩ := H X hX (flat h) (flat_smooth hh)
  have ey : Y = (fun y => L y (jet b (matrix (center n) h) y)) :=
    funext fun y => hY (std n) y (mem_univ _)
  rw [← ey]
  exact he (std n) hx

end Gromov.Compare
end
