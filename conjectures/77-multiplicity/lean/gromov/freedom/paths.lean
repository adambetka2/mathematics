module

public import gromov.freedom.density
public import gromov.bendings.conclusion

@[expose] public section

/-! Measure the dimension of derivatives of velocities of actual isometric paths in the same prescribed region. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Freedom

open scoped ContDiff Manifold
open Filter Topology Set Targets Jets Jets.RealChart
open Rigidity Unification Bendings Curved Compare
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {U : Set (M → R q)} {D : Set M} {c : Chart n M}
open Nash Patching Lifting

def Tangents (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (U : Set (M → R q)) (X : M → R q) (D : Set M) (V : M → R q) :=
  SmoothMap n V ∧ ∃ (E : Set M) (Y : Time × Unit → M → R q) (ε : Time),
    IsCompact E ∧ E ⊆ D ∧ Paths.Path n U (fun _ => X) (fun _ => V) E Y ε ∧
    ∀ t ≤ ε, Realizes n X (Y (t,())) univ

def paths (U : Set (M → R q)) (D : Set M) (p : Curved.domain X c (std q)) (k : ℕ) :
    Submodule ℝ (ArrayAt n k (Fin q)) :=
  Submodule.span ℝ {w | ∃ V, Tangents n U X D V ∧
    w = cut k (readField p (V ∘ c.val.symm) p)}

lemma tangent_le (hx : SmoothMap n X) (U : Set (M → R q)) (D : Set M)
    (p : Curved.domain X c (std q)) (k : ℕ) : paths U D p k ≤ space (identityMetric q) D p k := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨V,⟨hv,E,Y,ε,_,he,hy,hi⟩,rfl⟩
  have hb : BendsOn n X V univ :=
    Paths.necessary hy.velocity hy.maps () hx hv hy.positive
      (fun t ht a x ha => (hi t ht a x ha trivial).2)
  have hz : Ambient.Agree X (fun _ => V) 0 Dᶜ := fun _ _ h _ =>
    hy.velocity_off () (fun hm => h (he hm))
  exact Submodule.subset_span ⟨fun _ => V,bends_iff.mpr hb,hz,rfl⟩

theorem same_jets (hx : SmoothMap n X) (h : Paths.Germs n U X)
    (p : Curved.domain X c (std q)) (hi : c.val.symm p.val ∈ interior D) (k : ℕ) :
    paths U D p k = space (identityMetric q) D p k := by
  refine le_antisymm (tangent_le hx U D p k) (Submodule.span_le.mpr ?_)
  rintro w ⟨V,hv,_,rfl⟩
  obtain ⟨W,E,hw,hpw,_,he,hd,H⟩ := h (interior D) isOpen_interior _
    isCompact_singleton (singleton_subset_iff.mpr hi)
  have hb := bends_iff.mp hv
  obtain ⟨Z,Y,ε,hz,hin,hy,he'⟩ := H (V (std q)) (fun a x ha _ => hb a x ha trivial)
  have ht : Tangents n U X D Z := ⟨hz,E,Y,ε,he,hd.trans interior_subset,hy,he'⟩
  refine Submodule.subset_span ⟨Z,ht,congrArg (cut k) ?_⟩
  have ho := Curved.Atlas.dom_open (smooth_std.mpr hx) c (std q)
  have hv' : OnPatch (Curved.domain X c (std q)) (V (std q) ∘ c.val.symm) :=
    fun x => (hb c x.val x.property.1 trivial).1
  have hz' : OnPatch (Curved.domain X c (std q)) (Z ∘ c.val.symm) :=
    fun x => patch_of_map hz c ⟨x.val,x.property.1⟩
  refine local_eq ho (read_hol ho p hv') (read_hol ho p hz') ?_
  intro r
  filter_upwards [ho.eventually_mem p.property,(c.val.symm.continuousAt p.property.1).eventually
    (hw.eventually_mem (hpw rfl))] with x hx' hm
  rw [read_val ho p hv',read_val ho p hz',show (retract p x).val = x by simp [retract,hx']]
  exact congrFun (hin hm).symm r

end Gromov.Freedom
end
