module

public import gromov.curved.atlas_plan

@[expose] public section

/-! Restrict both atlases locally to the finitely many compact sets meeting the graph. -/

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

def active (C : Cover n M) (x : M) := {i | x ∈ C.K i}

lemma finite_active (C : Cover n M) (x : M) : (active C x).Finite :=
  C.small_finite.point_finite x

lemma buffer [T2Space M] (C : Cover n M) (x : M) :
    ∃ V ∈ 𝓝 x, IsOpen V ∧ (∀ y ∈ V, active C y ⊆ active C x) ∧
      ∀ i ∈ active C x, V ⊆ (C.chart i).val.source := by
  have hh : ∀ᶠ y in 𝓝 x, active C y ⊆ active C x :=
    C.small_finite.eventually_subset (fun i => (C.compact i).isClosed) x
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ active C x, y ∈ (C.chart i).val.source :=
    (finite_active C x).eventually_all.mpr fun i hi =>
      (C.chart i).val.open_source.eventually_mem (C.small_inside i hi)
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp (hh.and he)
  exact ⟨V,ho.mem_nhds hx,ho,fun _ hy => (hv hy).1,fun i hi _ hy => (hv hy).2 i hi⟩

structure Box (C : Cover n M) (D : Cover q N) (f : M → N)
    (O : ℕ → Set (Tower n k (R q))) (x : M) where
  U : Set M
  V : Set N
  opened : IsOpen U
  openV : IsOpen V
  mem : x ∈ U
  fits : MapsTo f U V
  src : ∀ i ∈ active C x, U ⊆ (C.chart i).val.source
  dst : ∀ j ∈ active D (f x), V ⊆ (D.chart j).val.source
  small : ∀ y ∈ U, active C y ⊆ active C x
  target : ∀ z ∈ V, active D z ⊆ active D (f x)
  good : f ∈ classOf C D O → ∀ i ∈ active C x, ∀ j ∈ active D (f x),
    ∀ y ∈ U, atPoint k f (C.chart i) (D.chart j) y ∈ O j

variable [T2Space M] [T2Space N]

theorem box (C : Cover n M) (D : Cover q N) (ho : ∀ j, IsOpen (O j))
    (hf : Smooth n q f) (x : M) : Nonempty (Box C D f O x) := by
  obtain ⟨A,ha,_,hs,hc⟩ := buffer C x
  obtain ⟨B,hb,hb',ht,hd⟩ := buffer D (f x)
  have he : ∀ᶠ y in 𝓝 x, ∀ i ∈ active C x, ∀ j ∈ active D (f x),
      f ∈ classOf C D O → atPoint k f (C.chart i) (D.chart j) y ∈ O j := by
    refine (finite_active C x).eventually_all.mpr fun i hi =>
      (finite_active D (f x)).eventually_all.mpr fun j hj => ?_
    by_cases h : f ∈ classOf C D O
    · have hcont := at_cont (k := k) hf (C.small_inside i hi) (D.small_inside j hj)
      exact (hcont.eventually ((ho j).eventually_mem (h.2 i j x hi hj))).mono fun _ hy _ => hy
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨U,hu,hu',hx⟩ := mem_nhds_iff.mp
    ((he.and (show ∀ᶠ y in 𝓝 x, y ∈ A from ha)).and (hf.1.continuousAt.eventually hb))
  exact ⟨⟨U,B,hu',hb',hx,fun _ hy => (hu hy).2,
    fun i hi _ hy => hc i hi (hu hy).1.2,hd,fun _ hy => hs _ (hu hy).1.2,ht,
    fun h i hi j hj _ hy => (hu hy).1.1 i hi j hj h⟩⟩

def number : (ℕ × ℕ × ℕ) ≃ ℕ :=
  (Equiv.prodCongr (Equiv.refl _) Nat.pairEquiv).trans Nat.pairEquiv

omit [T2Space N] [T2Space M] in
lemma finite_list {L : ℕ → Set M} (hl : LocallyFinite L)
    {A : ℕ → Set (ℕ × ℕ)} (ha : ∀ i, (A i).Finite) :
    LocallyFinite (fun r : ℕ => {y | y ∈ L (number.symm r).1 ∧
      (number.symm r).2 ∈ A (number.symm r).1}) := by
  intro x
  obtain ⟨W,hw,hf⟩ := hl x
  refine ⟨W,hw,(hf.biUnion (fun i _ => (ha i).image (fun a => number (i,a)))).subset ?_⟩
  rintro r ⟨y,⟨hy,ha⟩,hw⟩
  exact mem_iUnion₂.mpr ⟨(number.symm r).1,⟨y,hy,hw⟩,_,ha,number.apply_symm_apply r⟩

theorem plan [Nonempty M] [SecondCountableTopology M] (C : Cover n M) (D : Cover q N)
    (ho : ∀ j, IsOpen (O j)) (hf : Smooth n q f) :
    ∃ P : Plan C D f, f ∈ classOf C D O → ∀ i, P.ready O f i := by
  let B (x) := (box C D ho hf x).some
  obtain ⟨E,u,hu⟩ := adapted n M (fun x => (B x).U) (fun x => (B x).opened) (fun x => (B x).mem)
  let A (i : ℕ) := active C (u i) ×ˢ active D (f (u i))
  have af (i) : (A i).Finite := (finite_active _ _).prod (finite_active _ _)
  let pick := number.symm
  let src (r) := (pick r).2.1
  let dst (r) := (pick r).2.2
  let K (r) := {y | y ∈ E.K (pick r).1 ∧ (pick r).2 ∈ A (pick r).1}
  let L (r) := {y | y ∈ E.L (pick r).1 ∧ (pick r).2 ∈ A (pick r).1}
  let V (r) := {z | z ∈ (B (u (pick r).1)).V ∧ (pick r).2 ∈ A (pick r).1}
  have ee (r) (g : M → N) (hg : ∀ i, MapsTo g (L i) (V i))
      (y : M) (hy : y ∈ E.K r) : g y ∈ (B (u r)).V := by
    obtain ⟨a,ha⟩ := C.covers (u r)
    obtain ⟨b,hb⟩ := D.covers (f (u r))
    have ht : y ∈ L (number (r,a,b)) := by
      simp only [L,pick,Equiv.symm_apply_apply,mem_ofPred_eq]
      exact ⟨interior_subset (E.nested r hy),show u r ∈ C.K a from interior_subset ha,
        show f (u r) ∈ D.K b from interior_subset hb⟩
    have hh := hg _ ht
    simp only [V,pick,Equiv.symm_apply_apply,mem_ofPred_eq] at hh
    have e : (number.symm (number (r,a,b))).1 = r := congrArg Prod.fst (number.symm_apply_apply _)
    have he := hh.1
    rw [e] at he
    exact he
  have hh (S : Set M) (P : Prop) (hs : IsCompact S) :
      IsCompact {y | y ∈ S ∧ P} := by by_cases h : P <;> simp [h,hs]
  refine ⟨⟨src,dst,K,L,V,fun r => hh _ _ (E.compact _),fun r => hh _ _ (E.large _),
    ?_,?_,?_,?_,?_,finite_list E.localFinite af,?_⟩,?_⟩
  · intro r y hy
    have ha := hy.2
    simpa only [L,ha,and_true,ofPred_mem_eq] using E.nested _ hy.1
  · intro r y hy
    exact (B _).src _ hy.2.1 (hu _ hy.1)
  · intro r z hz
    exact (B _).dst _ hz.2.2 hz.1
  · intro r
    by_cases h : (pick r).2 ∈ A (pick r).1 <;> simp [V,h,Box.openV]
  · intro r y hy
    exact ⟨(B _).fits (hu _ hy.1),hy.2⟩
  · intro g hg a b y ha hb
    obtain ⟨r,hr⟩ := E.covers y
    have h₁ := (B (u r)).small y (hu _ (interior_subset (E.nested _ (interior_subset hr))))
    have h₂ := (B (u r)).target _ (ee r g hg y (interior_subset hr))
    refine ⟨number (r,a,b),?_⟩
    simp only [src,dst,K,pick,Equiv.symm_apply_apply,mem_ofPred_eq,true_and]
    exact ⟨interior_subset hr,h₁ ha,h₂ hb⟩
  · intro h r y hy
    exact (B _).good h _ hy.2.1 _ hy.2.2 y (hu _ (interior_subset (E.nested _ hy.1)))

end Gromov.Curved.Atlas
end
