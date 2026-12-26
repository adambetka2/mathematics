module

public import Gromov.EqualMetrics.GridRounding

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology

namespace Gromov.EqualMetrics.Folding

variable {n q k : ℕ}


open Set Gromov.Targets
open scoped Manifold ContDiff

variable {T : Type} [Fintype T] [DecidableEq T] {x : A T}

def floorNode (x : A T) : Node T := fun i => ⌊x i⌋

def face (x : A T) : Cube T :=
  ⟨floorNode x, Finset.univ.filter fun i => x i ≠ (⌊x i⌋ : ℝ)⟩

lemma on_face (x : A T) : x ∈ (face x).carrier := by
  intro i
  refine ⟨Int.floor_le _,?_⟩
  by_cases he : x i = (⌊x i⌋ : ℝ)
  · have hi : i ∉ (face x).axes := by simpa [face] using he
    rw [Cube.high,ite_eq_right hi,add_zero]
    exact he.le
  · have hi : i ∈ (face x).axes := by simpa [face] using he
    rw [Cube.high,ite_eq_left hi,Int.cast_add,Int.cast_one]
    exact (Int.lt_floor_add_one _).le

omit [DecidableEq T] in
lemma small_face (hh : ∀ e : Fin (n+1) ↪ T, ∃ i, ∃ z : ℤ, x (e i) = (z : ℝ)) :
    (face x).axes.card ≤ n := by
  by_contra! h
  have he : Fintype.card (Fin (n+1)) ≤ Fintype.card (face x).axes := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using Nat.succ_le_of_lt h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  obtain ⟨i,z,hz⟩ := hh (e.trans (Function.Embedding.subtype _))
  change x (e i).val = (z : ℝ) at hz
  have hn := (Finset.mem_filter.mp (e i).property).2
  exact hn (by rw [hz,Int.floor_intCast])

omit [DecidableEq T] in
lemma finite_faces {S : Set (A T)} (hs : IsCompact S) : (face '' S).Finite := by
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn (f := fun x => x.ofLp)
    (PiLp.continuous_ofLp _ _).continuousOn
  let V := {u : Node T | ∀ i, u i ∈ Icc ⌊-B⌋ ⌊B⌋}
  have hv : V.Finite := Set.Finite.pi' fun _ => finite_Icc _ _
  refine ((hv.prod (finite_univ : (univ : Set (Finset T)).Finite)).image
      (fun p => Cube.mk p.1 p.2)).subset ?_
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨(floorNode x,(face x).axes),⟨?_,mem_univ _⟩,rfl⟩
  intro i
  have ha := abs_le.mp ((Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x.ofLp i).trans (hB x hx)))
  exact ⟨Int.floor_mono ha.1,Int.floor_mono ha.2⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (R n) M] [IsManifold 𝓘(ℝ, R n) ∞ M]

lemma skeleton {f : M → T → ℝ} (hf : Continuous f) {K : Set M} (hK : IsCompact K) :
    ∃ (P : Set (Cube T)) (p : M → A T),
      P.Finite ∧ (∀ C ∈ P, C.axes.card ≤ n) ∧ Continuous p ∧ (∀ x, p x ∈ mesh P) ∧
      ∀ x ∈ K, ∀ i, |p x i - f x i| ≤ 3 := by
  obtain ⟨h,hh,hc,he⟩ := compact_approx (n := n) hf hK
  obtain ⟨b,hb,hb'⟩ := shift_exists hh hc
  obtain ⟨δ,hd,hd',hu⟩ := uniform_gap hc hb'
  let L (w : T → ℝ) : A T := WithLp.toLp 2 fun i => snap δ (w i + b i)
  have hl : Continuous L := (PiLp.continuous_toLp _ _).comp
    (continuous_pi fun i => (continuous_snap hd hd').comp ((continuous_apply i).add continuous_const))
  let p := L ∘ h
  have hp : IsCompact (range p) := by
    rw [show range p = L '' range h from range_comp _ _]
    exact hc.image hl
  refine ⟨face '' range p,p,finite_faces hp,?_,hl.comp hh.continuous,?_,?_⟩
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    refine small_face ?_
    intro e
    obtain ⟨i,hi⟩ := hu x e
    exact ⟨i,snap_integer hd hi⟩
  · intro x
    exact mem_biUnion (mem_image_of_mem face (mem_range_self x)) (on_face (p x))
  · intro x hx i
    have h₁ := (dist_le_pi_dist (h x) (f x) i).trans_lt (he x hx)
    have h₂ := (norm_le_pi_norm b i).trans_lt hb
    rw [Real.dist_eq] at h₁
    rw [Real.norm_eq_abs] at h₂
    change |snap δ (h x i + b i) - f x i| ≤ 3
    have h₃ := snap_close δ (h x i + b i)
    obtain ⟨_,_⟩ := abs_lt.mp h₁
    obtain ⟨_,_⟩ := abs_lt.mp h₂
    obtain ⟨_,_⟩ := abs_le.mp h₃
    exact abs_le.mpr ⟨by linarith,by linarith⟩

end Gromov.EqualMetrics.Folding
end
