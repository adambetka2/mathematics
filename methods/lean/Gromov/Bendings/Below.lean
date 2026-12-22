module

public import Gromov.Bendings.Cayley
public import Gromov.Bendings.LocalResult

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings
open scoped ContDiff Manifold
open Filter Topology Set Matrix Targets Rigidity Unification Jets.RealChart

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {O D : Set M} {U : Set (M → R q)}

lemma propagate (hf : Full X) (hc : IsConnected O)
    (h : ∀ p ∈ O, ∃ (A : MatQ q) (b : R q), Aᵀ = -A ∧
      ∀ᶠ z in 𝓝 p, V z = A *ᵥ X z + b) : KillingOn X V O := by
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨A,b,ha,he⟩ := h p hp
  let W := interior {z | V z = A *ᵥ X z + b}
  have hw : O ⊆ W := by
    apply hc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨p,hp,mem_interior_iff_mem_nhds.mpr he⟩
    rintro z ⟨hz,hzo⟩
    obtain ⟨B,d,_,hd⟩ := h z hzo
    let T := interior {y | V y = B *ᵥ X y + d}
    have ht : z ∈ T := mem_interior_iff_mem_nhds.mpr hd
    obtain ⟨w,htw,hww⟩ := mem_closure_iff.mp hz T isOpen_interior ht
    have e : ∀ᶠ y in 𝓝 w, B *ᵥ X y + d = A *ᵥ X y + b := by
      filter_upwards [isOpen_interior.eventually_mem htw,isOpen_interior.eventually_mem hww]
        with y hy hy'
      exact Eq.trans (Eq.symm (interior_subset hy)) (interior_subset hy')
    obtain ⟨rfl,rfl⟩ := Unification.unique hf e
    exact ht
  exact ⟨A,b,ha,fun _ hz => interior_subset (hw hz)⟩

theorem unique_motion (hf : Full X) (hr : KernelRigid n X)
    (ho : IsOpen O) (hc : IsConnected O) (h : BendsOn n X V O) :
    ∃! ab : MatQ q × R q, ab.1ᵀ = -ab.1 ∧ ∀ z ∈ O, V z = ab.1 *ᵥ X z + ab.2 := by
  obtain ⟨A,b,ha,he⟩ := (hr O ho hc V).mp h
  refine ⟨(A,b),⟨ha,he⟩,?_⟩
  rintro ⟨B,d⟩ ⟨_,hd⟩
  obtain ⟨p,hp⟩ := hc.nonempty
  have e : ∀ᶠ z in 𝓝 p, B *ᵥ X z + d = A *ᵥ X z + b :=
    (ho.eventually_mem hp).mono fun z hz => (hd z hz).symm.trans (he z hz)
  exact Prod.ext (Unification.unique hf e).1 (Unification.unique hf e).2

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

lemma shift (hu : RelativeGeneric n U) (hx : X ∈ U) (hv : SmoothMap n V)
    (hd : IsCompact D) (hz : EqOn V 0 Dᶜ) : ∃ t : ℝ, t ≠ 0 ∧ X - t • V ∈ U := by
  obtain ⟨C⟩ := Cover.exists_cover n M
  have hm := hu.1 X hx
  obtain ⟨w,hw⟩ := hu.2.1 X hx
  obtain ⟨v,hv'⟩ := immersion_open C hm
  obtain ⟨u,hu'⟩ := refine_windows w v X
  let Y : Unit → M → R q := fun _ => V
  have hY : ∀ a, SmoothMap n (Y a) := fun _ => hv
  have hclose : Close u (localMap X) (localMap X) := fun i _ _ => by simpa using u.pos i
  have h := window_control hm.1 hm.1 hY u hclose hd hd.isClosed (fun _ _ hp => hz hp)
  have hn : ∀ᶠ r in 𝓝[≠] (0 : Params Unit), r ≠ 0 := self_mem_nhdsWithin
  obtain ⟨r,hr,hc⟩ := (hn.and (h.filter_mono nhdsWithin_le_nhds)).exists
  have he : adjust X Y r = X - (-(r ())) • V := by
    funext z
    simp [adjust,Y,sub_eq_add_neg]
  have hs := hu' _ hc
  refine ⟨-(r ()),neg_ne_zero.mpr ?_,he ▸ hw _ (hv' _ (adjust_smooth hm.1 hY r) hs.2) hs.1⟩
  exact fun h0 => hr (funext fun a => by cases a; exact h0)

theorem local_motion (hu : RelativeGeneric n U) (hr : ∀ Y ∈ U, Rigid n Y)
    (hx : X ∈ U) (hf : Full X) (ho : IsOpen O) (hv : BendsOn n X V O) (p : M) (hp : p ∈ O) :
    ∃ (A : MatQ q) (b : R q), Aᵀ = -A ∧ ∀ᶠ z in 𝓝 p, V z = A *ᵥ X z + b := by
  obtain ⟨W,D,hw,hpw,hwd,hd,hdo,hcut⟩ :=
    truncate (n := n) X ho isCompact_singleton (singleton_subset_iff.mpr hp)
  obtain ⟨Y,hy,he,hz⟩ := hcut _ hv
  obtain ⟨t,ht,htx⟩ := shift hu hx hy hd hz
  have hpw' : p ∈ W := hpw (mem_singleton p)
  have hxy := hv.congr hw (hwd.trans hdo) he
  have h := hr _ htx W hw _ (hxy.polarize (hu.1 X hx).1 t) p hpw'
  obtain ⟨A,b,ha,hab⟩ := of_congruent hf ht h
  exact ⟨A,b,ha,((hw.eventually_mem hpw').and hab).mono fun z hz =>
    (he hz.1).symm.trans hz.2⟩

theorem kernel_of_open (hu : RelativeGeneric n U) (hr : ∀ Y ∈ U, Rigid n Y)
    (hx : X ∈ U) (hf : Full X) : KernelRigid n X := by
  intro O ho hc V
  exact ⟨fun h => propagate hf hc (local_motion hu hr hx hf ho h),
    fun h => h.bends (hu.1 _ hx).1 ho⟩

theorem strong76 (hn : 0 < n) (hq : q < slots n) :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧
      ∀ X ∈ U, Rigid n X ∧ Full X ∧ Global n X ∧ KernelRigid n X := by
  have base : ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Rigid n X ∧ Full X := by
    by_cases hp : 0 < q
    · have hn' : 2 ≤ n := by
        by_contra ht
        have : n = 1 := by omega
        simp [this,slots] at hq
        omega
      obtain ⟨U,hu,h⟩ := Unification.below (M := M) hn' hq hp
      exact ⟨U,hu,fun X hx => ⟨(h X hx).1,(h X hx).2.1⟩⟩
    obtain rfl : q = 0 := by omega
    obtain ⟨U,hu,h⟩ := Rigidity.cartan n 0 hn hq M
    exact ⟨U,hu,fun X hx => ⟨h X hx,fun _ _ _ _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨U,hu,h⟩ := base
  refine ⟨U,hu,fun X hx => ?_⟩
  obtain ⟨hr,hf⟩ := h X hx
  exact ⟨hr,hf,global_motion hr hf,kernel_of_open hu (fun _ hy => (h _ hy).1) hx hf⟩

end Gromov.Bendings
end
