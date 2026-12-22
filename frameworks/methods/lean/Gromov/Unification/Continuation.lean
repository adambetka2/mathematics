module

public import Gromov.Unification.Span

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Unification
open Gromov.Jets
open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Matrix

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]

open Rigidity Rigidity.Paired Universal Jets.RealChart
variable {b : RingX n q}

abbrev MatQ (q : ℕ) := Matrix (Fin q) (Fin q) ℝ

variable {X Y : M → R q} {V : Set M}

def Global (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) :=
  ∀ (V : Set M), IsOpen V → IsConnected V → ∀ Y : M → R q, Realizes n X Y V →
    ∃ (B : MatQ q) (c : R q), Bᵀ * B = 1 ∧ ∀ z ∈ V, Y z = B *ᵥ X z + c

lemma unique (hx : Full X) {A B : MatQ q} {u v : R q} {p : M}
    (h : ∀ᶠ z in 𝓝 p, A *ᵥ X z + u = B *ᵥ X z + v) : A = B ∧ u = v := by
  have he : A = B := by
    ext i j
    have hh : A i - B i = 0 := by
      apply hx p _ (v i - u i)
      filter_upwards [h] with z hz
      have e := congrFun hz i
      change A i ⬝ᵥ X z + u i = B i ⬝ᵥ X z + v i at e
      rw [sub_dotProduct]
      linarith
    exact congrFun (sub_eq_zero.mp hh) j
  subst B
  exact ⟨rfl,add_left_cancel h.self_of_nhds⟩

theorem global_motion (hr : Rigid n X) (hx : Full X) : Global n X := by
  intro V ho hc Y hY
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨B,v,hB,e⟩ := hr V ho Y hY p hp
  let W := interior {z | Y z = B *ᵥ X z + v}
  have hw : V ⊆ W := by
    apply hc.isPreconnected.subset_of_closure_inter_subset isOpen_interior
      ⟨p,hp,mem_interior_iff_mem_nhds.mpr e⟩
    rintro z ⟨hz,hz'⟩
    obtain ⟨A,u,_,he⟩ := hr V ho Y hY z hz'
    let O := interior {y | Y y = A *ᵥ X y + u}
    have hzo : z ∈ O := mem_interior_iff_mem_nhds.mpr he
    obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hz O isOpen_interior hzo
    have hew : ∀ᶠ y in 𝓝 w, A *ᵥ X y + u = B *ᵥ X y + v := by
      filter_upwards [isOpen_interior.eventually_mem hw,isOpen_interior.eventually_mem hw'] with y hy hy'
      exact Eq.trans (Eq.symm (interior_subset hy)) (interior_subset hy')
    obtain ⟨rfl,rfl⟩ := unique hx hew
    exact hzo
  exact ⟨B,v,hB,fun _ hz => interior_subset (hw hz)⟩

theorem fixed (hg : Global n X) (hx : Full X) (ho : IsOpen V) (hc : IsConnected V)
    (hy : Realizes n X Y V) {p : M} (hp : p ∈ V) (h : Y =ᶠ[𝓝 p] X) : EqOn Y X V := by
  obtain ⟨B,v,_,he⟩ := hg V ho hc Y hy
  have hh : ∀ᶠ z in 𝓝 p, B *ᵥ X z + v = (1 : MatQ q) *ᵥ X z + 0 := by
    filter_upwards [ho.eventually_mem hp,h] with z hz he'
    rw [← he z hz,he',one_mulVec,add_zero]
  obtain ⟨rfl,rfl⟩ := unique hx hh
  exact fun z hz => by simpa using he z hz

variable [Nonempty M] [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem below (hn : 2 ≤ n) (hq : q < slots n) (hp : 0 < q) :
    ∃ U : Set (M → R q), RelativeGeneric n U ∧ ∀ X ∈ U, Rigid n X ∧ Full X ∧ Global n X := by
  obtain ⟨b,S,G,hs,hb,ht⟩ := Paired.certificate hn hq hp
  obtain ⟨C⟩ := Cover.exists_cover n M
  let U := C.admissible b (Expr.weight b) ∩ {X : M → R q | Immersion n X}
  refine ⟨U,⟨fun _ h => h.2,?_,?_⟩,fun _ h => ⟨rigid C ht h.1,full C ht h.1,global_motion (rigid C ht h.1) (full C ht h.1)⟩⟩
  · intro X hX
    obtain ⟨w,hw⟩ := C.strong_open _ _ X hX.1
    exact ⟨w,fun Y hY H => ⟨hw Y hY.1 H,hY⟩⟩
  intro X hX w
  obtain ⟨v,hv⟩ := immersion_open C hX
  obtain ⟨u,hu⟩ := refine_windows w v X
  obtain ⟨Y,hY,he⟩ := Curved.Poly.strong_dense C hs hb le_rfl X hX.1 u
  exact ⟨Y,⟨hY,hv _ hY.1 (hu _ he).2⟩,(hu _ he).1⟩

end Gromov.Unification
end
