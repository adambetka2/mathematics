module

public import Gromov.Bendings.Below
public import Gromov.Bendings.Above

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings
open scoped ContDiff Manifold
open Filter Topology Set Matrix Targets Rigidity Unification

theorem cartan : Cartan76 := by
  intro n q hn hq M _ _ _ _ _ _
  obtain ⟨U,hu,h⟩ := strong76 (M := M) hn hq
  exact ⟨U,hu,fun _ hx => (h _ hx).1⟩

theorem microflexibility : Microflexibility := by
  intro n q hn hq M _ _ _ _ _ _
  obtain ⟨_,_,_,hg,hi,_⟩ := strong77 (M := M) hn hq
  exact ⟨_,hg,hi⟩

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X V : M → R q} {p a : M}

omit [TopologicalSpace M] in
lemma chord {O : Set M} (h : KillingOn X V O) (hp : p ∈ O) (ha : a ∈ O) :
    (X p - X a) ⬝ᵥ (V p - V a) = 0 := by
  obtain ⟨A,b,hA,e⟩ := h
  rw [e p hp,e a ha,add_sub_add_right_eq_sub,← mulVec_sub]
  have hh := skew_pair hA (X p - X a) (X p - X a)
  linarith

variable [T2Space M]

lemma prescribe (he : Extends n X) (hne : p ≠ a) (v : R q)
    (hv : BendsOn n X (fun _ => v) {a}ᶜ) :
    ∃ V, BendsOn n X V univ ∧ V =ᶠ[𝓝 p] (fun _ => v) ∧ V =ᶠ[𝓝 a] 0 := by
  obtain ⟨W,D,hw,hpw,_,hd,hi,H⟩ := he {a}ᶜ isClosed_singleton.isOpen_compl
    {p} isCompact_singleton (singleton_subset_iff.mpr hne)
  obtain ⟨V,h,hp,ha⟩ := H _ hv
  have hn : a ∈ Dᶜ := fun h => hi h rfl
  exact ⟨V,h,hp.eventuallyEq_of_mem (hw.mem_nhds (hpw rfl)),
    ha.eventuallyEq_of_mem (hd.isClosed.isOpen_compl.mem_nhds hn)⟩

variable [Nontrivial M] [ConnectedSpace M]

theorem incompatible (hq : 0 < q) (hr : KernelRigid n X) (he : Extends n X) : False := by
  obtain ⟨p,a,hne⟩ := exists_pair_ne M
  have H (v : R q) : ∃ V, KillingOn X V univ ∧ V p = v ∧ V a = 0 := by
    have hc := (hr _ isOpen_univ isConnected_univ (fun _ => v)).mpr
      ⟨0,v,by simp,fun _ _ => by simp⟩
    obtain ⟨V,hv,hp,ha⟩ := prescribe he hne v (fun c x hx _ => hc c x hx trivial)
    exact ⟨V,(hr _ isOpen_univ isConnected_univ V).mp hv,hp.eq_of_nhds,ha.eq_of_nhds⟩
  have eq : X p = X a := by
    apply sub_eq_zero.mp
    apply dotProduct_eq_zero
    intro v
    obtain ⟨V,hv,hp,ha⟩ := H v
    simpa only [hp,ha,sub_zero] using chord hv (mem_univ p) (mem_univ a)
  obtain ⟨V,⟨A,b,_,e⟩,hp,ha⟩ := H (fun _ => 1)
  have heq : V p = V a := by rw [e p trivial,e a trivial,eq]
  rw [hp,ha] at heq
  exact one_ne_zero (congrFun heq ⟨0,hq⟩ : (1 : ℝ) = 0)

variable [SecondCountableTopology M] [IsManifold 𝓘(ℝ,R n) ∞ M]

theorem dichotomy (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X) :
    (Typically n (KernelRigid (M := M) (q := q) n) ↔ q < slots n) ∧
    (Typically n (Extends (M := M) (q := q) n) ↔ slots n < q) := by
  have low (h : q < slots n) : Typically n (KernelRigid (M := M) (q := q) n) := by
    obtain ⟨U,hu,H⟩ := strong76 (M := M) hn h
    exact ⟨U,hu,fun _ hx => (H _ hx).2.2.2⟩
  have high (h : slots n < q) : Typically n (Extends (M := M) (q := q) n) := by
    obtain ⟨U,hu,hv,_,_⟩ := Unification.above (M := M) hn h
    exact ⟨U,hu,fun X hx => extend_of_inverse hv hx (hu.1 X hx).1⟩
  refine ⟨⟨fun h => ?_,low⟩,⟨fun h => ?_,high⟩⟩
  · by_contra ht
    exact clash h (high (by omega)) hi (fun _ => incompatible hp)
  · by_contra ht
    exact clash (low (by omega)) h hi (fun _ => incompatible hp)

theorem compare42 (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X)
    (hr : n ≤ 3 ∨ n + slots n ≤ q + 2 ∨ q ≤ slots n) :
    Curved.Case42 n q ↔ Typically n (Extends (M := M) (q := q) n) :=
  (sharp42 hn hr).trans (dichotomy hn hp hne hi).2.symm

end Gromov.Bendings
end
