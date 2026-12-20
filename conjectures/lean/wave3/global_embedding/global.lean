module
public import wave3.global_embedding.proof
public import gromov.lorentz.whitney
@[expose] public section
noncomputable section
namespace Wave3.GlobalEmbedding
open Gromov Gromov.Targets Gromov.Lorentz Set Filter Topology
open scoped ContDiff Manifold
variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
variable {X : M → R q}

/-- Weak Whitney embedding in the requested dimension, including dimension zero. -/
theorem seed [CompactSpace M] [T2Space M] [Nonempty M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (hq : slots n < q) (hq' : 2*n < q) :
    ∃ X : M → R q, Immersion n X ∧ Topology.IsEmbedding X := by
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact (R n) M
  have hh : ∃ Z : M → R q, Immersion n Z ∧ IsProperMap Z := by
    rcases Nat.eq_zero_or_pos n with h|h
    · subst n
      exact ⟨fun _ => 0,⟨fun _ => contDiffOn_const,
        fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩,isProperMap_const _⟩
    exact exists_proper_immersion_of_slots_lt h hq
  obtain ⟨_,hi,hp⟩ := hh
  obtain ⟨X,hx,hj,hpr⟩ := exists_properEmbedding_of_proper_immersion hq' hi hp
  exact ⟨X,hx,(hpr.continuous.isClosedEmbedding hj).isEmbedding⟩

lemma surplus (n : ℕ) : 2*n < slots n + 28 := by
  unfold slots
  have : 4*n ≤ n*(n+1)+54 := by
    by_cases h : 3 ≤ n
    · nlinarith
    omega
  omega

/-- Dimension zero and the empty manifold require no correction. -/
theorem trivial_source [CompactSpace M] [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M]
    (h : n = 0 ∨ IsEmpty M) (g : Tensors n M) :
    ∃ Y : M → R (slots n + 28), Realizes g Y := by
  cases isEmpty_or_nonempty M with
  | inl he =>
    exact ⟨fun _ => 0,contMDiff_const,fun p => isEmptyElim p,
      (continuous_const.isClosedEmbedding (fun {x} => isEmptyElim x)).isEmbedding,
      fun c x _ => isEmptyElim (c.val.symm x)⟩
  | inr he =>
    obtain ⟨Y,hy,hy'⟩ := seed (M := M) (by omega) (surplus n)
    have hn := h.resolve_right (not_isEmpty_of_nonempty M)
    subst n
    exact ⟨Y,smooth_iff.mp hy.1,tangent_injective hy,hy',fun _ _ _ => Subsingleton.elim _ _⟩

-- Coordinate pullback calculation from 77-micro/lean/statement_audit.lean.
theorem pullback (X : M → R q) (c : Chart n M) (x v w : R n) :
    (∑ i, ∑ j, v i * w j * metric X c x i j) =
    ∑ r, fderiv ℝ (localMap X c) x v r * fderiv ℝ (localMap X c) x w r := by
  let D := fderiv ℝ (localMap X c) x
  have hv (z : R n) (r : Fin q) : D z r = ∑ i, z i * D (basisVector i) r := by
    conv_lhs => rw [← basis_sum z]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  change (∑ i, ∑ j, v i * w j * ∑ r, D (basisVector i) r * D (basisVector j) r) =
    ∑ r, D v r * D w r
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm (f := fun i r => ∑ j, v i * w j *
    (D (basisVector i) r * D (basisVector j) r))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hv v,hv w,Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

variable [IsManifold 𝓘(ℝ,R n) ∞ M]
lemma induced (hX : Immersion n X) : Riemannian (metric (n := n) X) := by
  refine ⟨metric_tensor hX.1,?_⟩
  intro d u hu v hv
  rw [pullback]
  have h : fderiv ℝ (localMap X d) u v ≠ 0 :=
    (injective_iff_map_eq_zero _).mp (hX.2 d u hu) v |>.mt hv
  obtain ⟨r,hr⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun i _ => mul_self_nonneg _)
    ⟨r,Finset.mem_univ _,mul_self_pos.mpr hr⟩

variable [CompactSpace M]

/-- Every closed positive-dimensional source admits an open neighborhood
of realizable metrics in the specified dimension, with tunable margins. -/
theorem neighborhood [T2Space M] [Nonempty M] (hn : 0 < n)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hb' : b < 1) :
    ∃ (Z : M → R (slots n + 28)) (B : Budget n M),
      Riemannian (metric (n := n) Z) ∧ Topology.IsEmbedding Z ∧ Controls B Z a b ∧
      ∀ g : Tensors n M, SmoothTensor g → Bound B.input B.order B.tolerance (metric Z) g →
        ∃ Y : M → R (slots n + 28), Realizes g Y ∧
          Bound B.output 1 B.cap (localMap Z) (localMap Y) ∧
          (∀ x, ‖Y x - Z x‖ ≤ a) ∧ ∀ x y, (1-b) * ‖Z x - Z y‖ ≤ ‖Y x - Y y‖ := by
  obtain ⟨X,hx,he⟩ := seed (M := M) (by omega) (surplus n)
  obtain ⟨Z,B,hz,hze,_,_,hc,_⟩ := two_steps hn (by omega) hx he ha hb hb'
  exact ⟨Z,B,induced hz,hze,hc,fun _ hg ht => corrected hc hze hb' hg ht⟩

/-- An asymptotic test allowing every order, radius, chart system, and safe
displacement to vary. Only the ratio of error to actual tolerance matters. -/
theorem ratio {g : Tensors n M} (hg : SmoothTensor g)
    {Z : ℕ → M → R q} {B : ℕ → Budget n M} {a b err : ℕ → ℝ}
    (hc : ∀ j, Controls (B j) (Z j) (a j) (b j))
    (he : ∀ j, Topology.IsEmbedding (Z j)) (hb : ∀ j, b j < 1)
    (ht : ∀ j, Bound (B j).input (B j).order (err j) (metric (Z j)) g)
    (hl : Tendsto (fun j => err j / (B j).tolerance) atTop (𝓝 0)) :
    ∀ᶠ j in atTop, ∃ Y : M → R q, Realizes g Y ∧
      Bound (B j).output 1 (B j).cap (localMap (Z j)) (localMap Y) ∧
      (∀ x, ‖Y x - Z j x‖ ≤ a j) ∧ ∀ x y, (1-b j) * ‖Z j x - Z j y‖ ≤ ‖Y x - Y y‖ := by
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have hj' := (div_lt_one (B j).pos).mp hj
  exact corrected (hc j) (he j) (hb j) hg (fun i x hx => (ht j i x hx).trans hj')
end Wave3.GlobalEmbedding
