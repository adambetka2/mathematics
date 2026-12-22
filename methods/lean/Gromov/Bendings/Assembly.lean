module

public import Gromov.Bendings.Patch

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff Manifold
open Filter Topology Set Targets Nash Patching Lifting

variable {n q k : ℕ} {P M : Type} [TopologicalSpace P] [TopologicalSpace M]
    [ChartedSpace (R n) M] {K D : Set M} {C : Cover n M} {S : Machine n q k}
    {ρ : Partition n M} {g : P → Tensors n M} {A : Time × P → M → R q}

def Stage (D : Set M) (ρ : Partition n M) (A : Time × P → M → R q)
    (g : P → Tensors n M) (I : Finset ℕ) : Prop :=
  ∃ U : Time × P → M → R q, Remainder n U ∧ (∀ p, U (0,p) = 0) ∧
    (∀ a, EqOn (U a) 0 Dᶜ) ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p (c : Chart n M) x, x ∈ c.val.target →
      (metric (n := n) (A (t,p) + U (t,p)) - metric (n := n) (A (t,p))) c x =
        (t.val^2 * ∑ i ∈ I, ρ i (c.val.symm x)) • g p c x

variable [T2Space M] [IsManifold 𝓘(ℝ,R n) ∞ M] [CompactSpace P]

theorem finite_stage (hρ : Inside ρ C) (hk : IsCompact K) (hi : K ⊆ interior D) (hg : Data K g)
    (ha : Maps n univ A) (hfit : ∀ p, A (0,p) ∈ ClassOf C S) (I : Finset ℕ) :
    Stage D ρ A g I := by
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨0,zero,fun _ => rfl,fun _ _ _ => rfl,?_⟩
    exact Eventually.of_forall fun _ _ _ _ _ => by simp
  | @insert i I hi' ih =>
    obtain ⟨U,hu,h₀,hout,h⟩ := ih
    let Y := fun a => A a + U a
    have hy : Maps n univ Y := ha.add hu.maps
    have hf (p) : Y (0,p) ∈ ClassOf C S := by simpa [Y,h₀] using hfit p
    obtain ⟨V,hv,hv₀,hvo,he⟩ := patch hρ hk hi hg hy hf i
    refine ⟨U+V,hu.add hv,fun p => by simp [h₀,hv₀],?_,?_⟩
    · intro a z hz
      simp only [Pi.add_apply,hout a hz,hvo a hz,Pi.zero_apply,zero_add]
    filter_upwards [h,he] with t ht ht'
    intro p c x hx
    have h₁ := ht p c x hx
    have h₂ := ht' p c x hx
    simp only [Pi.sub_apply,Y] at h₁ h₂
    simp only [Pi.sub_apply,Pi.add_apply,← add_assoc,Finset.sum_insert hi',
      mul_add,add_smul,← h₂,← h₁]
    abel

variable [SecondCountableTopology M]

theorem prescribe (hk : IsCompact K) (hi : K ⊆ interior D) (hg : Data K g)
    (ha : Maps n univ A) (hfit : ∀ p, A (0,p) ∈ ClassOf C S) :
    ∃ U : Time × P → M → R q, Remainder n U ∧ (∀ p, U (0,p) = 0) ∧
      (∀ a, EqOn (U a) 0 Dᶜ) ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p,
        same (metric (A (t,p) + U (t,p))) (metric (A (t,p)) + (t.val^2) • g p) := by
  classical
  obtain ⟨ρ,hρ⟩ := C.split
  have hI := C.small_finite.finite_nonempty_inter_compact hk
  let I := hI.toFinset
  obtain ⟨U,hu,h₀,ho,h⟩ := finite_stage hρ hk hi hg ha hfit I
  refine ⟨U,hu,h₀,ho,?_⟩
  filter_upwards [h] with t ht
  intro p c x hx
  have he := ht p c x hx
  simp only [Pi.sub_apply] at he
  have hd : (t.val^2 * ∑ i ∈ I, ρ i (c.val.symm x)) • g p c x = (t.val^2) • g p c x := by
    by_cases hz : c.val.symm x ∈ K
    · have hsub : ρ.finsupport (c.val.symm x) ⊆ I := by
        intro i hi'
        have hh := ρ.finsupport_subset_fintsupport (c.val.symm x) hi'
        exact hI.mem_toFinset.mpr ⟨_,interior_subset (hρ.mem hh),hz⟩
      rw [ρ.sum_finsupport' _ (mem_univ _) hsub,mul_one]
    rw [hg.off p c x hx hz,smul_zero,smul_zero]
  rw [hd] at he
  exact (sub_eq_iff_eq_add'.mp he)

end Gromov.Bendings.Paths
end
