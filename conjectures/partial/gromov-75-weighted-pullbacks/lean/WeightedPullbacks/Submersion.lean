module

public import WeightedPullbacks.Differential

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Pullbacks.Frame

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Module LinearMap
open scoped ContDiff
variable {n a d k : ℕ}

def seed (z : Maps n d) (a k : ℕ) := truncate k (initial n a) z

def jac (c : Assignment a d) (z : Maps n d) (k : ℕ) :=
  fderiv ℝ (output c n k) (seed z a k)

lemma jac_apply (c : Assignment a d) (z : Maps n d) (w : Maps n a) (v : Maps n d)
    (t : SymSlotP n 2) (b : Box n k) :
    jac c z k (truncate k ((2 : ℝ)⁻¹ • w) v) (t,b) = vary c z w v t (coord b) := by
  let L : Data n k →L[ℝ] ℝ := ContinuousLinearMap.proj (t,b)
  let u := truncate k ((2 : ℝ)⁻¹ • w) v
  let line := fun s : ℝ => seed z a k + s • u
  have hd : HasDerivAt line u 0 := by
    have hh := ((hasDerivAt_id' (0 : ℝ)).smul_const u).const_add (seed z a k)
    rw [one_smul] at hh
    exact hh
  have h₁ : HasFDerivAt (output c n k) (jac c z k) (line 0) := by
    rw [show line 0 = seed z a k by simp [line]]
    exact ((smooth_output c n k).differentiable (by simp) _).hasFDerivAt
  have h₂ := L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (h₁.comp_hasDerivAt _ hd)
  have he : L ∘ output c n k ∘ line =
      fun s => rows c (squaredJet (ray (initial n a) ((2 : ℝ)⁻¹ • w) s)) (ray z v s) t (coord b) := by
    funext s
    exact congrArg L (output_eq c k (ray (initial n a) ((2 : ℝ)⁻¹ • w) s) (ray z v s))
  rw [he] at h₂
  exact h₂.unique (vary_deriv c z w v t (coord b))

lemma hit {c : Assignment a d} {l : Fin n} {z : Maps n d}
    (h : Rich c l z) (u : Data n k) (s : Finset (Box n k)) :
    ∃ x : Pair n a d k, ∀ b ∈ s, ∀ t, jac c z k x (t,b) = u (t,b) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · obtain ⟨b,hb,hmax⟩ := s.exists_max_image (fun b => priority l (coord b)) hs
      obtain ⟨x,hx⟩ := ih (s.erase b) (Finset.erase_ssubset hb)
      let y : Form n := fun t => u (t,b) - jac c z k x (t,b)
      obtain ⟨w,v,hv⟩ := pulse h (coord b) y
      refine ⟨x + truncate k ((2 : ℝ)⁻¹ • w) v, fun i hi t => ?_⟩
      rw [map_add, Pi.add_apply, jac_apply, hv _ (hmax i hi) t]
      by_cases he : i = b
      · subst i; simp [y]
      · simp [coord_injective.ne he, hx i (Finset.mem_erase.mpr ⟨he,hi⟩) t]
    · exact ⟨0,fun b hb => (hs ⟨b,hb⟩).elim⟩

lemma onto {c : Assignment a d} {l : Fin n} {z : Maps n d}
    (h : Rich c l z) (k : ℕ) : Function.Surjective (jac c z k) := by
  intro u
  obtain ⟨x,hx⟩ := hit h u Finset.univ
  exact ⟨x, funext fun ⟨t,b⟩ => hx b (Finset.mem_univ b) t⟩

theorem interior_squared (hn : 0 < n) (c : Assignment a d) (hc : Used c)
    {O : Set (Space n)} (hO : IsOpen O) (p x : O) (k : ℕ) (h : symDim n 2 ≤ a+d) :
    (interior (Squared c p x k)).Nonempty := by
  obtain ⟨z,hz⟩ := rich c ⟨0,hn⟩ hc h
  have hd := smooth_output c n k
  have hd' := hd.contDiffAt.hasStrictFDerivAt
    ((hd.differentiable (by simp) (seed z a k)).hasFDerivAt) (by simp)
  have he := hd'.map_nhds_eq_of_surj (range_eq_top.mpr (onto hz k))
  refine ⟨output c n k (seed z a k),mem_interior_iff_mem_nhds.mpr ?_⟩
  rw [← he]
  exact Filter.mem_of_superset Filter.range_mem_map (actual_superset c hO p x k)


theorem jet_interior : JetInterior := by
  intro n a d hn c hc O hO p x k
  have sq := interior_squared hn c hc hO p x k
  have sg : symDim n 2 ≤ a+d → (interior (Signed c p x k)).Nonempty := by
    intro h
    refine (sq h).mono (interior_mono ?_)
    rintro _ ⟨u,rfl⟩
    exact ⟨(⟨fun i y => u.1.val i y ^ 2,fun i y => (u.1.property i y).pow 2⟩,u.2),rfl⟩
  have fm : symDim n 2 ≤ a+d → (interior (Set.range (observe c n k))).Nonempty := by
    intro h
    refine (sg h).mono (interior_mono ?_)
    rintro _ ⟨u,rfl⟩
    exact ⟨_,(prolongation c hO u.1.property u.2.property x k).symm⟩
  exact ⟨sq,fun hk => ⟨⟨square_bound c hO p x hk,sq⟩,⟨smooth_bound c hO p x hk,sg⟩,
    ⟨gromov75 a d n k c hk,fm⟩⟩⟩

end Wave3.Pullbacks.Frame
end
