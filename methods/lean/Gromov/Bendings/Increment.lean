module

public import Gromov.Bendings.Remainder

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Bendings.Paths
open scoped ContDiff
open Filter Topology Set Targets Nash Lifting

variable {n q k : ℕ} {P : Type} [TopologicalSpace P] [CompactSpace P]
    {K L : Set (R n)} {F : Time × P → R n → R q} {g : P → R n → Mat n}

lemma quadratic_bound (hk : IsCompact K) (hg : On K g)
    (ho : ∀ p, Off K (g p)) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ (t : Time) p,
      Small k ((t.val^2) • g p) ((B * Real.sqrt t.val)^4) := by
  have hx : On K (fun _ : P => (0 : R n → R 1)) :=
    fun _ _ _ => Family.const (Reg.of_global contDiff_const)
  obtain ⟨B,hb,h⟩ := uniform_bounds hk hx hg k
  refine ⟨B,hb,?_⟩
  intro t p x
  by_cases hy : x ∈ K
  · intro j hj
    rw [iteratedFDeriv_const_smul_apply ((hg p x hy).atPt.of_le (by simp)),norm_smul,
      Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow,
      show 4 = 2*2 from rfl,pow_mul (Real.sqrt t.val),Real.sq_sqrt t.property.1,mul_comm (B^_)]
    exact mul_le_mul_of_nonneg_left (((h p x hy).2 j hj).trans
      (le_self_pow₀ hb (by decide : 2*2 ≠ 0))) (sq_nonneg _)
  have he : (t.val^2) • g p =ᶠ[𝓝 x] 0 := by
    filter_upwards [(ho p).near hk.isClosed hy] with y he
    simp [he]
  rw [control_iff,jet_zero he,norm_zero]
  positivity

theorem increment (S : Machine n q k) (hk : IsCompact K) (hl : IsCompact L)
    (hi : K ⊆ interior L) (hf : On L F) (hg : On L g)
    (hfit : ∀ p, ∀ x ∈ L, jet k (F (0,p)) x ∈ S.domain)
    (hs : ∀ p x i j, g p x i j = g p x j i) (ho : ∀ p, Off K (g p)) :
    ∃ u : Time × P → R n → R q, (∀ a x, Family u a x) ∧
      (∀ a, Off L (u a)) ∧ (∀ p, u (0,p) = 0) ∧
      (∀ᶠ t in 𝓝 (0 : Time), ∀ p,
        phi (F (t,p) + u (t,p)) = phi (F (t,p)) + (t.val^2) • g p) ∧
      ∀ j, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ t in 𝓝 (0 : Time), ∀ p,
        Bound j (u (t,p)) (B * (Real.sqrt t.val)^3) := by
  let G := fun a : Time × P => phi (F a) + (a.1.val^2) • g a.2
  have hG : On L G := by
    intro a x hx
    have hu : Family (fun z : Time × P => g z.2) a x :=
      (hg _ x hx).reparam continuous_snd.continuousAt rfl
    exact (hf a x hx).metric.add (hu.scale (r := fun z => z.1.val^2)
      ((continuous_subtypeVal.comp continuous_fst).pow 2))
  have sym : ∀ a, ∀ x ∈ L, ∀ᶠ y in 𝓝 x, ∀ i j, G a y i j = G a y j i := by
    intro a x _
    refine Eventually.of_forall fun y i j => ?_
    simp only [G,Pi.add_apply,Pi.smul_apply,phi_symm (F a) y i j,hs a.2 y i j]
  have off : ∀ a, ∀ x ∉ K, G a x = phi (F a) x := by
    intro a x hx
    simp [G,ho a.2 x hx]
  have start (p) : G (0,p) = phi (F (0,p)) := by simp [G]
  obtain ⟨r,u,hu,huo,hue,hs₀,H⟩ := local_estimate S hk hl hi hf hG hfit sym off start
  obtain ⟨B,hb,hB⟩ := quadratic_bound hk
    (fun p x hx => hg p x (interior_subset (hi hx))) ho k
  refine ⟨u,hu,huo,fun p => hs₀ (0,p) (by rw [r.start]; exact start p),?_,?_⟩
  · filter_upwards [r.same (P := P)] with t ht
    intro p
    have h := hue (t,p)
    rw [ht p] at h
    exact h
  intro j
  obtain ⟨C,hc,hC⟩ := H j
  refine ⟨C * B^3,mul_nonneg hc (pow_nonneg (zero_le_one.trans hb) _),?_⟩
  filter_upwards [r.same (P := P)] with t ht
  intro p
  have he := hC (t,p) (B * Real.sqrt t.val)
    (mul_nonneg (zero_le_one.trans hb) (Real.sqrt_nonneg _))
    (by rw [ht p]; simp only [G,add_sub_cancel_left]; exact hB t p)
  rwa [mul_pow,← mul_assoc] at he

end Gromov.Bendings.Paths
end
