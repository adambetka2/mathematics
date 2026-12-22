module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

set_option autoImplicit false
noncomputable section

open Filter Topology Module LinearMap Matrix

namespace Gromov.Pencil

variable {V E W H : Type} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [AddCommGroup H] [Module ℝ H] {k : ℕ}

def MaxColumns (A : V →ₗ[ℝ] E →ₗ[ℝ] W) (k : ℕ) : Prop :=
  ∀ x : V, ∀ g : Fin (k+1) → E, ¬ LinearIndependent ℝ (A x ∘ g)

theorem maximal [FiniteDimensional ℝ E] (A : V →ₗ[ℝ] E →ₗ[ℝ] W) :
    ∃ (k : ℕ) (x : V) (f : Fin k → E),
      LinearIndependent ℝ (A x ∘ f) ∧ MaxColumns A k := by
  classical
  let P (m : ℕ) := ∃ (x : V) (f : Fin m → E), LinearIndependent ℝ (A x ∘ f)
  have h0 : P 0 := ⟨0, Fin.elim0, linearIndependent_empty_type⟩
  let k := Nat.findGreatest P (finrank ℝ E)
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨x, f, hf⟩ := hk
  refine ⟨k, x, f, hf, ?_⟩
  intro y g hg
  have bd := (LinearIndependent.of_comp (A y) hg).fintype_card_le_finrank
  rw [Fintype.card_fin] at bd
  exact Nat.not_succ_le_self k (Nat.le_findGreatest (P := P) bd ⟨y, g, hg⟩)

theorem tangent {A : V →ₗ[ℝ] E →ₗ[ℝ] W} {x : V} {f : Fin k → E}
    (hi : LinearIndependent ℝ (A x ∘ f)) (hm : MaxColumns A k)
    {e : E} (he : A x e = 0) (y : V) : A y e ∈ LinearMap.range (A x) := by
  by_contra hn
  have outside : A y e ∉ Submodule.span ℝ (Set.range (A x ∘ f)) := by
    intro h
    apply hn
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨i,rfl⟩
    exact ⟨f i, rfl⟩
  let g : ℝ → Fin (k+1) → W := fun t => Fin.cons (A y e) (A (x + t • y) ∘ f)
  have h0 : LinearIndependent ℝ (g 0) := by
    simpa [g] using hi.finCons outside
  have hc : Continuous g := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [g, Fin.cons_zero] using
        (continuous_const : Continuous (fun _ : ℝ => A y e))
    · simp only [g, Fin.cons_succ, Function.comp_apply, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply]
      exact continuous_const.add (continuous_id.smul continuous_const)
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), LinearIndependent ℝ (g t) :=
    (hc.tendsto 0).eventually h0.eventually
  have ev' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (g t) :=
    ev.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hne⟩ := (ev'.and (self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ)).exists
  have tn : t ≠ 0 := hne
  apply hm (x + t • y) (Fin.cons (t⁻¹ • e) f)
  have eq : A (x + t • y) ∘ (Fin.cons (t⁻¹ • e) f : Fin (k+1) → E) = g t := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Function.comp_apply, Fin.cons_zero, g, map_add, map_smul,
        LinearMap.add_apply, LinearMap.smul_apply, he, zero_add]
      exact inv_smul_smul₀ tn _
    · simp [g]
  exact eq.symm ▸ ht

theorem kernel_value [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {A : V →ₗ[ℝ] E →ₗ[ℝ] W} (value : E →ₗ[ℝ] H)
    (gap : finrank ℝ E < finrank ℝ W)
    (onto : ∀ e, value e ≠ 0 → Function.Surjective (fun x => A x e))
    {x : V} {f : Fin k → E} (hi : LinearIndependent ℝ (A x ∘ f)) (hm : MaxColumns A k)
    {e : E} (he : A x e = 0) : value e = 0 := by
  by_contra h
  have hs : Function.Surjective (A x) := by
    intro w
    obtain ⟨y, rfl⟩ := onto e h w
    exact tangent hi hm he y
  exact (not_le_of_gt gap) (LinearMap.finrank_le_finrank_of_surjective hs)

def minor (A : V →ₗ[ℝ] E →ₗ[ℝ] W) (f : Fin k → E)
    (π : W →ₗ[ℝ] (Fin k → ℝ)) (x : V) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => π (A x (f j)) i

lemma minor_mul (A : V →ₗ[ℝ] E →ₗ[ℝ] W) (f : Fin k → E)
    (π : W →ₗ[ℝ] (Fin k → ℝ)) (x : V) (c : Fin k → ℝ) :
    minor A f π x *ᵥ c = π (∑ i, c i • (A x ∘ f) i) := by
  funext i
  simp [minor, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]

lemma minor_unit {A : V →ₗ[ℝ] E →ₗ[ℝ] W} {f : Fin k → E} {x : V}
    (hi : LinearIndependent ℝ (A x ∘ f)) :
    ∃ π : W →ₗ[ℝ] (Fin k → ℝ), minor A f π x = 1 := by
  let L := Fintype.linearCombination ℝ (A x ∘ f)
  have hi' : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi')
  refine ⟨π, ?_⟩
  ext i j
  have he := congrFun (LinearMap.congr_fun hπ (Pi.single j 1)) i
  simpa [L, Fintype.linearCombination_apply, Pi.single_apply, ite_smul,
    minor, Matrix.one_apply] using he

lemma independent_of_det {A : V →ₗ[ℝ] E →ₗ[ℝ] W} {f : Fin k → E}
    {π : W →ₗ[ℝ] (Fin k → ℝ)} {x : V} (h : (minor A f π x).det ≠ 0) :
    LinearIndependent ℝ (A x ∘ f) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hm := minor_mul A f π x c
  rw [hc, map_zero] at hm
  have eq := congrArg (fun z => (minor A f π x).adjugate *ᵥ z) hm
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at eq
  have hz : c = 0 := (smul_eq_zero.mp eq).resolve_left h
  exact fun i => congrFun hz i

lemma image_span {A : V →ₗ[ℝ] E →ₗ[ℝ] W} {f : Fin k → E} {x : V}
    (hi : LinearIndependent ℝ (A x ∘ f)) (hm : MaxColumns A k) (e : E) :
    ∃ c : Fin k → ℝ, ∑ i, c i • (A x ∘ f) i = A x e := by
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  by_contra hn
  apply hm x (Fin.cons e f)
  have h : A x ∘ (Fin.cons e f : Fin (k+1) → E) =
      (Fin.cons (A x e) (A x ∘ f) : Fin (k+1) → W) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  rw [h]
  exact hi.finCons hn

theorem seed [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] E →ₗ[ℝ] W) (value : E →ₗ[ℝ] H)
    (gap : finrank ℝ E < finrank ℝ W)
    (onto : ∀ e, value e ≠ 0 → Function.Surjective (fun x => A x e)) :
    ∃ (k : ℕ) (f : Fin k → E) (π : W →ₗ[ℝ] (Fin k → ℝ)) (x : V),
      minor A f π x = 1 ∧ ∀ (y : V) (e : E),
      let M := minor A f π y
      M.det ^ 2 • value e =
        M.det • value (∑ i, (M.adjugate *ᵥ π (A y e)) i • f i) := by
  obtain ⟨k, x, f, hi, hm⟩ := maximal A
  obtain ⟨π, hp⟩ := minor_unit hi
  refine ⟨k, f, π, x, hp, ?_⟩
  intro y e
  let M := minor A f π y
  by_cases h : M.det = 0
  · simp [show (minor A f π y).det = 0 from h]
  have hy : LinearIndependent ℝ (A y ∘ f) := independent_of_det h
  obtain ⟨c, hc⟩ := image_span hy hm e
  have he : A y (e - ∑ i, c i • f i) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simpa only [map_smul, Function.comp_apply] using hc.symm
  have ev := kernel_value value gap onto hy hm he
  rw [map_sub, sub_eq_zero] at ev
  have hh : M.adjugate *ᵥ π (A y e) = M.det • c := by
    rw [← hc, ← minor_mul, show minor A f π y = M from rfl, mulVec_mulVec,
        adjugate_mul, smul_mulVec, one_mulVec]
  dsimp only
  rw [hh]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    map_smul, ← ev, pow_two, M]

end Gromov.Pencil
end
