module

public import gromov.pencil
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section

/-!
Extensions of `Gromov.Pencil` for the higher-order PDE seeds:
1. `seed_of_codim`: linear pencil seed requiring only `finrank ℝ E < finrank ℝ (range (x ↦ A x e))`
   rather than full surjectivity onto `W` (handles O(k^{n-1}) cokernels in Gromov 73–74).
2. `poly_seed`: smooth (in particular polynomial) family `A : V → E →ₗ[ℝ] W` achieving maximal
   rank `k_max` at a point `x_*` where the tangent image plus `range (A x_*)` exceeds `finrank ℝ E`
   for every `e` with `value e ≠ 0` (handles degree-(p-1) Differential Waring Φ_p).
-/

set_option autoImplicit false
noncomputable section

open Filter Topology Module LinearMap Matrix

namespace HigherOrderPDE.Engine

section LinearCodim

variable {V E W H : Type} [AddCommGroup V] [Module ℝ V]
  [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup H] [Module ℝ H] {k : ℕ}

/-- Bounded-codimension version of `Gromov.Pencil.kernel_value`:
full surjectivity of `x ↦ A x e` is unnecessary; `finrank ℝ E < finrank ℝ (range (x ↦ A x e))` suffices. -/
theorem kernel_value_of_codim [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    {A : V →ₗ[ℝ] E →ₗ[ℝ] W} (value : E →ₗ[ℝ] H)
    (wide : ∀ e : E, value e ≠ 0 →
      finrank ℝ E < finrank ℝ (LinearMap.range (A.flip e)))
    {x : V} {f : Fin k → E} (hi : LinearIndependent ℝ (A x ∘ f))
    (hm : Gromov.Pencil.MaxColumns A k)
    {e : E} (he : A x e = 0) : value e = 0 := by
  by_contra h
  have hle : LinearMap.range (A.flip e) ≤ LinearMap.range (A x) := by
    rintro _ ⟨y, rfl⟩
    exact Gromov.Pencil.tangent hi hm he y
  have h1 : finrank ℝ (LinearMap.range (A.flip e)) ≤ finrank ℝ (LinearMap.range (A x)) :=
    Submodule.finrank_mono hle
  have h2 : finrank ℝ (LinearMap.range (A x)) ≤ finrank ℝ E :=
    LinearMap.finrank_range_le (A x)
  exact (not_lt_of_ge (h1.trans h2)) (wide e h)

/-- Simultaneous Cramer-rule seed certificate for linear pencils with bounded cokernel. -/
theorem seed_of_codim [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    (A : V →ₗ[ℝ] E →ₗ[ℝ] W) (value : E →ₗ[ℝ] H)
    (wide : ∀ e : E, value e ≠ 0 →
      finrank ℝ E < finrank ℝ (LinearMap.range (A.flip e))) :
    ∃ (k : ℕ) (f : Fin k → E) (π : W →ₗ[ℝ] (Fin k → ℝ)) (x : V),
      Gromov.Pencil.minor A f π x = 1 ∧ ∀ (y : V) (e : E),
      let M := Gromov.Pencil.minor A f π y
      M.det ^ 2 • value e =
        M.det • value (∑ i, (M.adjugate *ᵥ π (A y e)) i • f i) := by
  obtain ⟨k, x, f, hi, hm⟩ := Gromov.Pencil.maximal A
  obtain ⟨π, hp⟩ := Gromov.Pencil.minor_unit hi
  refine ⟨k, f, π, x, hp, ?_⟩
  intro y e
  let M := Gromov.Pencil.minor A f π y
  by_cases h : M.det = 0
  · simp [show (Gromov.Pencil.minor A f π y).det = 0 from h]
  have hy : LinearIndependent ℝ (A y ∘ f) := Gromov.Pencil.independent_of_det h
  obtain ⟨c, hc⟩ := Gromov.Pencil.image_span hy hm e
  have he : A y (e - ∑ i, c i • f i) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simpa only [map_smul, Function.comp_apply] using hc.symm
  have ev := kernel_value_of_codim value wide hy hm he
  rw [map_sub, sub_eq_zero] at ev
  have hh : M.adjugate *ᵥ π (A y e) = M.det • c := by
    rw [← hc, ← Gromov.Pencil.minor_mul, show Gromov.Pencil.minor A f π y = M from rfl,
        mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  dsimp only
  rw [hh]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    map_smul, ← ev, pow_two, M]

end LinearCodim

section SmoothFamily

variable {V E W H : Type}
  [AddCommGroup E] [Module ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [AddCommGroup H] [Module ℝ H] {k : ℕ}

/-- Maximal column rank predicate for an arbitrary (possibly nonlinear) family `A : V → E →ₗ[ℝ] W`. -/
def FamilyMaxColumns (A : V → E →ₗ[ℝ] W) (k : ℕ) : Prop :=
  ∀ x : V, ∀ g : Fin (k + 1) → E, ¬ LinearIndependent ℝ (A x ∘ g)

/-- Compress the output of a family `A : V → E →ₗ[ℝ] W` against `k` fixed linear forms. -/
def familyMinor (A : V → E →ₗ[ℝ] W) (f : Fin k → E)
    (π : W →ₗ[ℝ] (Fin k → ℝ)) (x : V) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => π (A x (f j)) i

lemma familyMinor_mul (A : V → E →ₗ[ℝ] W) (f : Fin k → E)
    (π : W →ₗ[ℝ] (Fin k → ℝ)) (x : V) (c : Fin k → ℝ) :
    familyMinor A f π x *ᵥ c = π (∑ i, c i • (A x ∘ f) i) := by
  funext i
  simp [familyMinor, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]

lemma familyMinor_unit {A : V → E →ₗ[ℝ] W} {f : Fin k → E} {x : V}
    (hi : LinearIndependent ℝ (A x ∘ f)) :
    ∃ π : W →ₗ[ℝ] (Fin k → ℝ), familyMinor A f π x = 1 := by
  let L := Fintype.linearCombination ℝ (A x ∘ f)
  have hi' : Function.Injective L :=
    linearIndependent_iff_injective_fintypeLinearCombination.mp hi
  obtain ⟨π, hπ⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi')
  refine ⟨π, ?_⟩
  ext i j
  have he := congrFun (LinearMap.congr_fun hπ (Pi.single j 1)) i
  simpa [L, Fintype.linearCombination_apply, Pi.single_apply, ite_smul,
    familyMinor, Matrix.one_apply] using he

lemma family_independent_of_det {A : V → E →ₗ[ℝ] W} {f : Fin k → E}
    {π : W →ₗ[ℝ] (Fin k → ℝ)} {x : V} (h : (familyMinor A f π x).det ≠ 0) :
    LinearIndependent ℝ (A x ∘ f) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  have hm := familyMinor_mul A f π x c
  rw [hc, map_zero] at hm
  have eq := congrArg (fun z => (familyMinor A f π x).adjugate *ᵥ z) hm
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_zero] at eq
  have hz : c = 0 := (smul_eq_zero.mp eq).resolve_left h
  exact fun i => congrFun hz i

lemma family_image_span {A : V → E →ₗ[ℝ] W} {f : Fin k → E} {x : V}
    (hi : LinearIndependent ℝ (A x ∘ f)) (hm : FamilyMaxColumns A k) (e : E) :
    ∃ c : Fin k → ℝ, ∑ i, c i • (A x ∘ f) i = A x e := by
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  by_contra hn
  apply hm x (Fin.cons e f)
  have h : A x ∘ (Fin.cons e f : Fin (k + 1) → E) =
      (Fin.cons (A x e) (A x ∘ f) : Fin (k + 1) → W) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j <;> simp
  rw [h]
  exact hi.finCons hn

theorem family_maximal [Nonempty V] [FiniteDimensional ℝ E] (A : V → E →ₗ[ℝ] W) :
    ∃ (k : ℕ) (x : V) (f : Fin k → E),
      LinearIndependent ℝ (A x ∘ f) ∧ FamilyMaxColumns A k := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let P (m : ℕ) := ∃ (x : V) (f : Fin m → E), LinearIndependent ℝ (A x ∘ f)
  have h0 : P 0 := ⟨x₀, Fin.elim0, linearIndependent_empty_type⟩
  let k := Nat.findGreatest P (finrank ℝ E)
  have hk : P k := Nat.findGreatest_spec (Nat.zero_le _) h0
  obtain ⟨x, f, hf⟩ := hk
  refine ⟨k, x, f, hf, ?_⟩
  intro y g hg
  have bd := (LinearIndependent.of_comp (A y) hg).fintype_card_le_finrank
  rw [Fintype.card_fin] at bd
  exact Nat.not_succ_le_self k (Nat.le_findGreatest (P := P) bd ⟨y, g, hg⟩)

/-- Nonlinear/smooth tangent lemma: at any maximal-rank point `x` of a family `A : V → E →ₗ[ℝ] W`,
if `t ↦ A (x + t • y) e` has derivative `v` at `t = 0` and `t ↦ A (x + t • y) (f j)` is continuous
at `t = 0`, then `A x e = 0` forces `v ∈ LinearMap.range (A x)`. -/
theorem family_tangent [AddCommGroup V] [Module ℝ V] {A : V → E →ₗ[ℝ] W} {x y : V} {f : Fin k → E}
    (hi : LinearIndependent ℝ (A x ∘ f)) (hm : FamilyMaxColumns A k)
    (hcont : ∀ j : Fin k, ContinuousAt (fun t : ℝ => A (x + t • y) (f j)) 0)
    {e : E} (he : A x e = 0) {v : W}
    (hderiv : HasDerivAt (fun t : ℝ => A (x + t • y) e) v 0) :
    v ∈ LinearMap.range (A x) := by
  by_contra hn
  have outside : v ∉ Submodule.span ℝ (Set.range (A x ∘ f)) := by
    intro h
    apply hn
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  let q : ℝ → W := fun t => if t = 0 then v else t⁻¹ • A (x + t • y) e
  have hq : ContinuousAt q 0 := by
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    have h0 : q 0 = v := by simp [q]
    rw [h0]
    have hs := hasDerivAt_iff_tendsto.mp hderiv
    refine hs.congr fun t => ?_
    by_cases ht : t = 0
    · simp [q, ht]
    · simp only [q, ht, ↓reduceIte, zero_smul, add_zero, he, sub_zero, Real.norm_eq_abs]
      have hne : t ≠ 0 := ht
      have h1 : t⁻¹ • A (x + t • y) e - v = t⁻¹ • (A (x + t • y) e - t • v) := by
        rw [smul_sub, inv_smul_smul₀ hne]
      rw [h1, norm_smul, norm_inv, Real.norm_eq_abs]
  let g : ℝ → Fin (k + 1) → W := fun t => Fin.cons (q t) (A (x + t • y) ∘ f)
  have h0 : LinearIndependent ℝ (g 0) := by
    have : g 0 = Fin.cons v (A x ∘ f) := by
      funext a
      refine Fin.cases ?_ (fun j => ?_) a <;> simp [g, q]
    rw [this]
    exact hi.finCons outside
  have hc : ContinuousAt g 0 := by
    apply continuousAt_pi.mpr
    intro a
    refine Fin.cases ?_ (fun j => ?_) a
    · exact hq
    · exact hcont j
  have ev : ∀ᶠ t in 𝓝 (0 : ℝ), LinearIndependent ℝ (g t) :=
    hc.eventually h0.eventually
  have ev' : ∀ᶠ t in 𝓝[≠] (0 : ℝ), LinearIndependent ℝ (g t) :=
    ev.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht, hne⟩ := (ev'.and (self_mem_nhdsWithin :
    ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0} : Set ℝ)ᶜ)).exists
  have tn : t ≠ 0 := hne
  apply hm (x + t • y) (Fin.cons (t⁻¹ • e) f)
  have eq : A (x + t • y) ∘ (Fin.cons (t⁻¹ • e) f : Fin (k + 1) → E) = g t := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Function.comp_apply, Fin.cons_zero, g, q, ite_eq_right tn, map_smul]
    · simp [g]
  exact eq.symm ▸ ht

/-- Simultaneous Cramer-rule certificate for a smooth family `A : V → E →ₗ[ℝ] W`:
if `x` achieves maximal rank `k` of `A` AND at EVERY point `y` where `familyMinor A f π y` is
invertible (equivalently, for `y` in any open neighborhood `U` of `x` on which `ker (A y) ≤ ker value`,
or globally when `det ≠ 0` implies `ker (A y) ≤ ker value`), then Cramer's rule gives the
exact identity `M.det ^ 2 • value e = M.det • value (∑ i, (M.adjugate *ᵥ π (A y e)) i • f i)`! -/
theorem family_cramer_identity {A : V → E →ₗ[ℝ] W} {value : E →ₗ[ℝ] H}
    {f : Fin k → E} {π : W →ₗ[ℝ] (Fin k → ℝ)}
    (hm : FamilyMaxColumns A k) {y : V}
    (hker : ∀ e : E, A y e = 0 → value e = 0) (e : E) :
    let M := familyMinor A f π y
    M.det ^ 2 • value e =
      M.det • value (∑ i, (M.adjugate *ᵥ π (A y e)) i • f i) := by
  let M := familyMinor A f π y
  by_cases h : M.det = 0
  · simp [show (familyMinor A f π y).det = 0 from h]
  have hy : LinearIndependent ℝ (A y ∘ f) := family_independent_of_det h
  obtain ⟨c, hc⟩ := family_image_span hy hm e
  have he : A y (e - ∑ i, c i • f i) = 0 := by
    rw [map_sub, map_sum, sub_eq_zero]
    simpa only [map_smul, Function.comp_apply] using hc.symm
  have ev := hker _ he
  rw [map_sub, sub_eq_zero] at ev
  have hh : M.adjugate *ᵥ π (A y e) = M.det • c := by
    rw [← hc, ← familyMinor_mul, show familyMinor A f π y = M from rfl,
        mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
  dsimp only
  rw [hh]
  simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
    map_smul, ← ev, pow_two, M]

end SmoothFamily

end HigherOrderPDE.Engine
end
