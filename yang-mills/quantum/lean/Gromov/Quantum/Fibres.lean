module

public import Gromov.Freedom.Multiplicity
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Quantum.Fibres

open scoped ContDiff Manifold InnerProductSpace
open Topology Set Filter Targets Rigidity Lifting Unification Freedom InnerProductSpace

section Kets

variable {ι : Type}

abbrev State (ι : Type) := lp (fun _ : ι => ℂ) 2

open Classical in
def ket (x : ι) : State ι := lp.single 2 x 1

theorem orthonormal_ket : Orthonormal ℂ (ket (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  simp [ket, lp.inner_single_left, lp.single_apply, Pi.single_apply]

theorem ext_kets {A B : State ι →L[ℂ] State ι}
    (h : ∀ i, A (ket i) = B (ket i)) : A = B := by
  classical
  apply lp.ext_continuousLinearMap (𝕜 := ℂ) (E := fun _ : ι => ℂ) (p := 2) ENNReal.ofNat_ne_top
  intro i
  apply ContinuousLinearMap.ext
  intro z
  have he : lp.single (E := fun _ : ι => ℂ) 2 i z = z • ket i := by
    unfold ket
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      lp.singleContinuousLinearMap_apply, he, map_smul, map_smul, h]

theorem scalar_of_singleton [Subsingleton ι] (x : ι) (A : State ι →L[ℂ] State ι) :
    ∃ c : ℂ, ∀ ψ, A ψ = c • ψ := by
  have span (ψ : State ι) : ψ = ψ x • ket x := by
    classical
    apply lp.ext
    funext y
    rw [Subsingleton.elim y x]
    simp [ket, lp.single_apply]
  refine ⟨A (ket x) x, fun ψ => ?_⟩
  conv_lhs => rw [span ψ, map_smul, span (A (ket x))]
  conv_rhs => rw [span ψ]
  rw [smul_comm]

theorem nonscalar {x y : ι} (h : x ≠ y) :
    ¬ ∃ c : ℂ, ∀ ψ, rankOne ℂ (ket x) (ket y) ψ = c • ψ := by
  rintro ⟨c, hc⟩
  have e := congrArg (fun z => inner ℂ (ket x) z) (hc (ket y))
  simp [inner_smul_right, orthonormal_ket.inner_eq_zero h,
    inner_self_eq_norm_sq_to_K, orthonormal_ket.norm_eq_one] at e

end Kets

variable {n q : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    {X : M → R q} {a : M}

def Fibre (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) (a : M) := {Y : M → R q // Realizes n X Y univ ∧ Y =ᶠ[𝓝 a] X}

def base (hX : SmoothMap n X) (a : M) : Fibre n X a :=
  ⟨X, fun c _ hx _ => ⟨(hX c).contDiffAt (c.val.open_target.mem_nhds hx), rfl⟩,
    EventuallyEq.rfl⟩

def Reading (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (a : M) (f : (M → R q) → ℂ) : Prop :=
  ∀ Y Z, same (n := n) (metric Y) (metric Z) → Y =ᶠ[𝓝 a] Z → f Y = f Z

theorem reading_scalar {f : (M → R q) → ℂ} (hf : Reading n a f)
    {A : State (Fibre n X a) →L[ℂ] State (Fibre n X a)}
    (hA : ∀ y, A (ket y) = f y.val • ket y) (ψ : State (Fibre n X a)) :
    A ψ = f X • ψ := by
  have e : A = f X • ContinuousLinearMap.id ℂ _ := by
    apply ext_kets
    intro y
    have hy : f y.val = f X :=
      hf _ _ (fun c x hx => (y.property.1 c x hx trivial).2) y.property.2
    rw [hA, hy]
    rfl
  rw [e]
  rfl

def ScalarSectors (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  ∀ a : M, ∀ A : State (Fibre n X a) →L[ℂ] State (Fibre n X a), ∃ c : ℂ, ∀ ψ, A ψ = c • ψ

theorem scalarSectors_iff (hx : SmoothMap n X) :
    ScalarSectors n X ↔ Anchored n X := by
  constructor
  · intro h Y hy a hY
    let y : Fibre n X a := ⟨Y, hy, hY⟩
    have e : y = base hx a := by
      by_contra he
      exact nonscalar he (h a _)
    exact congrArg Subtype.val e
  intro h a A
  have he (y : Fibre n X a) : y.val = X := h _ y.property.1 a y.property.2
  let : Subsingleton (Fibre n X a) := ⟨fun y z => Subtype.ext ((he y).trans (he z).symm)⟩
  exact scalar_of_singleton (base hx a) A

structure PathCode (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) (a : M) (D : Set M) (Y : Time → Fibre n X a) : Prop where
  start : (Y 0).val = X
  maps : Maps n univ (fun t => (Y t).val)
  support : ∃ K : Set M, IsCompact K ∧ K ⊆ D ∧ ∀ t, EqOn (Y t).val X Kᶜ
  separate : ∀ s t, Motion (Y s).val (Y t).val → s = t
  ortho : Orthonormal ℂ (ket ∘ Y)

def LocalCodes (n : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (R n) M]
    (X : M → R q) : Prop :=
  ∀ a : M, ∀ D : Set M, IsOpen D → D.Nonempty → a ∉ D →
    ∃ Y : Time → Fibre n X a, PathCode n X a D Y

theorem localCodes_of_many [T2Space M] (h : Many n univ X) : LocalCodes n X := by
  intro a D ho hD ha
  obtain ⟨Z, hz⟩ := h D ho hD ⟨a, ha⟩ 1
  obtain ⟨K, hc, hk, hfix⟩ := hz.support
  let r : Time → Fin 1 → Time := fun t _ => t
  have hn : a ∈ Kᶜ := fun he => ha (hk he)
  let Y : Time → Fibre n X a := fun t =>
    ⟨Z (r t), hz.solves _, Filter.eventually_of_mem (hc.isClosed.isOpen_compl.mem_nhds hn)
      (fun z hz => hfix _ hz)⟩
  have sep (s t : Time) (hm : Motion (Y s).val (Y t).val) : s = t :=
    congrFun (hz.separate (r s) (r t) hm) 0
  have inj : Function.Injective Y := by
    intro s t e
    apply sep
    rw [e]
    exact ⟨1, 0, by simp, fun z => by simp⟩
  exact ⟨Y, hz.start, hz.maps.reparam (r := r) (continuous_pi fun _ => continuous_id),
    ⟨K, hc, hk, fun t => hfix (r t)⟩, sep, orthonormal_ket.comp _ inj⟩

variable {D : Set M} {Y : Time → Fibre n X a}

theorem PathCode.finite (h : PathCode n X a D Y) (d : ℕ) :
    ∃ τ : Fin d → Time, Orthonormal ℂ (fun i => ket (Y (τ i))) := by
  let e : ℕ ↪ Time := Set.Infinite.natEmbedding _ (Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one))
  exact ⟨fun i => e i.val, h.ortho.comp (fun i : Fin d => e i.val)
    (e.injective.comp Fin.val_injective)⟩

theorem PathCode.matrix_units (h : PathCode n X a D Y) (i j k l : Time) :
    rankOne ℂ (ket (Y i)) (ket (Y j)) ∘L rankOne ℂ (ket (Y k)) (ket (Y l)) =
      if j = k then rankOne ℂ (ket (Y i)) (ket (Y l)) else 0 := by
  have he : inner ℂ (ket (Y j)) (ket (Y k)) = if j = k then 1 else 0 :=
    (orthonormal_iff_ite.mp h.ortho) j k
  rw [rankOne_comp_rankOne, he]
  split <;> simp

theorem PathCode.no_strong_lift (h : PathCode n X a D Y)
    (U : Time → State (Fibre n X a) →L[ℂ] State (Fibre n X a))
    (hu : ∀ t, ∃ c : ℂ, c ≠ 0 ∧ U t (ket (Y 0)) = c • ket (Y t)) :
    ¬ ∀ ψ, Continuous (fun t => U t ψ) := by
  intro hc
  let v := ket ∘ Y
  let f := fun t => inner ℂ (v 0) (U t (v 0))
  have hf : Continuous f := continuous_const.inner (hc (v 0))
  have singleton : {t | f t ≠ 0} = {0} := by
    ext t
    obtain ⟨c, hne, he⟩ := hu t
    change U t (v 0) = c • v t at he
    have e : inner ℂ (v 0) (v t) = if 0 = t then 1 else 0 :=
      (orthonormal_iff_ite.mp h.ortho) 0 t
    change inner ℂ (v 0) (U t (v 0)) ≠ 0 ↔ t = 0
    rw [he, inner_smul_right, e]
    by_cases ht : t = 0
    · simp [ht, hne]
    simp [ht, Ne.symm ht]
  have ho : IsOpen ({0} : Set Time) := singleton ▸ isOpen_ne_fun hf continuous_const
  have he := IsClopen.eq_univ ⟨isClosed_singleton, ho⟩ (singleton_nonempty 0)
  exact one_ne_zero (show (1 : Time) ∈ ({0} : Set Time) by rw [he]; trivial)

theorem PathCode.rotation (h : PathCode n X a D Y) :
    ∃ ψ : Time → State (Fibre n X a), Continuous ψ ∧
      ψ 0 = ket (Y 0) ∧ ψ 1 = ket (Y 1) ∧
      (∀ t, ‖ψ t‖ = 1 ∧ inner ℂ (ket (Y 0)) (ψ t) = Real.cos (t.val * (Real.pi / 2))) ∧
      ∀ (f : (M → R q) → ℂ), Reading n a f →
        ∀ A : State (Fibre n X a) →L[ℂ] State (Fibre n X a),
          (∀ y, A (ket y) = f y.val • ket y) → ∀ t, inner ℂ (ψ t) (A (ψ t)) = f X := by
  let v := ket (Y 0)
  let w := ket (Y 1)
  have hv : ‖v‖ = 1 := h.ortho.norm_eq_one 0
  have hw : ‖w‖ = 1 := h.ortho.norm_eq_one 1
  have ho : inner ℂ v w = 0 := h.ortho.inner_eq_zero zero_ne_one
  let θ := fun t : Time => t.val * (Real.pi / 2)
  let ψ := fun t : Time => (Real.cos (θ t) : ℂ) • v + (Real.sin (θ t) : ℂ) • w
  have hn (t : Time) : ‖ψ t‖ = 1 := by
    have hz : inner ℂ ((Real.cos (θ t) : ℂ) • v) ((Real.sin (θ t) : ℂ) • w) = 0 := by
      simp [inner_smul_left, inner_smul_right, ho]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold ψ
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hz]
    simp only [norm_smul, hv, hw, mul_one, ← sq, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.cos_sq_add_sin_sq, one_pow]
  refine ⟨ψ, ?_, ?_, ?_, fun t => ⟨hn t, ?_⟩, ?_⟩
  · unfold ψ θ
    fun_prop
  · simp [ψ, θ, v]
  · simp [ψ, θ, w]
  · change inner ℂ v (ψ t) = _
    simp [ψ, inner_add_right, inner_smul_right, ho, inner_self_eq_norm_sq_to_K, hv, θ]
  intro f hf A ha t
  rw [reading_scalar hf ha, inner_smul_right, inner_self_eq_norm_sq_to_K, hn]
  simp

variable [T2Space M] [Nontrivial M]

theorem incompatible (h : ScalarSectors n X) (hc : LocalCodes n X) : False := by
  obtain ⟨a, p, hap⟩ := exists_pair_ne M
  obtain ⟨Y, hy⟩ := hc a {a}ᶜ isClosed_singleton.isOpen_compl ⟨p, hap.symm⟩ (by simp)
  have he : Y 0 ≠ Y 1 := by
    intro e
    apply zero_ne_one (hy.separate 0 1 _)
    rw [e]
    exact ⟨1, 0, by simp, fun z => by simp⟩
  exact nonscalar he (h a _)

variable [ConnectedSpace M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, R n) ∞ M]

theorem dichotomy (hn : 0 < n) (hp : 0 < q) (hne : q ≠ slots n)
    (hi : ∃ X : M → R q, Immersion n X) :
    (Typically n (ScalarSectors (M := M) (q := q) n) ↔ q < slots n) ∧
    (Typically n (LocalCodes (M := M) (q := q) n) ↔ slots n < q) := by
  have low : Typically n (ScalarSectors (M := M) (q := q) n) ↔ q < slots n := by
    rw [← (Unification.dichotomy hn hp hne hi).1]
    constructor
    · rintro ⟨U, hU, h⟩
      exact ⟨U, hU, fun X hx => (scalarSectors_iff (hU.1 X hx).1).mp (h X hx)⟩
    rintro ⟨U, hU, h⟩
    exact ⟨U, hU, fun X hx => (scalarSectors_iff (hU.1 X hx).1).mpr (h X hx)⟩
  refine ⟨low, ?_, ?_⟩
  · intro h
    by_contra ht
    exact clash (low.mpr (by omega)) h hi (fun _ => incompatible)
  intro h
  obtain ⟨U, hU, hu⟩ := (Freedom.multiplicity hn hne hi).2.mpr h
  exact ⟨U, hU, fun X hx => localCodes_of_many (hu X hx)⟩

end Gromov.Quantum.Fibres
end
