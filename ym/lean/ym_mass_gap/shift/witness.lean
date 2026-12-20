module

public import ym_mass_gap.shift.generic

/-!
# An explicit nonsingular test field

We only use tangency to three generators at the identity. On a
four-dimensional torus the link velocities that realize the prescribed
curvature need just two of those generators per edge. A single patch
works at every side length greater than one.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
open MeasureTheory Filter Topology Set Module

namespace YMMassGap.Shift.Curl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem test_exists {α : Type*} [FiniteDimensional ℝ V]
    {l : Filter α} [l.NeBot] (A : α → V →ₗ[ℝ] V) (w : α → ℝ)
    (L : V →ₗ[ℝ] V) (inj : Function.Injective L)
    (h : ∀ v, Tendsto (fun a => w a • A a v) l (𝓝 (L v))) :
    ∃ a, Function.Injective (A a) := by
  let b := finBasis ℝ V
  let M := LinearMap.toMatrix b b
  have ht : Tendsto (fun a => M (w a • A a)) l (𝓝 (M L)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simpa only [M, LinearMap.toMatrix_apply, LinearMap.smul_apply, Basis.coord_apply,
      Function.comp_def] using
        ((b.coord i).continuous_of_finiteDimensional.tendsto _).comp (h (b j))
  have hd : (M L).det ≠ 0 := by
    rw [LinearMap.det_toMatrix, ← isUnit_iff_ne_zero,
        ← LinearMap.isUnit_iff_isUnit_det, LinearMap.isUnit_iff_ker_eq_bot,
        LinearMap.ker_eq_bot]
    exact inj
  have hc : Continuous (fun m : Matrix _ _ ℝ => m.det) :=
    (continuous_id' (X := Matrix (Fin (finrank ℝ V)) (Fin (finrank ℝ V)) ℝ)).matrix_det
  obtain ⟨a, ha⟩ := (((hc.tendsto (M L)).comp ht).eventually_ne hd).exists
  change (M _).det ≠ 0 at ha
  rw [LinearMap.det_toMatrix, LinearMap.det_smul] at ha
  refine ⟨a, ?_⟩
  rw [← LinearMap.ker_eq_bot, ← LinearMap.isUnit_iff_ker_eq_bot,
    LinearMap.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact right_ne_zero_of_mul ha

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  (ρ : K → V →ₗ[ℝ] V)

/-- A tangent direction in a group representation. Only positive
parameters are needed. -/
def Tangent (P : V →ₗ[ℝ] V) : Prop :=
  ∃ E : ℝ → K, Tendsto E (𝓝[>] 0) (𝓝 1) ∧ ∀ v, Tendsto
    (fun t => t⁻¹ • (ρ (E t) v - v)) (𝓝[>] 0) (𝓝 (P v))

structure Action : Prop where
  unit : ∀ v, ρ 1 v = v
  mul : ∀ a b v, ρ (a * b) v = ρ a (ρ b v)
  cont : Continuous (fun p : K × V => ρ p.1 p.2)

variable {ρ}

theorem Tangent.add {P Q : V →ₗ[ℝ] V} (hp : Tangent ρ P) (hq : Tangent ρ Q)
    (h : Action ρ) : Tangent ρ (P + Q) := by
  obtain ⟨F, hf, hf'⟩ := hp
  obtain ⟨H, hg, hg'⟩ := hq
  refine ⟨fun t => F t * H t, by simpa using hf.mul hg, fun v => ?_⟩
  have ht := (h.cont.tendsto (1, Q v)).comp (hf.prodMk_nhds (hg' v))
  simp only [Function.comp_def, h.unit] at ht
  have ha := (hf' v).add ht
  simp only [map_smul, map_sub, smul_sub] at ha
  simp only [LinearMap.add_apply, h.mul, smul_sub]
  exact ha.congr' (Eventually.of_forall fun _ => by abel)

omit [IsTopologicalGroup K] in
theorem Tangent.orZero {P : V →ₗ[ℝ] V} (hp : Tangent ρ P) (h : Action ρ)
    (p : Prop) [Decidable p] : Tangent ρ (if p then P else 0) := by
  split
  · exact hp
  · exact ⟨fun _ => 1, tendsto_const_nhds, fun v => by simp [h.unit]⟩

variable {D : Type*} [AddCommGroup D] (d : D)

abbrev Sites (D : Type*) := Axis → D
abbrev Links (D K : Type*) := Axis → Sites D → K

def step (i : Axis) : Sites D := Pi.single i d

def links (ρ : K → V →ₗ[ℝ] V) (a : Links D K) (i : Axis) (x : Sites D) := ρ (a i x)

section Directions
open Classical

variable (P Q R : V →ₗ[ℝ] V) (z : Sites D)

private def velocity (j : Axis) (x : Sites D) : V →ₗ[ℝ] V :=
  if j = 0 then 0 else
  if j = 1 then (if x 0 = z 0 then P else 0) + (if x 3 = z 3 then Q else 0) else
  if j = 2 then (if x 0 = z 0 then Q else 0) + (if x 1 = z 1 then R else 0) else
                (if x 0 = z 0 then R else 0) + (if x 2 = z 2 then P else 0)

omit [AddCommGroup D] in
private theorem tangent_velocity (h : Action ρ)
    (hp : Tangent ρ P) (hq : Tangent ρ Q) (hr : Tangent ρ R) (j : Axis) (x : Sites D) :
    Tangent ρ (velocity P Q R z j x) := by
  unfold velocity
  split
  · simpa using hp.orZero h False
  split
  · exact (hp.orZero h _).add (hq.orZero h _) h
  split
  · exact (hq.orZero h _).add (hr.orZero h _) h
  · exact (hr.orZero h _).add (hp.orZero h _) h

private def bend (i j : Axis) (x : Sites D) (v : V) :=
   (velocity P Q R z i x + velocity P Q R z j (x + step d i)) v -
   (velocity P Q R z j x + velocity P Q R z i (x + step d j)) v

private def triple (i j k : Axis) (a b c : V) :=
  let x := base (step d) z i j k
  bend d P Q R z i j x c - bend d P Q R z i k x b + bend d P Q R z j k x a

private def model : Four V →ₗ[ℝ] Four V where
  toFun := fun a => -spin P.toAddMonoidHom Q.toAddMonoidHom R.toAddMonoidHom a
  map_add' a b := by
    rw [← neg_add, neg_inj]
    simp only [spin, Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq]
    exact ⟨by abel, by abel, by abel, by abel⟩
  map_smul' c a := by
    simp only [spin, LinearMap.toAddMonoidHom_coe, Prod.smul_fst, Prod.smul_snd,
      map_smul, RingHom.id_apply, Prod.smul_mk, smul_sub, smul_add, smul_neg]

private theorem model_eq (hd : d ≠ 0) (v : Four V) :
    model P Q R v =
    (triple d P Q R z 1 2 3 v.2.1 v.2.2.1 v.2.2.2,
     -triple d P Q R z 0 2 3 v.1 v.2.2.1 v.2.2.2,
     triple d P Q R z 0 1 3 v.1 v.2.1 v.2.2.2,
     -triple d P Q R z 0 1 2 v.1 v.2.1 v.2.2.1) := by
  simp +decide [model, spin, triple, bend, velocity, base, step, hd,
    sub_eq_self]
  repeat' apply And.intro
  all_goals abel

omit [IsTopologicalGroup K] in
private theorem bend_limit (h : Action ρ) (E : Axis → Sites D → ℝ → K)
    (he : ∀ i x, Tendsto (E i x) (𝓝[>] 0) (𝓝 1))
    (hv : ∀ i x v, Tendsto (fun t => t⁻¹ • (ρ (E i x t) v - v))
                    (𝓝[>] 0) (𝓝 (velocity P Q R z i x v)))
    (i j : Axis) (x : Sites D) (v : V) :
    Tendsto (fun t => t⁻¹ • turn (step d) (field (links ρ) (fun k y => E k y t)) i j x v)
      (𝓝[>] 0) (𝓝 (bend d P Q R z i j x v)) := by
  have two (a b : Axis) :
      Tendsto (fun t => t⁻¹ • (ρ (E a x t) (ρ (E b (x + step d a) t) v) - v))
        (𝓝[>] 0) (𝓝 ((velocity P Q R z a x + velocity P Q R z b (x + step d a)) v)) := by
    have ht := (h.cont.tendsto (1, velocity P Q R z b (x + step d a) v)).comp
      ((he a x).prodMk_nhds (hv b (x + step d a) v))
    simp only [Function.comp_def, h.unit] at ht
    have ha := (hv a x v).add ht
    simp only [map_smul, map_sub, smul_sub] at ha
    simp only [LinearMap.add_apply, smul_sub]
    exact ha.congr' (Eventually.of_forall fun _ => by abel)
  simpa only [bend, turn, field, links, LinearMap.toAddMonoidHom_coe, ← smul_sub,
    sub_sub_sub_cancel_right] using (two i j).sub (two j i)

theorem witness (hd : d ≠ 0) (h : Action ρ) (hp : Tangent ρ P) (hq : Tangent ρ Q)
    (hr : Tangent ρ R) [FiniteDimensional ℝ V]
    (inj : Function.Injective (spin P.toAddMonoidHom Q.toAddMonoidHom R.toAddMonoidHom)) :
    ∃ g : Links D K, Function.Injective (block (step d) (field (links ρ) g) z) := by
  choose E he hv using tangent_velocity P Q R z h hp hq hr
  let a (t : ℝ) : Links D K := fun i x => E i x t
  have hlim (v : Four V) : Tendsto (fun t => t⁻¹ • test (step d) (links ρ) z (a t) v)
      (𝓝[>] 0) (𝓝 (model P Q R v)) := by
    have ht := bend_limit d P Q R z h E he hv
    have tr (i j k : Axis) (x y w : V) : Tendsto
        (fun t => t⁻¹ • row (step d) (field (links ρ) (a t)) z i j k x y w)
        (𝓝[>] 0) (𝓝 (triple d P Q R z i j k x y w)) := by
      let p := base (step d) z i j k
      simpa only [a, row, triple, smul_add, smul_sub, p] using
        ((ht i j p w).sub (ht i k p y)).add (ht j k p x)
    rw [model_eq d P Q R z hd]
    simp only [test, LinearMap.coe_mk, AddHom.coe_mk, block, Prod.smul_mk, smul_neg]
    exact (tr _ _ _ _ _ _).prodMk_nhds ((tr _ _ _ _ _ _).neg.prodMk_nhds
        ((tr _ _ _ _ _ _).prodMk_nhds (tr _ _ _ _ _ _).neg))
  have hinj : Function.Injective (model P Q R) := fun _ _ heq => inj (neg_injective heq)
  obtain ⟨t, ht⟩ := test_exists (fun t => test (step d) (links ρ) z (a t))
    (fun t : ℝ => t⁻¹) _ hinj hlim
  exact ⟨a t, ht⟩

end Directions

section Ensemble

open scoped InnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [CompactSpace K] [PreconnectedSpace K] [MeasurableSpace K] [BorelSpace K]
  [SecondCountableTopology K] [Finite D]

/-- Every law with a density on the full torus has injective covariant
curl almost surely when the orthogonal action has a compact triple with
zero common fixed space in its tangent directions. -/
theorem almost_sure (hd : d ≠ 0)
    (μ : Measure (Links D K)) [IsFiniteMeasure μ] [μ.IsMulLeftInvariant] [μ.OuterRegular]
    {ν : Measure (Links D K)} (hν : ν ≪ μ)
    (σ : K → W →ₗ[ℝ] W) (h : Action σ)
    (P Q R : W →ₗ[ℝ] W) (p : Tangent σ P) (q : Tangent σ Q) (r : Tangent σ R)
    (pq : ∀ v, P (Q v) = Q (P v) + R v)
    (qr : ∀ v, Q (R v) = R (Q v) + P v)
    (rp : ∀ v, R (P v) = P (R v) + Q v)
    (hp : ∀ u v, ⟪u, P v⟫_ℝ = -⟪P u, v⟫_ℝ)
    (hq : ∀ u v, ⟪u, Q v⟫_ℝ = -⟪Q u, v⟫_ℝ)
    (hr : ∀ u v, ⟪u, R v⟫_ℝ = -⟪R u, v⟫_ℝ)
    (cent : ∀ u, P u = 0 → Q u = 0 → R u = 0 → u = 0) :
    ∀ᵐ g ∂ν, Function.Injective (curl (step d) (field (links σ) g)) := by
  refine generic_curl (step d) (links σ) μ hν (fun _ _ _ _ _ => h.mul _ _ _) ?_ ?_
  · intro i x v
    have hc : Continuous (fun g : Links D K => (g i x, v)) := by fun_prop
    exact h.cont.comp hc
  · intro z
    apply witness d P Q R z hd h p q r
    exact principal P.toAddMonoidHom Q.toAddMonoidHom R.toAddMonoidHom pq qr rp hp hq hr cent

end Ensemble

end YMMassGap.Shift.Curl

