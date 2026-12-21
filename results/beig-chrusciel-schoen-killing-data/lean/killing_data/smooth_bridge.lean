module

public import killing_data.proof
public import gromov.physics.einstein.augmented.vacuum_example
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Smooth Chart-to-Jet Extraction Bridge, Genuine Non-KID Realizations, and `C³` Openness

Bridges the abstract algebraic 1-jet vacuum KID exclusion theorem (`Wave3.KID.generic`)
in `killing_data/proof.lean` to genuine smooth Riemannian 3-manifold initial data `(g, K)`
on open neighborhoods `O ⊆ ℝ³` of `0` in Riemann normal coordinates at `0`:

1. **Smooth Chart-to-Jet Extraction (`extractJet`, `extract_vacuum_jet`)**:
   Extracts `(Ric, K, ∇Ric, ∇K, ∇²K)` at `0` from smooth `(g, K)`, proves exact coordinate
   derivative formulas at `0` in normal coordinates (`g(0) = δ`, `∂g(0) = 0`), proves the
   3D Weyl-vanishing identity `R_{ljki}(0) = -curv(Ric)(k,i,j,l)`, Second Bianchi, contracted
   Bianchi, and 2-tensor Ricci identity, and shows smooth vacuum constraints through 1st
   derivative at `0` imply `Vacuum Λ (extractJet g K)`.
2. **Smooth KID PDE Bridge (`smooth_kid_implies_jet_kid`, `smooth_kid_zero_of_jet_zero`,
   `smooth_no_kid_of_score_ne_zero`)**:
   Proves that any smooth solution `(N, X)` of the KID PDE system
   `L_X g - 2 N K = 0` and `L_X K - ∇²N + N (Ric - 2 K² + (tr K) K - Λ g) = 0` on `O`
   has 1-jet `kidJetState N X` in the exact `Wave3.KID` kernel (`lie = 0` and `curl = 0`),
   and via an energy-decay Gronwall argument along segments that vanishing 1-jet at `0`
   forces `(N, X) ≡ (0, 0)` on any connected open neighborhood `O` of `0`.
3. **Genuine Smooth Non-KID Realization for Every `Λ` (`exists_smooth_no_kid_data`)**:
   Constructs an explicit globally smooth (`ContDiff ℝ ∞`), globally symmetric positive-definite
   Riemannian metric `seedMetric Λ` and symmetric 2-tensor `seedK` on `ℝ³` in normal coordinates
   at `0` satisfying `extractJet (seedMetric Λ) seedK = seed Λ`, proving unconditionally that
   no nonzero smooth KID exists on any connected open neighborhood of `0`.
4. **`C³` Openness (`smooth_vacuum_perturbation_no_kid`)**:
   Proves that around any smooth normal-coordinate datum `(g, K)` with `score Λ (extractJet g K) ≠ 0`
   (including `(seedMetric Λ, seedK)`), every sufficiently `C³`-close smooth normal-coordinate
   datum `(g', K')` admits no smooth KID with nonzero 1-jet at `0` (and no nonzero smooth KID
   at all on any connected open neighborhood of `0`).
5. **Direct Bridge to Exact Vacuum Family `(vacMetric3, vacK3 t)`**:
   Connects the repo's exact smooth `Λ = 0` vacuum family on `vacPatch3 = {x | x₀ > -1}`
   directly into `Wave3.KID`, proving `Vacuum 0 (extractJet vacMetric3 (vacK3 t))`,
   `score 0 (extractJet vacMetric3 (vacK3 t)) ≠ 0` for all `t ≠ 0`, and absence of nonzero
   smooth KIDs for `(vacMetric3, vacK3 t)` and all `C³`-close perturbations.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace Wave3.KID

open Filter Topology Set Metric
open scoped ContDiff BigOperators Matrix
open Gromov.Physics

/-! ### 1. Basic Helpers & Normal Coordinates at `0` -/

lemma matOne_eq_δ (i j : I) : matOne 3 i j = δ i j := by
  simp [matOne, Matrix.one_apply, δ]

/-- Normal coordinates at `0`: `g(0) = δ` and `∂_a g_{ij}(0) = 0`. -/
def NormalAtZero (g : Vec 3 → SMat 3) : Prop :=
  (∀ i j, g 0 i j = δ i j) ∧ (∀ a i j, pderiv a (fun y => g y i j) 0 = 0)

/-- Smooth initial data `(g, K)` on an open neighborhood `O ⊆ ℝ³` of `0`. -/
def SmoothDataOn (O : Set (Vec 3)) (g K : Vec 3 → SMat 3) : Prop :=
  IsOpen O ∧ (0 : Vec 3) ∈ O ∧
    ∀ x ∈ O, IsMetricAt g x ∧ ContDiffAt ℝ ∞ K x ∧ IsSymm (K x)

lemma SmoothDataOn.metricAt {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (h : SmoothDataOn O g K) {x : Vec 3} (hx : x ∈ O) : IsMetricAt g x :=
  (h.2.2 x hx).1

lemma SmoothDataOn.kSmoothAt {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (h : SmoothDataOn O g K) {x : Vec 3} (hx : x ∈ O) : ContDiffAt ℝ ∞ K x :=
  (h.2.2 x hx).2.1

lemma SmoothDataOn.kSymm {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (h : SmoothDataOn O g K) {x : Vec 3} (hx : x ∈ O) : IsSymm (K x) :=
  (h.2.2 x hx).2.2

lemma SmoothDataOn.kSymm_ev {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (h : SmoothDataOn O g K) {x : Vec 3} (hx : x ∈ O) : ∀ᶠ y in 𝓝 x, IsSymm (K y) :=
  Filter.eventually_of_mem (h.1.mem_nhds hx) fun _ hy => h.kSymm hy

lemma SmoothDataOn.gSymm_ev {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (h : SmoothDataOn O g K) {x : Vec 3} (hx : x ∈ O) : ∀ᶠ y in 𝓝 x, IsSymm (g y) :=
  (h.metricAt hx).2.mono fun _ hy => hy.1

private lemma eventually_differentiableAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec 3 → F} {x : Vec 3} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ f z :=
  ((hf.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono fun _ hz =>
    hz.differentiableAt (by simp)

private lemma eventually_contDiffAt_two {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec 3 → F} {x : Vec 3} (hf : ContDiffAt ℝ ∞ f x) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 f z :=
  (hf.of_le (by simp : (2 : WithTop ℕ∞) ≤ ∞)).eventually (by simp)

private lemma pderiv_contDiffAt_one {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec 3 → F} {x : Vec 3} (i : I) (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (pderiv i f) x :=
  (((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by simp))

/-- Extract the 1-jet covariant tensor package `(Ric, K, ∇Ric, ∇K, ∇²K)` at `0`. -/
def extractJet (g K : Vec 3 → SMat 3) : Data :=
  (ricci g 0,
   K 0,
   fun a i j => covDerivMat g (ricci g) 0 a i j,
   fun a i j => covDerivMat g K 0 a i j,
   fun a b i j => covDeriv3 g (covDerivMat g K) 0 a b i j)

private lemma pderiv_zero_of_eq_zero_nhds {f : Vec 3 → ℝ} {x : Vec 3} (a : I)
    (hf : f =ᶠ[𝓝 x] 0) : pderiv a f x = 0 := by
  have h0 : pderiv a (fun _ : Vec 3 => (0 : ℝ)) x = 0 := pderiv_const a 0 x
  exact (pderiv_congr a hf).trans h0

private lemma pderiv_sum_fin3 {f : I → Vec 3 → ℝ} {x : Vec 3} (a : I)
    (hf : ∀ i : I, DifferentiableAt ℝ (f i) x) :
    pderiv a (fun y => ∑ i : I, f i y) x = ∑ i : I, pderiv a (f i) x :=
  pderiv_sum Finset.univ a fun i _ => hf i

private lemma pderiv_mul_at_zero_of_zero {f h : Vec 3 → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hh : DifferentiableAt ℝ h 0)
    (h0 : h 0 = 0) (a : I) :
    pderiv a (fun y => f y * h y) 0 = f 0 * pderiv a h 0 := by
  rw [pderiv_mul a hf hh, h0, mul_zero, zero_add]

private lemma pderiv2_mul_at_zero_of_zero {f h : Vec 3 → ℝ}
    (hf : ContDiffAt ℝ ∞ f 0) (hh : ContDiffAt ℝ ∞ h 0)
    (h0 : h 0 = 0) (hfa : ∀ k, pderiv k f 0 = 0) (c a : I) :
    pderiv c (fun z => pderiv a (fun y => f y * h y) z) 0 =
      f 0 * pderiv c (fun z => pderiv a h z) 0 := by
  have hev : (fun z => pderiv a (fun y => f y * h y) z) =ᶠ[𝓝 (0 : Vec 3)]
      fun z => pderiv a f z * h z + f z * pderiv a h z := by
    filter_upwards [eventually_differentiableAt hf, eventually_differentiableAt hh] with z hfz hhz
    exact pderiv_mul a hfz hhz
  rw [pderiv_congr c hev]
  have hdf : ContDiffAt ℝ ∞ (pderiv a f) 0 := pderiv_contDiffAt a hf
  have hdh : ContDiffAt ℝ ∞ (pderiv a h) 0 := pderiv_contDiffAt a hh
  rw [pderiv_add c ((hdf.differentiableAt (by simp)).fun_mul (hh.differentiableAt (by simp)))
        ((hf.differentiableAt (by simp)).fun_mul (hdh.differentiableAt (by simp))),
      pderiv_mul c (hdf.differentiableAt (by simp)) (hh.differentiableAt (by simp)),
      pderiv_mul c (hf.differentiableAt (by simp)) (hdh.differentiableAt (by simp)),
      h0, hfa a, hfa c]
  ring

private lemma pderiv_prod_zero_at_zero {f h : Vec 3 → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hh : DifferentiableAt ℝ h 0)
    (hf0 : f 0 = 0) (hh0 : h 0 = 0) (a : I) :
    pderiv a (fun y => f y * h y) 0 = 0 := by
  rw [pderiv_mul a hf hh, hf0, hh0]; ring

/-! #### Normal-coordinate identities at `0` -/

lemma invMetric_at_zero_normal {g : Vec 3 → SMat 3} (hn : NormalAtZero g) (i j : I) :
    invMetric g 0 i j = δ i j := by
  have hg0 : toMat (g 0) = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext a b; rw [toMat_apply, hn.1 a b, Matrix.one_apply, δ]
  have hinv : (toMat (g 0))⁻¹ = (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
    Matrix.inv_eq_right_inv (by rw [hg0, mul_one])
  change (toMat (g 0))⁻¹ i j = δ i j
  rw [hinv, Matrix.one_apply, δ]

lemma christoffel_at_zero_normal {g : Vec 3 → SMat 3} (hn : NormalAtZero g) (l i j : I) :
    christoffel g 0 l i j = 0 := by
  unfold christoffel
  simp [hn.2]

lemma pderiv_invMetric_at_zero_normal {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (a i j : I) :
    pderiv a (fun y => invMetric g y i j) 0 = 0 := by
  rw [pderiv_invMetric_christoffel hg a i j]
  simp [christoffel_at_zero_normal hn]

lemma pderiv_christoffel_at_zero_normal {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (a l i j : I) :
    pderiv a (fun y => christoffel g y l i j) 0 =
      (1 / 2 : ℝ) * (pderiv a (pderiv i (fun y => g y j l)) 0 +
        pderiv a (pderiv j (fun y => g y i l)) 0 -
        pderiv a (pderiv l (fun y => g y i j)) 0) := by
  have hinv_d : ∀ m, DifferentiableAt ℝ (fun y => invMetric g y l m) 0 := fun m =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) l) m).differentiableAt (by simp)
  have hdg_d : ∀ k p q, DifferentiableAt ℝ (fun y => pderiv k (fun z => g z p q) y) 0 :=
    fun k p q => (pderiv_entry_contDiffAt hg.contDiffAt k p q).differentiableAt (by simp)
  unfold christoffel
  rw [pderiv_const_mul a (1 / 2) (DifferentiableAt.fun_sum fun m _ =>
        (hinv_d m).fun_mul (((hdg_d i j m).fun_add (hdg_d j i m)).fun_sub (hdg_d m i j))),
      pderiv_sum_fin3 a fun m =>
        (hinv_d m).fun_mul (((hdg_d i j m).fun_add (hdg_d j i m)).fun_sub (hdg_d m i j))]
  congr 1
  have hterm : ∀ m : I,
      pderiv a (fun y => invMetric g y l m *
        (pderiv i (fun z => g z j m) y + pderiv j (fun z => g z i m) y -
          pderiv m (fun z => g z i j) y)) 0 =
      δ l m * (pderiv a (pderiv i (fun z => g z j m)) 0 +
        pderiv a (pderiv j (fun z => g z i m)) 0 -
        pderiv a (pderiv m (fun z => g z i j)) 0) := by
    intro m
    rw [pderiv_mul_at_zero_of_zero (hinv_d m)
          (((hdg_d i j m).fun_add (hdg_d j i m)).fun_sub (hdg_d m i j))
          (by simp [hn.2]),
        invMetric_at_zero_normal hn l m,
        pderiv_sub a ((hdg_d i j m).fun_add (hdg_d j i m)) (hdg_d m i j),
        pderiv_add a (hdg_d i j m) (hdg_d j i m)]
  simp only [hterm, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma pderiv2_christoffel_at_zero_normal {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (c a l i j : I) :
    pderiv c (fun z => pderiv a (fun y => christoffel g y l i j) z) 0 =
      (1 / 2 : ℝ) * (pderiv c (pderiv a (pderiv i (fun y => g y j l))) 0 +
        pderiv c (pderiv a (pderiv j (fun y => g y i l))) 0 -
        pderiv c (pderiv a (pderiv l (fun y => g y i j))) 0) := by
  have hinv_cd : ∀ m, ContDiffAt ℝ ∞ (fun y => invMetric g y l m) 0 := fun m =>
    contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) l) m
  have hdg_cd : ∀ k p q, ContDiffAt ℝ ∞ (fun y => pderiv k (fun z => g z p q) y) 0 :=
    fun k p q => pderiv_entry_contDiffAt hg.contDiffAt k p q
  let D : I → Vec 3 → ℝ := fun m y =>
    pderiv i (fun z => g z j m) y + pderiv j (fun z => g z i m) y -
      pderiv m (fun z => g z i j) y
  have hD_cd : ∀ m, ContDiffAt ℝ ∞ (D m) 0 := fun m =>
    ((hdg_cd i j m).add (hdg_cd j i m)).sub (hdg_cd m i j)
  have hev : (fun z => pderiv a (fun y => christoffel g y l i j) z) =ᶠ[𝓝 (0 : Vec 3)]
      fun z => (1 / 2 : ℝ) * ∑ m : I, pderiv a (fun y => invMetric g y l m * D m y) z := by
    filter_upwards [hg.eventually] with z hz
    have hi : ∀ m, DifferentiableAt ℝ (fun y => invMetric g y l m) z := fun m =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hz) l) m).differentiableAt (by simp)
    have hd : ∀ m, DifferentiableAt ℝ (D m) z := fun m =>
      (((pderiv_entry_contDiffAt hz.contDiffAt i j m).add
        (pderiv_entry_contDiffAt hz.contDiffAt j i m)).sub
        (pderiv_entry_contDiffAt hz.contDiffAt m i j)).differentiableAt (by simp)
    unfold christoffel
    rw [pderiv_const_mul a (1 / 2) (DifferentiableAt.fun_sum fun m _ => (hi m).fun_mul (hd m)),
        pderiv_sum_fin3 a fun m => (hi m).fun_mul (hd m)]
  rw [pderiv_congr c hev,
      pderiv_const_mul c (1 / 2) (DifferentiableAt.fun_sum fun m _ =>
        (pderiv_contDiffAt a ((hinv_cd m).mul (hD_cd m))).differentiableAt (by simp)),
      pderiv_sum_fin3 c fun m =>
        (pderiv_contDiffAt a ((hinv_cd m).mul (hD_cd m))).differentiableAt (by simp)]
  congr 1
  have hterm : ∀ m : I,
      pderiv c (fun z => pderiv a (fun y => invMetric g y l m * D m y) z) 0 =
        δ l m * (pderiv c (pderiv a (pderiv i (fun y => g y j m))) 0 +
          pderiv c (pderiv a (pderiv j (fun y => g y i m))) 0 -
          pderiv c (pderiv a (pderiv m (fun y => g y i j))) 0) := by
    intro m
    rw [pderiv2_mul_at_zero_of_zero (hinv_cd m) (hD_cd m) (by simp [D, hn.2])
          (fun k => pderiv_invMetric_at_zero_normal hg hn k l m) c a,
        invMetric_at_zero_normal hn l m]
    congr 1
    have hda_ev : pderiv a (D m) =ᶠ[𝓝 (0 : Vec 3)] fun z =>
        pderiv a (pderiv i (fun y => g y j m)) z +
          pderiv a (pderiv j (fun y => g y i m)) z -
          pderiv a (pderiv m (fun y => g y i j)) z := by
      filter_upwards [eventually_differentiableAt (hdg_cd i j m),
        eventually_differentiableAt (hdg_cd j i m),
        eventually_differentiableAt (hdg_cd m i j)] with z h1 h2 h3
      exact (pderiv_sub a (h1.fun_add h2) h3).trans (by rw [pderiv_add a h1 h2])
    rw [pderiv_congr c hda_ev,
        pderiv_sub c (((pderiv_contDiffAt a (hdg_cd i j m)).differentiableAt (by simp)).fun_add
          ((pderiv_contDiffAt a (hdg_cd j i m)).differentiableAt (by simp)))
          ((pderiv_contDiffAt a (hdg_cd m i j)).differentiableAt (by simp)),
        pderiv_add c ((pderiv_contDiffAt a (hdg_cd i j m)).differentiableAt (by simp))
          ((pderiv_contDiffAt a (hdg_cd j i m)).differentiableAt (by simp))]
  simp only [hterm, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma riemann_at_zero_normal {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (l j k i : I) :
    riemann g 0 l j k i =
      (1 / 2 : ℝ) * (pderiv k (pderiv j (fun y => g y i l)) 0 -
        pderiv k (pderiv l (fun y => g y i j)) 0 -
        pderiv i (pderiv j (fun y => g y k l)) 0 +
        pderiv i (pderiv l (fun y => g y k j)) 0) := by
  have hg_cd : ∀ p q, ContDiffAt ℝ ∞ (fun y => g y p q) 0 := fun p q =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt p) q
  unfold riemann
  simp only [christoffel_at_zero_normal hn, mul_zero, sub_self, Finset.sum_const_zero, add_zero]
  rw [pderiv_christoffel_at_zero_normal hg hn k l i j,
      pderiv_christoffel_at_zero_normal hg hn i l k j,
      pderiv_comm k i (hg_cd j l)]
  ring

lemma pderiv_riemann_at_zero_normal {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (c l j k i : I) :
    pderiv c (fun y => riemann g y l j k i) 0 =
      (1 / 2 : ℝ) * (pderiv c (pderiv k (pderiv j (fun y => g y i l))) 0 -
        pderiv c (pderiv k (pderiv l (fun y => g y i j))) 0 -
        pderiv c (pderiv i (pderiv j (fun y => g y k l))) 0 +
        pderiv c (pderiv i (pderiv l (fun y => g y k j))) 0) := by
  have hG_cd : ∀ a p q, ContDiffAt ℝ ∞ (fun y => christoffel g y a p q) 0 :=
    christoffel_contDiffAt hg
  unfold riemann
  rw [pderiv_add c
        (((pderiv_contDiffAt k (hG_cd l i j)).differentiableAt (by simp)).fun_sub
          ((pderiv_contDiffAt i (hG_cd l k j)).differentiableAt (by simp)))
        (DifferentiableAt.fun_sum fun m _ =>
          (((hG_cd l k m).differentiableAt (by simp)).fun_mul ((hG_cd m i j).differentiableAt (by simp))).fun_sub
          (((hG_cd l i m).differentiableAt (by simp)).fun_mul ((hG_cd m k j).differentiableAt (by simp)))),
      pderiv_sub c ((pderiv_contDiffAt k (hG_cd l i j)).differentiableAt (by simp))
        ((pderiv_contDiffAt i (hG_cd l k j)).differentiableAt (by simp)),
      pderiv_sum_fin3 c fun m =>
        (((hG_cd l k m).differentiableAt (by simp)).fun_mul ((hG_cd m i j).differentiableAt (by simp))).fun_sub
        (((hG_cd l i m).differentiableAt (by simp)).fun_mul ((hG_cd m k j).differentiableAt (by simp)))]
  have hquad : ∀ m : I,
      pderiv c (fun y => christoffel g y l k m * christoffel g y m i j -
        christoffel g y l i m * christoffel g y m k j) 0 = 0 := fun m => by
    rw [pderiv_sub c (((hG_cd l k m).differentiableAt (by simp)).fun_mul ((hG_cd m i j).differentiableAt (by simp)))
          (((hG_cd l i m).differentiableAt (by simp)).fun_mul ((hG_cd m k j).differentiableAt (by simp))),
        pderiv_prod_zero_at_zero ((hG_cd l k m).differentiableAt (by simp)) ((hG_cd m i j).differentiableAt (by simp))
          (christoffel_at_zero_normal hn l k m) (christoffel_at_zero_normal hn m i j),
        pderiv_prod_zero_at_zero ((hG_cd l i m).differentiableAt (by simp)) ((hG_cd m k j).differentiableAt (by simp))
          (christoffel_at_zero_normal hn l i m) (christoffel_at_zero_normal hn m k j),
        sub_self]
  simp_rw [hquad, Finset.sum_const_zero, add_zero]
  rw [pderiv2_christoffel_at_zero_normal hg hn c k l i j,
      pderiv2_christoffel_at_zero_normal hg hn c i l k j]
  have hcomm : pderiv c (pderiv k (pderiv i (fun y => g y j l))) 0 =
      pderiv c (pderiv i (pderiv k (fun y => g y j l))) 0 := by
    apply pderiv_congr c
    filter_upwards [hg.1] with z hz
    exact pderiv_comm k i (contDiffAt_pi.mp (contDiffAt_pi.mp hz j) l)
  rw [hcomm]
  ring

lemma riemann_symm_pair_at_zero {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (l j k i : I) :
    riemann g 0 l j k i = riemann g 0 k i l j := by
  have hs_ev : ∀ᶠ y in 𝓝 (0 : Vec 3), IsSymm (g y) := hg.2.mono fun _ h => h.1
  have hg_cd : ∀ p q, ContDiffAt ℝ ∞ (fun y => g y p q) 0 := fun p q =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt p) q
  have hsym2 : ∀ a b p q, pderiv a (pderiv b (fun y => g y p q)) 0 =
      pderiv b (pderiv a (fun y => g y q p)) 0 := fun a b p q => by
    rw [pderiv_comm a b (hg_cd p q)]
    apply pderiv_congr b
    filter_upwards [eventually_eventually_nhds.mpr hs_ev] with z hz
    exact pderiv_congr a (hz.mono fun y hy => hy p q)
  rw [riemann_at_zero_normal hg hn l j k i, riemann_at_zero_normal hg hn k i l j,
      hsym2 k j i l, hsym2 k l i j, hsym2 i j k l, hsym2 i l k j]
  ring

lemma riemann_antisymm_first_at_zero {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (l j k i : I) :
    riemann g 0 l j k i = -riemann g 0 j l k i := by
  rw [riemann_symm_pair_at_zero hg hn l j k i, riemann_antisymm g 0 k i l j,
      ← riemann_symm_pair_at_zero hg hn j l k i]

/-- Dimension-3 Weyl-vanishing formula: in normal coordinates at `0`,
`R_{ljki}(0) = -curv(Ric(0)) k i j l`. -/
theorem riemann_eq_neg_curv_at_zero {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (l j k i : I) :
    riemann g 0 l j k i = -curv (ricci g 0) k i j l := by
  let R4 : I → I → I → I → ℝ := riemann g 0
  let Ric : S := ricci g 0
  have hRic_sym : ∀ a b, Ric a b = Ric b a := ricci_symm hg
  let D : I → I → I → I → ℝ := fun a b c d => R4 a b c d + curv Ric c d b a
  have hDa1 : ∀ a b c d, D a b c d = -D b a c d := fun a b c d => by
    dsimp only [D, R4]; rw [riemann_antisymm_first_at_zero hg hn]; unfold curv; ring
  have hDa2 : ∀ a b c d, D a b c d = -D a b d c := fun a b c d => by
    dsimp only [D, R4]; rw [riemann_antisymm g 0]; unfold curv; ring
  have hDp : ∀ a b c d, D a b c d = D c d a b := fun a b c d => by
    dsimp only [D, R4]; rw [riemann_symm_pair_at_zero hg hn]; unfold curv
    rw [δsym a c, δsym b d, δsym a d, δsym b c, hRic_sym a c, hRic_sym b d, hRic_sym a d, hRic_sym b c]
    ring
  have hDdiag1 : ∀ a c d, D a a c d = 0 := fun a c d => by linarith [hDa1 a a c d]
  have hDdiag2 : ∀ a b c, D a b c c = 0 := fun a b c => by linarith [hDa2 a b c c]
  have hDtr : ∀ a b, ∑ m : I, D m a m b = 0 := fun a b => by
    have hcurv_tr : ∑ m : I, curv Ric m b a m = -Ric a b := by
      fin_cases a <;> fin_cases b <;>
        (simp [curv, tr, δ, Fin.sum_univ_three];
         linarith only [hRic_sym 0 1, hRic_sym 0 2, hRic_sym 1 2])
    dsimp only [D]
    rw [Finset.sum_add_distrib, hcurv_tr]
    change Ric a b + -Ric a b = 0; ring
  -- Off-diagonal components vanish directly from `hDtr`:
  have h0102 : D 0 1 0 2 = 0 := by
    have h := hDtr 1 2; rw [Fin.sum_univ_three, hDdiag1 1, hDdiag2 2 1 2] at h; linarith
  have h0112 : D 0 1 1 2 = 0 := by
    have h := hDtr 0 2; rw [Fin.sum_univ_three, hDdiag1 0, hDdiag2 2 0 2] at h
    linarith [hDa1 0 1 1 2]
  have h0212 : D 0 2 1 2 = 0 := by
    have h := hDtr 0 1; rw [Fin.sum_univ_three, hDdiag1 0, hDdiag2 1 0 1] at h
    linarith [hDa1 0 2 1 2, hDa2 2 0 1 2]
  -- Diagonal components satisfy `x + y = 0, x + z = 0, y + z = 0`, hence all vanish:
  have ht0 := hDtr 0 0; rw [Fin.sum_univ_three, hDdiag1 0] at ht0
  have ht1 := hDtr 1 1; rw [Fin.sum_univ_three, hDdiag1 1] at ht1
  have ht2 := hDtr 2 2; rw [Fin.sum_univ_three, hDdiag1 2] at ht2
  have h1010 : D 1 0 1 0 = D 0 1 0 1 := by rw [hDa1 1 0 1 0, hDa2 0 1 1 0]; ring
  have h2020 : D 2 0 2 0 = D 0 2 0 2 := by rw [hDa1 2 0 2 0, hDa2 0 2 2 0]; ring
  have h2121 : D 2 1 2 1 = D 1 2 1 2 := by rw [hDa1 2 1 2 1, hDa2 1 2 2 1]; ring
  have h0101 : D 0 1 0 1 = 0 := by linarith
  have h0202 : D 0 2 0 2 = 0 := by linarith
  have h1212 : D 1 2 1 2 = 0 := by linarith
  -- Reduce any `(l, j, k, i)` to `0` by ordering each pair `(l, j)` and `(k, i)`:
  have hpair : ∀ x y : I, x < y → (x = 0 ∧ y = 1) ∨ (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 2) := by
    decide
  have hord : ∀ a b c d : I, a < b → c < d → D a b c d = 0 := by
    intro a b c d hab hcd
    rcases hpair a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hpair c d hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h0101
    · exact h0102
    · exact h0112
    · rw [hDp]; exact h0102
    · exact h0202
    · exact h0212
    · rw [hDp]; exact h0112
    · rw [hDp]; exact h0212
    · exact h1212
  have hDzero : ∀ a b c d : I, D a b c d = 0 := fun a b c d => by
    rcases lt_trichotomy a b with hab | rfl | hba
    · rcases lt_trichotomy c d with hcd | rfl | hdc
      · exact hord a b c d hab hcd
      · exact hDdiag2 a b c
      · rw [hDa2, hord a b d c hab hdc, neg_zero]
    · exact hDdiag1 a c d
    · rcases lt_trichotomy c d with hcd | rfl | hdc
      · rw [hDa1, hord b a c d hba hcd, neg_zero]
      · exact hDdiag2 a b c
      · rw [hDa1, hDa2, hord b a d c hba hdc, neg_zero, neg_zero]
  have h0 := hDzero l j k i
  dsimp only [D] at h0
  linarith

/-- Second Bianchi identity at `0` in normal coordinates. -/
theorem second_bianchi_at_zero {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (a l j k i : I) :
    pderiv a (fun y => riemann g y l j k i) 0 +
      pderiv k (fun y => riemann g y l j i a) 0 +
      pderiv i (fun y => riemann g y l j a k) 0 = 0 := by
  have hg_cd : ∀ p q, ContDiffAt ℝ ∞ (fun y => g y p q) 0 := fun p q =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt p) q
  have hcomm : ∀ u v w p q,
      pderiv u (pderiv v (pderiv w (fun y => g y p q))) 0 =
        pderiv v (pderiv u (pderiv w (fun y => g y p q))) 0 := fun u v w p q =>
    pderiv_comm u v (pderiv_contDiffAt w (hg_cd p q))
  rw [pderiv_riemann_at_zero_normal hg hn a l j k i,
      pderiv_riemann_at_zero_normal hg hn k l j i a,
      pderiv_riemann_at_zero_normal hg hn i l j a k,
      hcomm k i j a l, hcomm k i l a j, hcomm i a j k l, hcomm i a l k j,
      hcomm a k j i l, hcomm a k l i j]
  ring

lemma covDerivMat_at_zero_normal {g T : Vec 3 → SMat 3} (hn : NormalAtZero g) (a i j : I) :
    covDerivMat g T 0 a i j = pderiv a (fun y => T y i j) 0 := by
  unfold covDerivMat
  simp [christoffel_at_zero_normal hn]

lemma covDeriv3_at_zero_normal {g : Vec 3 → SMat 3} {S3 : Vec 3 → I → SMat 3}
    (hn : NormalAtZero g) (a b i j : I) :
    covDeriv3 g S3 0 a b i j = pderiv a (fun y => S3 y b i j) 0 := by
  unfold covDeriv3
  simp [christoffel_at_zero_normal hn]

lemma covDerivVec_at_zero_normal {g : Vec 3 → SMat 3} {Y : Vec 3 → Vec 3}
    (hn : NormalAtZero g) (i j : I) :
    covDerivVec g Y 0 i j = pderiv i (fun y => Y y j) 0 := by
  unfold covDerivVec
  simp [christoffel_at_zero_normal hn]

/-- Contracted differential Bianchi identity at `0` in normal coordinates:
`2 ∑_j ∇_j R_{aj} = ∇_a R`. -/
theorem contracted_bianchi_at_zero {g : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (a : I) :
    2 * (∑ j : I, covDerivMat g (ricci g) 0 j a j) =
      tr (fun i j => covDerivMat g (ricci g) 0 a i j) := by
  simp_rw [covDerivMat_at_zero_normal hn, tr]
  have hr_d : ∀ l j k i, DifferentiableAt ℝ (fun y => riemann g y l j k i) 0 :=
    fun l j k i => (riemann_contDiffAt hg l j k i).differentiableAt (by simp)
  have hric_p : ∀ c p q, pderiv c (fun y => ricci g y p q) 0 =
      ∑ k : I, pderiv c (fun y => riemann g y k p k q) 0 := fun c p q =>
    pderiv_sum_fin3 c fun k => hr_d k p k q
  simp_rw [hric_p]
  have hsum_bi : ∑ j : I, ∑ k : I,
      (pderiv a (fun y => riemann g y k j k j) 0 +
       pderiv k (fun y => riemann g y k j j a) 0 +
       pderiv j (fun y => riemann g y k j a k) 0) = 0 :=
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ =>
      second_bianchi_at_zero hg hn a k j k j
  have hanti1 : ∀ j k, pderiv k (fun y => riemann g y k j j a) 0 =
      -pderiv k (fun y => riemann g y k j a j) 0 := fun j k => by
    have hfun : (fun y => riemann g y k j j a) = fun y => -(riemann g y k j a j) :=
      funext fun y => riemann_antisymm g y k j j a
    rw [hfun, pderiv_neg]
  have hsym_ev : ∀ j k, (fun y => riemann g y k j a k) =ᶠ[𝓝 (0 : Vec 3)]
      fun y => -riemann g y k j k a := fun j k =>
    Eventually.of_forall fun y => riemann_antisymm g y k j a k
  have hanti2 : ∀ j k, pderiv j (fun y => riemann g y k j a k) 0 =
      -pderiv j (fun y => riemann g y k j k a) 0 := fun j k => by
    rw [pderiv_congr j (hsym_ev j k), pderiv_neg]
  have hric_sym_p : ∀ c p q,
      ∑ k : I, pderiv c (fun y => riemann g y k p k q) 0 =
        ∑ k : I, pderiv c (fun y => riemann g y k q k p) 0 := fun c p q => by
    rw [← hric_p c p q, ← hric_p c q p]
    exact pderiv_congr c (hg.eventually.mono fun y hy => ricci_symm hy p q)
  simp_rw [hanti1, hanti2, Finset.sum_add_distrib, Finset.sum_neg_distrib] at hsum_bi
  have hterm1 : ∑ j : I, ∑ k : I, pderiv k (fun y => riemann g y k j a j) 0 =
      ∑ j : I, ∑ k : I, pderiv j (fun y => riemann g y k a k j) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have h1 : ∀ j, pderiv k (fun y => riemann g y k j a j) 0 =
        pderiv k (fun y => riemann g y j k j a) 0 := fun j => by
      rw [pderiv_riemann_at_zero_normal hg hn k k j a j,
          pderiv_riemann_at_zero_normal hg hn k j k j a]
      ring
    simp_rw [h1]
    exact hric_sym_p k k a
  have hterm2 : ∑ j : I, ∑ k : I, pderiv j (fun y => riemann g y k j k a) 0 =
      ∑ j : I, ∑ k : I, pderiv j (fun y => riemann g y k a k j) 0 :=
    Finset.sum_congr rfl fun j _ => hric_sym_p j j a
  rw [hterm1, hterm2] at hsum_bi
  linarith

/-- Explicit formula for `∇_a ∇_b T_{ij}(0)` in normal coordinates at `0`. -/
lemma covDeriv2_mat_at_zero_normal {g T : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (hT : ContDiffAt ℝ ∞ T 0) (a b i j : I) :
    covDeriv3 g (covDerivMat g T) 0 a b i j =
      pderiv a (pderiv b (fun y => T y i j)) 0 -
        ∑ m : I, (pderiv a (fun y => christoffel g y m b i) 0 * T 0 m j +
          pderiv a (fun y => christoffel g y m b j) 0 * T 0 i m) := by
  have hT_cd : ∀ p q, ContDiffAt ℝ ∞ (fun y => T y p q) 0 := fun p q =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q
  have hG_cd : ∀ m p q, ContDiffAt ℝ ∞ (fun y => christoffel g y m p q) 0 :=
    christoffel_contDiffAt hg
  rw [covDeriv3_at_zero_normal hn]
  unfold covDerivMat
  rw [pderiv_sub a ((pderiv_contDiffAt b (hT_cd i j)).differentiableAt (by simp))
        (DifferentiableAt.fun_sum fun m _ =>
          (((hG_cd m b i).differentiableAt (by simp)).fun_mul ((hT_cd m j).differentiableAt (by simp))).fun_add
          (((hG_cd m b j).differentiableAt (by simp)).fun_mul ((hT_cd i m).differentiableAt (by simp)))),
      pderiv_sum_fin3 a fun m =>
        (((hG_cd m b i).differentiableAt (by simp)).fun_mul ((hT_cd m j).differentiableAt (by simp))).fun_add
        (((hG_cd m b j).differentiableAt (by simp)).fun_mul ((hT_cd i m).differentiableAt (by simp)))]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pderiv_add a (((hG_cd m b i).differentiableAt (by simp)).fun_mul ((hT_cd m j).differentiableAt (by simp)))
        (((hG_cd m b j).differentiableAt (by simp)).fun_mul ((hT_cd i m).differentiableAt (by simp))),
      pderiv_mul a ((hG_cd m b i).differentiableAt (by simp)) ((hT_cd m j).differentiableAt (by simp)),
      pderiv_mul a ((hG_cd m b j).differentiableAt (by simp)) ((hT_cd i m).differentiableAt (by simp)),
      christoffel_at_zero_normal hn m b i, christoffel_at_zero_normal hn m b j]
  ring

/-- Ricci commutator identity for any smooth `(0,2)`-tensor at `0` in normal coordinates:
`∇_a ∇_b T_{ij} - ∇_b ∇_a T_{ij} = -∑_l (R^l_{iab} T_{lj} + R^l_{jab} T_{il}) = comm(Ric, T)(a,b,i,j)`. -/
theorem ricci_identity_mat_at_zero {g T : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (hT : ContDiffAt ℝ ∞ T 0) (a b i j : I) :
    covDeriv3 g (covDerivMat g T) 0 a b i j - covDeriv3 g (covDerivMat g T) 0 b a i j =
      comm (ricci g 0) (T 0) a b i j := by
  have hT_cd : ∀ p q, ContDiffAt ℝ ∞ (fun y => T y p q) 0 := fun p q =>
    contDiffAt_pi.mp (contDiffAt_pi.mp hT p) q
  rw [covDeriv2_mat_at_zero_normal hg hn hT a b i j,
      covDeriv2_mat_at_zero_normal hg hn hT b a i j,
      pderiv_comm a b (hT_cd i j)]
  have hriem : ∀ l p, riemann g 0 l p a b =
      pderiv a (fun y => christoffel g y l b p) 0 - pderiv b (fun y => christoffel g y l a p) 0 :=
    fun l p => by
      unfold riemann
      simp [christoffel_at_zero_normal hn]
  unfold comm
  have hstep : ∀ l : I,
      -(pderiv a (fun y => christoffel g y l b i) 0 * T 0 l j +
        pderiv a (fun y => christoffel g y l b j) 0 * T 0 i l) +
      (pderiv b (fun y => christoffel g y l a i) 0 * T 0 l j +
        pderiv b (fun y => christoffel g y l a j) 0 * T 0 i l) =
      curv (ricci g 0) a b i l * T 0 l j + curv (ricci g 0) a b j l * T 0 i l := fun l => by
    have h1 := riemann_eq_neg_curv_at_zero hg hn l i a b
    have h2 := riemann_eq_neg_curv_at_zero hg hn l j a b
    rw [hriem l i] at h1
    rw [hriem l j] at h2
    linear_combination -h1 * T 0 l j - h2 * T 0 i l
  calc
    (pderiv b (pderiv a (fun y => T y i j)) 0 -
      ∑ m : I, (pderiv a (fun y => christoffel g y m b i) 0 * T 0 m j +
        pderiv a (fun y => christoffel g y m b j) 0 * T 0 i m)) -
    (pderiv b (pderiv a (fun y => T y i j)) 0 -
      ∑ m : I, (pderiv b (fun y => christoffel g y m a i) 0 * T 0 m j +
        pderiv b (fun y => christoffel g y m a j) 0 * T 0 i m))
      = ∑ m : I, (-(pderiv a (fun y => christoffel g y m b i) 0 * T 0 m j +
          pderiv a (fun y => christoffel g y m b j) 0 * T 0 i m) +
        (pderiv b (fun y => christoffel g y m a i) 0 * T 0 m j +
          pderiv b (fun y => christoffel g y m a j) 0 * T 0 i m)) := by
            simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]; ring
    _ = ∑ m : I, (curv (ricci g 0) a b i m * T 0 m j + curv (ricci g 0) a b j m * T 0 i m) :=
          Finset.sum_congr rfl fun m _ => hstep m

/-- Pure coordinate-derivative representation of `extractJet g K` at `0` in normal coordinates. -/
def coordJetFormula
    (d2g : I → I → S) (d3g : I → I → I → S) (k0 : S) (dk : T) (d2k : U) : Data :=
  let ric : S := fun j i =>
    (1 / 2 : ℝ) * ∑ k : I, (d2g k j i k - d2g k k i j - d2g i j k k + d2g i k k j)
  let dric : T := fun c j i =>
    (1 / 2 : ℝ) * ∑ k : I, (d3g c k j i k - d3g c k k i j - d3g c i j k k + d3g c i k k j)
  let dG : I → I → I → I → ℝ := fun a m b i =>
    (1 / 2 : ℝ) * (d2g a b i m + d2g a i b m - d2g a m b i)
  let d2Kcov : U := fun a b i j =>
    d2k a b i j - ∑ m : I, (dG a m b i * k0 m j + dG a m b j * k0 i m)
  (ric, k0, dric, dk, d2Kcov)

lemma extractJet_eq_coordJetFormula {g K : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (hK : ContDiffAt ℝ ∞ K 0) :
    extractJet g K = coordJetFormula
      (fun a b i j => pderiv a (pderiv b (fun y => g y i j)) 0)
      (fun c a b i j => pderiv c (pderiv a (pderiv b (fun y => g y i j))) 0)
      (K 0)
      (fun a i j => pderiv a (fun y => K y i j) 0)
      (fun a b i j => pderiv a (pderiv b (fun y => K y i j)) 0) := by
  have hr_d : ∀ l j k i, DifferentiableAt ℝ (fun y => riemann g y l j k i) 0 :=
    fun l j k i => (riemann_contDiffAt hg l j k i).differentiableAt (by simp)
  unfold extractJet coordJetFormula
  refine Prod.ext ?_ (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext j i
    dsimp only
    unfold ricci
    simp_rw [riemann_at_zero_normal hg hn, ← Finset.mul_sum]
  · funext c j i
    dsimp only
    rw [covDerivMat_at_zero_normal hn]
    unfold ricci
    rw [pderiv_sum_fin3 c fun k => hr_d k j k i]
    simp_rw [pderiv_riemann_at_zero_normal hg hn, ← Finset.mul_sum]
  · funext a i j
    dsimp only
    exact covDerivMat_at_zero_normal hn a i j
  · funext a b i j
    dsimp only
    rw [covDeriv2_mat_at_zero_normal hg hn hK a b i j]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pderiv_christoffel_at_zero_normal hg hn a m b i,
        pderiv_christoffel_at_zero_normal hg hn a m b j]

lemma continuous_coordJetFormula :
    Continuous (fun p : (I → I → S) × (I → I → I → S) × S × T × U =>
      coordJetFormula p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  unfold coordJetFormula
  fun_prop

/-! ### 2. Smooth Vacuum Einstein Constraints Bridge (`extract_vacuum_jet`) -/

/-- Smooth vacuum Hamiltonian constraint `R(g) + (tr_g K)² - |K|_g² - 2Λ`. -/
def hamiltonianΛ (Λ : ℝ) (g K : Vec 3 → SMat 3) (x : Vec 3) : ℝ :=
  scalarCurvature g x + (traceMat g K x) ^ 2 - innerMat g (K x) (K x) x - 2 * Λ

/-- Smooth vacuum momentum constraint `div_g(K - (tr_g K) g)_i = g^{jk} ∇_k K_{ij} - g^{ab} ∇_i K_{ab}`. -/
def momentumVec (g K : Vec 3 → SMat 3) (x : Vec 3) (i : I) : ℝ :=
  (∑ j : I, ∑ k : I, invMetric g x j k * covDerivMat g K x k i j) -
    ∑ a : I, ∑ b : I, invMetric g x a b * covDerivMat g K x i a b

/-- Smooth vacuum constraints vanishing at `0` through 1st derivative. -/
def SmoothVacuumAtZero (Λ : ℝ) (g K : Vec 3 → SMat 3) : Prop :=
  hamiltonianΛ Λ g K 0 = 0 ∧
    (∀ a : I, pderiv a (hamiltonianΛ Λ g K) 0 = 0) ∧
    (∀ i : I, momentumVec g K 0 i = 0) ∧
    (∀ a i : I, pderiv a (fun y => momentumVec g K y i) 0 = 0)

/-- Exact smooth vacuum constraints vanishing everywhere on `O`. -/
def SmoothVacuumOn (Λ : ℝ) (O : Set (Vec 3)) (g K : Vec 3 → SMat 3) : Prop :=
  ∀ x ∈ O, hamiltonianΛ Λ g K x = 0 ∧ ∀ i : I, momentumVec g K x i = 0

lemma SmoothVacuumOn.atZero {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hO : IsOpen O) (h0 : (0 : Vec 3) ∈ O) (hv : SmoothVacuumOn Λ O g K) :
    SmoothVacuumAtZero Λ g K := by
  refine ⟨(hv 0 h0).1, fun a => ?_, (hv 0 h0).2, fun a i => ?_⟩
  · exact pderiv_zero_of_eq_zero_nhds a
      (Filter.eventually_of_mem (hO.mem_nhds h0) fun y hy => (hv y hy).1)
  · exact pderiv_zero_of_eq_zero_nhds a
      (Filter.eventually_of_mem (hO.mem_nhds h0) fun y hy => (hv y hy).2 i)

lemma hamiltonianΛ_at_zero_normal {Λ : ℝ} {g K : Vec 3 → SMat 3}
    (hn : NormalAtZero g) :
    hamiltonianΛ Λ g K 0 =
      tr (R (extractJet g K)) + (tr (K 0)) ^ 2 - dot (K 0) (K 0) - 2 * Λ := by
  unfold hamiltonianΛ scalarCurvature traceMat innerMat tr dot R extractJet
  simp [invMetric_at_zero_normal hn, δ]

lemma pderiv_hamiltonianΛ_at_zero_normal {Λ : ℝ} {g K : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (hK : ContDiffAt ℝ ∞ K 0) (a : I) :
    pderiv a (hamiltonianΛ Λ g K) 0 =
      tr (V (extractJet g K) a) + 2 * tr (K 0) * tr (B (extractJet g K) a) -
        2 * dot (K 0) (B (extractJet g K) a) := by
  have hinv_d : ∀ i j, DifferentiableAt ℝ (fun y => invMetric g y i j) 0 := fun i j =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) i) j).differentiableAt (by simp)
  have hric_d : ∀ i j, DifferentiableAt ℝ (fun y => ricci g y i j) 0 := fun i j =>
    (ricci_contDiffAt hg i j).differentiableAt (by simp)
  have hK_d : ∀ i j, DifferentiableAt ℝ (fun y => K y i j) 0 := fun i j =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp hK i) j).differentiableAt (by simp)
  have hsc_d : DifferentiableAt ℝ (scalarCurvature g) 0 :=
    (scalarCurvature_contDiffAt hg).differentiableAt (by simp)
  have htr_d : DifferentiableAt ℝ (traceMat g K) 0 :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      (hinv_d i j).fun_mul (hK_d i j)
  have hin_d : DifferentiableAt ℝ (fun y => innerMat g (K y) (K y) y) 0 :=
    DifferentiableAt.fun_sum fun i _ => DifferentiableAt.fun_sum fun j _ =>
      DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        (((hinv_d i p).fun_mul (hinv_d j q)).fun_mul (hK_d i j)).fun_mul (hK_d p q)
  have hsc : pderiv a (scalarCurvature g) 0 = tr (V (extractJet g K) a) := by
    unfold scalarCurvature tr V extractJet
    rw [pderiv_sum_fin3 a fun i => DifferentiableAt.fun_sum fun j _ => (hinv_d i j).fun_mul (hric_d i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_sum_fin3 a fun j => (hinv_d i j).fun_mul (hric_d i j)]
    have hterm : ∀ j, pderiv a (fun y => invMetric g y i j * ricci g y i j) 0 =
        δ i j * covDerivMat g (ricci g) 0 a i j := fun j => by
      rw [pderiv_mul a (hinv_d i j) (hric_d i j), pderiv_invMetric_at_zero_normal hg hn,
          invMetric_at_zero_normal hn, covDerivMat_at_zero_normal hn]
      ring
    simp only [hterm, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have htr_p : pderiv a (traceMat g K) 0 = tr (B (extractJet g K) a) := by
    unfold traceMat tr B extractJet
    rw [pderiv_sum_fin3 a fun i => DifferentiableAt.fun_sum fun j _ => (hinv_d i j).fun_mul (hK_d i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_sum_fin3 a fun j => (hinv_d i j).fun_mul (hK_d i j)]
    have hterm : ∀ j, pderiv a (fun y => invMetric g y i j * K y i j) 0 =
        δ i j * covDerivMat g K 0 a i j := fun j => by
      rw [pderiv_mul a (hinv_d i j) (hK_d i j), pderiv_invMetric_at_zero_normal hg hn,
          invMetric_at_zero_normal hn, covDerivMat_at_zero_normal hn]
      ring
    simp only [hterm, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have htr0 : traceMat g K 0 = tr (K 0) := by
    unfold traceMat tr; simp [invMetric_at_zero_normal hn, δ]
  have htr_sq : pderiv a (fun y => (traceMat g K y) ^ 2) 0 =
      2 * tr (K 0) * tr (B (extractJet g K) a) := by
    have hsq : (fun y => (traceMat g K y) ^ 2) = fun y => traceMat g K y * traceMat g K y :=
      funext fun y => sq _
    rw [hsq, pderiv_mul a htr_d htr_d, htr0, htr_p]; ring
  have hin_p : pderiv a (fun y => innerMat g (K y) (K y) y) 0 =
      2 * dot (K 0) (B (extractJet g K) a) := by
    unfold innerMat dot B extractJet
    rw [pderiv_sum_fin3 a fun i => DifferentiableAt.fun_sum fun j _ =>
          DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
            (((hinv_d i p).fun_mul (hinv_d j q)).fun_mul (hK_d i j)).fun_mul (hK_d p q)]
    have hstep : ∀ i : I,
        pderiv a (fun y => ∑ j : I, ∑ p : I, ∑ q : I,
          invMetric g y i p * invMetric g y j q * K y i j * K y p q) 0 =
        2 * ∑ j : I, K 0 i j * covDerivMat g K 0 a i j := fun i => by
      rw [pderiv_sum_fin3 a fun j => DifferentiableAt.fun_sum fun p _ =>
            DifferentiableAt.fun_sum fun q _ =>
              (((hinv_d i p).fun_mul (hinv_d j q)).fun_mul (hK_d i j)).fun_mul (hK_d p q),
          Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pderiv_sum_fin3 a fun p => DifferentiableAt.fun_sum fun q _ =>
            (((hinv_d i p).fun_mul (hinv_d j q)).fun_mul (hK_d i j)).fun_mul (hK_d p q)]
      have hp : ∀ p : I,
          pderiv a (fun y => ∑ q : I, invMetric g y i p * invMetric g y j q * K y i j * K y p q) 0 =
          δ i p * (2 * K 0 i j * covDerivMat g K 0 a i j) := fun p => by
        rw [pderiv_sum_fin3 a fun q =>
              (((hinv_d i p).fun_mul (hinv_d j q)).fun_mul (hK_d i j)).fun_mul (hK_d p q)]
        have hq : ∀ q : I,
            pderiv a (fun y => invMetric g y i p * invMetric g y j q * K y i j * K y p q) 0 =
            δ i p * δ j q * (pderiv a (fun y => K y i j) 0 * K 0 p q +
              K 0 i j * pderiv a (fun y => K y p q) 0) := fun q => by
          rw [pderiv_mul a (((hinv_d i p).fun_mul (hinv_d j q)).fun_mul (hK_d i j)) (hK_d p q),
              pderiv_mul a ((hinv_d i p).fun_mul (hinv_d j q)) (hK_d i j),
              pderiv_mul a (hinv_d i p) (hinv_d j q),
              pderiv_invMetric_at_zero_normal hg hn, pderiv_invMetric_at_zero_normal hg hn,
              invMetric_at_zero_normal hn, invMetric_at_zero_normal hn]
          ring
        simp_rw [hq]
        by_cases hip : i = p
        · subst hip
          simp [δ, covDerivMat_at_zero_normal hn]; ring
        · simp [δ, hip]
      simp only [hp, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    simp_rw [hstep, ← Finset.mul_sum]
  unfold hamiltonianΛ
  rw [pderiv_sub a ((hsc_d.fun_add (htr_d.fun_pow 2)).fun_sub hin_d) (differentiableAt_const _),
      pderiv_const, sub_zero,
      pderiv_sub a (hsc_d.fun_add (htr_d.fun_pow 2)) hin_d,
      pderiv_add a hsc_d (htr_d.fun_pow 2), hsc, htr_sq, hin_p]

lemma momentumVec_at_zero_normal {g K : Vec 3 → SMat 3} (hn : NormalAtZero g) (i : I) :
    momentumVec g K 0 i = mom (B (extractJet g K)) i := by
  unfold momentumVec mom B extractJet
  simp only [invMetric_at_zero_normal hn, δ, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_sub_distrib]

lemma pderiv_momentumVec_at_zero_normal {g K : Vec 3 → SMat 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (hK : ContDiffAt ℝ ∞ K 0) (a i : I) :
    pderiv a (fun y => momentumVec g K y i) 0 = mom (H (extractJet g K) a) i := by
  have hinv_d : ∀ p q, DifferentiableAt ℝ (fun y => invMetric g y p q) 0 := fun p q =>
    (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg) p) q).differentiableAt (by simp)
  have hdK_d : ∀ k p q, DifferentiableAt ℝ (fun y => covDerivMat g K y k p q) 0 := fun k p q =>
    (covDerivMat_contDiffAt hg hK k p q).differentiableAt (by simp)
  have hpart1 : pderiv a (fun y => ∑ j : I, ∑ k : I, invMetric g y j k * covDerivMat g K y k i j) 0 =
      ∑ j : I, covDeriv3 g (covDerivMat g K) 0 a j i j := by
    rw [pderiv_sum_fin3 a fun j => DifferentiableAt.fun_sum fun k _ => (hinv_d j k).fun_mul (hdK_d k i j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pderiv_sum_fin3 a fun k => (hinv_d j k).fun_mul (hdK_d k i j)]
    have hterm : ∀ k, pderiv a (fun y => invMetric g y j k * covDerivMat g K y k i j) 0 =
        δ j k * covDeriv3 g (covDerivMat g K) 0 a k i j := fun k => by
      rw [pderiv_mul a (hinv_d j k) (hdK_d k i j), pderiv_invMetric_at_zero_normal hg hn,
          invMetric_at_zero_normal hn, covDeriv3_at_zero_normal hn]
      ring
    simp only [hterm, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hpart2 : pderiv a (fun y => ∑ p : I, ∑ q : I, invMetric g y p q * covDerivMat g K y i p q) 0 =
      ∑ j : I, covDeriv3 g (covDerivMat g K) 0 a i j j := by
    rw [pderiv_sum_fin3 a fun p => DifferentiableAt.fun_sum fun q _ => (hinv_d p q).fun_mul (hdK_d i p q)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv_sum_fin3 a fun q => (hinv_d p q).fun_mul (hdK_d i p q)]
    have hterm : ∀ q, pderiv a (fun y => invMetric g y p q * covDerivMat g K y i p q) 0 =
        δ p q * covDeriv3 g (covDerivMat g K) 0 a i p q := fun q => by
      rw [pderiv_mul a (hinv_d p q) (hdK_d i p q), pderiv_invMetric_at_zero_normal hg hn,
          invMetric_at_zero_normal hn, covDeriv3_at_zero_normal hn]
      ring
    simp only [hterm, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  unfold momentumVec mom H extractJet
  rw [pderiv_sub a
        (DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ => (hinv_d j k).fun_mul (hdK_d k i j))
        (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => (hinv_d p q).fun_mul (hdK_d i p q)),
      hpart1, hpart2, Finset.sum_sub_distrib]

/-- **Chart-to-Jet Vacuum Extraction Theorem**:
If smooth initial data `(g, K)` on an open neighborhood `O` of `0` in normal coordinates at `0`
satisfy the smooth vacuum Einstein constraints through 1st derivative at `0`, then `extractJet g K`
lies in `Wave3.KID.Vacuum Λ`. -/
theorem extract_vacuum_jet {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hv : SmoothVacuumAtZero Λ g K) :
    Vacuum Λ (extractJet g K) := by
  have hg0 := hd.metricAt hd.2.1
  have hK0 := hd.kSmoothAt hd.2.1
  have hKsym_ev := hd.kSymm_ev hd.2.1
  constructor
  · intro i j; exact ricci_symm hg0 i j
  · intro i j; exact hd.kSymm hd.2.1 i j
  · intro a i j
    change covDerivMat g (ricci g) 0 a i j = covDerivMat g (ricci g) 0 a j i
    rw [covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn]
    exact pderiv_congr a (hg0.eventually.mono fun y hy => ricci_symm hy i j)
  · intro a i j
    change covDerivMat g K 0 a i j = covDerivMat g K 0 a j i
    rw [covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn]
    exact pderiv_congr a (hKsym_ev.mono fun y hy => hy i j)
  · intro a b i j
    change covDeriv3 g (covDerivMat g K) 0 a b i j = covDeriv3 g (covDerivMat g K) 0 a b j i
    rw [covDeriv3_at_zero_normal hn, covDeriv3_at_zero_normal hn]
    apply pderiv_congr a
    filter_upwards [eventually_eventually_nhds.mpr hKsym_ev] with y hy
    unfold covDerivMat
    rw [pderiv_congr b (hy.mono fun z hz => hz i j)]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [hy.self_of_nhds m j, hy.self_of_nhds i m]; ring
  · intro a b i j
    exact ricci_identity_mat_at_zero hg0 hn hK0 a b i j
  · intro a
    exact contracted_bianchi_at_zero hg0 hn a
  · have h := hv.1
    rw [hamiltonianΛ_at_zero_normal hn] at h
    change tr (R (extractJet g K)) + (tr (K 0)) ^ 2 - dot (K 0) (K 0) = 2 * Λ
    linarith
  · intro i
    have h := hv.2.2.1 i
    rwa [momentumVec_at_zero_normal hn] at h
  · intro a
    have h := hv.2.1 a
    rwa [pderiv_hamiltonianΛ_at_zero_normal hg0 hn hK0 a] at h
  · intro a i
    have h := hv.2.2.2 a i
    rwa [pderiv_momentumVec_at_zero_normal hg0 hn hK0 a i] at h

theorem extract_vacuum_jet_of_on {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hv : SmoothVacuumOn Λ O g K) :
    Vacuum Λ (extractJet g K) :=
  extract_vacuum_jet hd hn (hv.atZero hd.1 hd.2.1)

/-! ### 3. Smooth KID PDE Bridge (`smooth_kid_implies_jet_kid` & Gronwall Uniqueness) -/

/-- Metric-raised square `(K²)_{ij} = K_{ia} g^{ab} K_{bj}`. -/
def kSquare (g K : Vec 3 → SMat 3) (x : Vec 3) (i j : I) : ℝ :=
  ∑ a : I, ∑ b : I, K x i a * invMetric g x a b * K x b j

/-- Smooth Killing Initial Data (KID) PDE system on an open set `O ⊆ ℝ³`:
`L_X g - 2 N K = 0` and `L_X K - ∇²N + N (Ric - 2 K² + (tr K) K - Λ g) = 0`. -/
def SmoothKID (Λ : ℝ) (g K : Vec 3 → SMat 3) (O : Set (Vec 3))
    (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) : Prop :=
  ContDiffOn ℝ ∞ N O ∧ ContDiffOn ℝ ∞ X O ∧
    (∀ x ∈ O, ∀ i j : I, lieDerivMetric g X x i j - 2 * N x * K x i j = 0) ∧
    (∀ x ∈ O, ∀ i j : I,
      lieDerivMat g X K x i j - hessian g N x i j +
        N x * (ricci g x i j - 2 * kSquare g K x i j +
          traceMat g K x * K x i j - Λ * g x i j) = 0)

/-- 1-jet state `(N(0), X(0), ∂N(0), skew(∂X(0)))` mapped into `Wave3.KID.State = Fin 10 → ℝ`
(with orientation sign `w 0 = -N(0), P = -∂N(0)` matching `L_X g - 2 N K = 0` to `A = F - w₀ K`). -/
def kidJetState (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) : State :=
  ![-N 0, X 0 0, X 0 1, X 0 2,
    -pderiv 0 N 0, -pderiv 1 N 0, -pderiv 2 N 0,
    (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 0) 0),
    (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 0) 0),
    (1 / 2 : ℝ) * (pderiv 1 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 1) 0)]

lemma kidJetState_eq_zero_iff (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) :
    kidJetState N X = 0 ↔
      N 0 = 0 ∧ (∀ i : I, X 0 i = 0) ∧ (∀ i : I, pderiv i N 0 = 0) ∧
        (∀ i j : I, pderiv i (fun y => X y j) 0 - pderiv j (fun y => X y i) 0 = 0) := by
  constructor
  · intro h
    have hc : ∀ k : Fin 10, kidJetState N X k = 0 := fun k => congrFun h k
    have h0 : -N 0 = 0 := hc 0
    have h1 : X 0 0 = 0 := hc 1
    have h2 : X 0 1 = 0 := hc 2
    have h3 : X 0 2 = 0 := hc 3
    have h4 : -pderiv 0 N 0 = 0 := hc 4
    have h5 : -pderiv 1 N 0 = 0 := hc 5
    have h6 : -pderiv 2 N 0 = 0 := hc 6
    have h7 : (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 0) 0) = 0 := hc 7
    have h8 : (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 0) 0) = 0 := hc 8
    have h9 : (1 / 2 : ℝ) * (pderiv 1 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 1) 0) = 0 := hc 9
    refine ⟨by linarith, fun i => by fin_cases i <;> assumption,
      fun i => by
        fin_cases i
        · change pderiv 0 N 0 = 0; linarith
        · change pderiv 1 N 0 = 0; linarith
        · change pderiv 2 N 0 = 0; linarith,
      fun i j => by
        fin_cases i <;> fin_cases j
        · change pderiv 0 (fun y => X y 0) 0 - pderiv 0 (fun y => X y 0) 0 = 0; ring
        · change pderiv 0 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 0) 0 = 0; linarith
        · change pderiv 0 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 0) 0 = 0; linarith
        · change pderiv 1 (fun y => X y 0) 0 - pderiv 0 (fun y => X y 1) 0 = 0; linarith
        · change pderiv 1 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 1) 0 = 0; ring
        · change pderiv 1 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 1) 0 = 0; linarith
        · change pderiv 2 (fun y => X y 0) 0 - pderiv 0 (fun y => X y 2) 0 = 0; linarith
        · change pderiv 2 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 2) 0 = 0; linarith
        · change pderiv 2 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 2) 0 = 0; ring⟩
  · rintro ⟨hN, hX, hp, hF⟩
    funext k
    fin_cases k
    · change -N 0 = 0; linarith
    · exact hX 0
    · exact hX 1
    · exact hX 2
    · change -pderiv 0 N 0 = 0; linarith [hp 0]
    · change -pderiv 1 N 0 = 0; linarith [hp 1]
    · change -pderiv 2 N 0 = 0; linarith [hp 2]
    · change (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 0) 0) = 0
      rw [hF 0 1]; ring
    · change (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 0) 0) = 0
      rw [hF 0 2]; ring
    · change (1 / 2 : ℝ) * (pderiv 1 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 1) 0) = 0
      rw [hF 1 2]; ring

/-- Yano identity for ANY smooth covector field `Y` at ANY metric point `x`:
`(1/2)(∇_i h_{jm} + ∇_j h_{im} - ∇_m h_{ij}) = ∇_i ∇_j Y_m + ∑_p R^p_{imj} Y_p`,
where `h = L_Y g`. -/
lemma yano_identity {g : Vec 3 → SMat 3} {Y : Vec 3 → Vec 3} {x : Vec 3}
    (hg : IsMetricAt g x) (hY : ContDiffAt ℝ ∞ Y x) (i j m : I) :
    (1 / 2 : ℝ) * (covDerivMat g (lieDerivMetric g Y) x i j m +
      covDerivMat g (lieDerivMetric g Y) x j i m -
      covDerivMat g (lieDerivMetric g Y) x m i j) =
      covDerivMat g (covDerivVec g Y) x i j m + ∑ p : I, riemann g x p i m j * Y x p := by
  have hs_ev : ∀ᶠ y in 𝓝 x, IsSymm (g y) := hg.2.mono fun _ h => h.1
  have hnab_cd : ∀ a b, ContDiffAt ℝ ∞ (fun y => covDerivVec g Y y a b) x :=
    covDerivVec_contDiffAt hg hY
  have hS : ∀ a p q, covDerivMat g (lieDerivMetric g Y) x a p q =
      covDerivMat g (covDerivVec g Y) x a p q + covDerivMat g (covDerivVec g Y) x a q p := by
    intro a p q
    unfold lieDerivMetric covDerivMat
    rw [pderiv_add a ((hnab_cd p q).differentiableAt (by simp))
          ((hnab_cd q p).differentiableAt (by simp))]
    have hsum : ∑ r : I, (christoffel g x r a p * (covDerivVec g Y x r q + covDerivVec g Y x q r) +
        christoffel g x r a q * (covDerivVec g Y x p r + covDerivVec g Y x r p)) =
      (∑ r : I, (christoffel g x r a p * covDerivVec g Y x r q +
        christoffel g x r a q * covDerivVec g Y x p r)) +
      (∑ r : I, (christoffel g x r a q * covDerivVec g Y x r p +
        christoffel g x r a p * covDerivVec g Y x q r)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hsum]; ring
  rw [hS i j m, hS j i m, hS m i j]
  have hr1 := ricci_identity_vec hg hY j i m
  have hr2 := ricci_identity_vec hg hY i m j
  have hr3 := ricci_identity_vec hg hY j m i
  have hbi : ∑ p : I, (riemann g x p m j i + riemann g x p j i m + riemann g x p i m j) * Y x p = 0 :=
    Finset.sum_eq_zero fun p _ => by rw [riemann_first_bianchi hs_ev p m j i, zero_mul]
  have ha : ∑ p : I, riemann g x p i j m * Y x p = -∑ p : I, riemann g x p i m j * Y x p := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by rw [riemann_antisymm g x p i j m]; ring
  simp_rw [add_mul, Finset.sum_add_distrib] at hbi
  linarith

/-- Palatini / Lie-derivative-of-Ricci identity at `0` in normal coordinates for ANY smooth
covector field `Y`: with `h = L_Y g`,
`(L_Y Ric)_{ij} = (1/2) ∑_l (∇_l ∇_i h_{jl} + ∇_l ∇_j h_{il} - ∇_l ∇_l h_{ij} - ∇_i ∇_j h_{ll})`. -/
theorem lie_ricci_palatini_at_zero {g : Vec 3 → SMat 3} {Y : Vec 3 → Vec 3}
    (hg : IsMetricAt g 0) (hn : NormalAtZero g) (hY_ev : ∀ᶠ y in 𝓝 (0 : Vec 3), ContDiffAt ℝ ∞ Y y) (i j : I) :
    ∑ l : I, (Y 0 l * covDerivMat g (ricci g) 0 l i j +
      covDerivVec g Y 0 i l * ricci g 0 l j + covDerivVec g Y 0 j l * ricci g 0 i l) =
      (1 / 2 : ℝ) * ∑ l : I,
        (covDeriv3 g (covDerivMat g (lieDerivMetric g Y)) 0 l i j l +
         covDeriv3 g (covDerivMat g (lieDerivMetric g Y)) 0 l j i l -
         covDeriv3 g (covDerivMat g (lieDerivMetric g Y)) 0 l l i j -
         covDeriv3 g (covDerivMat g (lieDerivMetric g Y)) 0 i j l l) := by
  have hY : ContDiffAt ℝ ∞ Y 0 := hY_ev.self_of_nhds
  let h : Vec 3 → SMat 3 := lieDerivMetric g Y
  let L : Vec 3 → I → I → I → ℝ := fun y a b m =>
    (1 / 2 : ℝ) * (covDerivMat g h y a b m + covDerivMat g h y b a m - covDerivMat g h y m a b)
  have hh_cd : ContDiffAt ℝ ∞ h 0 := contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b =>
    (covDerivVec_contDiffAt hg hY a b).add (covDerivVec_contDiffAt hg hY b a)
  have hdh_cd : ∀ a b c, ContDiffAt ℝ ∞ (fun y => covDerivMat g h y a b c) 0 :=
    fun a b c => covDerivMat_contDiffAt hg hh_cd a b c
  have hnabY_cd : ContDiffAt ℝ ∞ (covDerivVec g Y) 0 :=
    contDiffAt_pi.mpr fun a => contDiffAt_pi.mpr fun b => covDerivVec_contDiffAt hg hY a b
  have hddY_cd : ∀ a b c, ContDiffAt ℝ ∞ (fun y => covDerivMat g (covDerivVec g Y) y a b c) 0 :=
    fun a b c => covDerivMat_contDiffAt hg hnabY_cd a b c
  have hR_cd : ∀ p a b c, ContDiffAt ℝ ∞ (fun y => riemann g y p a b c) 0 :=
    fun p a b c => riemann_contDiffAt hg p a b c
  have hY_cd : ∀ p, ContDiffAt ℝ ∞ (fun y => Y y p) 0 := fun p => contDiffAt_pi.mp hY p
  have hL_ev : ∀ a b m, (fun y => L y a b m) =ᶠ[𝓝 (0 : Vec 3)] fun y =>
      covDerivMat g (covDerivVec g Y) y a b m + ∑ p : I, riemann g y p a m b * Y y p := fun a b m => by
    filter_upwards [hg.eventually, hY_ev] with y hy hYy
    exact yano_identity hy hYy a b m
  have hL_pderiv : ∀ c a b m,
      pderiv c (fun y => L y a b m) 0 =
        covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 c a b m +
        ∑ p : I, (pderiv c (fun y => riemann g y p a m b) 0 * Y 0 p +
          riemann g 0 p a m b * covDerivVec g Y 0 c p) := fun c a b m => by
    rw [pderiv_congr c (hL_ev a b m),
        pderiv_add c ((hddY_cd a b m).differentiableAt (by simp))
          (DifferentiableAt.fun_sum fun p _ =>
            ((hR_cd p a m b).differentiableAt (by simp)).fun_mul ((hY_cd p).differentiableAt (by simp))),
        covDeriv3_at_zero_normal hn,
        pderiv_sum_fin3 c fun p =>
          ((hR_cd p a m b).differentiableAt (by simp)).fun_mul ((hY_cd p).differentiableAt (by simp))]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv_mul c ((hR_cd p a m b).differentiableAt (by simp)) ((hY_cd p).differentiableAt (by simp)),
        covDerivVec_at_zero_normal hn]
  have hL_lhs : ∀ c a b m,
      pderiv c (fun y => L y a b m) 0 =
        (1 / 2 : ℝ) * (covDeriv3 g (covDerivMat g h) 0 c a b m +
          covDeriv3 g (covDerivMat g h) 0 c b a m -
          covDeriv3 g (covDerivMat g h) 0 c m a b) := fun c a b m => by
    unfold L
    rw [pderiv_const_mul c (1 / 2) ((((hdh_cd a b m).differentiableAt (by simp)).fun_add
          ((hdh_cd b a m).differentiableAt (by simp))).fun_sub ((hdh_cd m a b).differentiableAt (by simp))),
        pderiv_sub c (((hdh_cd a b m).differentiableAt (by simp)).fun_add
          ((hdh_cd b a m).differentiableAt (by simp))) ((hdh_cd m a b).differentiableAt (by simp)),
        pderiv_add c ((hdh_cd a b m).differentiableAt (by simp)) ((hdh_cd b a m).differentiableAt (by simp)),
        covDeriv3_at_zero_normal hn, covDeriv3_at_zero_normal hn, covDeriv3_at_zero_normal hn]
  have hh_sym : ∀ a b, covDeriv3 g (covDerivMat g h) 0 i a b a = covDeriv3 g (covDerivMat g h) 0 i a a b :=
    fun a b => by
      rw [covDeriv3_at_zero_normal hn, covDeriv3_at_zero_normal hn]
      apply pderiv_congr i
      filter_upwards with y
      unfold covDerivMat
      have heq : (fun z => h z b a) = fun z => h z a b := funext fun z => add_comm _ _
      rw [heq]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      have h1 : h y m a = h y a m := add_comm _ _
      have h2 : h y b m = h y m b := add_comm _ _
      rw [h1, h2]; ring
  have hpal_lhs : ∑ l : I, (pderiv l (fun y => L y i j l) 0 - pderiv i (fun y => L y l j l) 0) =
      (1 / 2 : ℝ) * ∑ l : I,
        (covDeriv3 g (covDerivMat g h) 0 l i j l +
         covDeriv3 g (covDerivMat g h) 0 l j i l -
         covDeriv3 g (covDerivMat g h) 0 l l i j -
         covDeriv3 g (covDerivMat g h) 0 i j l l) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hL_lhs l i j l, hL_lhs i l j l, hh_sym l j]; ring
  rw [← hpal_lhs]
  simp_rw [hL_pderiv]
  have hcomm_sum : ∑ l : I, (covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 l i j l -
      covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 i l j l) =
      ∑ l : I, ∑ p : I, (-riemann g 0 p j l i * covDerivVec g Y 0 p l -
        riemann g 0 p l l i * covDerivVec g Y 0 j p) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have hc := ricci_identity_mat_at_zero hg hn hnabY_cd l i j l
    rw [hc]
    unfold comm
    refine Finset.sum_congr rfl fun p _ => ?_
    have h1 := riemann_eq_neg_curv_at_zero hg hn p j l i
    have h2 := riemann_eq_neg_curv_at_zero hg hn p l l i
    rw [h1, h2]; ring
  have hR_ll : ∀ p a, ∑ l : I, riemann g 0 p l l a = -ricci g 0 p a := fun p a => by
    unfold ricci
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => riemann_antisymm_first_at_zero hg hn p l l a
  have hdR_ll : ∀ c p a, ∑ l : I, pderiv c (fun y => riemann g y p l l a) 0 =
      -covDerivMat g (ricci g) 0 c p a := fun c p a => by
    rw [covDerivMat_at_zero_normal hn]
    unfold ricci
    rw [pderiv_sum_fin3 c fun l => (hR_cd l p l a).differentiableAt (by simp),
        ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hg_cd : ∀ u v, ContDiffAt ℝ ∞ (fun y => g y u v) 0 := fun u v =>
      contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt u) v
    have hs_ev : ∀ᶠ y in 𝓝 (0 : Vec 3), IsSymm (g y) := hg.2.mono fun _ h => h.1
    have hsym3 : ∀ u v w r s,
        pderiv u (pderiv v (pderiv w (fun y => g y r s))) 0 =
          pderiv u (pderiv v (pderiv w (fun y => g y s r))) 0 := fun u v w r s => by
      apply pderiv_congr u
      filter_upwards [eventually_eventually_nhds.mpr (eventually_eventually_nhds.mpr hs_ev)] with z hz
      apply pderiv_congr v
      exact hz.mono fun y hy => pderiv_congr w (hy.mono fun q hq => hq r s)
    rw [pderiv_riemann_at_zero_normal hg hn c p l l a,
        pderiv_riemann_at_zero_normal hg hn c l p l a,
        hsym3 c l l a p, hsym3 c l p a l, hsym3 c a l l p, hsym3 c a p l l]
    ring
  have hdR_bi : ∀ p, ∑ l : I, pderiv l (fun y => riemann g y p i l j) 0 =
      covDerivMat g (ricci g) 0 p i j - covDerivMat g (ricci g) 0 i p j := fun p => by
    have h1 : ∀ l, pderiv l (fun y => riemann g y p i l j) 0 =
        pderiv l (fun y => riemann g y l j p i) 0 := fun l => by
      have hg_cd : ∀ u v, ContDiffAt ℝ ∞ (fun y => g y u v) 0 := fun u v =>
        contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt u) v
      have hs_ev : ∀ᶠ y in 𝓝 (0 : Vec 3), IsSymm (g y) := hg.2.mono fun _ h => h.1
      have hsym3 : ∀ u v w r s,
          pderiv u (pderiv v (pderiv w (fun y => g y r s))) 0 =
            pderiv u (pderiv w (pderiv v (fun y => g y s r))) 0 := fun u v w r s => by
        apply pderiv_congr u
        filter_upwards [hg.1, eventually_eventually_nhds.mpr hs_ev] with z hz hsz
        rw [pderiv_comm v w (contDiffAt_pi.mp (contDiffAt_pi.mp hz r) s)]
        apply pderiv_congr w
        exact (eventually_eventually_nhds.mpr hsz).mono fun y hy => pderiv_congr v (hy.mono fun q hq => hq r s)
      rw [pderiv_riemann_at_zero_normal hg hn l p i l j,
          pderiv_riemann_at_zero_normal hg hn l l j p i,
          hsym3 l l i j p, hsym3 l l p j i, hsym3 l j i l p, hsym3 l j p l i]
      ring
    have hsb : ∑ l : I, (pderiv l (fun y => riemann g y l j p i) 0 +
        pderiv p (fun y => riemann g y l j i l) 0 +
        pderiv i (fun y => riemann g y l j l p) 0) = 0 :=
      Finset.sum_eq_zero fun l _ => second_bianchi_at_zero hg hn l l j p i
    have hanti : ∀ l, pderiv p (fun y => riemann g y l j i l) 0 =
        -pderiv p (fun y => riemann g y l j l i) 0 := fun l => by
      have hfun : (fun y => riemann g y l j i l) = fun y => -(riemann g y l j l i) :=
        funext fun y => riemann_antisymm g y l j i l
      rw [hfun, pderiv_neg]
    have hric_p : ∀ c u v, ∑ l : I, pderiv c (fun y => riemann g y l u l v) 0 =
        covDerivMat g (ricci g) 0 c v u := fun c u v => by
      rw [covDerivMat_at_zero_normal hn,
          pderiv_congr c (hg.eventually.mono fun y hy => ricci_symm hy v u)]
      unfold ricci
      exact (pderiv_sum_fin3 c fun l => (hR_cd l u l v).differentiableAt (by simp)).symm
    simp_rw [h1]
    simp_rw [hanti, Finset.sum_add_distrib, Finset.sum_neg_distrib, hric_p] at hsb
    have hji : covDerivMat g (ricci g) 0 p i j = covDerivMat g (ricci g) 0 p j i := by
      rw [covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn]
      exact pderiv_congr p (hg.eventually.mono fun y hy => ricci_symm hy i j)
    have hjp : covDerivMat g (ricci g) 0 i p j = covDerivMat g (ricci g) 0 i j p := by
      rw [covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn]
      exact pderiv_congr i (hg.eventually.mono fun y hy => ricci_symm hy p j)
    linarith
  have hcancel : ∑ l : I, ∑ p : I,
      (-riemann g 0 p j l i * covDerivVec g Y 0 p l + riemann g 0 p i l j * covDerivVec g Y 0 l p) = 0 := by
    rw [Finset.sum_congr rfl fun l _ => Finset.sum_add_distrib, Finset.sum_add_distrib]
    have hswap : ∑ l : I, ∑ p : I, riemann g 0 p i l j * covDerivVec g Y 0 l p =
        ∑ l : I, ∑ p : I, riemann g 0 p j l i * covDerivVec g Y 0 p l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p _ => ?_
      rw [riemann_symm_pair_at_zero hg hn l i p j]
    rw [hswap]
    simp [Finset.sum_neg_distrib]
  have hsplit : ∑ l : I, ((covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 l i j l +
        ∑ p : I, (pderiv l (fun y => riemann g y p i l j) 0 * Y 0 p +
          riemann g 0 p i l j * covDerivVec g Y 0 l p)) -
      (covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 i l j l +
        ∑ p : I, (pderiv i (fun y => riemann g y p l l j) 0 * Y 0 p +
          riemann g 0 p l l j * covDerivVec g Y 0 i p))) =
    (∑ l : I, (covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 l i j l -
        covDeriv3 g (covDerivMat g (covDerivVec g Y)) 0 i l j l)) +
    (∑ l : I, ∑ p : I, riemann g 0 p i l j * covDerivVec g Y 0 l p) -
    (∑ l : I, ∑ p : I, riemann g 0 p l l j * covDerivVec g Y 0 i p) +
    (∑ p : I, ((∑ l : I, pderiv l (fun y => riemann g y p i l j) 0) -
        (∑ l : I, pderiv i (fun y => riemann g y p l l j) 0)) * Y 0 p) := by
    have hY_sum : ∑ p : I, ((∑ l : I, pderiv l (fun y => riemann g y p i l j) 0) -
          (∑ l : I, pderiv i (fun y => riemann g y p l l j) 0)) * Y 0 p =
        (∑ l : I, ∑ p : I, pderiv l (fun y => riemann g y p i l j) 0 * Y 0 p) -
        (∑ l : I, ∑ p : I, pderiv i (fun y => riemann g y p l l j) 0 * Y 0 p) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun p l => pderiv l (fun y => riemann g y p i l j) 0 * Y 0 p),
          Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
            (f := fun p l => pderiv i (fun y => riemann g y p l l j) 0 * Y 0 p)]
    rw [hY_sum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  rw [hsplit, hcomm_sum]
  simp_rw [hdR_bi, hdR_ll]
  have h1 : ∑ l : I, ∑ p : I, (-riemann g 0 p j l i * covDerivVec g Y 0 p l -
        riemann g 0 p l l i * covDerivVec g Y 0 j p) +
      ∑ l : I, ∑ p : I, riemann g 0 p i l j * covDerivVec g Y 0 l p =
      ∑ p : I, covDerivVec g Y 0 j p * ricci g 0 i p := by
    have hsplit2 : ∑ l : I, ∑ p : I, (-riemann g 0 p j l i * covDerivVec g Y 0 p l -
          riemann g 0 p l l i * covDerivVec g Y 0 j p) =
        (∑ l : I, ∑ p : I, -riemann g 0 p j l i * covDerivVec g Y 0 p l) -
        (∑ p : I, (∑ l : I, riemann g 0 p l l i) * covDerivVec g Y 0 j p) := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      exact Finset.sum_comm
    rw [hsplit2]
    have hcan : (∑ l : I, ∑ p : I, -riemann g 0 p j l i * covDerivVec g Y 0 p l) +
        (∑ l : I, ∑ p : I, riemann g 0 p i l j * covDerivVec g Y 0 l p) = 0 := by
      rw [← Finset.sum_add_distrib]
      exact (Finset.sum_congr rfl fun l _ => (Finset.sum_add_distrib).symm).trans hcancel
    simp_rw [hR_ll]
    have hneg : -(∑ p : I, -ricci g 0 p i * covDerivVec g Y 0 j p) =
        ∑ p : I, covDerivVec g Y 0 j p * ricci g 0 i p := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [ricci_symm hg p i]; ring
    linarith only [hcan, hneg]
  have h2 : -(∑ l : I, ∑ p : I, riemann g 0 p l l j * covDerivVec g Y 0 i p) =
      ∑ p : I, covDerivVec g Y 0 i p * ricci g 0 p j := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hR_ll]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have h3 : ∑ p : I, (covDerivMat g (ricci g) 0 p i j - covDerivMat g (ricci g) 0 i p j -
        -covDerivMat g (ricci g) 0 i p j) * Y 0 p =
      ∑ p : I, Y 0 p * covDerivMat g (ricci g) 0 p i j :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [h3]
  simp only [Finset.sum_add_distrib]
  linarith only [h1, h2]

private lemma F_kidJetState (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) (i j : I) :
    F (kidJetState N X) i j =
      (1 / 2 : ℝ) * (pderiv i (fun y => X y j) 0 - pderiv j (fun y => X y i) 0) := by
  fin_cases i <;> fin_cases j <;>
    simp [F, kidJetState] <;> ring

private lemma X_kidJetState (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) (i : I) :
    Wave3.KID.X (kidJetState N X) i = X 0 i := by
  fin_cases i <;> rfl

private lemma P_kidJetState (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) (i : I) :
    Wave3.KID.P (kidJetState N X) i = -pderiv i N 0 := by
  fin_cases i <;> rfl

private lemma w0_kidJetState (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) :
    kidJetState N X 0 = -N 0 := rfl

/-- **Smooth KID-to-Jet Bridge**:
If `(N, X)` satisfies the smooth KID PDE system `L_X g - 2 N K = 0` and
`L_X K - ∇²N + N (Ric - 2 K² + (tr K) K - Λ g) = 0` on an open neighborhood `O` of `0`
in normal coordinates at `0`, then its 1-jet `kidJetState N X` satisfies BOTH
`Wave3.KID.lie = 0` and `Wave3.KID.curl = 0` (`Compatible Λ (extractJet g K) (kidJetState N X)`). -/
theorem smooth_kid_implies_jet_kid {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {X : Vec 3 → Vec 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hkid : SmoothKID Λ g K O N X) :
    Compatible Λ (extractJet g K) (kidJetState N X) := by
  have hO := hd.1
  have h0 := hd.2.1
  have hg0 := hd.metricAt h0
  have hK0 := hd.kSmoothAt h0
  have hN0 : ContDiffAt ℝ ∞ N 0 := hkid.1.contDiffAt (hO.mem_nhds h0)
  have hX0 : ContDiffAt ℝ ∞ X 0 := hkid.2.1.contDiffAt (hO.mem_nhds h0)
  have hX_ev : ∀ᶠ y in 𝓝 (0 : Vec 3), ContDiffAt ℝ ∞ X y :=
    Filter.eventually_of_mem (hO.mem_nhds h0) fun y hy => hkid.2.1.contDiffAt (hO.mem_nhds hy)
  let z := extractJet g K
  let w := kidJetState N X
  have hA : ∀ i j, covDerivVec g X 0 i j = A z w i j := fun i j => by
    have hlie0 := hkid.2.2.1 0 h0 i j
    unfold lieDerivMetric at hlie0
    simp only [covDerivVec_at_zero_normal hn] at hlie0 ⊢
    unfold A
    dsimp only [z, w, Wave3.KID.K, extractJet]
    rw [F_kidJetState, w0_kidJetState]
    linarith
  have hG0 : ∀ i j,
      ricci g 0 i j - 2 * kSquare g K 0 i j + traceMat g K 0 * K 0 i j - Λ * g 0 i j =
        G Λ z i j := fun i j => by
    unfold G kSquare traceMat R Wave3.KID.K tr
    dsimp only [z, extractJet]
    simp only [invMetric_at_zero_normal hn, hn.1, δ, ite_mul, mul_ite, one_mul, mul_one,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    ring
  have hHess : ∀ i j, -hessian g N 0 i j = Hess Λ z w i j := fun i j => by
    have hev0 := hkid.2.2.2 0 h0 i j
    rw [hG0 i j] at hev0
    unfold lieDerivMat at hev0
    simp only [invMetric_at_zero_normal hn, δ, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hev0
    unfold Hess
    have hw0 : w 0 = -N 0 := w0_kidJetState N X
    rw [hw0]
    have hsum : ∑ l : I, (X 0 l * covDerivMat g K 0 l i j +
        covDerivVec g X 0 i l * K 0 l j + covDerivVec g X 0 j l * K 0 i l) =
      ∑ l : I, (Wave3.KID.X w l * B z l i j + A z w i l * Wave3.KID.K z l j +
        A z w j l * Wave3.KID.K z i l) :=
      Finset.sum_congr rfl fun l _ => by
        dsimp only [w]
        rw [X_kidJetState, hA i l, hA j l]
        rfl
    have hsum_sym : ∑ l : I, (X 0 l * covDerivMat g K 0 l i j +
        covDerivVec g X 0 i l * K 0 l j + covDerivVec g X 0 j l * K 0 l i) =
      ∑ l : I, (X 0 l * covDerivMat g K 0 l i j +
        covDerivVec g X 0 i l * K 0 l j + covDerivVec g X 0 j l * K 0 i l) :=
      Finset.sum_congr rfl fun l _ => by rw [hd.kSymm h0 l i]
    rw [hsum_sym, hsum] at hev0
    linarith
  have hNK_cd : ContDiffAt ℝ ∞ (fun y i j => (-N y) * K y i j) 0 :=
    contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j =>
      hN0.neg.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 i) j)
  have hcovNK : ∀ a i j,
      covDerivMat g (fun y p q => (-N y) * K y p q) 0 a i j = NK z w a i j := fun a i j => by
    rw [covDerivMat_at_zero_normal hn,
        pderiv_mul a (hN0.neg.differentiableAt (by simp))
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hK0 i) j).differentiableAt (by simp)),
        pderiv_neg]
    unfold NK Wave3.KID.K B
    dsimp only [z, w, extractJet]
    rw [P_kidJetState, w0_kidJetState, covDerivMat_at_zero_normal hn]
  have hcov2NK : ∀ a b i j,
      covDeriv3 g (covDerivMat g (fun y p q => (-N y) * K y p q)) 0 a b i j =
        DDNK Λ z w a b i j := fun a b i j => by
    have hev : (fun y => covDerivMat g (fun r p q => (-N r) * K r p q) y b i j) =ᶠ[𝓝 (0 : Vec 3)]
        fun y => (-pderiv b N y) * K y i j + (-N y) * covDerivMat g K y b i j := by
      filter_upwards [eventually_differentiableAt hN0,
        eventually_differentiableAt (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 i) j)] with y hNy hKy
      unfold covDerivMat
      dsimp only
      rw [pderiv_mul b (f := fun r => -N r) hNy.neg hKy, pderiv_neg]
      have hsum : ∑ m : I, (christoffel g y m b i * (-N y * K y m j) +
          christoffel g y m b j * (-N y * K y i m)) =
        (-N y) * ∑ m : I, (christoffel g y m b i * K y m j + christoffel g y m b j * K y i m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by ring
      rw [hsum]
      ring
    rw [covDeriv3_at_zero_normal hn, pderiv_congr a hev]
    have hdN_d : DifferentiableAt ℝ (fun y => -pderiv b N y) 0 :=
      (pderiv_contDiffAt b hN0).neg.differentiableAt (by simp)
    have hK_d : DifferentiableAt ℝ (fun y => K y i j) 0 :=
      (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 i) j).differentiableAt (by simp)
    have hN_d : DifferentiableAt ℝ (fun y => -N y) 0 := hN0.neg.differentiableAt (by simp)
    have hdK_d : DifferentiableAt ℝ (fun y => covDerivMat g K y b i j) 0 :=
      (covDerivMat_contDiffAt hg0 hK0 b i j).differentiableAt (by simp)
    rw [pderiv_add a (hdN_d.fun_mul hK_d) (hN_d.fun_mul hdK_d),
        pderiv_mul a hdN_d hK_d, pderiv_mul a hN_d hdK_d, pderiv_neg, pderiv_neg]
    have hhess_eq : -pderiv a (pderiv b N) 0 = Hess Λ z w a b := by
      rw [← hHess a b]; unfold hessian covDerivVec
      simp [christoffel_at_zero_normal hn]
    have hP_eq : ∀ c, P w c = -pderiv c N 0 := P_kidJetState N X
    have hw0_eq : w 0 = -N 0 := w0_kidJetState N X
    have hK_eq : Wave3.KID.K z i j = K 0 i j := rfl
    have hB_eq : ∀ c, B z c i j = pderiv c (fun y => K y i j) 0 := fun c =>
      covDerivMat_at_zero_normal hn c i j
    have hH_eq : H z a b i j = pderiv a (fun y => covDerivMat g K y b i j) 0 :=
      covDeriv3_at_zero_normal hn a b i j
    unfold DDNK
    rw [hhess_eq, hP_eq a, hP_eq b, hw0_eq, hK_eq, hB_eq a, hB_eq b, hH_eq,
        covDerivMat_at_zero_normal hn]
    ring
  have hlie_ev : lieDerivMetric g X =ᶠ[𝓝 (0 : Vec 3)] fun y p q => (-2 : ℝ) * ((-N y) * K y p q) := by
    filter_upwards [hO.mem_nhds h0] with y hy
    funext p q
    have h1 := hkid.2.2.1 y hy p q
    linarith
  have hcov_lie : ∀ a p q,
      covDerivMat g (lieDerivMetric g X) 0 a p q = -2 * NK z w a p q := fun a p q => by
    rw [covDerivMat_at_zero_normal hn,
        pderiv_congr a (hlie_ev.mono fun y hy => congrFun (congrFun hy p) q),
        pderiv_const_mul a (-2) ((contDiffAt_pi.mp (contDiffAt_pi.mp hNK_cd p) q).differentiableAt (by simp))]
    have h1 := hcovNK a p q
    rw [covDerivMat_at_zero_normal hn] at h1
    rw [h1]
  have hcov2_lie : ∀ a b p q,
      covDeriv3 g (covDerivMat g (lieDerivMetric g X)) 0 a b p q = -2 * DDNK Λ z w a b p q := fun a b p q => by
    have hcd1_ev : (fun y => covDerivMat g (lieDerivMetric g X) y b p q) =ᶠ[𝓝 (0 : Vec 3)]
        fun y => (-2 : ℝ) * covDerivMat g (fun r u v => (-N r) * K r u v) y b p q := by
      filter_upwards [eventually_eventually_nhds.mpr hlie_ev,
        eventually_differentiableAt (contDiffAt_pi.mp (contDiffAt_pi.mp hNK_cd p) q)] with y hy hny
      unfold covDerivMat
      rw [pderiv_congr b (hy.mono fun r hr => congrFun (congrFun hr p) q),
          pderiv_const_mul b (-2) hny]
      have h0y := hy.self_of_nhds
      have hpt : ∀ u v, lieDerivMetric g X y u v = (-2 : ℝ) * ((-N y) * K y u v) :=
        fun u v => congrFun (congrFun h0y u) v
      have hsum : ∑ r : I, (christoffel g y r b p * lieDerivMetric g X y r q +
          christoffel g y r b q * lieDerivMetric g X y p r) =
        (-2 : ℝ) * ∑ r : I, (christoffel g y r b p * ((-N y) * K y r q) +
          christoffel g y r b q * ((-N y) * K y p r)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by rw [hpt r q, hpt p r]; ring
      dsimp only
      rw [hsum]
      ring
    rw [covDeriv3_at_zero_normal hn, pderiv_congr a hcd1_ev,
        pderiv_const_mul a (-2) ((covDerivMat_contDiffAt hg0 hNK_cd b p q).differentiableAt (by simp))]
    have h2 := hcov2NK a b p q
    rw [covDeriv3_at_zero_normal hn] at h2
    rw [h2]
  constructor
  · -- Part 1: `lie Λ z w i j = 0` directly from Palatini!
    intro i j
    have hpal := lie_ricci_palatini_at_zero hg0 hn hX_ev i j
    simp_rw [hcov2_lie] at hpal
    unfold lie
    have hlhs : ∑ l : I, (Wave3.KID.X w l * V z l i j + A z w i l * R z l j + A z w j l * R z i l) =
        ∑ l : I, (X 0 l * covDerivMat g (ricci g) 0 l i j +
          covDerivVec g X 0 i l * ricci g 0 l j + covDerivVec g X 0 j l * ricci g 0 i l) :=
      Finset.sum_congr rfl fun l _ => by
        rw [X_kidJetState, hA i l, hA j l]; rfl
    have hrhs : ∑ l : I, (DDNK Λ z w l l i j + DDNK Λ z w i j l l -
          DDNK Λ z w l i j l - DDNK Λ z w l j i l) =
        (1 / 2 : ℝ) * ∑ l : I, (-2 * DDNK Λ z w l i j l + -2 * DDNK Λ z w l j i l -
          -2 * DDNK Λ z w l l i j - -2 * DDNK Λ z w i j l l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Finset.sum_sub_distrib, hlhs, hrhs, hpal, sub_self]
  · -- Part 2: `curl Λ z w a i j = 0` by differentiating the second KID PDE and antisymmetrizing!
    intro a i j
    let Gfun : Vec 3 → SMat 3 := fun y p q =>
      ricci g y p q - 2 * kSquare g K y p q + traceMat g K y * K y p q - Λ * g y p q
    have hG_cd : ∀ p q, ContDiffAt ℝ ∞ (fun y => Gfun y p q) 0 := fun p q => by
      have hinv := invMetric_contDiffAt hg0
      have hsq : ContDiffAt ℝ ∞ (fun y => kSquare g K y p q) 0 :=
        ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ =>
          ((contDiffAt_pi.mp (contDiffAt_pi.mp hK0 p) r).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hinv r) s)).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 s) q)
      have htr : ContDiffAt ℝ ∞ (traceMat g K) 0 :=
        ContDiffAt.sum fun r _ => ContDiffAt.sum fun s _ =>
          (contDiffAt_pi.mp (contDiffAt_pi.mp hinv r) s).mul
            (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 r) s)
      exact (((ricci_contDiffAt hg0 p q).sub (contDiffAt_const.mul hsq)).add
        (htr.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 p) q))).sub
        (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hg0.contDiffAt p) q))
    have hDG : ∀ c p q, pderiv c (fun y => Gfun y p q) 0 = DG z c p q := fun c p q => by
      have hinv_d : ∀ r s, DifferentiableAt ℝ (fun y => invMetric g y r s) 0 := fun r s =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg0) r) s).differentiableAt (by simp)
      have hK_d : ∀ r s, DifferentiableAt ℝ (fun y => K y r s) 0 := fun r s =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 r) s).differentiableAt (by simp)
      have hsq_p : pderiv c (fun y => kSquare g K y p q) 0 =
          ∑ l : I, (B z c p l * K 0 l q + K 0 p l * B z c l q) := by
        unfold kSquare
        rw [pderiv_sum_fin3 c fun r => DifferentiableAt.fun_sum fun s _ =>
              ((hK_d p r).fun_mul (hinv_d r s)).fun_mul (hK_d s q)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pderiv_sum_fin3 c fun s => ((hK_d p r).fun_mul (hinv_d r s)).fun_mul (hK_d s q)]
        have ht : ∀ s, pderiv c (fun y => K y p r * invMetric g y r s * K y s q) 0 =
            δ r s * (B z c p r * K 0 s q + K 0 p r * B z c s q) := fun s => by
          rw [pderiv_mul c ((hK_d p r).fun_mul (hinv_d r s)) (hK_d s q),
              pderiv_mul c (hK_d p r) (hinv_d r s),
              pderiv_invMetric_at_zero_normal hg0 hn, invMetric_at_zero_normal hn]
          unfold B
          dsimp only [z, extractJet]
          rw [covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn]
          ring
        simp only [ht, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have htr_p : pderiv c (traceMat g K) 0 = tr (B z c) := by
        unfold traceMat tr B
        dsimp only [z, extractJet]
        rw [pderiv_sum_fin3 c fun r => DifferentiableAt.fun_sum fun s _ => (hinv_d r s).fun_mul (hK_d r s)]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [pderiv_sum_fin3 c fun s => (hinv_d r s).fun_mul (hK_d r s)]
        have ht : ∀ s, pderiv c (fun y => invMetric g y r s * K y r s) 0 =
            δ r s * covDerivMat g K 0 c r s := fun s => by
          rw [pderiv_mul c (hinv_d r s) (hK_d r s), pderiv_invMetric_at_zero_normal hg0 hn,
              invMetric_at_zero_normal hn, covDerivMat_at_zero_normal hn]; ring
        simp only [ht, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have htr0 : traceMat g K 0 = tr (K 0) := by
        unfold traceMat tr; simp [invMetric_at_zero_normal hn, δ]
      have htr_d : DifferentiableAt ℝ (traceMat g K) 0 :=
        DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ => (hinv_d r s).fun_mul (hK_d r s)
      have hsq_d : DifferentiableAt ℝ (fun y => kSquare g K y p q) 0 :=
        DifferentiableAt.fun_sum fun r _ => DifferentiableAt.fun_sum fun s _ =>
          ((hK_d p r).fun_mul (hinv_d r s)).fun_mul (hK_d s q)
      have hric_d : DifferentiableAt ℝ (fun y => ricci g y p q) 0 :=
        (ricci_contDiffAt hg0 p q).differentiableAt (by simp)
      have hg_d : DifferentiableAt ℝ (fun y => g y p q) 0 :=
        (contDiffAt_pi.mp (contDiffAt_pi.mp hg0.contDiffAt p) q).differentiableAt (by simp)
      have hV_eq : V z c p q = pderiv c (fun y => ricci g y p q) 0 :=
        covDerivMat_at_zero_normal hn c p q
      have hB_eq : B z c p q = pderiv c (fun y => K y p q) 0 :=
        covDerivMat_at_zero_normal hn c p q
      have hK_eq : Wave3.KID.K z = K 0 := rfl
      unfold Gfun DG
      rw [pderiv_sub c (((hric_d.fun_sub (hsq_d.const_mul 2)).fun_add (htr_d.fun_mul (hK_d p q))))
            (hg_d.const_mul Λ),
          pderiv_const_mul c Λ hg_d, hn.2 c p q, mul_zero, sub_zero,
          pderiv_add c (hric_d.fun_sub (hsq_d.const_mul 2)) (htr_d.fun_mul (hK_d p q)),
          pderiv_sub c hric_d (hsq_d.const_mul 2), pderiv_const_mul c 2 hsq_d,
          pderiv_mul c htr_d (hK_d p q), hsq_p, htr_p, htr0, hV_eq, hB_eq, hK_eq]
      ring
    -- Differentiate the 2nd KID PDE `hessian g N = lieDerivMat g X K + N * Gfun` along `a` and `i`:
    have hhess_ev : ∀ p q, (fun y => hessian g N y p q) =ᶠ[𝓝 (0 : Vec 3)]
        fun y => lieDerivMat g X K y p q + N y * Gfun y p q := fun p q => by
      filter_upwards [hO.mem_nhds h0] with y hy
      have h2 := hkid.2.2.2 y hy p q
      dsimp only [Gfun]
      linarith
    have hlieK_p : ∀ c p q,
        pderiv c (fun y => lieDerivMat g X K y p q) 0 =
          ∑ l : I, (A z w c l * B z l p q + Wave3.KID.X w l * H z c l p q +
            covDerivMat g (covDerivVec g X) 0 c p l * K 0 l q + A z w p l * B z c l q +
            covDerivMat g (covDerivVec g X) 0 c q l * K 0 p l + A z w q l * B z c p l) := fun c p q => by
      have hinv_d : ∀ l m, DifferentiableAt ℝ (fun y => invMetric g y l m) 0 := fun l m =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp (invMetric_contDiffAt hg0) l) m).differentiableAt (by simp)
      have hX_d : ∀ m, DifferentiableAt ℝ (fun y => X y m) 0 := fun m =>
        (contDiffAt_pi.mp hX0 m).differentiableAt (by simp)
      have hdK_d : ∀ l r s, DifferentiableAt ℝ (fun y => covDerivMat g K y l r s) 0 := fun l r s =>
        (covDerivMat_contDiffAt hg0 hK0 l r s).differentiableAt (by simp)
      have hdX_d : ∀ r s, DifferentiableAt ℝ (fun y => covDerivVec g X y r s) 0 := fun r s =>
        (covDerivVec_contDiffAt hg0 hX0 r s).differentiableAt (by simp)
      have hK_d : ∀ r s, DifferentiableAt ℝ (fun y => K y r s) 0 := fun r s =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 r) s).differentiableAt (by simp)
      unfold lieDerivMat
      rw [pderiv_sum_fin3 c fun l => DifferentiableAt.fun_sum fun m _ =>
            (hinv_d l m).fun_mul ((((hX_d m).fun_mul (hdK_d l p q)).fun_add
              ((hdX_d p m).fun_mul (hK_d l q))).fun_add ((hdX_d q m).fun_mul (hK_d l p)))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pderiv_sum_fin3 c fun m =>
            (hinv_d l m).fun_mul ((((hX_d m).fun_mul (hdK_d l p q)).fun_add
              ((hdX_d p m).fun_mul (hK_d l q))).fun_add ((hdX_d q m).fun_mul (hK_d l p)))]
      have ht : ∀ m : I,
          pderiv c (fun y => invMetric g y l m *
            (X y m * covDerivMat g K y l p q +
              covDerivVec g X y p m * K y l q + covDerivVec g X y q m * K y l p)) 0 =
          δ l m * (A z w c m * B z l p q + Wave3.KID.X w m * H z c l p q +
            covDerivMat g (covDerivVec g X) 0 c p m * K 0 l q + A z w p m * B z c l q +
            covDerivMat g (covDerivVec g X) 0 c q m * K 0 p l + A z w q m * B z c p l) := fun m => by
        rw [pderiv_mul c (hinv_d l m)
              ((((hX_d m).fun_mul (hdK_d l p q)).fun_add ((hdX_d p m).fun_mul (hK_d l q))).fun_add
                ((hdX_d q m).fun_mul (hK_d l p))),
            pderiv_invMetric_at_zero_normal hg0 hn, invMetric_at_zero_normal hn,
            pderiv_add c (((hX_d m).fun_mul (hdK_d l p q)).fun_add ((hdX_d p m).fun_mul (hK_d l q)))
              ((hdX_d q m).fun_mul (hK_d l p)),
            pderiv_add c ((hX_d m).fun_mul (hdK_d l p q)) ((hdX_d p m).fun_mul (hK_d l q)),
            pderiv_mul c (hX_d m) (hdK_d l p q),
            pderiv_mul c (hdX_d p m) (hK_d l q),
            pderiv_mul c (hdX_d q m) (hK_d l p)]
        have hKsym_lp : K 0 l p = K 0 p l := hd.kSymm h0 l p
        have hdKsym_lp : pderiv c (fun y => K y l p) 0 = pderiv c (fun y => K y p l) 0 :=
          pderiv_congr c ((hd.kSymm_ev h0).mono fun y hy => hy l p)
        rw [← covDerivVec_at_zero_normal hn c m, hA c m, hA p m, hA q m,
            ← X_kidJetState N X m, ← covDeriv3_at_zero_normal hn c l p q,
            ← covDerivMat_at_zero_normal hn c p m, ← covDerivMat_at_zero_normal hn c q m,
            hKsym_lp, hdKsym_lp, ← covDerivMat_at_zero_normal hn c l q,
            ← covDerivMat_at_zero_normal hn c p l]
        change 0 * _ + δ l m * _ = _
        simp only [zero_mul, zero_add]
        dsimp only [z, w, B, H, extractJet]
        ring
      simp only [ht, δ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hlieK_d : ∀ p q, DifferentiableAt ℝ (fun y => lieDerivMat g X K y p q) 0 := fun p q => by
      have hinv := invMetric_contDiffAt hg0
      exact (ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
          ((((contDiffAt_pi.mp hX0 m).mul (covDerivMat_contDiffAt hg0 hK0 l p q)).add
            ((covDerivVec_contDiffAt hg0 hX0 p m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 l) q))).add
            ((covDerivVec_contDiffAt hg0 hX0 q m).mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK0 l) p)))).differentiableAt (by simp)
    have hhess_p : ∀ c p q,
        covDerivMat g (hessian g N) 0 c p q =
          pderiv c (fun y => lieDerivMat g X K y p q) 0 +
            (-Wave3.KID.P w c) * G Λ z p q + (-w 0) * DG z c p q := fun c p q => by
      rw [covDerivMat_at_zero_normal hn, pderiv_congr c (hhess_ev p q),
          pderiv_add c (hlieK_d p q) ((hN0.differentiableAt (by simp)).fun_mul ((hG_cd p q).differentiableAt (by simp))),
          pderiv_mul c (hN0.differentiableAt (by simp)) ((hG_cd p q).differentiableAt (by simp)),
          hDG c p q]
      dsimp only [Gfun, w]
      rw [hG0 p q, P_kidJetState, w0_kidJetState]
      ring
    -- Apply `ricci_identity_scal` to `N` at `0`:
    have hricN := ricci_identity_scal hg0 hN0 a i j
    rw [hhess_p a i j, hhess_p i a j, hlieK_p a i j, hlieK_p i a j] at hricN
    -- Rewrite `-∑ l, riemann g 0 l j a i * pderiv l N 0 = -∑ l, curv (R z) a i j l * P w l`:
    have hricN_rhs : -∑ l : I, riemann g 0 l j a i * pderiv l N 0 =
        -∑ l : I, curv (R z) a i j l * Wave3.KID.P w l := by
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      dsimp only [w]
      rw [riemann_eq_neg_curv_at_zero hg0 hn l j a i, P_kidJetState]
      change -(curv (R z) a i j l) * pderiv l N 0 = curv (R z) a i j l * (-pderiv l N 0)
      ring
    rw [hricN_rhs] at hricN
    -- Substitute Yano for `∇_a ∇_j X_l` and `∇_i ∇_j X_l`, and Ricci for `∇_a ∇_i X_l - ∇_i ∇_a X_l`:
    have hyano_aj : ∀ l, covDerivMat g (covDerivVec g X) 0 a j l =
        C z w j a l - ∑ p : I, riemann g 0 p a l j * X 0 p := fun l => by
      have hy := yano_identity hg0 hX0 a j l
      rw [hcov_lie a j l, hcov_lie j a l, hcov_lie l a j] at hy
      have hsym_nk : NK z w l a j = NK z w l j a := by
        unfold NK Wave3.KID.K B
        dsimp only [z, extractJet]
        rw [hd.kSymm h0 a j, covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn,
            pderiv_congr l ((hd.kSymm_ev h0).mono fun y hy => hy a j)]
      unfold C
      linarith
    have hyano_ij : ∀ l, covDerivMat g (covDerivVec g X) 0 i j l =
        C z w j i l - ∑ p : I, riemann g 0 p i l j * X 0 p := fun l => by
      have hy := yano_identity hg0 hX0 i j l
      rw [hcov_lie i j l, hcov_lie j i l, hcov_lie l i j] at hy
      have hsym_nk : NK z w l i j = NK z w l j i := by
        unfold NK Wave3.KID.K B
        dsimp only [z, extractJet]
        rw [hd.kSymm h0 i j, covDerivMat_at_zero_normal hn, covDerivMat_at_zero_normal hn,
            pderiv_congr l ((hd.kSymm_ev h0).mono fun y hy => hy i j)]
      unfold C
      linarith
    have hcomm_X : ∀ l, covDerivMat g (covDerivVec g X) 0 a i l -
        covDerivMat g (covDerivVec g X) 0 i a l =
        -∑ p : I, riemann g 0 p l a i * X 0 p := fun l => ricci_identity_vec hg0 hX0 a i l
    have hcomm_K1 : ∀ l, H z a l i j = H z l a i j -
        ∑ m : I, (riemann g 0 m i a l * K 0 m j + riemann g 0 m j a l * K 0 i m) := fun l => by
      have hc := ricci_identity_mat_at_zero hg0 hn hK0 a l i j
      change H z a l i j - H z l a i j = comm (ricci g 0) (K 0) a l i j at hc
      unfold comm at hc
      have hsum : ∑ m : I, (curv (ricci g 0) a l i m * K 0 m j + curv (ricci g 0) a l j m * K 0 i m) =
          -∑ m : I, (riemann g 0 m i a l * K 0 m j + riemann g 0 m j a l * K 0 i m) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [riemann_eq_neg_curv_at_zero hg0 hn m i a l, riemann_eq_neg_curv_at_zero hg0 hn m j a l]
        ring
      linarith
    have hcomm_K2 : ∀ l, H z i l a j = H z l i a j -
        ∑ m : I, (riemann g 0 m a i l * K 0 m j + riemann g 0 m j i l * K 0 a m) := fun l => by
      have hc := ricci_identity_mat_at_zero hg0 hn hK0 i l a j
      change H z i l a j - H z l i a j = comm (ricci g 0) (K 0) i l a j at hc
      unfold comm at hc
      have hsum : ∑ m : I, (curv (ricci g 0) i l a m * K 0 m j + curv (ricci g 0) i l j m * K 0 a m) =
          -∑ m : I, (riemann g 0 m a i l * K 0 m j + riemann g 0 m j i l * K 0 a m) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [riemann_eq_neg_curv_at_zero hg0 hn m a i l, riemann_eq_neg_curv_at_zero hg0 hn m j i l]
        ring
      linarith
    -- Check the exact cancellation of all `X 0 p * R * K` curvature terms!
    have hcurv_cancel :
        ∑ l : I, (Wave3.KID.X w l *
            (-(∑ m : I, (riemann g 0 m i a l * K 0 m j + riemann g 0 m j a l * K 0 i m)) +
              (∑ m : I, (riemann g 0 m a i l * K 0 m j + riemann g 0 m j i l * K 0 a m))) +
          (-∑ p : I, riemann g 0 p l a i * X 0 p) * K 0 l j +
          (-∑ p : I, riemann g 0 p a l j * X 0 p) * K 0 i l -
          (-∑ p : I, riemann g 0 p i l j * X 0 p) * K 0 a l) = 0 := by
      dsimp only [w]
      simp_rw [X_kidJetState]
      have h1 : ∑ l : I, X 0 l * (∑ m : I, (riemann g 0 m a i l * K 0 m j - riemann g 0 m i a l * K 0 m j)) +
          ∑ l : I, (-∑ p : I, riemann g 0 p l a i * X 0 p) * K 0 l j = 0 := by
        have ha1 : ∑ l : I, (-∑ p : I, riemann g 0 p l a i * X 0 p) * K 0 l j =
            ∑ p : I, X 0 p * ∑ m : I, (-riemann g 0 p m a i * K 0 m j) := by
          trans ∑ l : I, ∑ p : I, -(riemann g 0 p l a i * X 0 p * K 0 l j)
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
        rw [ha1, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        suffices h0sum : ∑ m : I, ((riemann g 0 m a i p * K 0 m j - riemann g 0 m i a p * K 0 m j) +
            -riemann g 0 p m a i * K 0 m j) = 0 by rw [h0sum, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hbi := riemann_first_bianchi (hd.gSymm_ev h0) m p a i
        have h_ia := riemann_antisymm g 0 m i a p
        have h_pm := riemann_antisymm_first_at_zero hg0 hn p m a i
        have h_ip := riemann_antisymm g 0 m a i p
        have h_pa := riemann_antisymm g 0 m p a i
        -- `R_{m a i p} - R_{m i a p} - R_{p m a i} = R_{m a i p} + R_{m i p a} + R_{m p a i} = 0`!
        have hcoeff : riemann g 0 m a i p - riemann g 0 m i a p - riemann g 0 p m a i = 0 := by
          linarith
        linear_combination hcoeff * K 0 m j
      have h2 : ∑ l : I, X 0 l * (∑ m : I, -riemann g 0 m j a l * K 0 i m) +
          ∑ l : I, (-∑ p : I, riemann g 0 p a l j * X 0 p) * K 0 i l = 0 := by
        have ha2 : ∑ l : I, (-∑ p : I, riemann g 0 p a l j * X 0 p) * K 0 i l =
            ∑ p : I, X 0 p * ∑ m : I, (-riemann g 0 p a m j * K 0 i m) := by
          trans ∑ l : I, ∑ p : I, -(riemann g 0 p a l j * X 0 p * K 0 i l)
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
        rw [ha2, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        suffices h0sum : ∑ m : I, (-riemann g 0 m j a p * K 0 i m + -riemann g 0 p a m j * K 0 i m) = 0 by
          rw [h0sum, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hpair := riemann_symm_pair_at_zero hg0 hn p a m j
        have hanti := riemann_antisymm g 0 m j p a
        linear_combination -(hpair + hanti) * K 0 i m
      have h3 : ∑ l : I, X 0 l * (∑ m : I, riemann g 0 m j i l * K 0 a m) -
          ∑ l : I, (-∑ p : I, riemann g 0 p i l j * X 0 p) * K 0 a l = 0 := by
        have ha3 : ∑ l : I, (-∑ p : I, riemann g 0 p i l j * X 0 p) * K 0 a l =
            ∑ p : I, X 0 p * ∑ m : I, (-riemann g 0 p i m j * K 0 a m) := by
          trans ∑ l : I, ∑ p : I, -(riemann g 0 p i l j * X 0 p * K 0 a l)
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ => by ring
        rw [ha3, ← Finset.sum_sub_distrib]
        refine Finset.sum_eq_zero fun p _ => ?_
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        suffices h0sum : ∑ m : I, (riemann g 0 m j i p * K 0 a m - -riemann g 0 p i m j * K 0 a m) = 0 by
          rw [h0sum, mul_zero]
        refine Finset.sum_eq_zero fun m _ => ?_
        have hpair := riemann_symm_pair_at_zero hg0 hn p i m j
        have hanti := riemann_antisymm g 0 m j p i
        linear_combination (hpair + hanti) * K 0 a m
      have hre : ∑ l : I, (X 0 l *
            (-(∑ m : I, (riemann g 0 m i a l * K 0 m j + riemann g 0 m j a l * K 0 i m)) +
              (∑ m : I, (riemann g 0 m a i l * K 0 m j + riemann g 0 m j i l * K 0 a m))) +
          (-∑ p : I, riemann g 0 p l a i * X 0 p) * K 0 l j +
          (-∑ p : I, riemann g 0 p a l j * X 0 p) * K 0 i l -
          (-∑ p : I, riemann g 0 p i l j * X 0 p) * K 0 a l) =
        (∑ l : I, X 0 l * (∑ m : I, (riemann g 0 m a i l * K 0 m j - riemann g 0 m i a l * K 0 m j)) +
          ∑ l : I, (-∑ p : I, riemann g 0 p l a i * X 0 p) * K 0 l j) +
        (∑ l : I, X 0 l * (∑ m : I, -riemann g 0 m j a l * K 0 i m) +
          ∑ l : I, (-∑ p : I, riemann g 0 p a l j * X 0 p) * K 0 i l) +
        (∑ l : I, X 0 l * (∑ m : I, riemann g 0 m j i l * K 0 a m) -
          ∑ l : I, (-∑ p : I, riemann g 0 p i l j * X 0 p) * K 0 a l) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
          mul_add, mul_sub, mul_neg, neg_mul]
        ring
      rw [hre, h1, h2, h3]; ring
    -- Assemble `curl Λ z w a i j = 0`:
    have hdiff_lie :
        (∑ l : I, (A z w a l * B z l i j + Wave3.KID.X w l * H z a l i j +
            covDerivMat g (covDerivVec g X) 0 a i l * K 0 l j + A z w i l * B z a l j +
            covDerivMat g (covDerivVec g X) 0 a j l * K 0 i l + A z w j l * B z a i l)) -
        (∑ l : I, (A z w i l * B z l a j + Wave3.KID.X w l * H z i l a j +
            covDerivMat g (covDerivVec g X) 0 i a l * K 0 l j + A z w a l * B z i l j +
            covDerivMat g (covDerivVec g X) 0 i j l * K 0 a l + A z w j l * B z i a l)) =
        ∑ l : I, (Wave3.KID.X w l * (H z l a i j - H z l i a j) +
          A z w a l * curlK z l i j + A z w i l * curlK z a l j + A z w j l * curlK z a i l +
          C z w j a l * K 0 i l - C z w j i l * K 0 a l) := by
      rw [← Finset.sum_sub_distrib]
      have hterm_eq : ∀ l : I,
          (A z w a l * B z l i j + Wave3.KID.X w l * H z a l i j +
            covDerivMat g (covDerivVec g X) 0 a i l * K 0 l j + A z w i l * B z a l j +
            covDerivMat g (covDerivVec g X) 0 a j l * K 0 i l + A z w j l * B z a i l) -
          (A z w i l * B z l a j + Wave3.KID.X w l * H z i l a j +
            covDerivMat g (covDerivVec g X) 0 i a l * K 0 l j + A z w a l * B z i l j +
            covDerivMat g (covDerivVec g X) 0 i j l * K 0 a l + A z w j l * B z i a l) =
          (Wave3.KID.X w l * (H z l a i j - H z l i a j) +
            A z w a l * curlK z l i j + A z w i l * curlK z a l j + A z w j l * curlK z a i l +
            C z w j a l * K 0 i l - C z w j i l * K 0 a l) +
          (Wave3.KID.X w l *
              (-(∑ m : I, (riemann g 0 m i a l * K 0 m j + riemann g 0 m j a l * K 0 i m)) +
                (∑ m : I, (riemann g 0 m a i l * K 0 m j + riemann g 0 m j i l * K 0 a m))) +
            (-∑ p : I, riemann g 0 p l a i * X 0 p) * K 0 l j +
            (-∑ p : I, riemann g 0 p a l j * X 0 p) * K 0 i l -
            (-∑ p : I, riemann g 0 p i l j * X 0 p) * K 0 a l) := fun l => by
        rw [hcomm_K1 l, hcomm_K2 l, hyano_aj l, hyano_ij l]
        have hcx := hcomm_X l
        unfold curlK
        linear_combination hcx * K 0 l j
      rw [Finset.sum_congr rfl fun l _ => hterm_eq l, Finset.sum_add_distrib, hcurv_cancel, add_zero]
    unfold curl
    change (∑ l : I, (curv (R z) a i j l * Wave3.KID.P w l +
      Wave3.KID.X w l * (H z l a i j - H z l i a j) +
      A z w a l * curlK z l i j + A z w i l * curlK z a l j + A z w j l * curlK z a i l +
      C z w j a l * K 0 i l - C z w j i l * K 0 a l)) -
      (Wave3.KID.P w a * G Λ z i j + w 0 * DG z a i j -
        Wave3.KID.P w i * G Λ z a j - w 0 * DG z i a j) = 0
    have hsplit_c : ∑ l : I, (curv (R z) a i j l * Wave3.KID.P w l +
        Wave3.KID.X w l * (H z l a i j - H z l i a j) +
        A z w a l * curlK z l i j + A z w i l * curlK z a l j + A z w j l * curlK z a i l +
        C z w j a l * K 0 i l - C z w j i l * K 0 a l) =
      (∑ l : I, curv (R z) a i j l * Wave3.KID.P w l) +
      (∑ l : I, (Wave3.KID.X w l * (H z l a i j - H z l i a j) +
        A z w a l * curlK z l i j + A z w i l * curlK z a l j + A z w j l * curlK z a i l +
        C z w j a l * K 0 i l - C z w j i l * K 0 a l)) := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]; ring
    rw [hsplit_c, ← hdiff_lie]
    linarith

/-! #### Gronwall prolongation uniqueness: zero 1-jet at `0` implies `(N, X) ≡ (0, 0)` on connected `O` -/

/-- Energy-decay Gronwall lemma on `[0, 1]` for a `C¹` vector function `W : ℝ → (Fin 10 → ℝ)`
satisfying `W 0 = 0` and `|W'_k(t)| ≤ M ∑_j |W_j(t)|`. -/
private lemma ode_zero_on_Icc {W W' : ℝ → Fin 10 → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h0 : W 0 = 0)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 10, HasDerivAt (fun s => W s k) (W' t k) t)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 10, |W' t k| ≤ M * ∑ j : Fin 10, |W t j|) :
    ∀ t ∈ Icc (0 : ℝ) 1, W t = 0 := by
  let q : ℝ → ℝ := fun t => ∑ k : Fin 10, (W t k) ^ 2
  let C : ℝ := 20 * M + 1
  let E : ℝ → ℝ := fun t => q t * Real.exp (-C * t)
  have hE_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt E (((∑ k : Fin 10, 2 * W t k * W' t k) - C * q t) * Real.exp (-C * t)) t := by
    intro t ht
    have hq : HasDerivAt q (∑ k : Fin 10, 2 * W t k * W' t k) t := by
      have h1 := HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) => (hdiff t ht k).pow 2
      convert h1 using 1
      refine Finset.sum_congr rfl fun k _ => by ring
    have hexp : HasDerivAt (fun s => Real.exp (-C * s)) (-C * Real.exp (-C * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ => -C * s) (-C) t := by
        simpa using (hasDerivAt_id t).const_mul (-C)
      simpa [mul_comm] using hlin.exp
    have hmul := hq.mul hexp
    convert hmul using 1; ring
  have hE_nonpos : ∀ t ∈ Icc (0 : ℝ) 1,
      ((∑ k : Fin 10, 2 * W t k * W' t k) - C * q t) * Real.exp (-C * t) ≤ 0 := by
    intro t ht
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    have hcs : (∑ j : Fin 10, |W t j|) ^ 2 ≤ 10 * q t := by
      have hsq_nn : 0 ≤ ∑ j : Fin 10, ∑ k : Fin 10, (|W t j| - |W t k|) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ j : Fin 10, ∑ k : Fin 10, (|W t j| - |W t k|) ^ 2 =
          20 * q t - 2 * (∑ j : Fin 10, |W t j|) ^ 2 := by
        have h1 : ∀ j k : Fin 10, (|W t j| - |W t k|) ^ 2 =
            (W t j) ^ 2 + (W t k) ^ 2 - 2 * (|W t j| * |W t k|) := fun j k => by
          rw [sub_sq, sq_abs, sq_abs]; ring
        simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
          ← Finset.mul_sum, ← Finset.sum_mul]
        dsimp only [q]; rw [sq]; ring
      linarith
    have hstep : ∑ k : Fin 10, 2 * W t k * W' t k ≤ 20 * M * q t := by
      calc
        ∑ k : Fin 10, 2 * W t k * W' t k
            ≤ ∑ k : Fin 10, 2 * |W t k| * |W' t k| := Finset.sum_le_sum fun k _ => by
              have h1 := le_abs_self (2 * W t k * W' t k)
              rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h1
              exact h1
        _ ≤ ∑ k : Fin 10, 2 * |W t k| * (M * ∑ j : Fin 10, |W t j|) := Finset.sum_le_sum fun k _ =>
              mul_le_mul_of_nonneg_left (hbound t ht k) (by positivity)
        _ = 2 * M * (∑ j : Fin 10, |W t j|) ^ 2 := by
              rw [sq, ← Finset.sum_mul, ← Finset.mul_sum]
              ring
        _ ≤ 2 * M * (10 * q t) := mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = 20 * M * q t := by ring
    have hq_nn : 0 ≤ q t := Finset.sum_nonneg fun k _ => sq_nonneg _
    dsimp only [C]
    linarith
  have hE_cont : ContinuousOn E (Icc 0 1) := fun t ht => (hE_deriv t ht).continuousAt.continuousWithinAt
  have hE_anti : AntitoneOn E (Icc 0 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 1) hE_cont
      (fun t ht => (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hE_deriv t (interior_subset ht)).deriv]
        exact hE_nonpos t (interior_subset ht))
  intro t ht
  have hle : E t ≤ E 0 := hE_anti (left_mem_Icc.mpr zero_le_one) ht ht.1
  have hE0 : E 0 = 0 := by simp [E, q, h0]
  rw [hE0] at hle
  have hq0 : q t ≤ 0 := nonpos_of_mul_nonpos_left hle (Real.exp_pos _)
  funext k
  have hk : (W t k) ^ 2 ≤ 0 := by
    have hle_sum : (W t k) ^ 2 ≤ q t :=
      Finset.single_le_sum (f := fun j => (W t j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ k)
    linarith
  exact sq_eq_zero_iff.mp (le_antisymm hk (sq_nonneg _))

/-- Pointwise covariant 1-jet state `W_x(N, X) ∈ ℝ¹⁰`:
`(N(x), ∂_i N(x), X_i(x), Ω_{01}(x), Ω_{02}(x), Ω_{12}(x))` where
`Ω_{ij} = (1/2)(∇_i X_j - ∇_j X_i)`. -/
def kidPointState (g : Vec 3 → SMat 3) (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) (x : Vec 3) : State :=
  ![N x, pderiv 0 N x, pderiv 1 N x, pderiv 2 N x,
    X x 0, X x 1, X x 2,
    (1 / 2 : ℝ) * (covDerivVec g X x 0 1 - covDerivVec g X x 1 0),
    (1 / 2 : ℝ) * (covDerivVec g X x 0 2 - covDerivVec g X x 2 0),
    (1 / 2 : ℝ) * (covDerivVec g X x 1 2 - covDerivVec g X x 2 1)]

private lemma kidPointState_zero_iff_kidJetState {g : Vec 3 → SMat 3} (hn : NormalAtZero g)
    (N : Vec 3 → ℝ) (X : Vec 3 → Vec 3) :
    kidPointState g N X 0 = 0 ↔ kidJetState N X = 0 := by
  rw [kidJetState_eq_zero_iff]
  constructor
  · intro h
    have hc : ∀ k : Fin 10, kidPointState g N X 0 k = 0 := fun k => congrFun h k
    have h0 : N 0 = 0 := hc 0
    have h1 : pderiv 0 N 0 = 0 := hc 1
    have h2 : pderiv 1 N 0 = 0 := hc 2
    have h3 : pderiv 2 N 0 = 0 := hc 3
    have h4 : X 0 0 = 0 := hc 4
    have h5 : X 0 1 = 0 := hc 5
    have h6 : X 0 2 = 0 := hc 6
    have h7 : (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 0) 0) = 0 := by
      have hh := hc 7; change (1 / 2 : ℝ) * (covDerivVec g X 0 0 1 - covDerivVec g X 0 1 0) = 0 at hh
      rwa [covDerivVec_at_zero_normal hn, covDerivVec_at_zero_normal hn] at hh
    have h8 : (1 / 2 : ℝ) * (pderiv 0 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 0) 0) = 0 := by
      have hh := hc 8; change (1 / 2 : ℝ) * (covDerivVec g X 0 0 2 - covDerivVec g X 0 2 0) = 0 at hh
      rwa [covDerivVec_at_zero_normal hn, covDerivVec_at_zero_normal hn] at hh
    have h9 : (1 / 2 : ℝ) * (pderiv 1 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 1) 0) = 0 := by
      have hh := hc 9; change (1 / 2 : ℝ) * (covDerivVec g X 0 1 2 - covDerivVec g X 0 2 1) = 0 at hh
      rwa [covDerivVec_at_zero_normal hn, covDerivVec_at_zero_normal hn] at hh
    refine ⟨h0, fun i => by fin_cases i <;> assumption, fun i => by fin_cases i <;> assumption,
      fun i j => by
        fin_cases i <;> fin_cases j
        · change pderiv 0 (fun y => X y 0) 0 - pderiv 0 (fun y => X y 0) 0 = 0; ring
        · change pderiv 0 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 0) 0 = 0; linarith
        · change pderiv 0 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 0) 0 = 0; linarith
        · change pderiv 1 (fun y => X y 0) 0 - pderiv 0 (fun y => X y 1) 0 = 0; linarith
        · change pderiv 1 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 1) 0 = 0; ring
        · change pderiv 1 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 1) 0 = 0; linarith
        · change pderiv 2 (fun y => X y 0) 0 - pderiv 0 (fun y => X y 2) 0 = 0; linarith
        · change pderiv 2 (fun y => X y 1) 0 - pderiv 1 (fun y => X y 2) 0 = 0; linarith
        · change pderiv 2 (fun y => X y 2) 0 - pderiv 2 (fun y => X y 2) 0 = 0; ring⟩
  · rintro ⟨hN, hX, hp, hF⟩
    funext k
    fin_cases k
    · exact hN
    · exact hp 0
    · exact hp 1
    · exact hp 2
    · exact hX 0
    · exact hX 1
    · exact hX 2
    · change (1 / 2 : ℝ) * (covDerivVec g X 0 0 1 - covDerivVec g X 0 1 0) = 0
      rw [covDerivVec_at_zero_normal hn, covDerivVec_at_zero_normal hn, hF 0 1]; ring
    · change (1 / 2 : ℝ) * (covDerivVec g X 0 0 2 - covDerivVec g X 0 2 0) = 0
      rw [covDerivVec_at_zero_normal hn, covDerivVec_at_zero_normal hn, hF 0 2]; ring
    · change (1 / 2 : ℝ) * (covDerivVec g X 0 1 2 - covDerivVec g X 0 2 1) = 0
      rw [covDerivVec_at_zero_normal hn, covDerivVec_at_zero_normal hn, hF 1 2]; ring

/-- Linear prolongation ODE matrix coefficients for `∂_k (kidPointState g N X)` along a smooth KID. -/
private def kidProlongApply (Λ : ℝ) (g K : Vec 3 → SMat 3) (x : Vec 3) (k : I) (w : State) : State :=
  let Nv : ℝ := w 0
  let pv : Vec 3 := ![w 1, w 2, w 3]
  let Xv : Vec 3 := ![w 4, w 5, w 6]
  let Om : SMat 3 := ![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]]
  let dX : SMat 3 := fun i j => Om i j + Nv * K x i j
  let Gx : SMat 3 := fun i j =>
    ricci g x i j - 2 * kSquare g K x i j + traceMat g K x * K x i j - Λ * g x i j
  let lieK : SMat 3 := fun i j =>
    ∑ l : I, ∑ m : I, invMetric g x l m *
      (Xv m * covDerivMat g K x l i j + dX i m * K x l j + dX j m * K x l i)
  let dp : Vec 3 := fun j =>
    lieK k j + Nv * Gx k j + ∑ l : I, christoffel g x l k j * pv l
  let dXv : Vec 3 := fun j =>
    dX k j + ∑ l : I, christoffel g x l k j * Xv l
  let dOm : SMat 3 := fun i j =>
    (∑ l : I, riemann g x l k i j * Xv l) +
    (pv i * K x j k + Nv * covDerivMat g K x i j k - pv j * K x i k - Nv * covDerivMat g K x j i k) +
    ∑ l : I, (christoffel g x l k i * Om l j + christoffel g x l k j * Om i l)
  ![pv k, dp 0, dp 1, dp 2, dXv 0, dXv 1, dXv 2, dOm 0 1, dOm 0 2, dOm 1 2]

private lemma kidProlongApply_isLinear (Λ : ℝ) (g K : Vec 3 → SMat 3) (x : Vec 3) (k : I) :
    ∀ w : State, kidProlongApply Λ g K x k w =
      fun r => ∑ c : Fin 10, kidProlongApply Λ g K x k (Pi.single c 1) r * w c := by
  have hpv : ∀ i : I, Row (fun w : State => (![w 1, w 2, w 3] : Vec 3) i) := fun i => by
    fin_cases i <;> exact Row.coord _
  have hXv : ∀ i : I, Row (fun w : State => (![w 4, w 5, w 6] : Vec 3) i) := fun i => by
    fin_cases i <;> exact Row.coord _
  have hOm : ∀ i j : I, Row (fun w : State =>
      (![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) i j) := Row.rot
  have hdX : ∀ i j : I, Row (fun w : State =>
      (![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) i j + w 0 * K x i j) :=
    fun i j => (hOm i j).add ((Row.coord 0).mul _)
  have hdp : ∀ j : I, Row (fun w : State =>
      (∑ l : I, ∑ m : I, invMetric g x l m *
        ((![w 4, w 5, w 6] : Vec 3) m * covDerivMat g K x l k j +
          ((![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) k m + w 0 * K x k m) * K x l j +
          ((![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) j m + w 0 * K x j m) * K x l k)) +
      w 0 * (ricci g x k j - 2 * kSquare g K x k j + traceMat g K x * K x k j - Λ * g x k j) +
      ∑ l : I, christoffel g x l k j * (![w 1, w 2, w 3] : Vec 3) l) := fun j =>
    ((Row.sum _ fun l => Row.sum _ fun m => Row.left _
      ((((hXv m).mul _).add ((hdX k m).mul _)).add ((hdX j m).mul _))).add
      ((Row.coord 0).mul _)).add
      (Row.sum _ fun l => Row.left _ (hpv l))
  have hdXv : ∀ j : I, Row (fun w : State =>
      ((![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) k j + w 0 * K x k j) +
      ∑ l : I, christoffel g x l k j * (![w 4, w 5, w 6] : Vec 3) l) := fun j =>
    (hdX k j).add (Row.sum _ fun l => Row.left _ (hXv l))
  have hdOm : ∀ i j : I, Row (fun w : State =>
      (∑ l : I, riemann g x l k i j * (![w 4, w 5, w 6] : Vec 3) l) +
      ((![w 1, w 2, w 3] : Vec 3) i * K x j k + w 0 * covDerivMat g K x i j k -
        (![w 1, w 2, w 3] : Vec 3) j * K x i k - w 0 * covDerivMat g K x j i k) +
      ∑ l : I, (christoffel g x l k i * (![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) l j +
        christoffel g x l k j * (![![0, w 7, w 8], ![-w 7, 0, w 9], ![-w 8, -w 9, 0]] : SMat 3) i l)) :=
    fun i j =>
      ((Row.sum _ fun l => Row.left _ (hXv l)).add
        (((((hpv i).mul _).add ((Row.coord 0).mul _)).sub ((hpv j).mul _)).sub ((Row.coord 0).mul _))).add
        (Row.sum _ fun l => (Row.left _ (hOm l j)).add (Row.left _ (hOm i l)))
  intro w
  funext r
  have hr : Row (fun u => kidProlongApply Λ g K x k u r) := by
    fin_cases r
    · exact hpv k
    · exact hdp 0
    · exact hdp 1
    · exact hdp 2
    · exact hdXv 0
    · exact hdXv 1
    · exact hdXv 2
    · exact hdOm 0 1
    · exact hdOm 0 2
    · exact hdOm 1 2
  exact (hr w).symm

private lemma kidProlong_pderiv {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {X : Vec 3 → Vec 3}
    (hd : SmoothDataOn O g K) (hkid : SmoothKID Λ g K O N X)
    {x : Vec 3} (hx : x ∈ O) (k : I) (r : Fin 10) :
    pderiv k (fun y => kidPointState g N X y r) x =
      kidProlongApply Λ g K x k (kidPointState g N X x) r := by
  have hg := hd.metricAt hx
  have hK := hd.kSmoothAt hx
  have hN : ContDiffAt ℝ ∞ N x := hkid.1.contDiffAt (hd.1.mem_nhds hx)
  have hX : ContDiffAt ℝ ∞ X x := hkid.2.1.contDiffAt (hd.1.mem_nhds hx)
  have hOm_eq : ∀ i j,
      (![![0, kidPointState g N X x 7, kidPointState g N X x 8],
         ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
         ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) i j =
      (1 / 2 : ℝ) * (covDerivVec g X x i j - covDerivVec g X x j i) := fun i j => by
    fin_cases i <;> fin_cases j <;> simp [kidPointState] <;> ring
  have hdX_eq : ∀ i j,
      (1 / 2 : ℝ) * (covDerivVec g X x i j - covDerivVec g X x j i) + N x * K x i j =
        covDerivVec g X x i j := fun i j => by
    have h1 := hkid.2.2.1 x hx i j
    unfold lieDerivMetric at h1; linarith
  have hdp_eq : ∀ j,
      pderiv k (pderiv j N) x =
        lieDerivMat g X K x k j +
          N x * (ricci g x k j - 2 * kSquare g K x k j + traceMat g K x * K x k j - Λ * g x k j) +
          ∑ l : I, christoffel g x l k j * pderiv l N x := fun j => by
    have h2 := hkid.2.2.2 x hx k j
    unfold hessian covDerivVec at h2; linarith
  have hdOm_eq : ∀ i j,
      pderiv k (fun y => (1 / 2 : ℝ) * (covDerivVec g X y i j - covDerivVec g X y j i)) x =
        (∑ l : I, riemann g x l k i j * X x l) +
        (pderiv i N x * K x j k + N x * covDerivMat g K x i j k -
          pderiv j N x * K x i k - N x * covDerivMat g K x j i k) +
        ∑ l : I, (christoffel g x l k i *
            ((1 / 2 : ℝ) * (covDerivVec g X x l j - covDerivVec g X x j l)) +
          christoffel g x l k j *
            ((1 / 2 : ℝ) * (covDerivVec g X x i l - covDerivVec g X x l i))) := fun i j => by
    have hkp := killing_prolongation hg hX k i j
    have hlie_ev : lieDerivMetric g X =ᶠ[𝓝 x] fun y a b => 2 * N y * K y a b := by
      filter_upwards [hd.1.mem_nhds hx] with y hy
      funext a b; linarith [hkid.2.2.1 y hy a b]
    have hcov_2NK : ∀ a b c,
        covDerivMat g (lieDerivMetric g X) x a b c =
          2 * (pderiv a N x * K x b c + N x * covDerivMat g K x a b c) := fun a b c => by
      unfold covDerivMat
      rw [pderiv_congr a (hlie_ev.mono fun y hy => congrFun (congrFun hy b) c)]
      have hpt : ∀ p q, lieDerivMetric g X x p q = 2 * N x * K x p q :=
        fun p q => congrFun (congrFun hlie_ev.self_of_nhds p) q
      have hsum : ∑ m : I, (christoffel g x m a b * lieDerivMetric g X x m c +
          christoffel g x m a c * lieDerivMetric g X x b m) =
        2 * N x * ∑ m : I, (christoffel g x m a b * K x m c + christoffel g x m a c * K x b m) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun m _ => by rw [hpt m c, hpt b m]; ring
      rw [pderiv_mul a (f := fun y => 2 * N y) ((hN.differentiableAt (by simp)).const_mul 2)
            ((contDiffAt_pi.mp (contDiffAt_pi.mp hK b) c).differentiableAt (by simp)),
          pderiv_const_mul a 2 (hN.differentiableAt (by simp)), hsum]
      ring
    conv at hkp => lhs; unfold covDerivMat
    rw [hcov_2NK i j k, hcov_2NK j i k] at hkp
    dsimp only at hkp
    linarith
  have hN0 : kidPointState g N X x 0 = N x := rfl
  have hP_eq : ∀ l, (![kidPointState g N X x 1, kidPointState g N X x 2, kidPointState g N X x 3] : Vec 3) l =
      pderiv l N x := fun l => by fin_cases l <;> rfl
  have hX_eq : ∀ l, (![kidPointState g N X x 4, kidPointState g N X x 5, kidPointState g N X x 6] : Vec 3) l =
      X x l := fun l => by fin_cases l <;> rfl
  have hlie_rewrite : ∀ j,
      (∑ l : I, ∑ m : I, invMetric g x l m *
        ((![kidPointState g N X x 4, kidPointState g N X x 5, kidPointState g N X x 6] : Vec 3) m *
          covDerivMat g K x l k j +
        ((![![0, kidPointState g N X x 7, kidPointState g N X x 8],
            ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
            ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) k m +
          kidPointState g N X x 0 * K x k m) * K x l j +
        ((![![0, kidPointState g N X x 7, kidPointState g N X x 8],
            ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
            ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) j m +
          kidPointState g N X x 0 * K x j m) * K x l k)) =
      lieDerivMat g X K x k j := fun j => by
    unfold lieDerivMat
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun m _ => ?_
    rw [hOm_eq k m, hOm_eq j m, hN0, hdX_eq k m, hdX_eq j m, hX_eq m]
  have hstep_dp : ∀ j : I,
      pderiv k (pderiv j N) x =
        (∑ l : I, ∑ m : I, invMetric g x l m *
          ((![kidPointState g N X x 4, kidPointState g N X x 5, kidPointState g N X x 6] : Vec 3) m *
            covDerivMat g K x l k j +
          ((![![0, kidPointState g N X x 7, kidPointState g N X x 8],
              ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
              ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) k m +
            kidPointState g N X x 0 * K x k m) * K x l j +
          ((![![0, kidPointState g N X x 7, kidPointState g N X x 8],
              ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
              ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) j m +
            kidPointState g N X x 0 * K x j m) * K x l k)) +
        kidPointState g N X x 0 * (ricci g x k j - 2 * kSquare g K x k j + traceMat g K x * K x k j - Λ * g x k j) +
        ∑ l : I, christoffel g x l k j *
          (![kidPointState g N X x 1, kidPointState g N X x 2, kidPointState g N X x 3] : Vec 3) l := fun j => by
    rw [hlie_rewrite j, hdp_eq j, hN0]
    exact congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l _ => by rw [hP_eq l])
  have hstep_dX : ∀ j : I,
      pderiv k (fun y => X y j) x =
        ((![![0, kidPointState g N X x 7, kidPointState g N X x 8],
            ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
            ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) k j +
          kidPointState g N X x 0 * K x k j) +
        ∑ l : I, christoffel g x l k j *
          (![kidPointState g N X x 4, kidPointState g N X x 5, kidPointState g N X x 6] : Vec 3) l := fun j => by
    rw [hOm_eq k j, hN0, hdX_eq k j]
    unfold covDerivVec
    have hsum : ∑ l : I, christoffel g x l k j *
        (![kidPointState g N X x 4, kidPointState g N X x 5, kidPointState g N X x 6] : Vec 3) l =
        ∑ l : I, christoffel g x l k j * X x l :=
      Finset.sum_congr rfl fun l _ => by rw [hX_eq l]
    rw [hsum]; ring
  have hstep_dOm : ∀ i j : I,
      pderiv k (fun y => (1 / 2 : ℝ) * (covDerivVec g X y i j - covDerivVec g X y j i)) x =
        (∑ l : I, riemann g x l k i j *
          (![kidPointState g N X x 4, kidPointState g N X x 5, kidPointState g N X x 6] : Vec 3) l) +
        ((![kidPointState g N X x 1, kidPointState g N X x 2, kidPointState g N X x 3] : Vec 3) i * K x j k +
          kidPointState g N X x 0 * covDerivMat g K x i j k -
          (![kidPointState g N X x 1, kidPointState g N X x 2, kidPointState g N X x 3] : Vec 3) j * K x i k -
          kidPointState g N X x 0 * covDerivMat g K x j i k) +
        ∑ l : I, (christoffel g x l k i *
            (![![0, kidPointState g N X x 7, kidPointState g N X x 8],
               ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
               ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) l j +
          christoffel g x l k j *
            (![![0, kidPointState g N X x 7, kidPointState g N X x 8],
               ![-kidPointState g N X x 7, 0, kidPointState g N X x 9],
               ![-kidPointState g N X x 8, -kidPointState g N X x 9, 0]] : SMat 3) i l) := fun i j => by
    rw [hdOm_eq i j, hN0, hP_eq i, hP_eq j]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (Finset.sum_congr rfl fun l _ => by rw [hX_eq l]) rfl)
      (Finset.sum_congr rfl fun l _ => by rw [hOm_eq l j, hOm_eq i l])
  fin_cases r
  · exact (hP_eq k).symm
  · exact hstep_dp 0
  · exact hstep_dp 1
  · exact hstep_dp 2
  · exact hstep_dX 0
  · exact hstep_dX 1
  · exact hstep_dX 2
  · exact hstep_dOm 0 1
  · exact hstep_dOm 0 2
  · exact hstep_dOm 1 2

private lemma kidProlongApply_continuousOn {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (k : I) (w : State) (r : Fin 10) :
    ContinuousOn (fun x => kidProlongApply Λ g K x k w r) O := by
  intro x hx
  have hg := hd.metricAt hx
  have hK := hd.kSmoothAt hx
  have hinv := invMetric_contDiffAt hg
  have hsq : ∀ i j, ContDiffAt ℝ ∞ (fun y => kSquare g K y i j) x := fun i j =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      ((contDiffAt_pi.mp (contDiffAt_pi.mp hK i) a).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b)).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hK b) j)
  have htr : ContDiffAt ℝ ∞ (traceMat g K) x :=
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ =>
      (contDiffAt_pi.mp (contDiffAt_pi.mp hinv a) b).mul
        (contDiffAt_pi.mp (contDiffAt_pi.mp hK a) b)
  have hcd : ContDiffAt ℝ ∞ (fun y => kidProlongApply Λ g K y k w r) x := by
    fin_cases r
    · exact contDiffAt_const
    · exact ((ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
          (((contDiffAt_const.mul (covDerivMat_contDiffAt hg hK l k 0)).add
            ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) m))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) 0))).add
            ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 0) m))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) k)))).add
        (contDiffAt_const.mul ((((ricci_contDiffAt hg k 0).sub (contDiffAt_const.mul (hsq k 0))).add
          (htr.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) 0))).sub
          (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt k) 0))))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k 0).mul contDiffAt_const)
    · exact ((ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
          (((contDiffAt_const.mul (covDerivMat_contDiffAt hg hK l k 1)).add
            ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) m))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) 1))).add
            ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 1) m))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) k)))).add
        (contDiffAt_const.mul ((((ricci_contDiffAt hg k 1).sub (contDiffAt_const.mul (hsq k 1))).add
          (htr.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) 1))).sub
          (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt k) 1))))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k 1).mul contDiffAt_const)
    · exact ((ContDiffAt.sum fun l _ => ContDiffAt.sum fun m _ =>
        (contDiffAt_pi.mp (contDiffAt_pi.mp hinv l) m).mul
          (((contDiffAt_const.mul (covDerivMat_contDiffAt hg hK l k 2)).add
            ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) m))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) 2))).add
            ((contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 2) m))).mul
              (contDiffAt_pi.mp (contDiffAt_pi.mp hK l) k)))).add
        (contDiffAt_const.mul ((((ricci_contDiffAt hg k 2).sub (contDiffAt_const.mul (hsq k 2))).add
          (htr.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) 2))).sub
          (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hg.contDiffAt k) 2))))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k 2).mul contDiffAt_const)
    · exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) 0))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k 0).mul contDiffAt_const)
    · exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) 1))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k 1).mul contDiffAt_const)
    · exact (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK k) 2))).add
        (ContDiffAt.sum fun l _ => (christoffel_contDiffAt hg l k 2).mul contDiffAt_const)
    · exact ((ContDiffAt.sum fun l _ => (riemann_contDiffAt hg l k 0 1).mul contDiffAt_const).add
        ((((contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 1) k)).add
          (contDiffAt_const.mul (covDerivMat_contDiffAt hg hK 0 1 k))).sub
          (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 0) k))).sub
          (contDiffAt_const.mul (covDerivMat_contDiffAt hg hK 1 0 k)))).add
        (ContDiffAt.sum fun l _ => ((christoffel_contDiffAt hg l k 0).mul contDiffAt_const).add
          ((christoffel_contDiffAt hg l k 1).mul contDiffAt_const))
    · exact ((ContDiffAt.sum fun l _ => (riemann_contDiffAt hg l k 0 2).mul contDiffAt_const).add
        ((((contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 2) k)).add
          (contDiffAt_const.mul (covDerivMat_contDiffAt hg hK 0 2 k))).sub
          (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 0) k))).sub
          (contDiffAt_const.mul (covDerivMat_contDiffAt hg hK 2 0 k)))).add
        (ContDiffAt.sum fun l _ => ((christoffel_contDiffAt hg l k 0).mul contDiffAt_const).add
          ((christoffel_contDiffAt hg l k 2).mul contDiffAt_const))
    · exact ((ContDiffAt.sum fun l _ => (riemann_contDiffAt hg l k 1 2).mul contDiffAt_const).add
        ((((contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 2) k)).add
          (contDiffAt_const.mul (covDerivMat_contDiffAt hg hK 1 2 k))).sub
          (contDiffAt_const.mul (contDiffAt_pi.mp (contDiffAt_pi.mp hK 1) k))).sub
          (contDiffAt_const.mul (covDerivMat_contDiffAt hg hK 2 1 k)))).add
        (ContDiffAt.sum fun l _ => ((christoffel_contDiffAt hg l k 1).mul contDiffAt_const).add
          ((christoffel_contDiffAt hg l k 2).mul contDiffAt_const))
  exact hcd.continuousAt.continuousWithinAt

private lemma kidPointState_zero_along_segment {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {X : Vec 3 → Vec 3}
    (hd : SmoothDataOn O g K) (hkid : SmoothKID Λ g K O N X)
    {x₀ x₁ : Vec 3} (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x₀ + t • (x₁ - x₀) ∈ O)
    (hz : kidPointState g N X x₀ = 0) :
    kidPointState g N X x₁ = 0 := by
  let γ : ℝ → Vec 3 := fun t => x₀ + t • (x₁ - x₀)
  let v : Vec 3 := x₁ - x₀
  let W : ℝ → State := fun t => kidPointState g N X (γ t)
  let W' : ℝ → State := fun t r => ∑ k : I, v k * kidProlongApply Λ g K (γ t) k (W t) r
  have hγ_cont : Continuous γ := by unfold γ; fun_prop
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
    simpa only [zero_add, one_smul] using
      (hasDerivAt_const t x₀).fun_add ((hasDerivAt_id' t).smul_const v)
  have hW_diff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin 10,
      HasDerivAt (fun s => W s r) (W' t r) t := by
    intro t ht r
    have hxt : γ t ∈ O := hseg t ht
    have hg := hd.metricAt hxt
    have hN : ContDiffAt ℝ ∞ N (γ t) := hkid.1.contDiffAt (hd.1.mem_nhds hxt)
    have hX : ContDiffAt ℝ ∞ X (γ t) := hkid.2.1.contDiffAt (hd.1.mem_nhds hxt)
    have hcd_r : ContDiffAt ℝ ∞ (fun y => kidPointState g N X y r) (γ t) := by
      fin_cases r
      · exact hN
      · exact pderiv_contDiffAt 0 hN
      · exact pderiv_contDiffAt 1 hN
      · exact pderiv_contDiffAt 2 hN
      · exact contDiffAt_pi.mp hX 0
      · exact contDiffAt_pi.mp hX 1
      · exact contDiffAt_pi.mp hX 2
      · exact contDiffAt_const.mul ((covDerivVec_contDiffAt hg hX 0 1).sub (covDerivVec_contDiffAt hg hX 1 0))
      · exact contDiffAt_const.mul ((covDerivVec_contDiffAt hg hX 0 2).sub (covDerivVec_contDiffAt hg hX 2 0))
      · exact contDiffAt_const.mul ((covDerivVec_contDiffAt hg hX 1 2).sub (covDerivVec_contDiffAt hg hX 2 1))
    have hcomp := (hcd_r.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hval : (fderiv ℝ (fun y => kidPointState g N X y r) (γ t)) v = W' t r := by
      have hv_sum : v = ∑ k : I, v k • eVec k := by
        funext j; simp [eVec, Pi.single_apply]
      conv_lhs => rw [hv_sum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul, ← pderiv_eq_fderiv, kidProlong_pderiv hd hkid hxt k r]
    rw [← hval]
    exact hcomp
  -- Uniform bound `M` on the linear coefficients along the compact segment `γ '' [0, 1] ⊆ O`:
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : Fin 10, |W' t r| ≤ M * ∑ c : Fin 10, |W t c| := by
    have hcoeff_bd : ∀ k : I, ∀ r c : Fin 10, ∃ B : ℝ, 0 ≤ B ∧
        ∀ t ∈ Icc (0 : ℝ) 1, |v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r| ≤ B := by
      intro k r c
      have hcont : ContinuousOn (fun t => v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r) (Icc 0 1) :=
        continuousOn_const.mul ((kidProlongApply_continuousOn hd k (Pi.single c 1) r).comp
          hγ_cont.continuousOn (fun t ht => hseg t ht))
      obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
      exact ⟨max B 0, le_max_right _ _, fun t ht => by
        have h1 : |v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r| ≤ B := by
          simpa [Real.norm_eq_abs] using hB t ht
        exact h1.trans (le_max_left _ _)⟩
    choose B hBnn hB using hcoeff_bd
    let M : ℝ := ∑ k : I, ∑ r : Fin 10, ∑ c : Fin 10, B k r c
    refine ⟨M, Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun r _ => Finset.sum_nonneg fun c _ => hBnn k r c, ?_⟩
    intro t ht r
    have hlin : W' t r = ∑ c : Fin 10, (∑ k : I, v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r) * W t c := by
      unfold W'
      conv_lhs =>
        arg 2; ext k
        rw [congrFun (kidProlongApply_isLinear Λ g K (γ t) k (W t)) r, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hlin]
    calc
      |∑ c : Fin 10, (∑ k : I, v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r) * W t c|
          ≤ ∑ c : Fin 10, |(∑ k : I, v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r) * W t c| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c : Fin 10, M * |W t c| := Finset.sum_le_sum fun c _ => by
            rw [abs_mul]
            apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
            calc
              |∑ k : I, v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r|
                  ≤ ∑ k : I, |v k * kidProlongApply Λ g K (γ t) k (Pi.single c 1) r| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ k : I, B k r c := Finset.sum_le_sum fun k _ => hB k r c t ht
              _ ≤ ∑ k : I, ∑ r' : Fin 10, ∑ c' : Fin 10, B k r' c' :=
                    Finset.sum_le_sum fun k _ =>
                      (Finset.single_le_sum (f := fun c' => B k r c') (fun c' _ => hBnn k r c') (Finset.mem_univ c)).trans
                      (Finset.single_le_sum (f := fun r' => ∑ c' : Fin 10, B k r' c')
                        (fun r' _ => Finset.sum_nonneg fun c' _ => hBnn k r' c') (Finset.mem_univ r))
      _ = M * ∑ c : Fin 10, |W t c| := by rw [← Finset.mul_sum]
  obtain ⟨M, hM, hbd⟩ := hM_exists
  have hW0 : W 0 = 0 := by simpa [W, γ] using hz
  have hW1 := ode_zero_on_Icc hM hW0 hW_diff hbd 1 (right_mem_Icc.mpr zero_le_one)
  simpa [W, γ, v] using hW1

/-- **Unique Continuation of Smooth KIDs**:
If `(N, X)` satisfies the smooth KID PDE on a connected open neighborhood `O` of `0`
and its 1-jet at `0` vanishes (`kidJetState N X = 0`), then `(N, X) ≡ (0, 0)` everywhere on `O`. -/
theorem smooth_kid_zero_of_jet_zero {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {X : Vec 3 → Vec 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hconn : IsPreconnected O)
    (hkid : SmoothKID Λ g K O N X) (hz : kidJetState N X = 0) :
    ∀ x ∈ O, N x = 0 ∧ X x = 0 := by
  let Z : Set (Vec 3) := {x | kidPointState g N X x = 0}
  have hcont : ContinuousOn (kidPointState g N X) O := by
    refine continuousOn_pi.mpr fun r x hx => ?_
    have hg := hd.metricAt hx
    have hN : ContDiffAt ℝ ∞ N x := hkid.1.contDiffAt (hd.1.mem_nhds hx)
    have hX : ContDiffAt ℝ ∞ X x := hkid.2.1.contDiffAt (hd.1.mem_nhds hx)
    have hcd : ContDiffAt ℝ ∞ (fun y => kidPointState g N X y r) x := by
      fin_cases r
      · exact hN
      · exact pderiv_contDiffAt 0 hN
      · exact pderiv_contDiffAt 1 hN
      · exact pderiv_contDiffAt 2 hN
      · exact contDiffAt_pi.mp hX 0
      · exact contDiffAt_pi.mp hX 1
      · exact contDiffAt_pi.mp hX 2
      · exact contDiffAt_const.mul ((covDerivVec_contDiffAt hg hX 0 1).sub (covDerivVec_contDiffAt hg hX 1 0))
      · exact contDiffAt_const.mul ((covDerivVec_contDiffAt hg hX 0 2).sub (covDerivVec_contDiffAt hg hX 2 0))
      · exact contDiffAt_const.mul ((covDerivVec_contDiffAt hg hX 1 2).sub (covDerivVec_contDiffAt hg hX 2 1))
    exact hcd.continuousAt.continuousWithinAt
  -- `O ∩ Z` is open: if `x₀ ∈ O ∩ Z`, every point in a ball `ball x₀ r ⊆ O` connects by a segment!
  have hOZ_open : IsOpen (O ∩ Z) := by
    rw [Metric.isOpen_iff]
    intro x₀ ⟨hx₀, hz₀⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hd.1 x₀ hx₀
    refine ⟨r, hr, fun x₁ hx₁ => ⟨hball hx₁, ?_⟩⟩
    apply kidPointState_zero_along_segment hd hkid _ hz₀
    intro t ht
    apply hball
    rw [Metric.mem_ball] at hx₁ ⊢
    have hdist : dist (x₀ + t • (x₁ - x₀)) x₀ = t * dist x₁ x₀ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, dist_eq_norm]
    rw [hdist]
    exact (mul_le_of_le_one_left dist_nonneg ht.2).trans_lt hx₁
  -- `O \ Z` is also open in `ℝ³` because `kidPointState` is continuous on open `O`!
  have hO_compl_open : IsOpen (O \ Z) := by
    have h1 : IsOpen (O ∩ kidPointState g N X ⁻¹' ({0} : Set State)ᶜ) :=
      hcont.isOpen_inter_preimage hd.1 isClosed_singleton.isOpen_compl
    convert h1 using 1
    ext x; simp [Z]
  have hsub : O ⊆ (O ∩ Z) ∪ (O \ Z) := fun x hx => by
    by_cases h : x ∈ Z
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have h0_mem : (0 : Vec 3) ∈ O ∩ (O ∩ Z) :=
    ⟨hd.2.1, hd.2.1, (kidPointState_zero_iff_kidJetState hn N X).mpr hz⟩
  have hempty : (O ∩ (O \ Z)).Nonempty → False := by
    intro hne
    obtain ⟨y, hyO, hy1, hy2⟩ := hconn (O ∩ Z) (O \ Z) hOZ_open hO_compl_open hsub
      ⟨0, h0_mem⟩ hne
    exact hy2.2 hy1.2
  intro x hx
  have hxZ : x ∈ Z := by
    by_contra hxn
    exact hempty ⟨x, hx, hx, hxn⟩
  refine ⟨congrFun hxZ 0, funext fun i => ?_⟩
  fin_cases i
  · exact congrFun hxZ 4
  · exact congrFun hxZ 5
  · exact congrFun hxZ 6

/-- **Certified Non-KID Exclusion for Smooth Data**:
If `score Λ (extractJet g K) ≠ 0`, then NO nonzero smooth KID exists on any connected open
neighborhood `O` of `0`. -/
theorem smooth_no_kid_of_score_ne_zero {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hconn : IsPreconnected O)
    (hscore : score Λ (extractJet g K) ≠ 0) :
    ∀ N X, SmoothKID Λ g K O N X → ∀ x ∈ O, N x = 0 ∧ X x = 0 := fun N X hkid =>
  smooth_kid_zero_of_jet_zero hd hn hconn hkid
    (excludes hscore (kidJetState N X) (smooth_kid_implies_jet_kid hd hn hkid))

/-! ### 4. Explicit Globally Smooth Non-KID Realization for Every `Λ` (`exists_smooth_no_kid_data`) -/

/-- The 3D curvature gradient tensor `T_{c l j k i}` generated by `seedV`. -/
def seedT (c l j k i : I) : ℝ :=
  δ l k * seedV c j i - δ l i * seedV c j k - δ j k * seedV c l i + δ j i * seedV c l k

/-- Quadratic normal-coordinate metric term realizing `Ric(0) = iso Λ`. -/
def seedQ2 (Λ : ℝ) (x : Vec 3) : SMat 3 := fun i j =>
  -(Λ / 9) * ((x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * δ i j - x i * x j)

/-- Cubic normal-coordinate metric term realizing `∇Ric(0) = seedV`. -/
def seedQ3 (x : Vec 3) : SMat 3 := fun i j =>
  -(1 / 6 : ℝ) * ∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * x p * x q * x r

/-- Rational global damping factor `1 / (1 + (16 Λ² + 10⁶) ‖x‖⁴)` with `d(0) = 1`, `∂d(0) = 0`. -/
def seedDamp (Λ : ℝ) (x : Vec 3) : ℝ :=
  (1 + (16 * Λ ^ 2 + 1000000) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2)⁻¹

/-- Globally smooth, globally positive-definite Riemannian metric on `ℝ³` in normal coordinates
at `0` realizing `Ric(0) = iso Λ` and `∇Ric(0) = seedV`. -/
def seedMetric (Λ : ℝ) (x : Vec 3) : SMat 3 := fun i j =>
  δ i j + seedDamp Λ x * (seedQ2 Λ x i j + seedQ3 x i j)

/-- Globally smooth symmetric 2-tensor on `ℝ³` realizing `K(0) = 0, ∇K(0) = seedB, ∇²K(0) = seedH`. -/
def seedK (x : Vec 3) : SMat 3 := fun i j =>
  (∑ a : I, seedB a i j * x a) + (1 / 2 : ℝ) * ∑ a : I, ∑ b : I, seedH a b i j * x a * x b

lemma seedQ2_symm (Λ : ℝ) (x : Vec 3) : IsSymm (seedQ2 Λ x) := fun i j => by
  unfold seedQ2; rw [δsym i j]; ring

lemma seedT_symm_pair (c l j k i : I) : seedT c l j k i = seedT c k i l j := by
  unfold seedT
  rw [δsym l k, δsym l i, δsym j k, δsym j i, seed_vsym c j i, seed_vsym c j k,
      seed_vsym c l i, seed_vsym c l k]
  ring

lemma seedQ3_symm (x : Vec 3) : IsSymm (seedQ3 x) := fun i j => by
  unfold seedQ3
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun r _ => ?_
  rw [seedT_symm_pair r i q j p]; ring

lemma seedMetric_symm (Λ : ℝ) (x : Vec 3) : IsSymm (seedMetric Λ x) := fun i j => by
  unfold seedMetric
  rw [δsym i j, seedQ2_symm Λ x i j, seedQ3_symm x i j]

lemma seedK_symm (x : Vec 3) : IsSymm (seedK x) := fun i j => by
  unfold seedK
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by rw [seed_bsym a i j]
  · congr 1
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [seed_hsym a b i j]

lemma seedDamp_smooth (Λ : ℝ) : ContDiff ℝ ∞ (seedDamp Λ) := by
  have hc : ∀ i : I, ContDiff ℝ ∞ (fun x : Vec 3 => x i) := fun i =>
    contDiff_apply ℝ (fun _ : I => ℝ) i
  unfold seedDamp
  refine ContDiff.inv ?_ (fun x => ne_of_gt (by positivity))
  exact contDiff_const.add (contDiff_const.mul
    ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2) |>.pow 2))

lemma seedQ2_smooth (Λ : ℝ) : ContDiff ℝ ∞ (seedQ2 Λ) := by
  have hc : ∀ i : I, ContDiff ℝ ∞ (fun x : Vec 3 => x i) := fun i =>
    contDiff_apply ℝ (fun _ : I => ℝ) i
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold seedQ2
  exact contDiff_const.mul (((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2) |>.mul contDiff_const).sub
    ((hc i).mul (hc j)))

lemma seedQ3_smooth : ContDiff ℝ ∞ seedQ3 := by
  have hc : ∀ i : I, ContDiff ℝ ∞ (fun x : Vec 3 => x i) := fun i =>
    contDiff_apply ℝ (fun _ : I => ℝ) i
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold seedQ3
  exact contDiff_const.mul (ContDiff.sum fun p _ => ContDiff.sum fun q _ => ContDiff.sum fun r _ =>
    ((contDiff_const.mul (hc p)).mul (hc q)).mul (hc r))

lemma seedMetric_smooth (Λ : ℝ) : ContDiff ℝ ∞ (seedMetric Λ) :=
  contDiff_pi.mpr fun i => contDiff_pi.mpr fun j =>
    contDiff_const.add ((seedDamp_smooth Λ).mul
      ((contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j).add
        (contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j)))

lemma seedK_smooth : ContDiff ℝ ∞ seedK := by
  have hc : ∀ i : I, ContDiff ℝ ∞ (fun x : Vec 3 => x i) := fun i =>
    contDiff_apply ℝ (fun _ : I => ℝ) i
  refine contDiff_pi.mpr fun i => contDiff_pi.mpr fun j => ?_
  unfold seedK
  exact (ContDiff.sum fun a _ => contDiff_const.mul (hc a)).add
    (contDiff_const.mul (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      (contDiff_const.mul (hc a)).mul (hc b)))

private lemma seedV_abs_le (c i j : I) : |seedV c i j| ≤ 1 := by
  fin_cases c <;> fin_cases i <;> fin_cases j <;> norm_num [seedV]

private lemma δ_abs_le (i j : I) : |δ i j| ≤ 1 := by
  unfold δ; split_ifs <;> norm_num

private lemma seedT_abs_le (c l j k i : I) : |seedT c l j k i| ≤ 4 := by
  unfold seedT
  have h1 : |δ l k * seedV c j i| ≤ 1 := by
    rw [abs_mul]; nlinarith [δ_abs_le l k, seedV_abs_le c j i, abs_nonneg (δ l k), abs_nonneg (seedV c j i)]
  have h2 : |δ l i * seedV c j k| ≤ 1 := by
    rw [abs_mul]; nlinarith [δ_abs_le l i, seedV_abs_le c j k, abs_nonneg (δ l i), abs_nonneg (seedV c j k)]
  have h3 : |δ j k * seedV c l i| ≤ 1 := by
    rw [abs_mul]; nlinarith [δ_abs_le j k, seedV_abs_le c l i, abs_nonneg (δ j k), abs_nonneg (seedV c l i)]
  have h4 : |δ j i * seedV c l k| ≤ 1 := by
    rw [abs_mul]; nlinarith [δ_abs_le j i, seedV_abs_le c l k, abs_nonneg (δ j i), abs_nonneg (seedV c l k)]
  have ha := abs_add_le (δ l k * seedV c j i - δ l i * seedV c j k - δ j k * seedV c l i) (δ j i * seedV c l k)
  have hb := abs_sub (δ l k * seedV c j i - δ l i * seedV c j k) (δ j k * seedV c l i)
  have hc := abs_sub (δ l k * seedV c j i) (δ l i * seedV c j k)
  linarith

lemma seedMetric_posDef (Λ : ℝ) (x : Vec 3) : PosDef (seedMetric Λ x) := by
  intro v hv
  let r2 : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
  let r : ℝ := Real.sqrt r2
  have hr2_nn : 0 ≤ r2 := by positivity
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = r2 := Real.sq_sqrt hr2_nn
  have hxi : ∀ i : I, |x i| ≤ r := fun i => by
    rw [← Real.sqrt_sq_eq_abs]
    apply Real.sqrt_le_sqrt
    fin_cases i <;> dsimp [r2] <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  let v2 : ℝ := ∑ i : I, v i ^ 2
  have hv2_pos : 0 < v2 := by
    have h1 := euclInner_self_pos hv
    unfold euclInner at h1
    simpa only [v2, sq] using h1
  have hvi : ∀ i : I, |v i| ^ 2 ≤ v2 := fun i => by
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hvivj : ∀ i j : I, |v i * v j| ≤ v2 := fun i j => by
    rw [abs_mul]
    nlinarith [sq_nonneg (|v i| - |v j|), hvi i, hvi j]
  have hq2_bd : ∀ i j : I, |seedQ2 Λ x i j| ≤ (2 / 9 : ℝ) * |Λ| * r2 := fun i j => by
    unfold seedQ2
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 9)]
    have h1 : |r2 * δ i j - x i * x j| ≤ 2 * r2 := by
      have hδ : |δ i j| ≤ 1 := by unfold δ; split_ifs <;> norm_num
      have hxij : |x i * x j| ≤ r2 := by
        rw [abs_mul, ← hr_sq, sq]
        exact mul_le_mul (hxi i) (hxi j) (abs_nonneg _) hr_nn
      calc
        |r2 * δ i j - x i * x j| ≤ |r2 * δ i j| + |x i * x j| := abs_sub _ _
        _ = r2 * |δ i j| + |x i * x j| := by rw [abs_mul, abs_of_nonneg hr2_nn]
        _ ≤ r2 * 1 + r2 := add_le_add (mul_le_mul_of_nonneg_left hδ hr2_nn) hxij
        _ = 2 * r2 := by ring
    calc
      |Λ| / 9 * |r2 * δ i j - x i * x j| ≤ |Λ| / 9 * (2 * r2) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 / 9 : ℝ) * |Λ| * r2 := by ring
  have hq3_bd : ∀ i j : I, |seedQ3 x i j| ≤ 18 * r ^ 3 := fun i j => by
    unfold seedQ3
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have hsum : |∑ p : I, ∑ q : I, ∑ s : I, seedT s i p j q * x p * x q * x s| ≤ 108 * r ^ 3 := by
      calc
        |∑ p : I, ∑ q : I, ∑ s : I, seedT s i p j q * x p * x q * x s|
            ≤ ∑ p : I, ∑ q : I, ∑ s : I, |seedT s i p j q * x p * x q * x s| :=
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ =>
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun q _ =>
                  Finset.abs_sum_le_sum_abs _ _))
        _ ≤ ∑ _p : I, ∑ _q : I, ∑ _s : I, 4 * r ^ 3 :=
              Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun s _ => by
                rw [abs_mul, abs_mul, abs_mul]
                calc
                  |seedT s i p j q| * |x p| * |x q| * |x s|
                      ≤ 4 * r * r * r :=
                        mul_le_mul (mul_le_mul (mul_le_mul (seedT_abs_le s i p j q) (hxi p) (abs_nonneg _) (by norm_num))
                          (hxi q) (abs_nonneg _) (by positivity)) (hxi s) (abs_nonneg _) (by positivity)
                  _ = 4 * r ^ 3 := by ring
        _ = 108 * r ^ 3 := by simp [Finset.sum_const, Fintype.card_fin]; ring
    linarith
  have hden_pos : 0 < 1 + (16 * Λ ^ 2 + 1000000) * r2 ^ 2 := by positivity
  have hbd_tot : 2 * |Λ| * r2 + 162 * r ^ 3 ≤ (1 / 2 : ℝ) * (1 + (16 * Λ ^ 2 + 1000000) * r2 ^ 2) := by
    have hpart1 : 2 * |Λ| * r2 ≤ (1 / 4 : ℝ) * (1 + 16 * Λ ^ 2 * r2 ^ 2) := by
      have hsq : 0 ≤ (1 - 4 * |Λ| * r2) ^ 2 := sq_nonneg _
      have ha : |Λ| ^ 2 = Λ ^ 2 := sq_abs Λ
      nlinarith
    have hpart2 : 162 * r ^ 3 ≤ (1 / 4 : ℝ) * (1 + 1000000 * r2 ^ 2) := by
      rw [← hr_sq]
      by_cases hr1 : r ≤ 1 / 10
      · nlinarith [sq_nonneg r]
      · push Not at hr1
        have hr4 : r ^ 3 ≤ 10 * (r ^ 2) ^ 2 := by nlinarith [sq_nonneg r]
        nlinarith [sq_nonneg (r ^ 2)]
    have hnn : 0 ≤ (16 * Λ ^ 2 + 1000000) * r2 ^ 2 := by positivity
    linarith
  have hpert : |∑ i : I, ∑ j : I, v i * v j * (seedDamp Λ x * (seedQ2 Λ x i j + seedQ3 x i j))| ≤
      (1 / 2 : ℝ) * v2 := by
    have hd_pos : 0 < seedDamp Λ x := inv_pos.mpr hden_pos
    calc
      |∑ i : I, ∑ j : I, v i * v j * (seedDamp Λ x * (seedQ2 Λ x i j + seedQ3 x i j))|
          ≤ ∑ i : I, ∑ j : I, |v i * v j * (seedDamp Λ x * (seedQ2 Λ x i j + seedQ3 x i j))| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : I, ∑ _j : I, v2 * (seedDamp Λ x * ((2 / 9 : ℝ) * |Λ| * r2 + 18 * r ^ 3)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
              rw [abs_mul (v i * v j), abs_mul (seedDamp Λ x), abs_of_pos hd_pos]
              exact mul_le_mul (hvivj i j)
                (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hq2_bd i j) (hq3_bd i j))) hd_pos.le)
                (by positivity) hv2_pos.le
      _ = v2 * (seedDamp Λ x * (2 * |Λ| * r2 + 162 * r ^ 3)) := by
            simp [Finset.sum_const, Fintype.card_fin]; ring
      _ ≤ v2 * (1 / 2 : ℝ) := by
            apply mul_le_mul_of_nonneg_left _ hv2_pos.le
            unfold seedDamp
            rw [inv_mul_le_iff₀ hden_pos]
            linarith
      _ = (1 / 2 : ℝ) * v2 := by ring
  have hsplit : ∑ i : I, ∑ j : I, v i * v j * seedMetric Λ x i j =
      v2 + ∑ i : I, ∑ j : I, v i * v j * (seedDamp Λ x * (seedQ2 Λ x i j + seedQ3 x i j)) := by
    unfold seedMetric
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    simp [v2, δ, sq]
  rw [hsplit]
  have hlo := neg_abs_le (∑ i : I, ∑ j : I, v i * v j * (seedDamp Λ x * (seedQ2 Λ x i j + seedQ3 x i j)))
  linarith

/-- `seedMetric Λ` is a globally smooth, globally symmetric, positive-definite Riemannian metric on `ℝ³`. -/
theorem seedMetric_isMetric (Λ : ℝ) : IsMetric (seedMetric Λ) :=
  ⟨seedMetric_smooth Λ, fun x => ⟨seedMetric_symm Λ x, seedMetric_posDef Λ x⟩⟩

/-! #### Exact derivative evaluation at `0` for `seedMetric Λ` and `seedK` -/

private lemma seedDamp_zero (Λ : ℝ) : seedDamp Λ 0 = 1 := by
  simp [seedDamp]

private lemma pderiv_seedDamp_zero (Λ : ℝ) (a : I) : pderiv a (seedDamp Λ) 0 = 0 := by
  have hd : DifferentiableAt ℝ (seedDamp Λ) 0 := (seedDamp_smooth Λ).differentiable (by simp) 0
  have hline : HasDerivAt (fun t : ℝ => seedDamp Λ (0 + t • eVec a)) 0 0 := by
    have hfun : (fun t : ℝ => seedDamp Λ (0 + t • eVec a)) =
        fun t => (1 + (16 * Λ ^ 2 + 1000000) * t ^ 4)⁻¹ := by
      funext t
      unfold seedDamp
      have hpow : ((0 + t • eVec a) 0 ^ 2 + (0 + t • eVec a) 1 ^ 2 + (0 + t • eVec a) 2 ^ 2) ^ 2 =
          t ^ 4 := by
        fin_cases a <;> (simp [eVec]; ring)
      rw [hpow]
    rw [hfun]
    have h1 : HasDerivAt (fun t : ℝ => 1 + (16 * Λ ^ 2 + 1000000) * t ^ 4) 0 0 := by
      have hp := ((hasDerivAt_id (0 : ℝ)).pow 4).const_mul (16 * Λ ^ 2 + 1000000)
      simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add hp
    simpa using h1.fun_inv (by norm_num : (1 : ℝ) + (16 * Λ ^ 2 + 1000000) * (0 : ℝ) ^ 4 ≠ 0)
  exact (hasDerivAt_pderiv_line a hd).unique hline

private lemma pderiv_coord_eq_δ (a i : I) (x : Vec 3) :
    pderiv a (fun y : Vec 3 => y i) x = δ a i := by
  rw [pderiv_coord]
  unfold δ
  by_cases h : a = i
  · subst h; simp
  · simp [h]

private lemma pderiv_monom2 (p q a : I) (x : Vec 3) :
    pderiv a (fun y : Vec 3 => y p * y q) x = δ a p * x q + x p * δ a q := by
  have hc : ∀ i : I, DifferentiableAt ℝ (fun y : Vec 3 => y i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).differentiableAt
  rw [pderiv_mul a (hc p) (hc q), pderiv_coord_eq_δ, pderiv_coord_eq_δ]

private lemma pderiv2_monom2 (p q a b : I) (x : Vec 3) :
    pderiv a (pderiv b (fun y : Vec 3 => y p * y q)) x = δ b p * δ a q + δ a p * δ b q := by
  have hfun : pderiv b (fun y : Vec 3 => y p * y q) = fun y => δ b p * y q + y p * δ b q :=
    funext fun y => pderiv_monom2 p q b y
  rw [hfun]
  have hc : ∀ i : I, DifferentiableAt ℝ (fun y : Vec 3 => y i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).differentiableAt
  rw [pderiv_add a ((hc q).const_mul (δ b p)) ((hc p).mul_const (δ b q)),
      pderiv_const_mul a (δ b p) (hc q),
      pderiv_mul a (hc p) (differentiableAt_const _), pderiv_const,
      pderiv_coord_eq_δ, pderiv_coord_eq_δ]
  ring

private lemma pderiv3_monom2 (p q c a b : I) (x : Vec 3) :
    pderiv c (pderiv a (pderiv b (fun y : Vec 3 => y p * y q))) x = 0 := by
  have hfun : pderiv a (pderiv b (fun y : Vec 3 => y p * y q)) = fun _ => δ b p * δ a q + δ a p * δ b q :=
    funext fun y => pderiv2_monom2 p q a b y
  rw [hfun, pderiv_const]

private lemma pderiv_monom3 (p q r a : I) (x : Vec 3) :
    pderiv a (fun y : Vec 3 => y p * y q * y r) x =
      δ a p * x q * x r + x p * δ a q * x r + x p * x q * δ a r := by
  have hc : ∀ i : I, DifferentiableAt ℝ (fun y : Vec 3 => y i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).differentiableAt
  rw [pderiv_mul a ((hc p).fun_mul (hc q)) (hc r), pderiv_monom2 p q a x, pderiv_coord_eq_δ]
  ring

private lemma pderiv2_monom3 (p q r a b : I) (x : Vec 3) :
    pderiv a (pderiv b (fun y : Vec 3 => y p * y q * y r)) x =
      δ b p * (δ a q * x r + x q * δ a r) +
      δ b q * (δ a p * x r + x p * δ a r) +
      δ b r * (δ a p * x q + x p * δ a q) := by
  have hfun : pderiv b (fun y : Vec 3 => y p * y q * y r) =
      fun y => δ b p * (y q * y r) + δ b q * (y p * y r) + δ b r * (y p * y q) :=
    funext fun y => by rw [pderiv_monom3 p q r b y]; ring
  rw [hfun]
  have hc : ∀ i : I, DifferentiableAt ℝ (fun y : Vec 3 => y i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).differentiableAt
  rw [pderiv_add a ((((hc q).fun_mul (hc r)).const_mul _).fun_add (((hc p).fun_mul (hc r)).const_mul _))
        (((hc p).fun_mul (hc q)).const_mul _),
      pderiv_add a (((hc q).fun_mul (hc r)).const_mul _) (((hc p).fun_mul (hc r)).const_mul _),
      pderiv_const_mul a _ ((hc q).fun_mul (hc r)),
      pderiv_const_mul a _ ((hc p).fun_mul (hc r)),
      pderiv_const_mul a _ ((hc p).fun_mul (hc q)),
      pderiv_monom2 q r a x, pderiv_monom2 p r a x, pderiv_monom2 p q a x]

private lemma pderiv3_monom3 (p q r c a b : I) (x : Vec 3) :
    pderiv c (pderiv a (pderiv b (fun y : Vec 3 => y p * y q * y r))) x =
      δ b p * (δ a q * δ c r + δ c q * δ a r) +
      δ b q * (δ a p * δ c r + δ c p * δ a r) +
      δ b r * (δ a p * δ c q + δ c p * δ a q) := by
  have hfun : pderiv a (pderiv b (fun y : Vec 3 => y p * y q * y r)) =
      fun y => (δ b p * δ a q + δ b q * δ a p) * y r +
        (δ b p * δ a r + δ b r * δ a p) * y q +
        (δ b q * δ a r + δ b r * δ a q) * y p :=
    funext fun y => by rw [pderiv2_monom3 p q r a b y]; ring
  rw [hfun]
  have hc : ∀ i : I, DifferentiableAt ℝ (fun y : Vec 3 => y i) x := fun i =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) i).differentiableAt
  rw [pderiv_add c (((hc r).const_mul _).fun_add ((hc q).const_mul _)) ((hc p).const_mul _),
      pderiv_add c ((hc r).const_mul _) ((hc q).const_mul _),
      pderiv_const_mul c _ (hc r), pderiv_const_mul c _ (hc q), pderiv_const_mul c _ (hc p),
      pderiv_coord_eq_δ, pderiv_coord_eq_δ, pderiv_coord_eq_δ]
  ring

/-- Master damping lemma: if `d(0) = 1`, `∂d(0) = 0`, `p(0) = 0`, `∂p(0) = 0`, then
`d * p` has the exact same 0th, 1st, 2nd, and 3rd partial derivatives at `0` as `p`. -/
private lemma damped_derivs_at_zero {d p : Vec 3 → ℝ}
    (hd : ContDiffAt ℝ ∞ d 0) (hp : ContDiffAt ℝ ∞ p 0)
    (hd0 : d 0 = 1) (hd1 : ∀ a, pderiv a d 0 = 0)
    (hp0 : p 0 = 0) (hp1 : ∀ a, pderiv a p 0 = 0) :
    (d 0 * p 0 = 0) ∧
    (∀ a, pderiv a (fun y => d y * p y) 0 = 0) ∧
    (∀ a b, pderiv a (pderiv b (fun y => d y * p y)) 0 = pderiv a (pderiv b p) 0) ∧
    (∀ c a b, pderiv c (pderiv a (pderiv b (fun y => d y * p y))) 0 =
      pderiv c (pderiv a (pderiv b p)) 0) := by
  have h1 : ∀ a, pderiv a (fun y => d y * p y) 0 = 0 := fun a => by
    rw [pderiv_mul a (hd.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
        hp0, hp1 a]; ring
  have h2 : ∀ a b, pderiv a (pderiv b (fun y => d y * p y)) 0 = pderiv a (pderiv b p) 0 := fun a b => by
    rw [pderiv2_mul_at_zero_of_zero hd hp hp0 hd1 a b, hd0, one_mul]
  have h3 : ∀ c a b, pderiv c (pderiv a (pderiv b (fun y => d y * p y))) 0 =
      pderiv c (pderiv a (pderiv b p)) 0 := fun c a b => by
    have hev1 : pderiv b (fun y => d y * p y) =ᶠ[𝓝 (0 : Vec 3)]
        fun y => pderiv b d y * p y + d y * pderiv b p y := by
      filter_upwards [eventually_differentiableAt hd, eventually_differentiableAt hp] with y hdy hpy
      exact pderiv_mul b hdy hpy
    have hev2 : pderiv a (pderiv b (fun y => d y * p y)) =ᶠ[𝓝 (0 : Vec 3)]
        fun y => (pderiv a (pderiv b d) y * p y + pderiv b d y * pderiv a p y) +
          (pderiv a d y * pderiv b p y + d y * pderiv a (pderiv b p) y) := by
      filter_upwards [eventually_eventually_nhds.mpr hev1,
        eventually_contDiffAt_two hd, eventually_contDiffAt_two hp] with y hy hdy hpy
      rw [pderiv_congr a hy]
      have hbd := pderiv_contDiffAt_one b hdy
      have hbp := pderiv_contDiffAt_one b hpy
      have hdy1 : DifferentiableAt ℝ d y := hdy.differentiableAt (by norm_num)
      have hpy1 : DifferentiableAt ℝ p y := hpy.differentiableAt (by norm_num)
      rw [pderiv_add a (hbd.fun_mul hpy1) (hdy1.fun_mul hbp),
          pderiv_mul a hbd hpy1, pderiv_mul a hdy1 hbp]
    rw [pderiv_congr c hev2]
    have hbd_cd := pderiv_contDiffAt b hd
    have habd_cd := pderiv_contDiffAt a hbd_cd
    have had_cd := pderiv_contDiffAt a hd
    have hap_cd := pderiv_contDiffAt a hp
    have hbp_cd := pderiv_contDiffAt b hp
    have habp_cd := pderiv_contDiffAt a hbp_cd
    rw [pderiv_add c
          (((habd_cd.differentiableAt (by simp)).fun_mul (hp.differentiableAt (by simp))).fun_add
            ((hbd_cd.differentiableAt (by simp)).fun_mul (hap_cd.differentiableAt (by simp))))
          (((had_cd.differentiableAt (by simp)).fun_mul (hbp_cd.differentiableAt (by simp))).fun_add
            ((hd.differentiableAt (by simp)).fun_mul (habp_cd.differentiableAt (by simp)))),
        pderiv_add c ((habd_cd.differentiableAt (by simp)).fun_mul (hp.differentiableAt (by simp)))
          ((hbd_cd.differentiableAt (by simp)).fun_mul (hap_cd.differentiableAt (by simp))),
        pderiv_add c ((had_cd.differentiableAt (by simp)).fun_mul (hbp_cd.differentiableAt (by simp)))
          ((hd.differentiableAt (by simp)).fun_mul (habp_cd.differentiableAt (by simp))),
        pderiv_mul c (habd_cd.differentiableAt (by simp)) (hp.differentiableAt (by simp)),
        pderiv_mul c (hbd_cd.differentiableAt (by simp)) (hap_cd.differentiableAt (by simp)),
        pderiv_mul c (had_cd.differentiableAt (by simp)) (hbp_cd.differentiableAt (by simp)),
        pderiv_mul c (hd.differentiableAt (by simp)) (habp_cd.differentiableAt (by simp)),
        hp0, hp1 a, hp1 b, hp1 c, hd0, hd1 a, hd1 b, hd1 c]
    ring
  exact ⟨by rw [hd0, hp0, mul_zero], h1, h2, h3⟩

private lemma seedQ2_derivs (Λ : ℝ) (i j : I) :
    seedQ2 Λ 0 i j = 0 ∧
    (∀ a, pderiv a (fun y => seedQ2 Λ y i j) 0 = 0) ∧
    (∀ a b, pderiv a (pderiv b (fun y => seedQ2 Λ y i j)) 0 =
      -(Λ / 9) * (2 * δ a b * δ i j - (δ b i * δ a j + δ a i * δ b j))) ∧
    (∀ c a b, pderiv c (pderiv a (pderiv b (fun y => seedQ2 Λ y i j))) 0 = 0) := by
  have hfun : (fun y => seedQ2 Λ y i j) = fun y =>
      -(Λ / 9) * ((δ i j * (y 0 * y 0) + δ i j * (y 1 * y 1) + δ i j * (y 2 * y 2)) - y i * y j) := by
    funext y; unfold seedQ2; ring
  have hcd2 : ∀ p q : I, ContDiff ℝ ∞ (fun y : Vec 3 => y p * y q) := fun p q =>
    (contDiff_apply ℝ (fun _ : I => ℝ) p).mul (contDiff_apply ℝ (fun _ : I => ℝ) q)
  have hp1 : ∀ a y, pderiv a (fun z => seedQ2 Λ z i j) y =
      -(Λ / 9) * ((δ i j * (δ a 0 * y 0 + y 0 * δ a 0) +
        δ i j * (δ a 1 * y 1 + y 1 * δ a 1) +
        δ i j * (δ a 2 * y 2 + y 2 * δ a 2)) - (δ a i * y j + y i * δ a j)) := by
    intro a y
    rw [hfun]
    have h0 := (hcd2 0 0).differentiable (by simp) y
    have h1 := (hcd2 1 1).differentiable (by simp) y
    have h2 := (hcd2 2 2).differentiable (by simp) y
    have hij := (hcd2 i j).differentiable (by simp) y
    rw [pderiv_const_mul a _ ((((h0.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)).fun_sub hij),
        pderiv_sub a (((h0.const_mul _).fun_add (h1.const_mul _)).fun_add (h2.const_mul _)) hij,
        pderiv_add a ((h0.const_mul _).fun_add (h1.const_mul _)) (h2.const_mul _),
        pderiv_add a (h0.const_mul _) (h1.const_mul _),
        pderiv_const_mul a _ h0, pderiv_const_mul a _ h1, pderiv_const_mul a _ h2,
        pderiv_monom2 0 0 a y, pderiv_monom2 1 1 a y, pderiv_monom2 2 2 a y, pderiv_monom2 i j a y]
  have hp2 : ∀ a b y, pderiv a (pderiv b (fun z => seedQ2 Λ z i j)) y =
      -(Λ / 9) * (2 * δ a b * δ i j - (δ b i * δ a j + δ a i * δ b j)) := by
    intro a b y
    have hf1 : pderiv b (fun z => seedQ2 Λ z i j) = fun z =>
        -(Λ / 9) * ((2 * δ i j * δ b 0) * z 0 + (2 * δ i j * δ b 1) * z 1 +
          (2 * δ i j * δ b 2) * z 2 - (δ b i * z j + δ b j * z i)) :=
      funext fun z => by rw [hp1 b z]; ring
    rw [hf1]
    have hc : ∀ k : I, DifferentiableAt ℝ (fun z : Vec 3 => z k) y := fun k =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : I => ℝ) k).differentiableAt
    rw [pderiv_const_mul a _ (((((hc 0).const_mul _).fun_add ((hc 1).const_mul _)).fun_add
          ((hc 2).const_mul _)).fun_sub (((hc j).const_mul _).fun_add ((hc i).const_mul _))),
        pderiv_sub a ((((hc 0).const_mul _).fun_add ((hc 1).const_mul _)).fun_add ((hc 2).const_mul _))
          (((hc j).const_mul _).fun_add ((hc i).const_mul _)),
        pderiv_add a (((hc 0).const_mul _).fun_add ((hc 1).const_mul _)) ((hc 2).const_mul _),
        pderiv_add a ((hc 0).const_mul _) ((hc 1).const_mul _),
        pderiv_add a ((hc j).const_mul _) ((hc i).const_mul _),
        pderiv_const_mul a _ (hc 0), pderiv_const_mul a _ (hc 1), pderiv_const_mul a _ (hc 2),
        pderiv_const_mul a _ (hc j), pderiv_const_mul a _ (hc i),
        pderiv_coord_eq_δ, pderiv_coord_eq_δ, pderiv_coord_eq_δ,
        pderiv_coord_eq_δ, pderiv_coord_eq_δ]
    have hδsum : δ b 0 * δ a 0 + δ b 1 * δ a 1 + δ b 2 * δ a 2 = δ a b := by
      fin_cases a <;> fin_cases b <;> norm_num [δ]
    linear_combination -(Λ / 9) * (2 * δ i j) * hδsum
  refine ⟨by simp [seedQ2], fun a => by simp [hp1], fun a b => hp2 a b 0, fun c a b => ?_⟩
  have hf2 : pderiv a (pderiv b (fun z => seedQ2 Λ z i j)) = fun _ =>
      -(Λ / 9) * (2 * δ a b * δ i j - (δ b i * δ a j + δ a i * δ b j)) :=
    funext fun y => hp2 a b y
  rw [hf2, pderiv_const]

private lemma seedQ3_derivs (i j : I) :
    seedQ3 0 i j = 0 ∧
    (∀ a, pderiv a (fun y => seedQ3 y i j) 0 = 0) ∧
    (∀ a b, pderiv a (pderiv b (fun y => seedQ3 y i j)) 0 = 0) ∧
    (∀ c a b, pderiv c (pderiv a (pderiv b (fun y => seedQ3 y i j))) 0 =
      -(1 / 6 : ℝ) * (seedT c i b j a + seedT a i b j c + seedT c i a j b +
        seedT b i a j c + seedT a i c j b + seedT b i c j a)) := by
  have hcd3 : ∀ p q r : I, ContDiff ℝ ∞ (fun y : Vec 3 => y p * y q * y r) := fun p q r =>
    ((contDiff_apply ℝ (fun _ : I => ℝ) p).mul (contDiff_apply ℝ (fun _ : I => ℝ) q)).mul
      (contDiff_apply ℝ (fun _ : I => ℝ) r)
  have hfun : (fun y => seedQ3 y i j) = fun y =>
      -(1 / 6 : ℝ) * ∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (y p * y q * y r) := by
    funext y; unfold seedQ3; congr 1
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  have hp1 : ∀ b y, pderiv b (fun z => seedQ3 z i j) y =
      -(1 / 6 : ℝ) * ∑ p : I, ∑ q : I, ∑ r : I,
        seedT r i p j q * pderiv b (fun z : Vec 3 => z p * z q * z r) y := by
    intro b y
    rw [hfun]
    have hd : ∀ p q r, DifferentiableAt ℝ (fun z : Vec 3 => seedT r i p j q * (z p * z q * z r)) y :=
      fun p q r => ((hcd3 p q r).differentiable (by simp) y).const_mul _
    rw [pderiv_const_mul b _ (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
          DifferentiableAt.fun_sum fun r _ => hd p q r),
        pderiv_sum_fin3 b fun p => DifferentiableAt.fun_sum fun q _ =>
          DifferentiableAt.fun_sum fun r _ => hd p q r]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv_sum_fin3 b fun q => DifferentiableAt.fun_sum fun r _ => hd p q r]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv_sum_fin3 b fun r => hd p q r]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact pderiv_const_mul b _ ((hcd3 p q r).differentiable (by simp) y)
  have hp2 : ∀ a b y, pderiv a (pderiv b (fun z => seedQ3 z i j)) y =
      -(1 / 6 : ℝ) * ∑ p : I, ∑ q : I, ∑ r : I,
        seedT r i p j q * pderiv a (pderiv b (fun z : Vec 3 => z p * z q * z r)) y := by
    intro a b y
    have hf1 : pderiv b (fun z => seedQ3 z i j) = fun z =>
        -(1 / 6 : ℝ) * ∑ p : I, ∑ q : I, ∑ r : I,
          seedT r i p j q * pderiv b (fun u : Vec 3 => u p * u q * u r) z :=
      funext fun z => hp1 b z
    rw [hf1]
    have hd : ∀ p q r, DifferentiableAt ℝ
        (fun z => seedT r i p j q * pderiv b (fun u : Vec 3 => u p * u q * u r) z) y :=
      fun p q r => ((pderiv_contDiff b (hcd3 p q r)).differentiable (by simp) y).const_mul _
    rw [pderiv_const_mul a _ (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
          DifferentiableAt.fun_sum fun r _ => hd p q r),
        pderiv_sum_fin3 a fun p => DifferentiableAt.fun_sum fun q _ =>
          DifferentiableAt.fun_sum fun r _ => hd p q r]
    congr 1; refine Finset.sum_congr rfl fun p _ => ?_
    rw [pderiv_sum_fin3 a fun q => DifferentiableAt.fun_sum fun r _ => hd p q r]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [pderiv_sum_fin3 a fun r => hd p q r]
    refine Finset.sum_congr rfl fun r _ => ?_
    exact pderiv_const_mul a _ ((pderiv_contDiff b (hcd3 p q r)).differentiable (by simp) y)
  have hp3 : ∀ c a b, pderiv c (pderiv a (pderiv b (fun z => seedQ3 z i j))) 0 =
      -(1 / 6 : ℝ) * (seedT c i b j a + seedT a i b j c + seedT c i a j b +
        seedT b i a j c + seedT a i c j b + seedT b i c j a) := by
    intro c a b
    have hf2 : pderiv a (pderiv b (fun z => seedQ3 z i j)) = fun z =>
        -(1 / 6 : ℝ) * ∑ p : I, ∑ q : I, ∑ r : I,
          seedT r i p j q * pderiv a (pderiv b (fun u : Vec 3 => u p * u q * u r)) z :=
      funext fun z => hp2 a b z
    rw [hf2]
    have hd : ∀ p q r, DifferentiableAt ℝ
        (fun z => seedT r i p j q * pderiv a (pderiv b (fun u : Vec 3 => u p * u q * u r)) z) 0 :=
      fun p q r => ((pderiv_contDiff a (pderiv_contDiff b (hcd3 p q r))).differentiable (by simp) 0).const_mul _
    rw [pderiv_const_mul c _ (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
          DifferentiableAt.fun_sum fun r _ => hd p q r),
        pderiv_sum_fin3 c fun p => DifferentiableAt.fun_sum fun q _ =>
          DifferentiableAt.fun_sum fun r _ => hd p q r]
    congr 1
    have hinner : ∀ p, pderiv c (fun z => ∑ q : I, ∑ r : I,
          seedT r i p j q * pderiv a (pderiv b (fun u : Vec 3 => u p * u q * u r)) z) 0 =
        ∑ q : I, ∑ r : I, seedT r i p j q *
          (δ b p * (δ a q * δ c r + δ c q * δ a r) +
           δ b q * (δ a p * δ c r + δ c p * δ a r) +
           δ b r * (δ a p * δ c q + δ c p * δ a q)) := fun p => by
      rw [pderiv_sum_fin3 c fun q => DifferentiableAt.fun_sum fun r _ => hd p q r]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv_sum_fin3 c fun r => hd p q r]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pderiv_const_mul c _ ((pderiv_contDiff a (pderiv_contDiff b (hcd3 p q r))).differentiable (by simp) 0),
          pderiv3_monom3]
    simp_rw [hinner]
    have hdelta : ∀ u v w : I,
        ∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ u p * (δ v q * δ w r)) =
          seedT w i u j v := fun u v w => by
      simp [δ, mul_ite, Finset.sum_ite_eq]
    have hexp : ∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q *
        (δ b p * (δ a q * δ c r + δ c q * δ a r) +
         δ b q * (δ a p * δ c r + δ c p * δ a r) +
         δ b r * (δ a p * δ c q + δ c p * δ a q)) =
      (∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ b p * (δ a q * δ c r))) +
      (∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ b p * (δ c q * δ a r))) +
      (∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ a p * (δ b q * δ c r))) +
      (∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ c p * (δ b q * δ a r))) +
      (∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ a p * (δ c q * δ b r))) +
      (∑ p : I, ∑ q : I, ∑ r : I, seedT r i p j q * (δ c p * (δ a q * δ b r))) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => by ring
    rw [hexp, hdelta b a c, hdelta b c a, hdelta a b c, hdelta c b a, hdelta a c b, hdelta c a b]
    ring
  refine ⟨by simp [seedQ3], fun a => by simp [hp1, pderiv_monom3],
    fun a b => by simp [hp2, pderiv2_monom3], hp3⟩

private lemma seedMetric_derivs_at_zero (Λ : ℝ) (i j : I) :
    seedMetric Λ 0 i j = δ i j ∧
    (∀ a, pderiv a (fun y => seedMetric Λ y i j) 0 = 0) ∧
    (∀ a b, pderiv a (pderiv b (fun y => seedMetric Λ y i j)) 0 =
      -(Λ / 9) * (2 * δ a b * δ i j - (δ b i * δ a j + δ a i * δ b j))) ∧
    (∀ c a b, pderiv c (pderiv a (pderiv b (fun y => seedMetric Λ y i j))) 0 =
      -(1 / 6 : ℝ) * (seedT c i b j a + seedT a i b j c + seedT c i a j b +
        seedT b i a j c + seedT a i c j b + seedT b i c j a)) := by
  let p : Vec 3 → ℝ := fun y => seedQ2 Λ y i j + seedQ3 y i j
  have hp_cd : ContDiffAt ℝ ∞ p 0 :=
    ((contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j).add
      (contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j)).contDiffAt
  have hq2 := seedQ2_derivs Λ i j
  have hq3 := seedQ3_derivs i j
  have hp0 : p 0 = 0 := by simp [p, hq2.1, hq3.1]
  have hp1 : ∀ a, pderiv a p 0 = 0 := fun a => by
    rw [pderiv_add a ((contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j).differentiable (by simp) 0)
          ((contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j).differentiable (by simp) 0),
        hq2.2.1 a, hq3.2.1 a, add_zero]
  have hp2 : ∀ a b, pderiv a (pderiv b p) 0 =
      -(Λ / 9) * (2 * δ a b * δ i j - (δ b i * δ a j + δ a i * δ b j)) := fun a b => by
    have hev : pderiv b p = fun y => pderiv b (fun z => seedQ2 Λ z i j) y + pderiv b (fun z => seedQ3 z i j) y :=
      funext fun y => pderiv_add b
        ((contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j).differentiable (by simp) y)
        ((contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j).differentiable (by simp) y)
    rw [hev, pderiv_add a
          ((pderiv_contDiff b (contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j)).differentiable (by simp) 0)
          ((pderiv_contDiff b (contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j)).differentiable (by simp) 0),
        hq2.2.2.1 a b, hq3.2.2.1 a b, add_zero]
  have hp3 : ∀ c a b, pderiv c (pderiv a (pderiv b p)) 0 =
      -(1 / 6 : ℝ) * (seedT c i b j a + seedT a i b j c + seedT c i a j b +
        seedT b i a j c + seedT a i c j b + seedT b i c j a) := fun c a b => by
    have hev1 : pderiv b p = fun y => pderiv b (fun z => seedQ2 Λ z i j) y + pderiv b (fun z => seedQ3 z i j) y :=
      funext fun y => pderiv_add b
        ((contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j).differentiable (by simp) y)
        ((contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j).differentiable (by simp) y)
    have hev2 : pderiv a (pderiv b p) = fun y =>
        pderiv a (pderiv b (fun z => seedQ2 Λ z i j)) y + pderiv a (pderiv b (fun z => seedQ3 z i j)) y :=
      funext fun y => by
        rw [hev1]
        exact pderiv_add a
          ((pderiv_contDiff b (contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j)).differentiable (by simp) y)
          ((pderiv_contDiff b (contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j)).differentiable (by simp) y)
    rw [hev2, pderiv_add c
          ((pderiv_contDiff a (pderiv_contDiff b (contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j))).differentiable (by simp) 0)
          ((pderiv_contDiff a (pderiv_contDiff b (contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j))).differentiable (by simp) 0),
        hq2.2.2.2 c a b, hq3.2.2.2 c a b, zero_add]
  have hdamp := damped_derivs_at_zero (seedDamp_smooth Λ).contDiffAt hp_cd
    (seedDamp_zero Λ) (pderiv_seedDamp_zero Λ) hp0 hp1
  have hdp_cd : ContDiff ℝ ∞ (fun y => seedDamp Λ y * p y) :=
    (seedDamp_smooth Λ).mul ((contDiff_pi.mp (contDiff_pi.mp (seedQ2_smooth Λ) i) j).add
      (contDiff_pi.mp (contDiff_pi.mp seedQ3_smooth i) j))
  have hm1 : ∀ b, pderiv b (fun y => seedMetric Λ y i j) = pderiv b (fun y => seedDamp Λ y * p y) := fun b =>
    funext fun y => by
      change pderiv b (fun z => δ i j + seedDamp Λ z * p z) y = _
      rw [pderiv_add b (differentiableAt_const _) (hdp_cd.differentiable (by simp) y), pderiv_const, zero_add]
  refine ⟨by change δ i j + seedDamp Λ 0 * p 0 = δ i j; rw [hdamp.1, add_zero],
    fun a => by rw [hm1 a]; exact hdamp.2.1 a,
    fun a b => by rw [hm1 b, hdamp.2.2.1 a b, hp2 a b],
    fun c a b => by rw [hm1 b, hdamp.2.2.2 c a b, hp3 c a b]⟩

theorem seedMetric_normalAtZero (Λ : ℝ) : NormalAtZero (seedMetric Λ) :=
  ⟨fun i j => (seedMetric_derivs_at_zero Λ i j).1,
   fun a i j => (seedMetric_derivs_at_zero Λ i j).2.1 a⟩

private lemma seedK_derivs_at_zero (i j : I) :
    seedK 0 i j = 0 ∧
    (∀ a, pderiv a (fun y => seedK y i j) 0 = seedB a i j) ∧
    (∀ a b, pderiv a (pderiv b (fun y => seedK y i j)) 0 = seedH a b i j) := by
  have hc : ∀ k : I, ContDiff ℝ ∞ (fun y : Vec 3 => y k) := fun k =>
    contDiff_apply ℝ (fun _ : I => ℝ) k
  have hcd2 : ∀ p q : I, ContDiff ℝ ∞ (fun y : Vec 3 => y p * y q) := fun p q => (hc p).mul (hc q)
  have hfun : (fun y => seedK y i j) = fun y =>
      (∑ a : I, seedB a i j * y a) + (1 / 2 : ℝ) * ∑ a : I, ∑ b : I, seedH a b i j * (y a * y b) := by
    funext y; unfold seedK; congr 2
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hp1 : ∀ b y, pderiv b (fun z => seedK z i j) y =
      seedB b i j + (1 / 2 : ℝ) * ∑ p : I, ∑ q : I, seedH p q i j * (δ b p * y q + y p * δ b q) := by
    intro b y
    rw [hfun]
    have hd1 : DifferentiableAt ℝ (fun z => ∑ a : I, seedB a i j * z a) y :=
      DifferentiableAt.fun_sum fun a _ => ((hc a).differentiable (by simp) y).const_mul _
    have hd2 : DifferentiableAt ℝ (fun z => ∑ p : I, ∑ q : I, seedH p q i j * (z p * z q)) y :=
      DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ =>
        ((hcd2 p q).differentiable (by simp) y).const_mul _
    rw [pderiv_add b hd1 (hd2.const_mul _),
        pderiv_sum_fin3 b fun a => ((hc a).differentiable (by simp) y).const_mul _,
        pderiv_const_mul b _ hd2,
        pderiv_sum_fin3 b fun p => DifferentiableAt.fun_sum fun q _ =>
          ((hcd2 p q).differentiable (by simp) y).const_mul _]
    congr 1
    · have ht : ∀ a, pderiv b (fun z : Vec 3 => seedB a i j * z a) y = seedB a i j * δ b a := fun a => by
        rw [pderiv_const_mul b _ ((hc a).differentiable (by simp) y), pderiv_coord_eq_δ]
      simp only [ht, δ, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    · congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pderiv_sum_fin3 b fun q => ((hcd2 p q).differentiable (by simp) y).const_mul _]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv_const_mul b _ ((hcd2 p q).differentiable (by simp) y), pderiv_monom2]
  have hp2 : ∀ a b, pderiv a (pderiv b (fun z => seedK z i j)) 0 = seedH a b i j := by
    intro a b
    have hf1 : pderiv b (fun z => seedK z i j) = fun z =>
        seedB b i j + (1 / 2 : ℝ) * ∑ p : I, ∑ q : I,
          seedH p q i j * (δ b p * z q + z p * δ b q) :=
      funext fun z => hp1 b z
    rw [hf1]
    have hd : ∀ p q, DifferentiableAt ℝ (fun z : Vec 3 => seedH p q i j * (δ b p * z q + z p * δ b q)) 0 :=
      fun p q => ((((hc q).differentiable (by simp) 0).const_mul _).fun_add
        (((hc p).differentiable (by simp) 0).mul_const _)).const_mul _
    rw [pderiv_add a (differentiableAt_const _)
          ((DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => hd p q).const_mul _),
        pderiv_const, zero_add, pderiv_const_mul a _
          (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => hd p q),
        pderiv_sum_fin3 a fun p => DifferentiableAt.fun_sum fun q _ => hd p q]
    have hinner : ∀ p, pderiv a (fun z => ∑ q : I, seedH p q i j * (δ b p * z q + z p * δ b q)) 0 =
        ∑ q : I, seedH p q i j * (δ b p * δ a q + δ a p * δ b q) := fun p => by
      rw [pderiv_sum_fin3 a fun q => hd p q]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pderiv_const_mul a _ ((((hc q).differentiable (by simp) 0).const_mul _).fun_add
            (((hc p).differentiable (by simp) 0).mul_const _)),
          pderiv_add a (((hc q).differentiable (by simp) 0).const_mul _)
            (((hc p).differentiable (by simp) 0).mul_const _),
          pderiv_const_mul a _ ((hc q).differentiable (by simp) 0),
          pderiv_mul a ((hc p).differentiable (by simp) 0) (differentiableAt_const _),
          pderiv_const, pderiv_coord_eq_δ, pderiv_coord_eq_δ]
      ring
    simp_rw [hinner, mul_add, Finset.sum_add_distrib]
    have h1 : ∑ p : I, ∑ q : I, seedH p q i j * (δ b p * δ a q) = seedH b a i j := by
      simp [δ, mul_ite, Finset.sum_ite_eq]
    have h2 : ∑ p : I, ∑ q : I, seedH p q i j * (δ a p * δ b q) = seedH a b i j := by
      simp [δ, mul_ite, Finset.sum_ite_eq]
    rw [h1, h2, seed_hcomm b a i j]
    ring
  refine ⟨by simp [seedK], fun a => by simp [hp1], hp2⟩

/-- **Exact Seed Realization**: `(seedMetric Λ, seedK)` realizes `seed Λ` identically for EVERY `Λ`. -/
theorem extractJet_seedMetric_seedK (Λ : ℝ) :
    extractJet (seedMetric Λ) seedK = seed Λ := by
  have hg0 : IsMetricAt (seedMetric Λ) 0 := (seedMetric_isMetric Λ).atPt 0
  have hn : NormalAtZero (seedMetric Λ) := seedMetric_normalAtZero Λ
  have hK0 : ContDiffAt ℝ ∞ seedK 0 := seedK_smooth.contDiffAt
  rw [extractJet_eq_coordJetFormula hg0 hn hK0]
  unfold coordJetFormula seed
  have hd2 : ∀ a b i j, pderiv a (pderiv b (fun y => seedMetric Λ y i j)) 0 =
      -(Λ / 9) * (2 * δ a b * δ i j - (δ b i * δ a j + δ a i * δ b j)) :=
    fun a b i j => (seedMetric_derivs_at_zero Λ i j).2.2.1 a b
  have hd3 : ∀ c a b i j, pderiv c (pderiv a (pderiv b (fun y => seedMetric Λ y i j))) 0 =
      -(1 / 6 : ℝ) * (seedT c i b j a + seedT a i b j c + seedT c i a j b +
        seedT b i a j c + seedT a i c j b + seedT b i c j a) :=
    fun c a b i j => (seedMetric_derivs_at_zero Λ i j).2.2.2 c a b
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext j i
    simp_rw [hd2]
    fin_cases j <;> fin_cases i <;> norm_num [iso, δ, Fin.sum_univ_three] <;> ring
  · funext i j
    exact (seedK_derivs_at_zero i j).1
  · funext c j i
    simp_rw [hd3]
    fin_cases c <;> fin_cases j <;> fin_cases i <;>
      norm_num [seedT, seedV, δ, Fin.sum_univ_three]
  · funext a i j
    exact (seedK_derivs_at_zero i j).2.1 a
  · funext a b i j
    simp_rw [(seedK_derivs_at_zero _ _).1, (seedK_derivs_at_zero i j).2.2 a b]
    simp

theorem seedMetric_seedK_smoothDataOn (Λ : ℝ) {O : Set (Vec 3)} (hO : IsOpen O) (h0 : (0 : Vec 3) ∈ O) :
    SmoothDataOn O (seedMetric Λ) seedK :=
  ⟨hO, h0, fun x _ => ⟨(seedMetric_isMetric Λ).atPt x, seedK_smooth.contDiffAt, seedK_symm x⟩⟩

theorem seedMetric_seedK_vacuum_at_zero (Λ : ℝ) :
    SmoothVacuumAtZero Λ (seedMetric Λ) seedK := by
  have hg0 : IsMetricAt (seedMetric Λ) 0 := (seedMetric_isMetric Λ).atPt 0
  have hn : NormalAtZero (seedMetric Λ) := seedMetric_normalAtZero Λ
  have hK0 : ContDiffAt ℝ ∞ seedK 0 := seedK_smooth.contDiffAt
  have hv : Vacuum Λ (extractJet (seedMetric Λ) seedK) := by
    rw [extractJet_seedMetric_seedK Λ]; exact seed_vacuum Λ
  refine ⟨?_, fun a => ?_, fun i => ?_, fun a i => ?_⟩
  · rw [hamiltonianΛ_at_zero_normal hn]
    have hs := hv.scalar
    change tr (R (extractJet (seedMetric Λ) seedK)) +
        (tr (seedK 0)) ^ 2 - dot (seedK 0) (seedK 0) = 2 * Λ at hs
    linarith
  · rw [pderiv_hamiltonianΛ_at_zero_normal hg0 hn hK0 a]
    exact hv.dscalar a
  · rw [momentumVec_at_zero_normal hn i]
    exact hv.vector i
  · rw [pderiv_momentumVec_at_zero_normal hg0 hn hK0 a i]
    exact hv.dvector a i

/-- **Genuine Smooth Non-KID Realization for Every Cosmological Constant `Λ`**:
For EVERY `Λ : ℝ`, there exist globally smooth (`ContDiff ℝ ∞`) initial data `(g, K)` on `ℝ³`
with `g` globally symmetric positive definite in normal coordinates at `0`, `K` globally symmetric,
satisfying the vacuum constraints through 1st derivative at `0` and realizing `seed Λ`
(`score Λ (extractJet g K) ≠ 0`), such that on EVERY connected open neighborhood `O` of `0`,
NO nonzero smooth KID `(N, X)` exists (`∀ x ∈ O, N x = 0 ∧ X x = 0`). -/
theorem exists_smooth_no_kid_data (Λ : ℝ) :
    ∃ g K : Vec 3 → SMat 3,
      IsMetric g ∧ NormalAtZero g ∧ ContDiff ℝ ∞ K ∧ (∀ x, IsSymm (K x)) ∧
      SmoothVacuumAtZero Λ g K ∧
      extractJet g K = seed Λ ∧
      score Λ (extractJet g K) ≠ 0 ∧
      ∀ O : Set (Vec 3), IsOpen O → (0 : Vec 3) ∈ O → IsPreconnected O →
        ∀ N X, SmoothKID Λ g K O N X → ∀ x ∈ O, N x = 0 ∧ X x = 0 := by
  refine ⟨seedMetric Λ, seedK, seedMetric_isMetric Λ, seedMetric_normalAtZero Λ,
    seedK_smooth, seedK_symm, seedMetric_seedK_vacuum_at_zero Λ,
    extractJet_seedMetric_seedK Λ, ?_, ?_⟩
  · rw [extractJet_seedMetric_seedK Λ]; exact seed_score Λ
  · intro O hO h0 hconn N X hkid
    exact smooth_no_kid_of_score_ne_zero (seedMetric_seedK_smoothDataOn Λ hO h0)
      (seedMetric_normalAtZero Λ) hconn
      (by rw [extractJet_seedMetric_seedK Λ]; exact seed_score Λ) N X hkid

/-! ### 5. `C³` Openness Around Non-KID Smooth Data (`smooth_vacuum_perturbation_no_kid`) -/

/-- `C³` closeness at `0` between two pairs `(g, K)` and `(g', K')` (in particular implied by
any `C³(O)` uniform norm bound `< ε` on an open neighborhood `O ∋ 0`). -/
def C3CloseAtZero (g K g' K' : Vec 3 → SMat 3) (ε : ℝ) : Prop :=
  (∀ i j, |g' 0 i j - g 0 i j| < ε) ∧
  (∀ a i j, |pderiv a (fun y => g' y i j) 0 - pderiv a (fun y => g y i j) 0| < ε) ∧
  (∀ a b i j, |pderiv a (pderiv b (fun y => g' y i j)) 0 -
      pderiv a (pderiv b (fun y => g y i j)) 0| < ε) ∧
  (∀ c a b i j, |pderiv c (pderiv a (pderiv b (fun y => g' y i j))) 0 -
      pderiv c (pderiv a (pderiv b (fun y => g y i j))) 0| < ε) ∧
  (∀ i j, |K' 0 i j - K 0 i j| < ε) ∧
  (∀ a i j, |pderiv a (fun y => K' y i j) 0 - pderiv a (fun y => K y i j) 0| < ε) ∧
  (∀ a b i j, |pderiv a (pderiv b (fun y => K' y i j)) 0 -
      pderiv a (pderiv b (fun y => K y i j)) 0| < ε)

/-- **C³ Openness Theorem (`smooth_vacuum_perturbation_no_kid`)**:
Around ANY smooth normal-coordinate initial datum `(g, K)` with `score Λ (extractJet g K) ≠ 0`,
there exists `ε > 0` such that EVERY `C³`-close smooth normal-coordinate datum `(g', K')` on
any open neighborhood `O'` of `0` has `score Λ (extractJet g' K') ≠ 0`, admits NO smooth KID
with nonzero 1-jet at `0`, and on any connected `O'` admits NO nonzero smooth KID at all. -/
theorem smooth_vacuum_perturbation_no_kid {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g)
    (hscore : score Λ (extractJet g K) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (O' : Set (Vec 3)) (g' K' : Vec 3 → SMat 3),
        SmoothDataOn O' g' K' → NormalAtZero g' → C3CloseAtZero g K g' K' ε →
        score Λ (extractJet g' K') ≠ 0 ∧
        (∀ N X, SmoothKID Λ g' K' O' N X → kidJetState N X = 0) ∧
        (IsPreconnected O' → ∀ N X, SmoothKID Λ g' K' O' N X → ∀ x ∈ O', N x = 0 ∧ X x = 0) := by
  have hopen : IsOpen {z : Data | score Λ z ≠ 0} :=
    isOpen_ne_fun (smooth_score Λ).continuous continuous_const
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp hopen (extractJet g K) hscore
  let d2g : I → I → S := fun a b i j => pderiv a (pderiv b (fun y => g y i j)) 0
  let d3g : I → I → I → S := fun c a b i j => pderiv c (pderiv a (pderiv b (fun y => g y i j))) 0
  let dk : T := fun a i j => pderiv a (fun y => K y i j) 0
  let d2k : U := fun a b i j => pderiv a (pderiv b (fun y => K y i j)) 0
  let M : ℝ := 1 + (∑ a : I, ∑ b : I, ∑ i : I, ∑ j : I, |d2g a b i j|) +
    ∑ i : I, ∑ j : I, |K 0 i j|
  have hM_ge : 1 ≤ M := by
    have h1 : 0 ≤ ∑ a : I, ∑ b : I, ∑ i : I, ∑ j : I, |d2g a b i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    have h2 : 0 ≤ ∑ i : I, ∑ j : I, |K 0 i j| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hd2g_le : ∀ a b i j, |d2g a b i j| ≤ M := fun a b i j => by
    have h1 : |d2g a b i j| ≤ ∑ a' : I, ∑ b' : I, ∑ i' : I, ∑ j' : I, |d2g a' b' i' j'| :=
      (Finset.single_le_sum (f := fun j' => |d2g a b i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans <|
      (Finset.single_le_sum (f := fun i' => ∑ j', |d2g a b i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans <|
      (Finset.single_le_sum (f := fun b' => ∑ i', ∑ j', |d2g a b' i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ b)).trans <|
      Finset.single_le_sum (f := fun a' => ∑ b', ∑ i', ∑ j', |d2g a' b' i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 : 0 ≤ ∑ i' : I, ∑ j' : I, |K 0 i' j'| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  have hK0_le : ∀ i j, |K 0 i j| ≤ M := fun i j => by
    have h1 : |K 0 i j| ≤ ∑ i' : I, ∑ j' : I, |K 0 i' j'| :=
      (Finset.single_le_sum (f := fun j' => |K 0 i j'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans <|
      Finset.single_le_sum (f := fun i' => ∑ j', |K 0 i' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : 0 ≤ ∑ a' : I, ∑ b' : I, ∑ i' : I, ∑ j' : I, |d2g a' b' i' j'| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let ε : ℝ := min 1 (δ₀ / (20 * M + 20))
  have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hδ₀ (by linarith))
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_δ : (20 * M + 20) * ε ≤ δ₀ := by
    have h1 : ε ≤ δ₀ / (20 * M + 20) := min_le_right _ _
    have hden : 0 < 20 * M + 20 := by linarith
    have h2 := (le_div_iff₀ hden).mp h1
    linarith
  refine ⟨ε, hε_pos, fun O' g' K' hd' hn' hclose => ?_⟩
  let d2g' : I → I → S := fun a b i j => pderiv a (pderiv b (fun y => g' y i j)) 0
  let d3g' : I → I → I → S := fun c a b i j => pderiv c (pderiv a (pderiv b (fun y => g' y i j))) 0
  let dk' : T := fun a i j => pderiv a (fun y => K' y i j) 0
  let d2k' : U := fun a b i j => pderiv a (pderiv b (fun y => K' y i j)) 0
  have hd2g_diff : ∀ a b i j, |d2g' a b i j - d2g a b i j| < ε := fun a b i j => by
    simpa [Real.dist_eq] using hclose.2.2.1 a b i j
  have hd3g_diff : ∀ c a b i j, |d3g' c a b i j - d3g c a b i j| < ε := fun c a b i j => by
    simpa [Real.dist_eq] using hclose.2.2.2.1 c a b i j
  have hK0_diff : ∀ i j, |K' 0 i j - K 0 i j| < ε := fun i j => by
    simpa [Real.dist_eq] using hclose.2.2.2.2.1 i j
  have hdk_diff : ∀ a i j, |dk' a i j - dk a i j| < ε := fun a i j => by
    simpa [Real.dist_eq] using hclose.2.2.2.2.2.1 a i j
  have hd2k_diff : ∀ a b i j, |d2k' a b i j - d2k a b i j| < ε := fun a b i j => by
    simpa [Real.dist_eq] using hclose.2.2.2.2.2.2 a b i j
  have hdist_lt : dist (extractJet g' K') (extractJet g K) < δ₀ := by
    rw [extractJet_eq_coordJetFormula (hd'.metricAt hd'.2.1) hn' (hd'.kSmoothAt hd'.2.1),
        extractJet_eq_coordJetFormula (hd.metricAt hd.2.1) hn (hd.kSmoothAt hd.2.1)]
    unfold coordJetFormula
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · rw [dist_pi_lt_iff hδ₀]; intro j
      rw [dist_pi_lt_iff hδ₀]; intro i
      rw [Real.dist_eq]
      have hsub : (1 / 2 : ℝ) * ∑ k : I, (d2g' k j i k - d2g' k k i j - d2g' i j k k + d2g' i k k j) -
          (1 / 2 : ℝ) * ∑ k : I, (d2g k j i k - d2g k k i j - d2g i j k k + d2g i k k j) =
        (1 / 2 : ℝ) * ∑ k : I, ((d2g' k j i k - d2g k j i k) - (d2g' k k i j - d2g k k i j) -
          (d2g' i j k k - d2g i j k k) + (d2g' i k k j - d2g i k k j)) := by
        rw [← mul_sub, ← Finset.sum_sub_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have hsum_bd : |∑ k : I, ((d2g' k j i k - d2g k j i k) - (d2g' k k i j - d2g k k i j) -
          (d2g' i j k k - d2g i j k k) + (d2g' i k k j - d2g i k k j))| ≤ 12 * ε := by
        calc
          _ ≤ ∑ k : I, |(d2g' k j i k - d2g k j i k) - (d2g' k k i j - d2g k k i j) -
                (d2g' i j k k - d2g i j k k) + (d2g' i k k j - d2g i k k j)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : I, (4 * ε) := Finset.sum_le_sum fun k _ => by
              have h1 := (hd2g_diff k j i k).le
              have h2 := (hd2g_diff k k i j).le
              have h3 := (hd2g_diff i j k k).le
              have h4 := (hd2g_diff i k k j).le
              have ha := abs_add_le ((d2g' k j i k - d2g k j i k) - (d2g' k k i j - d2g k k i j) -
                (d2g' i j k k - d2g i j k k)) (d2g' i k k j - d2g i k k j)
              have hb := abs_sub ((d2g' k j i k - d2g k j i k) - (d2g' k k i j - d2g k k i j))
                (d2g' i j k k - d2g i j k k)
              have hc := abs_sub (d2g' k j i k - d2g k j i k) (d2g' k k i j - d2g k k i j)
              linarith
          _ = 12 * ε := by simp [Finset.sum_const, Fintype.card_fin]; ring
      nlinarith
    · rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_pi_lt_iff hδ₀]; intro i
        rw [dist_pi_lt_iff hδ₀]; intro j
        rw [Real.dist_eq]
        have h1 := hK0_diff i j
        nlinarith
      · rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, ?_⟩
        · rw [dist_pi_lt_iff hδ₀]; intro c
          rw [dist_pi_lt_iff hδ₀]; intro j
          rw [dist_pi_lt_iff hδ₀]; intro i
          rw [Real.dist_eq]
          have hsub : (1 / 2 : ℝ) * ∑ k : I, (d3g' c k j i k - d3g' c k k i j - d3g' c i j k k + d3g' c i k k j) -
              (1 / 2 : ℝ) * ∑ k : I, (d3g c k j i k - d3g c k k i j - d3g c i j k k + d3g c i k k j) =
            (1 / 2 : ℝ) * ∑ k : I, ((d3g' c k j i k - d3g c k j i k) - (d3g' c k k i j - d3g c k k i j) -
              (d3g' c i j k k - d3g c i j k k) + (d3g' c i k k j - d3g c i k k j)) := by
            rw [← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; exact Finset.sum_congr rfl fun k _ => by ring
          rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
          have hsum_bd : |∑ k : I, ((d3g' c k j i k - d3g c k j i k) - (d3g' c k k i j - d3g c k k i j) -
              (d3g' c i j k k - d3g c i j k k) + (d3g' c i k k j - d3g c i k k j))| ≤ 12 * ε := by
            calc
              _ ≤ ∑ k : I, |(d3g' c k j i k - d3g c k j i k) - (d3g' c k k i j - d3g c k k i j) -
                    (d3g' c i j k k - d3g c i j k k) + (d3g' c i k k j - d3g c i k k j)| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : I, (4 * ε) := Finset.sum_le_sum fun k _ => by
                  have h1 := (hd3g_diff c k j i k).le
                  have h2 := (hd3g_diff c k k i j).le
                  have h3 := (hd3g_diff c i j k k).le
                  have h4 := (hd3g_diff c i k k j).le
                  have ha := abs_add_le ((d3g' c k j i k - d3g c k j i k) - (d3g' c k k i j - d3g c k k i j) -
                    (d3g' c i j k k - d3g c i j k k)) (d3g' c i k k j - d3g c i k k j)
                  have hb := abs_sub ((d3g' c k j i k - d3g c k j i k) - (d3g' c k k i j - d3g c k k i j))
                    (d3g' c i j k k - d3g c i j k k)
                  have hc := abs_sub (d3g' c k j i k - d3g c k j i k) (d3g' c k k i j - d3g c k k i j)
                  linarith
              _ = 12 * ε := by simp [Finset.sum_const, Fintype.card_fin]; ring
          nlinarith
        · rw [Prod.dist_eq, max_lt_iff]
          refine ⟨?_, ?_⟩
          · rw [dist_pi_lt_iff hδ₀]; intro a
            rw [dist_pi_lt_iff hδ₀]; intro i
            rw [dist_pi_lt_iff hδ₀]; intro j
            rw [Real.dist_eq]
            have h1 := hdk_diff a i j
            nlinarith
          · rw [dist_pi_lt_iff hδ₀]; intro a
            rw [dist_pi_lt_iff hδ₀]; intro b
            rw [dist_pi_lt_iff hδ₀]; intro i
            rw [dist_pi_lt_iff hδ₀]; intro j
            rw [Real.dist_eq]
            let dG : I → I → I → I → ℝ := fun p m q r =>
              (1 / 2 : ℝ) * (d2g p q r m + d2g p r q m - d2g p m q r)
            let dG' : I → I → I → I → ℝ := fun p m q r =>
              (1 / 2 : ℝ) * (d2g' p q r m + d2g' p r q m - d2g' p m q r)
            have hdG_bd : ∀ p m q r, |dG p m q r| ≤ (3 / 2 : ℝ) * M := fun p m q r => by
              unfold dG
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              have ha := abs_sub (d2g p q r m + d2g p r q m) (d2g p m q r)
              have hb := abs_add_le (d2g p q r m) (d2g p r q m)
              linarith [hd2g_le p q r m, hd2g_le p r q m, hd2g_le p m q r]
            have hdG_diff : ∀ p m q r, |dG' p m q r - dG p m q r| ≤ (3 / 2 : ℝ) * ε := fun p m q r => by
              have hre : dG' p m q r - dG p m q r =
                  (1 / 2 : ℝ) * ((d2g' p q r m - d2g p q r m) + (d2g' p r q m - d2g p r q m) -
                    (d2g' p m q r - d2g p m q r)) := by unfold dG dG'; ring
              rw [hre, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              have ha := abs_sub ((d2g' p q r m - d2g p q r m) + (d2g' p r q m - d2g p r q m))
                (d2g' p m q r - d2g p m q r)
              have hb := abs_add_le (d2g' p q r m - d2g p q r m) (d2g' p r q m - d2g p r q m)
              linarith [hd2g_diff p q r m, hd2g_diff p r q m, hd2g_diff p m q r]
            have hprod_diff : ∀ m p q r : I,
                |dG' a m b p * K' 0 q r - dG a m b p * K 0 q r| ≤ (3 * M + 3 / 2) * ε := fun m p q r => by
              have hre : dG' a m b p * K' 0 q r - dG a m b p * K 0 q r =
                  (dG' a m b p - dG a m b p) * K' 0 q r + dG a m b p * (K' 0 q r - K 0 q r) := by ring
              rw [hre]
              have hK'_bd : |K' 0 q r| ≤ M + 1 := by
                have htr : |K' 0 q r| = |(K' 0 q r - K 0 q r) + K 0 q r| := by ring_nf
                rw [htr]
                linarith [abs_add_le (K' 0 q r - K 0 q r) (K 0 q r), hK0_diff q r, hK0_le q r]
              have h1 : |(dG' a m b p - dG a m b p) * K' 0 q r| ≤ (3 / 2 : ℝ) * ε * (M + 1) := by
                rw [abs_mul]
                exact mul_le_mul (hdG_diff a m b p) hK'_bd (abs_nonneg _) (by positivity)
              have h2 : |dG a m b p * (K' 0 q r - K 0 q r)| ≤ (3 / 2 : ℝ) * M * ε := by
                rw [abs_mul]
                exact mul_le_mul (hdG_bd a m b p) (hK0_diff q r).le (abs_nonneg _) (by positivity)
              linarith [abs_add_le ((dG' a m b p - dG a m b p) * K' 0 q r) (dG a m b p * (K' 0 q r - K 0 q r))]
            have hre_tot : (d2k' a b i j - ∑ m : I, (dG' a m b i * K' 0 m j + dG' a m b j * K' 0 i m)) -
                (d2k a b i j - ∑ m : I, (dG a m b i * K 0 m j + dG a m b j * K 0 i m)) =
              (d2k' a b i j - d2k a b i j) -
                ∑ m : I, ((dG' a m b i * K' 0 m j - dG a m b i * K 0 m j) +
                  (dG' a m b j * K' 0 i m - dG a m b j * K 0 i m)) := by
              have hsd : (∑ m : I, (dG' a m b i * K' 0 m j + dG' a m b j * K' 0 i m)) -
                  (∑ m : I, (dG a m b i * K 0 m j + dG a m b j * K 0 i m)) =
                ∑ m : I, ((dG' a m b i * K' 0 m j - dG a m b i * K 0 m j) +
                  (dG' a m b j * K' 0 i m - dG a m b j * K 0 i m)) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun m _ => by ring
              linarith
            change |(d2k' a b i j - ∑ m : I, (dG' a m b i * K' 0 m j + dG' a m b j * K' 0 i m)) -
                (d2k a b i j - ∑ m : I, (dG a m b i * K 0 m j + dG a m b j * K 0 i m))| < δ₀
            rw [hre_tot]
            have hsum_bd : |∑ m : I, ((dG' a m b i * K' 0 m j - dG a m b i * K 0 m j) +
                (dG' a m b j * K' 0 i m - dG a m b j * K 0 i m))| ≤ (18 * M + 9) * ε := by
              calc
                _ ≤ ∑ m : I, |(dG' a m b i * K' 0 m j - dG a m b i * K 0 m j) +
                      (dG' a m b j * K' 0 i m - dG a m b j * K 0 i m)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _m : I, ((6 * M + 3) * ε) := Finset.sum_le_sum fun m _ => by
                    have h1 := hprod_diff m i m j
                    have h2 := hprod_diff m j i m
                    linarith [abs_add_le (dG' a m b i * K' 0 m j - dG a m b i * K 0 m j)
                      (dG' a m b j * K' 0 i m - dG a m b j * K 0 i m)]
                _ = (18 * M + 9) * ε := by simp [Finset.sum_const, Fintype.card_fin]; ring
            have htot := abs_sub (d2k' a b i j - d2k a b i j)
              (∑ m : I, ((dG' a m b i * K' 0 m j - dG a m b i * K 0 m j) +
                (dG' a m b j * K' 0 i m - dG a m b j * K 0 i m)))
            have hd2k_lt := hd2k_diff a b i j
            nlinarith
  have hsc' : score Λ (extractJet g' K') ≠ 0 := hball hdist_lt
  exact ⟨hsc',
    fun N X hkid => excludes hsc' (kidJetState N X) (smooth_kid_implies_jet_kid hd' hn' hkid),
    fun hconn N X hkid => smooth_no_kid_of_score_ne_zero hd' hn' hconn hsc' N X hkid⟩

/-- Specialized `C³` openness around `(seedMetric Λ, seedK)` for EVERY cosmological constant `Λ`. -/
theorem smooth_seed_perturbation_no_kid (Λ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (O' : Set (Vec 3)) (g' K' : Vec 3 → SMat 3),
        SmoothDataOn O' g' K' → NormalAtZero g' → C3CloseAtZero (seedMetric Λ) seedK g' K' ε →
        score Λ (extractJet g' K') ≠ 0 ∧
        (∀ N X, SmoothKID Λ g' K' O' N X → kidJetState N X = 0) ∧
        (IsPreconnected O' → ∀ N X, SmoothKID Λ g' K' O' N X → ∀ x ∈ O', N x = 0 ∧ X x = 0) :=
  smooth_vacuum_perturbation_no_kid (seedMetric_seedK_smoothDataOn Λ isOpen_univ (mem_univ 0))
    (seedMetric_normalAtZero Λ) (by rw [extractJet_seedMetric_seedK Λ]; exact seed_score Λ)

/-! ### 6. Direct Bridge to the Exact Smooth Vacuum Family `(vacMetric3, vacK3 t)` -/

open Gromov.Physics.Einstein.Augmented in
lemma vacMetric3_normalAtZero : NormalAtZero vacMetric3 :=
  ⟨fun i j => by simp [vacMetric3, matOne, Matrix.one_apply, δ],
   fun a i j => by simp [vacMetric3, pderiv_const]⟩

open Gromov.Physics.Einstein.Augmented in
lemma vacK3_smoothDataOn (t : ℝ) : SmoothDataOn vacPatch3 vacMetric3 (vacK3 t) :=
  ⟨vacPatch3_isOpen, zero_mem_vacPatch3, fun x hx =>
    ⟨vacMetric3_isMetric.atPt x, vacK3_contDiffAt_patch t hx, vacK3_symm t x⟩⟩

open Gromov.Physics.Einstein.Augmented in
lemma vacK3_smoothVacuumOn (t : ℝ) : SmoothVacuumOn 0 vacPatch3 vacMetric3 (vacK3 t) := by
  intro x hx
  have hvac := vacK3_vacuum t hx
  have hh : Gromov.Physics.Einstein.hamiltonian vacMetric3 (vacK3 t) x = 0 := congrArg Prod.fst hvac
  have hm : Gromov.Physics.Einstein.momentum vacMetric3 (vacK3 t) x = 0 := congrArg Prod.snd hvac
  refine ⟨?_, fun i => ?_⟩
  · unfold hamiltonianΛ
    unfold Gromov.Physics.Einstein.hamiltonian at hh
    linarith
  · have hmi := congrFun hm i
    simp only [Pi.zero_apply] at hmi
    unfold Gromov.Physics.Einstein.momentum at hmi
    unfold momentumVec
    have hswap : ∑ j : I, ∑ k : I, invMetric vacMetric3 x j k * covDerivMat vacMetric3 (vacK3 t) x k i j =
        ∑ j : I, ∑ k : I, invMetric vacMetric3 x j k * covDerivMat vacMetric3 (vacK3 t) x k j i := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [vacMetric3_covDerivMat, vacMetric3_covDerivMat,
          pderiv_congr k (Eventually.of_forall fun y => vacK3_symm t y i j)]
    rw [hswap]
    linarith

open Gromov.Physics.Einstein.Augmented in
/-- The exact smooth vacuum family `(vacMetric3, vacK3 t)` maps via `extract_vacuum_jet`
into `Wave3.KID.Vacuum 0` for every `t : ℝ`. -/
theorem vacK3_extract_vacuum_jet (t : ℝ) : Vacuum 0 (extractJet vacMetric3 (vacK3 t)) :=
  extract_vacuum_jet_of_on (vacK3_smoothDataOn t) vacMetric3_normalAtZero (vacK3_smoothVacuumOn t)

open Gromov.Physics.Einstein.Augmented in
/-- Exact evaluation of `extractJet vacMetric3 (vacK3 t)` at `0`. -/
lemma vacK3_extractJet_eq (t : ℝ) :
    extractJet vacMetric3 (vacK3 t) =
      (0, vacK_axis, 0, vacDK_axis t 1, fun a b i j => vacDDK_axis a t 1 b i j) := by
  have h0 : (0 : Vec 3) = ![(0 : ℝ), 0, 0] := by ext i; fin_cases i <;> rfl
  have hm : (-1 : ℝ) < 0 := by norm_num
  have hK0 : vacK3 t 0 = vacK_axis := by rw [h0]; exact vacK3_xaxis t hm
  have hdK0 : ∀ a i j, pderiv a (fun y => vacK3 t y i j) 0 = vacDK_axis t 1 a i j := fun a i j => by
    rw [h0]; simpa using vacDK3_xaxis t hm a i j
  have hddK0 : ∀ a b i j, pderiv a (pderiv b (fun y => vacK3 t y i j)) 0 = vacDDK_axis a t 1 b i j :=
    fun a b i j => by rw [h0]; simpa using vacDDK3_xaxis t hm a b i j
  unfold extractJet
  refine Prod.ext ?_ (Prod.ext hK0 (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · funext i j; exact vacMetric3_ricci 0 i j
  · funext a i j
    dsimp only
    rw [covDerivMat_at_zero_normal vacMetric3_normalAtZero]
    have hfun : (fun y => ricci vacMetric3 y i j) = fun _ => 0 := funext fun y => vacMetric3_ricci y i j
    rw [hfun, pderiv_const]; rfl
  · funext a i j
    dsimp only
    rw [covDerivMat_at_zero_normal vacMetric3_normalAtZero]
    exact hdK0 a i j
  · funext a b i j
    dsimp only
    rw [covDeriv2_mat_at_zero_normal (vacMetric3_isMetric.atPt 0) vacMetric3_normalAtZero
          (vacK3_contDiffAt_patch t zero_mem_vacPatch3)]
    have hG0 : ∀ m p q, pderiv a (fun y => christoffel vacMetric3 y m p q) 0 = 0 := fun m p q => by
      have hfun : (fun y => christoffel vacMetric3 y m p q) = fun _ => 0 :=
        funext fun y => vacMetric3_christoffel y m p q
      rw [hfun, pderiv_const]
    simp_rw [hG0, zero_mul, add_zero, Finset.sum_const_zero, sub_zero]
    exact hddK0 a b i j

open Gromov.Physics.Einstein.Augmented in
/-- For EVERY `t ≠ 0`, the exact smooth vacuum solution `(vacMetric3, vacK3 t)` satisfies
`Wave3.KID.score 0 (extractJet vacMetric3 (vacK3 t)) ≠ 0`. -/
theorem vacK3_extract_score_ne_zero {t : ℝ} (ht : t ≠ 0) :
    score 0 (extractJet vacMetric3 (vacK3 t)) ≠ 0 := by
  rw [score_iff, vacK3_extractJet_eq t]
  intro w hw
  have htest : test 0 (0, vacK_axis, 0, vacDK_axis t 1, fun a b i j => vacDDK_axis a t 1 b i j) w =
      ![-(5 / 2 : ℝ) * t * w 3 - 2 * t * w 6,
        (1 / 2 : ℝ) * t * w 3 + 2 * t * w 6,
        2 * t * w 7 - 10 * w 0 + w 1,
        8 * w 0 - w 1,
        w 2 - (1 / 2 : ℝ) * w 3 - 3 * w 6,
        t * w 4 + 2 * w 2 - w 3 + 3 * w 5,
        t * w 3 - t * w 5 + w 0,
        -t * w 8 + 4 * w 0,
        2 * t * w 0 - t * w 9 + 3 * w 8,
        (7 / 2 : ℝ) * t * w 0 - w 2 + 3 * w 7] := by
    funext i
    fin_cases i <;>
      norm_num [test, lie, curl, DDNK, Hess, C, NK, DG, G, curv, curlK, A, F, P, X,
        R, K, V, B, H, δ, tr, vacK_axis, vacDK_axis, vacDDK_axis, Fin.sum_univ_succ] <;> ring
  rw [htest] at hw
  have h0 := congrFun hw 0; have h1 := congrFun hw 1; have h2 := congrFun hw 2
  have h3 := congrFun hw 3; have h4 := congrFun hw 4; have h5 := congrFun hw 5
  have h6 := congrFun hw 6; have h7 := congrFun hw 7; have h8 := congrFun hw 8
  have h9 := congrFun hw 9
  norm_num at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hw3 : w 3 = 0 := by
    have : t * w 3 = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  have hw6 : w 6 = 0 := by
    have : t * w 6 = 0 := by rw [hw3] at h1; linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  have hw2 : w 2 = 0 := by linarith
  have hw0_eq : w 0 = t * w 7 := by linarith
  have hw7 : w 7 = 0 := by
    have hquad : (7 / 2 * t ^ 2 + 3) * w 7 = 0 := by
      rw [hw0_eq, hw2] at h9; linarith
    have hpos : (7 / 2 : ℝ) * t ^ 2 + 3 ≠ 0 := by positivity
    exact (mul_eq_zero.mp hquad).resolve_left hpos
  have hw0 : w 0 = 0 := by rw [hw0_eq, hw7, mul_zero]
  have hw1 : w 1 = 0 := by linarith
  have hw5 : w 5 = 0 := by
    have : t * w 5 = 0 := by rw [hw3, hw0] at h6; linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  have hw4 : w 4 = 0 := by
    have : t * w 4 = 0 := by rw [hw2, hw3, hw5] at h5; linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  have hw8 : w 8 = 0 := by
    have : t * w 8 = 0 := by rw [hw0] at h7; linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  have hw9 : w 9 = 0 := by
    have : t * w 9 = 0 := by rw [hw0, hw8] at h8; linarith
    exact (mul_eq_zero.mp this).resolve_left ht
  funext i
  fin_cases i <;> assumption

open Gromov.Physics.Einstein.Augmented in
/-- **Exact Vacuum Family Non-KID Theorem**:
For EVERY `t ≠ 0`, the genuine exact smooth vacuum solution `(vacMetric3, vacK3 t)` on
`vacPatch3 = {x ∈ ℝ³ | x₀ > -1}` admits NO nonzero smooth KID on `vacPatch3` (or on any
connected open neighborhood `O ⊆ vacPatch3` of `0`), and every sufficiently `C³`-close
smooth normal-coordinate perturbation likewise admits NO nonzero smooth KID. -/
theorem vacK3_no_smooth_kid {t : ℝ} (ht : t ≠ 0) :
    (∀ N X, SmoothKID 0 vacMetric3 (vacK3 t) vacPatch3 N X →
      ∀ x ∈ vacPatch3, N x = 0 ∧ X x = 0) ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (O' : Set (Vec 3)) (g' K' : Vec 3 → SMat 3),
        SmoothDataOn O' g' K' → NormalAtZero g' → C3CloseAtZero vacMetric3 (vacK3 t) g' K' ε →
        score 0 (extractJet g' K') ≠ 0 ∧
        (∀ N X, SmoothKID 0 g' K' O' N X → kidJetState N X = 0) ∧
        (IsPreconnected O' → ∀ N X, SmoothKID 0 g' K' O' N X → ∀ x ∈ O', N x = 0 ∧ X x = 0) := by
  have hconv : Convex ℝ vacPatch3 := by
    intro x hx y hy a b ha hb hab
    change (-1 : ℝ) < a * x 0 + b * y 0
    change (-1 : ℝ) < x 0 at hx
    change (-1 : ℝ) < y 0 at hy
    by_cases ha0 : a = 0
    · have hb1 : b = 1 := by linarith
      rw [ha0, hb1]; linarith
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have h1 : 0 < a * (x 0 + 1) := mul_pos hap (by linarith)
      have h2 : 0 ≤ b * (y 0 + 1) := mul_nonneg hb (by linarith)
      linarith
  exact ⟨smooth_no_kid_of_score_ne_zero (vacK3_smoothDataOn t) vacMetric3_normalAtZero
      hconv.isPreconnected (vacK3_extract_score_ne_zero ht),
    smooth_vacuum_perturbation_no_kid (vacK3_smoothDataOn t) vacMetric3_normalAtZero
      (vacK3_extract_score_ne_zero ht)⟩

end Wave3.KID
end
