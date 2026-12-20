module

public import higher_order_pde.defs.monge_ampere
public import higher_order_pde.defs.higher_isometric
public import higher_order_pde.engine.jet_estimates

@[expose] public section

/-! Exact algebraic, differential, and compactly supported compatibility identities for the
Monge–Ampère / Von Kármán system:
- `C₂(metric2 v) = -2 DetHess v`
- `C₂(symGrad w) = 0`
- `C₂(VK v w) = -DetHess v`
- `C₂(linVK v dv dw) = -linDetHess v dv`
- `CurvatureCompat (C2 A)` and `CurvatureCompat (DetHess v)`
- Exact quadratic identity `VK (v + dv) (w + dw) = VK v w + linVK v dv dw + ½ metric2 dv`
- Compactly supported necessity: for any smooth `v` and smooth `ṽ` with `Off L ṽ` (`L` closed),
  `DetHess (v + ṽ) - DetHess v` is `IsCompactlyCompatible L` and satisfies `CurvatureCompat`. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Gromov.Targets Gromov.Nash Filter Set Topology
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.HigherIsometric

namespace HigherOrderPDE.MongeAmpere

section CalculusHelpers

variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma d1_congr {f g : R n → F} {x : R n} (h : f =ᶠ[𝓝 x] g) (i : Fin n) :
    d1 i f x = d1 i g x := by
  unfold d1; rw [h.fderiv_eq]

lemma d2_congr {f g : R n → F} {x : R n} (h : f =ᶠ[𝓝 x] g) (i j : Fin n) :
    d2 i j f x = d2 i j g x := by
  unfold d2
  apply d1_congr _ i
  filter_upwards [eventually_eventually_nhds.mpr h] with y hy
  exact d1_congr hy j

lemma d1_add {f g : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 i (f + g) x = d1 i f x + d1 i g x := by
  unfold d1; rw [fderiv_add hf hg]; rfl

lemma d1_sub {f g : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 i (f - g) x = d1 i f x - d1 i g x := by
  unfold d1; rw [fderiv_sub hf hg]; rfl

lemma d1_const_smul {f : R n → F} {x : R n} (hf : DifferentiableAt ℝ f x)
    (c : ℝ) (i : Fin n) :
    d1 i (c • f) x = c • d1 i f x := by
  unfold d1; rw [fderiv_const_smul hf]; rfl

lemma d1_fun_mul {f g : R n → ℝ} {x : R n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (i : Fin n) :
    d1 i (fun y => f y * g y) x = d1 i f x * g x + f x * d1 i g x := by
  unfold d1
  rw [fderiv_fun_mul hf hg]
  change f x * fderiv ℝ g x (basisVector i) + g x * fderiv ℝ f x (basisVector i) = _
  ring

lemma d1_eval_coord {q : ℕ} {f : R n → R q} {x : R n} (hf : DifferentiableAt ℝ f x)
    (i : Fin n) (r : Fin q) :
    d1 i (fun y => f y r) x = d1 i f x r := by
  let proj : R q →L[ℝ] ℝ := ContinuousLinearMap.proj r
  have h : (fun y => f y r) = proj ∘ f := rfl
  unfold d1
  rw [h, fderiv_comp x proj.differentiableAt hf, proj.fderiv]
  rfl

lemma d1_sum {ι : Type*} [Fintype ι] {G : ι → R n → ℝ} {x : R n}
    (hG : ∀ t, DifferentiableAt ℝ (G t) x) (i : Fin n) :
    d1 i (fun y => ∑ t : ι, G t y) x = ∑ t : ι, d1 i (G t) x := by
  have hfn : (fun y => ∑ t : ι, G t y) = ∑ t : ι, G t := by ext y; simp
  rw [hfn]
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; unfold d1; simp
  | cons t₀ S ht₀ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      d1_add (hG t₀) (DifferentiableAt.sum fun t _ => hG t), ih]

lemma d2_eq_fderiv2 {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    d2 i j f x = fderiv ℝ (fderiv ℝ f) x (basisVector i) (basisVector j) := by
  have hh : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  change fderiv ℝ (fun y => fderiv ℝ f y (basisVector j)) x (basisVector i) = _
  rw [fderiv_clm_apply hh (differentiableAt_const _)]
  simp

lemma d2_comm {f : R n → F} {x : R n} (hf : ContDiffAt ℝ ∞ f x) (i j : Fin n) :
    d2 i j f x = d2 j i f x := by
  rw [d2_eq_fderiv2 hf, d2_eq_fderiv2 hf]
  exact hf.isSymmSndFDerivAt (by simp) (basisVector i) (basisVector j)

lemma d3_comm_12 {f : R n → F} {x : R n} (hf : Reg f x) (k i j : Fin n) :
    d1 k (d2 i j f) x = d1 i (d2 k j f) x :=
  d2_comm (reg_d1 hf j).atPt k i

lemma d3_comm_23 {f : R n → F} {x : R n} (hf : Reg f x) (k i j : Fin n) :
    d1 k (d2 i j f) x = d1 k (d2 j i f) x := by
  apply d1_congr _ k
  filter_upwards [hf] with y hy
  exact d2_comm hy i j

lemma d2_add {f g : R n → F} {x : R n} (hf : Reg f x) (hg : Reg g x) (i j : Fin n) :
    d2 i j (f + g) x = d2 i j f x + d2 i j g x := by
  have he : d1 j (f + g) =ᶠ[𝓝 x] d1 j f + d1 j g :=
    (hf.and hg).mono fun _ hy =>
      d1_add (hy.1.differentiableAt (by simp)) (hy.2.differentiableAt (by simp)) j
  rw [d2, d1_congr he i]
  exact d1_add ((reg_d1 hf j).atPt.differentiableAt (by simp))
    ((reg_d1 hg j).atPt.differentiableAt (by simp)) i

lemma d2_const_smul {f : R n → F} {x : R n} (hf : Reg f x) (c : ℝ) (i j : Fin n) :
    d2 i j (c • f) x = c • d2 i j f x := by
  have he : d1 j (c • f) =ᶠ[𝓝 x] c • d1 j f :=
    hf.mono fun _ hy => d1_const_smul (hy.differentiableAt (by simp)) c j
  rw [d2, d1_congr he i]
  exact d1_const_smul ((reg_d1 hf j).atPt.differentiableAt (by simp)) c i

lemma d2_sum {ι : Type*} [Fintype ι] {G : ι → R n → ℝ} {x : R n}
    (hG : ∀ t, Reg (G t) x) (i j : Fin n) :
    d2 i j (fun y => ∑ t : ι, G t y) x = ∑ t : ι, d2 i j (G t) x := by
  have he : d1 j (fun y => ∑ t : ι, G t y) =ᶠ[𝓝 x] fun y => ∑ t : ι, d1 j (G t) y := by
    have hall : ∀ᶠ y in 𝓝 x, ∀ t : ι, ContDiffAt ℝ ∞ (G t) y := Filter.eventually_all.mpr hG
    exact hall.mono fun _ hy => d1_sum (fun t => (hy t).differentiableAt (by simp)) j
  rw [d2, d1_congr he i]
  exact d1_sum (fun t => (reg_d1 (hG t) j).atPt.differentiableAt (by simp)) i

lemma d2_fun_mul {f g : R n → ℝ} {x : R n} (hf : Reg f x) (hg : Reg g x) (i j : Fin n) :
    d2 i j (fun y => f y * g y) x =
      d2 i j f x * g x + d1 j f x * d1 i g x + d1 i f x * d1 j g x + f x * d2 i j g x := by
  have he : d1 j (fun y => f y * g y) =ᶠ[𝓝 x]
      (fun y => d1 j f y * g y) + (fun y => f y * d1 j g y) :=
    (hf.and hg).mono fun _ hy =>
      d1_fun_mul (hy.1.differentiableAt (by simp)) (hy.2.differentiableAt (by simp)) j
  rw [d2, d1_congr he i]
  have hdf := (reg_d1 hf j).atPt.differentiableAt (by simp)
  have hdg := (reg_d1 hg j).atPt.differentiableAt (by simp)
  have hf0 := hf.atPt.differentiableAt (by simp)
  have hg0 := hg.atPt.differentiableAt (by simp)
  rw [d1_add (hdf.fun_mul hg0) (hf0.fun_mul hdg), d1_fun_mul hdf hg0, d1_fun_mul hf0 hdg]
  change d2 i j f x * g x + d1 j f x * d1 i g x + (d1 i f x * d1 j g x + f x * d2 i j g x) = _
  ring

lemma reg_mat_entry {A : R n → Mat n} {x : R n} (hA : Reg A x) (i j : Fin n) :
    Reg (fun y => A y i j) x :=
  reg_coord (reg_coord hA i) j

end CalculusHelpers

section CoreIdentities

variable {n k : ℕ}

lemma reg_metric2 {v : R n → R k} {x : R n} (hv : Reg v x) : Reg (metric2 v) x := by
  refine reg_pi fun a => reg_pi fun b => reg_finset_sum Finset.univ fun r _ => ?_
  exact reg_mul_real (reg_coord (reg_d1 hv a) r) (reg_coord (reg_d1 hv b) r)

lemma reg_symGrad {w : R n → R n} {x : R n} (hw : Reg w x) : Reg (symGrad w) x := by
  refine reg_pi fun a => reg_pi fun b => reg_const_smul_fun (1 / 2 : ℝ) ?_
  exact (reg_coord (reg_d1 hw a) b).add (reg_coord (reg_d1 hw b) a)

lemma c2_add {A B : R n → Mat n} {x : R n} (hA : Reg A x) (hB : Reg B x)
    (i j s t : Fin n) : C2 (A + B) x i j s t = C2 A x i j s t + C2 B x i j s t := by
  unfold C2
  have hcomp (p q a b : Fin n) :
      d2 p q (fun y => (A + B) y a b) x =
        d2 p q (fun y => A y a b) x + d2 p q (fun y => B y a b) x :=
    d2_add (reg_mat_entry hA a b) (reg_mat_entry hB a b) p q
  rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]
  ring

lemma c2_sub {A B : R n → Mat n} {x : R n} (hA : Reg A x) (hB : Reg B x)
    (i j s t : Fin n) : C2 (A - B) x i j s t = C2 A x i j s t - C2 B x i j s t := by
  have h1 : A - B = A + (-1 : ℝ) • B := by ext y a b; simp [sub_eq_add_neg]
  have h2 : C2 ((-1 : ℝ) • B) x i j s t = -C2 B x i j s t := by
    unfold C2
    have hcomp (p q a b : Fin n) :
        d2 p q (fun y => ((-1 : ℝ) • B) y a b) x = -(d2 p q (fun y => B y a b) x) := by
      have hfn : (fun y => ((-1 : ℝ) • B) y a b) = (-1 : ℝ) • (fun y => B y a b) := rfl
      rw [hfn, d2_const_smul (reg_mat_entry hB a b) (-1) p q]; simp
    rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]; ring
  have hregB : Reg ((-1 : ℝ) • B) x := reg_const_smul_fun (-1 : ℝ) hB
  rw [h1, c2_add hA hregB, h2, sub_eq_add_neg]

lemma c2_smul {A : R n → Mat n} {x : R n} (c : ℝ) (hA : Reg A x)
    (i j s t : Fin n) : C2 (c • A) x i j s t = c * C2 A x i j s t := by
  unfold C2
  have hcomp (p q a b : Fin n) :
      d2 p q (fun y => (c • A) y a b) x = c * d2 p q (fun y => A y a b) x := by
    have hfn : (fun y => (c • A) y a b) = c • (fun y => A y a b) := rfl
    rw [hfn, d2_const_smul (reg_mat_entry hA a b) c p q, smul_eq_mul]
  rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]
  ring

lemma c2_congr {A B : R n → Mat n} {x : R n} (hAB : A =ᶠ[𝓝 x] B)
    (i j s t : Fin n) : C2 A x i j s t = C2 B x i j s t := by
  unfold C2
  have hcomp (p q a b : Fin n) :
      d2 p q (fun y => A y a b) x = d2 p q (fun y => B y a b) x :=
    d2_congr (hAB.mono fun _ hy => congrFun (congrFun hy a) b) p q
  rw [hcomp i s j t, hcomp j t i s, hcomp i t j s, hcomp j s i t]

/-- Exact Saint-Venant / Gauss identity: `C₂(metric2 v) = -2 DetHess v`. -/
theorem c2_metric_eq_neg_two_detHess {v : R n → R k} {x : R n} (hv : Reg v x)
    (i j s t : Fin n) :
    C2 (metric2 v) x i j s t = -2 * DetHess v x i j s t := by
  unfold C2 metric2 DetHess
  have hterm (a b c d : Fin n) :
      d2 a c (fun y => ∑ r : Fin k, d1 b v y r * d1 d v y r) x =
        ∑ r : Fin k, (d1 a (d2 c b (fun y => v y r)) x * d1 d v x r +
          d2 c b v x r * d2 a d v x r +
          d2 a b v x r * d2 c d v x r +
          d1 b v x r * d1 a (d2 c d (fun y => v y r)) x) := by
    rw [d2_sum (fun r => reg_mul_real (reg_coord (reg_d1 hv b) r) (reg_coord (reg_d1 hv d) r))]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hfb : Reg (fun y => d1 b v y r) x := reg_coord (reg_d1 hv b) r
    have hfd : Reg (fun y => d1 d v y r) x := reg_coord (reg_d1 hv d) r
    rw [d2_fun_mul hfb hfd a c]
    have h1b : (fun y => d1 b v y r) =ᶠ[𝓝 x] d1 b (fun y => v y r) :=
      hv.mono fun _ hy => (d1_eval_coord (hy.differentiableAt (by simp)) b r).symm
    have h1d : (fun y => d1 d v y r) =ᶠ[𝓝 x] d1 d (fun y => v y r) :=
      hv.mono fun _ hy => (d1_eval_coord (hy.differentiableAt (by simp)) d r).symm
    rw [d2_congr h1b a c, d2_congr h1d a c,
      d1_eval_coord ((reg_d1 hv b).atPt.differentiableAt (by simp)) c r,
      d1_eval_coord ((reg_d1 hv d).atPt.differentiableAt (by simp)) a r,
      d1_eval_coord ((reg_d1 hv b).atPt.differentiableAt (by simp)) a r,
      d1_eval_coord ((reg_d1 hv d).atPt.differentiableAt (by simp)) c r]
    rfl
  rw [hterm i j s t, hterm j i t s, hterm i j t s, hterm j i s t]
  rw [mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  have hvr : Reg (fun y => v y r) x := reg_coord hv r
  have h3_1 : d1 i (d2 s j (fun y => v y r)) x = d1 j (d2 s i (fun y => v y r)) x := by
    rw [d3_comm_23 hvr i s j, d3_comm_12 hvr i j s, d3_comm_23 hvr j i s]
  have h3_2 : d1 i (d2 t j (fun y => v y r)) x = d1 j (d2 t i (fun y => v y r)) x := by
    rw [d3_comm_23 hvr i t j, d3_comm_12 hvr i j t, d3_comm_23 hvr j i t]
  have h3_3 : d1 i (d2 s t (fun y => v y r)) x = d1 i (d2 t s (fun y => v y r)) x :=
    d3_comm_23 hvr i s t
  have h3_4 : d1 j (d2 t s (fun y => v y r)) x = d1 j (d2 s t (fun y => v y r)) x :=
    d3_comm_23 hvr j t s
  have hc1 : d2 s j v x r = d2 j s v x r := congrFun (d2_comm hv.atPt s j) r
  have hc2 : d2 t j v x r = d2 j t v x r := congrFun (d2_comm hv.atPt t j) r
  have hc3 : d2 t i v x r = d2 i t v x r := congrFun (d2_comm hv.atPt t i) r
  have hc4 : d2 s i v x r = d2 i s v x r := congrFun (d2_comm hv.atPt s i) r
  have hc5 : d2 j i v x r = d2 i j v x r := congrFun (d2_comm hv.atPt j i) r
  have hc6 : d2 t s v x r = d2 s t v x r := congrFun (d2_comm hv.atPt t s) r
  rw [h3_1, h3_2, h3_3, h3_4, hc1, hc2, hc3, hc4, hc5, hc6]
  ring

/-- `C₂(symGrad w) = 0` identically for smooth vector fields `w`. -/
theorem c2_symGrad_eq_zero {w : R n → R n} {x : R n} (hw : Reg w x) (i j s t : Fin n) :
    C2 (symGrad w) x i j s t = 0 := by
  unfold C2 symGrad
  have hterm (a b c d : Fin n) :
      d2 a c (fun y => (1 / 2 : ℝ) * (d1 b w y d + d1 d w y b)) x =
        (1 / 2 : ℝ) * (d1 a (d2 c b (fun y => w y d)) x +
          d1 a (d2 c d (fun y => w y b)) x) := by
    have h1 : Reg (fun y => d1 b w y d) x := reg_coord (reg_d1 hw b) d
    have h2 : Reg (fun y => d1 d w y b) x := reg_coord (reg_d1 hw d) b
    have hsm : (fun y => (1 / 2 : ℝ) * (d1 b w y d + d1 d w y b)) =
        (1 / 2 : ℝ) • ((fun y => d1 b w y d) + (fun y => d1 d w y b)) := by ext y; simp
    rw [hsm, d2_const_smul (h1.add h2), d2_add h1 h2, smul_eq_mul]
    have ha (p q : Fin n) :
        d2 a c (fun y => d1 p w y q) x = d1 a (d2 c p (fun y => w y q)) x :=
      d2_congr (hw.mono fun _ hy => (d1_eval_coord (hy.differentiableAt (by simp)) p q).symm) a c
    rw [ha b d, ha d b]
  rw [hterm i j s t, hterm j i t s, hterm i j t s, hterm j i s t]
  have hwi : Reg (fun y => w y i) x := reg_coord hw i
  have hwj : Reg (fun y => w y j) x := reg_coord hw j
  have hws : Reg (fun y => w y s) x := reg_coord hw s
  have hwt : Reg (fun y => w y t) x := reg_coord hw t
  have e1 : d1 i (d2 s j (fun y => w y t)) x = d1 j (d2 s i (fun y => w y t)) x := by
    rw [d3_comm_23 hwt i s j, d3_comm_12 hwt i j s, d3_comm_23 hwt j i s]
  have e2 : d1 i (d2 s t (fun y => w y j)) x = d1 i (d2 t s (fun y => w y j)) x :=
    d3_comm_23 hwj i s t
  have e3 : d1 j (d2 t i (fun y => w y s)) x = d1 i (d2 t j (fun y => w y s)) x := by
    rw [d3_comm_23 hws j t i, d3_comm_12 hws j i t, d3_comm_23 hws i j t]
  have e4 : d1 j (d2 t s (fun y => w y i)) x = d1 j (d2 s t (fun y => w y i)) x :=
    d3_comm_23 hwi j t s
  rw [e1, e2, e3, e4]
  ring

/-- Fundamental Von Kármán compatibility identity: `C₂(VK v w) = -DetHess v`. -/
theorem c2_VK_eq_neg_detHess {v : R n → R k} {w : R n → R n} {x : R n}
    (hv : Reg v x) (hw : Reg w x) (i j s t : Fin n) :
    C2 (VK v w) x i j s t = -DetHess v x i j s t := by
  have hm := reg_metric2 hv
  have hsg := reg_symGrad hw
  have hregHm : Reg ((1 / 2 : ℝ) • metric2 v) x := reg_const_smul_fun (1 / 2 : ℝ) hm
  have hvk : VK v w = (1 / 2 : ℝ) • metric2 v + symGrad w := by ext y a b; rfl
  rw [hvk, c2_add hregHm hsg, c2_smul _ hm,
    c2_metric_eq_neg_two_detHess hv, c2_symGrad_eq_zero hw]
  ring

/-- `C₂(A)` satisfies algebraic Riemann symmetries and 1st & 2nd Bianchi identities. -/
theorem c2_curvatureCompat {A : R n → Mat n} {x : R n} (hA : Reg A x)
    (hsym : ∀ᶠ y in 𝓝 x, IsSymMat (A y)) :
    CurvatureCompat (C2 A) x := by
  have hcomp (a b : Fin n) : Reg (fun y => A y a b) x := reg_mat_entry hA a b
  have hsym2 (p q a b : Fin n) :
      d2 p q (fun y => A y a b) x = d2 p q (fun y => A y b a) x :=
    d2_congr (hsym.mono fun _ hy => hy a b) p q
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j s t; unfold C2; ring
  · intro i j s t; unfold C2; ring
  · intro i j s t
    unfold C2
    rw [d2_comm (hcomp j t).atPt i s, d2_comm (hcomp i s).atPt j t,
      d2_comm (hcomp j s).atPt i t, d2_comm (hcomp i t).atPt j s,
      hsym2 s i j t, hsym2 t j i s, hsym2 t i j s, hsym2 s j i t]
    ring
  · intro i j s t
    unfold C2
    rw [hsym2 i s j t, hsym2 i t j s, hsym2 i j s t,
      d2_comm (hcomp s j).atPt i t, d2_comm (hcomp i t).atPt s j,
      hsym2 t i s j,
      d2_comm (hcomp i s).atPt t j, d2_comm (hcomp i j).atPt t s]
    ring
  · intro m i j s t
    have hc2_d1 (u p q r l : Fin n) :
        d1 u (fun y => C2 A y p q r l) x =
          d1 u (d2 p r (fun y => A y q l)) x + d1 u (d2 q l (fun y => A y p r)) x
          - d1 u (d2 p l (fun y => A y q r)) x - d1 u (d2 q r (fun y => A y p l)) x := by
      have f1 : DifferentiableAt ℝ (d2 p r (fun y => A y q l)) x :=
        (reg_d1 (reg_d1 (hcomp q l) r) p).atPt.differentiableAt (by simp)
      have f2 : DifferentiableAt ℝ (d2 q l (fun y => A y p r)) x :=
        (reg_d1 (reg_d1 (hcomp p r) l) q).atPt.differentiableAt (by simp)
      have f3 : DifferentiableAt ℝ (d2 p l (fun y => A y q r)) x :=
        (reg_d1 (reg_d1 (hcomp q r) l) p).atPt.differentiableAt (by simp)
      have f4 : DifferentiableAt ℝ (d2 q r (fun y => A y p l)) x :=
        (reg_d1 (reg_d1 (hcomp p l) r) q).atPt.differentiableAt (by simp)
      change d1 u (((d2 p r (fun y => A y q l) + d2 q l (fun y => A y p r))
        - d2 p l (fun y => A y q r)) - d2 q r (fun y => A y p l)) x = _
      rw [d1_sub ((f1.add f2).sub f3) f4, d1_sub (f1.add f2) f3, d1_add f1 f2]
    rw [hc2_d1 m i j s t, hc2_d1 s i j t m, hc2_d1 t i j m s]
    have c1 := d3_comm_12 (hcomp j t) m i s; rw [d3_comm_23 (hcomp j t) i m s] at c1
    have c2 := d3_comm_12 (hcomp i s) m j t; rw [d3_comm_23 (hcomp i s) j m t] at c2
    have c3 := d3_comm_12 (hcomp j s) m i t; rw [d3_comm_23 (hcomp j s) i m t] at c3
    have c4 := d3_comm_12 (hcomp i t) m j s; rw [d3_comm_23 (hcomp i t) j m s] at c4
    have c5 := d3_comm_12 (hcomp j m) s i t; rw [d3_comm_23 (hcomp j m) i s t] at c5
    have c6 := d3_comm_12 (hcomp i m) s j t; rw [d3_comm_23 (hcomp i m) j s t] at c6
    have d1' := d3_comm_12 (hcomp j t) s i m
    have d2' := d3_comm_12 (hcomp i s) t j m
    have d3' := d3_comm_12 (hcomp j s) t i m
    have d4' := d3_comm_12 (hcomp i t) s j m
    have d5' := d3_comm_12 (hcomp j m) t i s
    have d6' := d3_comm_12 (hcomp i m) t j s
    linarith [c1, c2, c3, c4, c5, c6, d1', d2', d3', d4', d5', d6']

/-- `DetHess v` automatically satisfies `CurvatureCompat`. -/
theorem detHess_curvatureCompat {v : R n → R k} {x : R n} (hv : Reg v x) :
    CurvatureCompat (DetHess v) x := by
  have hm := reg_metric2 hv
  have hsym : ∀ᶠ y in 𝓝 x, IsSymMat (metric2 v y) :=
    Eventually.of_forall fun _ i j => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hc := c2_curvatureCompat hm hsym
  have heq : DetHess v =ᶠ[𝓝 x] (-(1 / 2 : ℝ)) • C2 (metric2 v) := by
    filter_upwards [eventually_eventually_nhds.mpr hv] with y hy
    ext i j s t
    simp only [Pi.smul_apply, smul_eq_mul, c2_metric_eq_neg_two_detHess hy]
    ring
  have hpt (i j s t : Fin n) : DetHess v x i j s t = -(1 / 2 : ℝ) * C2 (metric2 v) x i j s t := by
    rw [c2_metric_eq_neg_two_detHess hv]; ring
  refine ⟨fun i j s t => by rw [hpt, hpt, hc.1 i j s t]; ring,
    fun i j s t => by rw [hpt, hpt, hc.2.1 i j s t]; ring,
    fun i j s t => by rw [hpt, hpt, hc.2.2.1 i j s t],
    fun i j s t => by rw [hpt, hpt, hpt]; linarith [hc.2.2.2.1 i j s t], ?_⟩
  intro m i j s t
  have hd (p a b c d : Fin n) :
      d1 p (fun y => DetHess v y a b c d) x =
        -(1 / 2 : ℝ) * d1 p (fun y => C2 (metric2 v) y a b c d) x := by
    have hf : (fun y => DetHess v y a b c d) =ᶠ[𝓝 x]
        (-(1 / 2 : ℝ)) • (fun y => C2 (metric2 v) y a b c d) :=
      heq.mono fun _ hy => congrFun (congrFun (congrFun (congrFun hy a) b) c) d
    rw [d1_congr hf p]
    have hdiff : DifferentiableAt ℝ (fun y => C2 (metric2 v) y a b c d) x := by
      have f1 := (reg_d1 (reg_d1 (reg_mat_entry hm b d) c) a).atPt.differentiableAt (by simp)
      have f2 := (reg_d1 (reg_d1 (reg_mat_entry hm a c) d) b).atPt.differentiableAt (by simp)
      have f3 := (reg_d1 (reg_d1 (reg_mat_entry hm b c) d) a).atPt.differentiableAt (by simp)
      have f4 := (reg_d1 (reg_d1 (reg_mat_entry hm a d) c) b).atPt.differentiableAt (by simp)
      exact ((f1.add f2).sub f3).sub f4
    simpa [smul_eq_mul] using d1_const_smul hdiff (-(1 / 2 : ℝ)) p
  rw [hd m i j s t, hd s i j t m, hd t i j m s]
  linarith [hc.2.2.2.2 m i j s t]

/-- Exact quadratic expansion of `VK`. -/
theorem vk_exact_quadratic {v dv : R n → R k} {w dw : R n → R n} {x : R n}
    (hv : DifferentiableAt ℝ v x) (hdv : DifferentiableAt ℝ dv x)
    (hw : DifferentiableAt ℝ w x) (hdw : DifferentiableAt ℝ dw x) :
    VK (v + dv) (w + dw) x =
      VK v w x + linVK v dv dw x + (1 / 2 : ℝ) • metric2 dv x := by
  ext i j
  simp only [VK, linVK, symGrad, metric2, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    d1_add hv hdv, d1_add hw hdw]
  have hsum : (∑ a : Fin k, (d1 i v x a + d1 i dv x a) * (d1 j v x a + d1 j dv x a)) =
      (∑ a : Fin k, d1 i v x a * d1 j v x a) +
      (∑ a : Fin k, (d1 i v x a * d1 j dv x a + d1 j v x a * d1 i dv x a)) +
      (∑ a : Fin k, d1 i dv x a * d1 j dv x a) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]
  ring

/-- Pack/split roundtrip lemmas for `VKPacked`. -/
theorem splitVK_packVK (v : R n → R k) (w : R n → R n) :
    splitVK (packVK v w) = (v, w) := by
  ext x i <;> simp [splitVK, packVK]

theorem packVK_splitVK (u : R n → R (k + n)) :
    packVK (splitVK u).1 (splitVK u).2 = u := by
  ext x i
  refine Fin.addCases (fun a => ?_) (fun j => ?_) i <;> simp [splitVK, packVK]

/-- Necessary compactly supported compatibility condition:
if `v : ℝ^n → ℝ^k` is smooth and `vt` is a smooth compactly supported correction (`Off L vt`
for a closed set `L`), then the exact Monge–Ampère curvature change
`δR = DetHess (v + vt) - DetHess v` is ALWAYS `IsCompactlyCompatible L δR` (realized as `-C₂(e)`
for a smooth symmetric matrix field `e` supported in `L`) and satisfies `CurvatureCompat` everywhere. -/
theorem detHess_diff_compact_compatible {L : Set (R n)} (hL : IsClosed L)
    {v vt : R n → R k} (hv : ContDiff ℝ ∞ v) (hvt : ContDiff ℝ ∞ vt) (hoff : Off L vt) :
    IsCompactlyCompatible L (fun x => DetHess (v + vt) x - DetHess v x) ∧
    ∀ x, CurvatureCompat (fun y => DetHess (v + vt) y - DetHess v y) x := by
  let e : R n → Mat n := fun x => (1 / 2 : ℝ) • (metric2 (v + vt) x - metric2 v x)
  have he_sm : ContDiff ℝ ∞ e := by
    have hm1 : ContDiff ℝ ∞ (metric2 (v + vt)) :=
      contDiff_iff_contDiffAt.mpr fun x =>
        (reg_metric2 (Reg.of_global (hv.add hvt) (x := x))).atPt
    have hm2 : ContDiff ℝ ∞ (metric2 v) :=
      contDiff_iff_contDiffAt.mpr fun x => (reg_metric2 (Reg.of_global hv (x := x))).atPt
    exact (contDiff_const (c := (1 / 2 : ℝ))).smul (hm1.sub hm2)
  have he_sym : ∀ x, IsSymMat (e x) := by
    intro x i j
    simp only [e, metric2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    congr 1
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have he_off : Off L e := by
    intro x hx
    have hzero : vt =ᶠ[𝓝 x] 0 := by
      filter_upwards [hL.isOpen_compl.eventually_mem hx] with y hy
      exact hoff y hy
    have hvv : v + vt =ᶠ[𝓝 x] v := hzero.mono fun y hy => by simp [hy]
    ext i j
    have hd1 (m : Fin n) : d1 m (v + vt) x = d1 m v x := d1_congr hvv m
    simp [e, metric2, hd1]
  have he_eq : (fun x => DetHess (v + vt) x - DetHess v x) = fun x => -(C2 e x) := by
    funext x
    ext i j s t
    have hreg_sum : Reg (v + vt) x := Reg.of_global (hv.add hvt)
    have h1 := c2_metric_eq_neg_two_detHess hreg_sum i j s t
    have h2 := c2_metric_eq_neg_two_detHess (Reg.of_global hv (x := x)) i j s t
    have hm1 : Reg (metric2 (v + vt)) x := reg_metric2 hreg_sum
    have hm2 : Reg (metric2 v) x := reg_metric2 (Reg.of_global hv)
    have hce : C2 e x i j s t = (1 / 2 : ℝ) * (C2 (metric2 (v + vt)) x i j s t - C2 (metric2 v) x i j s t) := by
      change C2 ((1 / 2 : ℝ) • (metric2 (v + vt) - metric2 v)) x i j s t = _
      rw [c2_smul (1 / 2 : ℝ) (hm1.sub hm2), c2_sub hm1 hm2]
    simp only [Pi.sub_apply, Pi.neg_apply, hce, h1, h2]
    ring
  refine ⟨⟨e, he_sm, he_sym, he_off, he_eq⟩, fun x => ?_⟩
  rw [he_eq]
  have hc := c2_curvatureCompat (Reg.of_global he_sm (x := x)) (Eventually.of_forall he_sym)
  refine ⟨fun i j s t => by simp [hc.1 i j s t],
    fun i j s t => by simp [hc.2.1 i j s t],
    fun i j s t => by simp [hc.2.2.1 i j s t],
    fun i j s t => by simp; linarith [hc.2.2.2.1 i j s t], ?_⟩
  intro m i j s t
  have hneg (p a b c d : Fin n) :
      d1 p (fun y => -C2 e y a b c d) x = -d1 p (fun y => C2 e y a b c d) x := by
    have hfn : (fun y => -C2 e y a b c d) = (-1 : ℝ) • (fun y => C2 e y a b c d) := by
      ext y; simp
    rw [hfn]
    have hdiff : DifferentiableAt ℝ (fun y => C2 e y a b c d) x := by
      have hm := Reg.of_global he_sm (x := x)
      have f1 := (reg_d1 (reg_d1 (reg_mat_entry hm b d) c) a).atPt.differentiableAt (by simp)
      have f2 := (reg_d1 (reg_d1 (reg_mat_entry hm a c) d) b).atPt.differentiableAt (by simp)
      have f3 := (reg_d1 (reg_d1 (reg_mat_entry hm b c) d) a).atPt.differentiableAt (by simp)
      have f4 := (reg_d1 (reg_d1 (reg_mat_entry hm a d) c) b).atPt.differentiableAt (by simp)
      exact ((f1.add f2).sub f3).sub f4
    simpa using d1_const_smul hdiff (-1 : ℝ) p
  change d1 m (fun y => -C2 e y i j s t) x +
    d1 s (fun y => -C2 e y i j t m) x + d1 t (fun y => -C2 e y i j m s) x = 0
  rw [hneg m i j s t, hneg s i j t m, hneg t i j m s]
  linarith [hc.2.2.2.2 m i j s t]

end CoreIdentities
end HigherOrderPDE.MongeAmpere
end
