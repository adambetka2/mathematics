module

public import higher_order_pde.higher_isometric.decomposition
public import higher_order_pde.higher_isometric.seed
public import higher_order_pde.waring.openness
public import higher_order_pde.engine.jet_estimates
public import higher_order_pde.engine.generalized_nash

@[expose] public section

/-! Smooth local openness and generic infinitesimal invertibility for Gromov Items 73–74
(`l = 2` higher isometric immersions `Ψ₂(f) = (g(f), K⁺(f)) ∈ Sym²(ℝ^n)* × Sym⁴(ℝ^n)*`)
at the sharp threshold `q > qThreshold n = s_{n,2} + s_{n,4}`:
1. Instantiates `psi2Op n q : NonlinearOp n q 2 (Target2 n)` exploiting the exact quadratic
   identity `Psi2 (X + Y) = Psi2 X + linPsi2 X Y + Psi2 Y` in `j² f`.
2. Compiles any universal polynomial multiplier `b ∈ idealPsi2 n q` into a finite-order smooth
   right-inverse `GenMachine (psi2Op n q) d` (`higher_isometric_machine_of_multiplier`).
3. Proves the sharp threshold theorem (`higher_isometric_sharp_openness`): for EVERY `n ≥ 1`,
   EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`, and EVERY `x₀ ∈ ℝ^n`, there exist a finite-order
   right-inverse machine `S : GenMachine (psi2Op n q) d` and a strong Whitney open-dense set
   `U ⊆ C^∞(ℝ^n, ℝ^q)` on which EVERY `X ∈ U` admits a compact neighborhood `L` of `x₀` with
   `UniformCompactOpen Psi2 ValidTarget2 X K L` for every compact `K ⊆ interior L`! -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators
open Filter Topology Set Metric
open Gromov.Targets Gromov.Nash Gromov.Jets Gromov.Jets.RealChart Gromov.Universal
open HigherOrderPDE HigherOrderPDE.Engine HigherOrderPDE.MongeAmpere HigherOrderPDE.Waring

namespace HigherOrderPDE.HigherIsometric

section TargetSlots

variable {n : ℕ}

/-- Coordinate projection `Target2 n →L[ℝ] ℝ` indexed by `Slot2 n = SymSlotP n 2 ⊕ SymSlotP n 4`. -/
def slot2 (s : Slot2 n) : Target2 n →L[ℝ] ℝ :=
  match s with
  | .inl t2 =>
    ((ContinuousLinearMap.proj (repT t2 1) : R n →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj (repT t2 0) : Mat n →L[ℝ] R n)).comp
      (ContinuousLinearMap.fst ℝ (Mat n) (TenP n 4))
  | .inr t4 =>
    (slotP t4).comp (ContinuousLinearMap.snd ℝ (Mat n) (TenP n 4))

lemma slot2_separates (u v : Target2 n) (hu : ValidTarget2 u) (hv : ValidTarget2 v)
    (h : ∀ s : Slot2 n, slot2 s u = slot2 s v) : u = v := by
  apply Prod.ext
  · funext i j
    let I : Fin 2 → Fin n := ![i, j]
    let t2 : SymSlotP n 2 := symOfTuple I
    obtain ⟨σ, hσ⟩ := exists_perm_of_symOfTuple_eq (symOfTuple_repT t2)
    have h1 := h (.inl t2)
    change u.1 (repT t2 0) (repT t2 1) = v.1 (repT t2 0) (repT t2 1) at h1
    have h0 : I 0 = i := rfl
    have h1' : I 1 = j := rfl
    have hσ0 := congrFun hσ 0
    have hσ1 := congrFun hσ 1
    simp only [Function.comp_apply, h0, h1'] at hσ0 hσ1
    have hne : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
    match ha : σ 0, hb : σ 1 with
    | 0, 0 => exfalso; exact hne (ha.trans hb.symm)
    | 0, 1 => rw [ha] at hσ0; rw [hb] at hσ1; rw [← hσ0, ← hσ1]; exact h1
    | 1, 0 => rw [ha] at hσ0; rw [hb] at hσ1; rw [← hσ0, ← hσ1, hu.1, hv.1]; exact h1
    | 1, 1 => exfalso; exact hne (ha.trans hb.symm)
  · exact slotP_separates u.2 v.2 hu.2 hv.2 fun t4 => h (.inr t4)

end TargetSlots

section NonlinearOperator

variable {n q m j : ℕ}

private lemma reg_pi_apply {ι : Type} [Fintype ι] {E : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : R n → ∀ i, E i} {x : R n} (hf : Reg f x) (i : ι) :
    Reg (fun y => f y i) x :=
  hf.mono fun y hy =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := E) i).contDiff.contDiffAt.comp y hy

private lemma d2_sub {f g : R n → R q} {x : R n}
    (hf : Reg f x) (hg : Reg g x) (i l : Fin n) :
    d2 i l (f - g) x = d2 i l f x - d2 i l g x := by
  have heq : d1 l (f - g) =ᶠ[𝓝 x] d1 l f - d1 l g := by
    filter_upwards [hf, hg] with y hfy hgy
    exact d1_sub (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp)) l
  change d1 i (d1 l (f - g)) x = d1 i (d1 l f) x - d1 i (d1 l g) x
  rw [d1_congr heq i]
  exact d1_sub ((reg_d1 hf l).atPt.differentiableAt (by simp))
    ((reg_d1 hg l).atPt.differentiableAt (by simp)) i

lemma reg_metric2 {X : R n → R q} {x : R n} (hX : Reg X x) : Reg (metric2 X) x :=
  reg_pi fun i => reg_pi fun k => reg_finset_sum Finset.univ fun r _ =>
    reg_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hX k) r)

lemma reg_gram2 {X : R n → R q} {x : R n} (hX : Reg X x) : Reg (gram2 X) x :=
  reg_pi fun I => reg_finset_sum Finset.univ fun r _ =>
    reg_mul_real (reg_coord (reg_d2 hX (I 0) (I 1)) r) (reg_coord (reg_d2 hX (I 2) (I 3)) r)

lemma reg_extrinsic4 {X : R n → R q} {x : R n} (hX : Reg X x) : Reg (extrinsic4 X) x :=
  reg_pi fun I =>
    reg_const_smul_fun (1 / 3 : ℝ)
      ((reg_pi_apply (reg_gram2 hX) I).add
        (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3]) |>.add
        (reg_pi_apply (reg_gram2 hX) ![I 0, I 3, I 1, I 2]))

lemma reg_psi2 {X : R n → R q} {x : R n} (hX : Reg X x) : Reg (Psi2 X) x :=
  reg_prodMk (reg_metric2 hX) (reg_extrinsic4 hX)

lemma reg_linMetric2 {X V : R n → R q} {x : R n} (hX : Reg X x) (hV : Reg V x) :
    Reg (linMetric2 X V) x :=
  reg_pi fun i => reg_pi fun k => reg_finset_sum Finset.univ fun r _ =>
    (reg_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hV k) r)).add
      (reg_mul_real (reg_coord (reg_d1 hV i) r) (reg_coord (reg_d1 hX k) r))

lemma reg_linGram2 {X V : R n → R q} {x : R n} (hX : Reg X x) (hV : Reg V x) :
    Reg (linGram2 X V) x :=
  reg_pi fun I => reg_finset_sum Finset.univ fun r _ =>
    (reg_mul_real (reg_coord (reg_d2 hX (I 0) (I 1)) r) (reg_coord (reg_d2 hV (I 2) (I 3)) r)).add
      (reg_mul_real (reg_coord (reg_d2 hV (I 0) (I 1)) r) (reg_coord (reg_d2 hX (I 2) (I 3)) r))

lemma reg_linExtrinsic4 {X V : R n → R q} {x : R n} (hX : Reg X x) (hV : Reg V x) :
    Reg (linExtrinsic4 X V) x :=
  reg_pi fun I =>
    reg_const_smul_fun (1 / 3 : ℝ)
      ((reg_pi_apply (reg_linGram2 hX hV) I).add
        (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 2, I 1, I 3]) |>.add
        (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 3, I 1, I 2]))

lemma reg_linPsi2 {X V : R n → R q} {x : R n} (hX : Reg X x) (hV : Reg V x) :
    Reg (linPsi2 X V) x :=
  reg_prodMk (reg_linMetric2 hX hV) (reg_linExtrinsic4 hX hV)

lemma growth_metric2 {X : R n → R q} {x : R n} {B t : ℝ} (hX : Reg X x) (ht : 1 ≤ t)
    (hB : Growth (m + 2) j X x B t) :
    Growth m j (metric2 X) x ((q : ℝ) * (2 ^ (m + j) * B * B)) t := by
  have hB0 : 0 ≤ B := hB.low.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hB1 : Growth (m + 1) j X x B t := hB.mono ht (by omega) (by omega) le_rfl
  have hM0 : 0 ≤ (q : ℝ) * (2 ^ (m + j) * B * B) := by positivity
  refine growth_pi (reg_metric2 hX) hM0 ht0 fun i =>
    growth_pi (reg_pi_apply (reg_metric2 hX) i) hM0 ht0 fun k => ?_
  have hsum := growth_finset_sum (B := 2 ^ (m + j) * B * B) (Finset.univ : Finset (Fin q))
    (fun r _ => reg_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hX k) r))
    (by positivity) ht0
    (fun r _ => growth_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hX k) r)
      (growth_coord (reg_d1 hX i) (growth_d1 hX hB1 i) r)
      (growth_coord (reg_d1 hX k) (growth_d1 hX hB1 k) r) ht)
  simpa [metric2, Finset.card_fin] using hsum

lemma growth_gram2_entry {X : R n → R q} {x : R n} {B t : ℝ} (hX : Reg X x) (ht : 1 ≤ t)
    (hB : Growth (m + 2) j X x B t) (I : Fin 4 → Fin n) :
    Growth m j (fun y => gram2 X y I) x ((q : ℝ) * (2 ^ (m + j) * B * B)) t := by
  have hB0 : 0 ≤ B := hB.low.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  have hsum := growth_finset_sum (B := 2 ^ (m + j) * B * B) (Finset.univ : Finset (Fin q))
    (fun r _ => reg_mul_real (reg_coord (reg_d2 hX (I 0) (I 1)) r)
      (reg_coord (reg_d2 hX (I 2) (I 3)) r))
    (by positivity) ht0
    (fun r _ => growth_mul_real
      (reg_coord (reg_d2 hX (I 0) (I 1)) r) (reg_coord (reg_d2 hX (I 2) (I 3)) r)
      (growth_coord (reg_d2 hX (I 0) (I 1)) (growth_d2 hX hB (I 0) (I 1)) r)
      (growth_coord (reg_d2 hX (I 2) (I 3)) (growth_d2 hX hB (I 2) (I 3)) r) ht)
  simpa [gram2, Finset.card_fin] using hsum

lemma growth_extrinsic4 {X : R n → R q} {x : R n} {B t : ℝ} (hX : Reg X x) (ht : 1 ≤ t)
    (hB : Growth (m + 2) j X x B t) :
    Growth m j (extrinsic4 X) x ((q : ℝ) * (2 ^ (m + j) * B * B)) t := by
  have hB0 : 0 ≤ B := hB.low.nonneg
  have ht0 : 0 ≤ t := zero_le_one.trans ht
  let M : ℝ := (q : ℝ) * (2 ^ (m + j) * B * B)
  have hM0 : 0 ≤ M := by positivity
  refine growth_pi (reg_extrinsic4 hX) hM0 ht0 fun I => ?_
  have h1 := growth_gram2_entry hX ht hB I
  have h2 := growth_gram2_entry hX ht hB ![I 0, I 2, I 1, I 3]
  have h3 := growth_gram2_entry hX ht hB ![I 0, I 3, I 1, I 2]
  have hadd := (h1.add h2 (reg_pi_apply (reg_gram2 hX) I).atPt
    (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3]).atPt).add h3
    ((reg_pi_apply (reg_gram2 hX) I).add
      (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3])).atPt
    (reg_pi_apply (reg_gram2 hX) ![I 0, I 3, I 1, I 2]).atPt
  have hsm := growth_const_smul_fun (1 / 3 : ℝ)
    (((reg_pi_apply (reg_gram2 hX) I).add
      (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3])).add
      (reg_pi_apply (reg_gram2 hX) ![I 0, I 3, I 1, I 2])) hadd
  refine hsm.mono ht le_rfl le_rfl ?_
  have habs : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
  rw [habs]; linarith

lemma growth_psi2 {X : R n → R q} {x : R n} {B t : ℝ} (hX : Reg X x) (ht : 1 ≤ t)
    (hB : Growth (m + 2) j X x B t) :
    Growth m j (Psi2 X) x ((q : ℝ) * (2 ^ (m + j) * B * B)) t :=
  growth_prodMk (reg_metric2 hX) (reg_extrinsic4 hX)
    (growth_metric2 hX ht hB) (growth_extrinsic4 hX ht hB)

lemma control_psi2 {X : R n → R q} {x : R n} {C : ℝ} (hX : Reg X x)
    (hC : Control (m + 2) X x C) :
    Control m (Psi2 X) x ((q : ℝ) * (2 ^ m * C * C)) := by
  have hC0 : 0 ≤ C := hC.nonneg
  have hC1 : Control (m + 1) X x C := hC.mono (by omega) le_rfl
  let M : ℝ := (q : ℝ) * (2 ^ m * C * C)
  have hM0 : 0 ≤ M := by positivity
  refine control_prodMk (reg_metric2 hX) (reg_extrinsic4 hX) ?_ ?_
  · refine control_pi (reg_metric2 hX) hM0 fun i =>
      control_pi (reg_pi_apply (reg_metric2 hX) i) hM0 fun k => ?_
    have hsum := control_finset_sum (B := 2 ^ m * C * C) (Finset.univ : Finset (Fin q))
      (fun r _ => reg_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hX k) r))
      (by positivity)
      (fun r _ => control_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hX k) r)
        (control_coord (reg_d1 hX i) (control_d1 hX hC1 i) r)
        (control_coord (reg_d1 hX k) (control_d1 hX hC1 k) r))
    simpa [metric2, Finset.card_fin] using hsum
  · refine control_pi (reg_extrinsic4 hX) hM0 fun I => ?_
    have hG (J : Fin 4 → Fin n) : Control m (fun y => gram2 X y J) x M := by
      have hsum := control_finset_sum (B := 2 ^ m * C * C) (Finset.univ : Finset (Fin q))
        (fun r _ => reg_mul_real (reg_coord (reg_d2 hX (J 0) (J 1)) r)
          (reg_coord (reg_d2 hX (J 2) (J 3)) r))
        (by positivity)
        (fun r _ => control_mul_real
          (reg_coord (reg_d2 hX (J 0) (J 1)) r) (reg_coord (reg_d2 hX (J 2) (J 3)) r)
          (control_coord (reg_d2 hX (J 0) (J 1)) (control_d2 hX hC (J 0) (J 1)) r)
          (control_coord (reg_d2 hX (J 2) (J 3)) (control_d2 hX hC (J 2) (J 3)) r))
      simpa [gram2, M, Finset.card_fin] using hsum
    have hadd := ((hG I).add (hG ![I 0, I 2, I 1, I 3])
      (reg_pi_apply (reg_gram2 hX) I).atPt
      (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3]).atPt).add
      (hG ![I 0, I 3, I 1, I 2])
      ((reg_pi_apply (reg_gram2 hX) I).add
        (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3])).atPt
      (reg_pi_apply (reg_gram2 hX) ![I 0, I 3, I 1, I 2]).atPt
    have hsm := control_const_smul_fun (1 / 3 : ℝ)
      (((reg_pi_apply (reg_gram2 hX) I).add
        (reg_pi_apply (reg_gram2 hX) ![I 0, I 2, I 1, I 3])).add
        (reg_pi_apply (reg_gram2 hX) ![I 0, I 3, I 1, I 2])) hadd
    refine hsm.mono le_rfl ?_
    have habs : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [habs]; linarith

lemma control_linPsi2 {X V : R n → R q} {x : R n} {B D : ℝ}
    (hX : Reg X x) (hV : Reg V x)
    (hB : Control (m + 2) X x B) (hD : Control (m + 2) V x D) :
    Control m (linPsi2 X V) x (2 * (q : ℝ) * (2 ^ m * B * D)) := by
  have hB0 : 0 ≤ B := hB.nonneg
  have hD0 : 0 ≤ D := hD.nonneg
  have hB1 : Control (m + 1) X x B := hB.mono (by omega) le_rfl
  have hD1 : Control (m + 1) V x D := hD.mono (by omega) le_rfl
  let M : ℝ := 2 * (q : ℝ) * (2 ^ m * B * D)
  have hM0 : 0 ≤ M := by positivity
  refine control_prodMk (reg_linMetric2 hX hV) (reg_linExtrinsic4 hX hV) ?_ ?_
  · refine control_pi (reg_linMetric2 hX hV) hM0 fun i =>
      control_pi (reg_pi_apply (reg_linMetric2 hX hV) i) hM0 fun k => ?_
    have hsum := control_finset_sum (B := 2 * (2 ^ m * B * D)) (Finset.univ : Finset (Fin q))
      (fun r _ => (reg_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hV k) r)).add
        (reg_mul_real (reg_coord (reg_d1 hV i) r) (reg_coord (reg_d1 hX k) r)))
      (by positivity)
      (fun r _ => by
        have h1 := control_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hV k) r)
          (control_coord (reg_d1 hX i) (control_d1 hX hB1 i) r)
          (control_coord (reg_d1 hV k) (control_d1 hV hD1 k) r)
        have h2 := control_mul_real (reg_coord (reg_d1 hV i) r) (reg_coord (reg_d1 hX k) r)
          (control_coord (reg_d1 hV i) (control_d1 hV hD1 i) r)
          (control_coord (reg_d1 hX k) (control_d1 hX hB1 k) r)
        have ha := h1.add h2
          (reg_mul_real (reg_coord (reg_d1 hX i) r) (reg_coord (reg_d1 hV k) r)).atPt
          (reg_mul_real (reg_coord (reg_d1 hV i) r) (reg_coord (reg_d1 hX k) r)).atPt
        exact ha.mono le_rfl (by ring_nf; linarith))
    refine hsum.mono le_rfl ?_
    simp only [Finset.card_fin]; linarith
  · refine control_pi (reg_linExtrinsic4 hX hV) hM0 fun I => ?_
    have hLG (J : Fin 4 → Fin n) : Control m (fun y => linGram2 X V y J) x M := by
      have hsum := control_finset_sum (B := 2 * (2 ^ m * B * D)) (Finset.univ : Finset (Fin q))
        (fun r _ => (reg_mul_real (reg_coord (reg_d2 hX (J 0) (J 1)) r)
            (reg_coord (reg_d2 hV (J 2) (J 3)) r)).add
          (reg_mul_real (reg_coord (reg_d2 hV (J 0) (J 1)) r)
            (reg_coord (reg_d2 hX (J 2) (J 3)) r)))
        (by positivity)
        (fun r _ => by
          have h1 := control_mul_real
            (reg_coord (reg_d2 hX (J 0) (J 1)) r) (reg_coord (reg_d2 hV (J 2) (J 3)) r)
            (control_coord (reg_d2 hX (J 0) (J 1)) (control_d2 hX hB (J 0) (J 1)) r)
            (control_coord (reg_d2 hV (J 2) (J 3)) (control_d2 hV hD (J 2) (J 3)) r)
          have h2 := control_mul_real
            (reg_coord (reg_d2 hV (J 0) (J 1)) r) (reg_coord (reg_d2 hX (J 2) (J 3)) r)
            (control_coord (reg_d2 hV (J 0) (J 1)) (control_d2 hV hD (J 0) (J 1)) r)
            (control_coord (reg_d2 hX (J 2) (J 3)) (control_d2 hX hB (J 2) (J 3)) r)
          have ha := h1.add h2
            (reg_mul_real (reg_coord (reg_d2 hX (J 0) (J 1)) r)
              (reg_coord (reg_d2 hV (J 2) (J 3)) r)).atPt
            (reg_mul_real (reg_coord (reg_d2 hV (J 0) (J 1)) r)
              (reg_coord (reg_d2 hX (J 2) (J 3)) r)).atPt
          exact ha.mono le_rfl (by ring_nf; linarith))
      refine hsum.mono le_rfl ?_
      simp only [Finset.card_fin]; dsimp only [M]; linarith
    have hadd := ((hLG I).add (hLG ![I 0, I 2, I 1, I 3])
      (reg_pi_apply (reg_linGram2 hX hV) I).atPt
      (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 2, I 1, I 3]).atPt).add
      (hLG ![I 0, I 3, I 1, I 2])
      ((reg_pi_apply (reg_linGram2 hX hV) I).add
        (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 2, I 1, I 3])).atPt
      (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 3, I 1, I 2]).atPt
    have hsm := control_const_smul_fun (1 / 3 : ℝ)
      (((reg_pi_apply (reg_linGram2 hX hV) I).add
        (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 2, I 1, I 3])).add
        (reg_pi_apply (reg_linGram2 hX hV) ![I 0, I 3, I 1, I 2])) hadd
    refine hsm.mono le_rfl ?_
    have habs : |(1 / 3 : ℝ)| = 1 / 3 := by norm_num
    rw [habs]; linarith

/-- The Gromov `l = 2` higher isometric immersion operator `Ψ₂(f) = (g(f), K⁺(f))`
packaged as a `NonlinearOp n q 2 (Target2 n)`. -/
def psi2Op (n q : ℕ) : NonlinearOp n q 2 (Target2 n) where
  phi := Psi2
  variation := linPsi2
  Valid := ValidTarget2
  valid_sub := fun ha hb =>
    ⟨fun i j => by simp only [Prod.fst_sub, Pi.sub_apply, ha.1 i j, hb.1 i j],
     fun σ I => by simp only [Prod.snd_sub, Pi.sub_apply, ha.2 σ I, hb.2 σ I]⟩
  valid_add := fun ha hb =>
    ⟨fun i j => by simp only [Prod.fst_add, Pi.add_apply, ha.1 i j, hb.1 i j],
     fun σ I => by simp only [Prod.snd_add, Pi.add_apply, ha.2 σ I, hb.2 σ I]⟩
  valid_phi := fun hX => psi2_valid hX.atPt
  reg_phi := fun hX => reg_psi2 hX
  local_phi := fun {X Y x} hXY => by
    apply Prod.ext
    · funext i k
      dsimp only [Psi2, metric2]
      refine Finset.sum_congr rfl fun r _ => by rw [d1_congr hXY i, d1_congr hXY k]
    · funext I
      have hG (J : Fin 4 → Fin n) : gram2 X x J = gram2 Y x J :=
        Finset.sum_congr rfl fun r _ => by rw [d2_congr hXY (J 0) (J 1), d2_congr hXY (J 2) (J 3)]
      dsimp only [Psi2, extrinsic4]
      rw [hG I, hG ![I 0, I 2, I 1, I 3], hG ![I 0, I 3, I 1, I 2]]
  growth_phi := fun k j B hB => by
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    refine ⟨(q : ℝ) * (2 ^ (k + j) * B * B), by positivity, ?_⟩
    intro X x t hX ht hg
    exact growth_psi2 hX ht hg
  step_bound := fun k B hB => by
    let M : ℝ := 2 * (q : ℝ) * (2 ^ k * (B + 1))
    refine ⟨M, by positivity, ?_⟩
    intro X Y V h x C D hX hY hV heq hXB hYC _hC1 hVD
    have hC0 : 0 ≤ C := hYC.nonneg
    have hD0 : 0 ≤ D := hVD.nonneg
    have hstep : h - Psi2 (X + Y) =ᶠ[𝓝 x] linPsi2 X (V - Y) - Psi2 Y := by
      filter_upwards [eventually_eventually_nhds.mpr hX, eventually_eventually_nhds.mpr hY,
        eventually_eventually_nhds.mpr hV, heq] with y hx hy hv hxy
      have hquad := psi2_exact_quadratic hx hy
      have hlin_sub : linPsi2 X (V - Y) y = linPsi2 X V y - linPsi2 X Y y := by
        apply Prod.ext
        · funext i l
          simp only [linPsi2, linMetric2, Prod.fst_sub, Pi.sub_apply,
            d1_sub (hv.self_of_nhds.differentiableAt (by simp))
              (hy.self_of_nhds.differentiableAt (by simp))]
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun _ _ => by ring
        · funext I
          have hLG (J : Fin 4 → Fin n) : linGram2 X (V - Y) y J = linGram2 X V y J - linGram2 X Y y J := by
            simp only [linGram2, d2_sub hv hy, Pi.sub_apply]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun _ _ => by ring
          simp only [linPsi2, linExtrinsic4, Prod.snd_sub, Pi.sub_apply]
          rw [hLG I, hLG ![I 0, I 2, I 1, I 3], hLG ![I 0, I 3, I 1, I 2]]
          ring
      change h y - Psi2 (X + Y) y = linPsi2 X (V - Y) y - Psi2 Y y
      change linPsi2 X V y = h y - Psi2 X y at hxy
      rw [hquad, hlin_sub, hxy]
      abel
    have h1 := control_linPsi2 hX (hV.sub hY) hXB hVD
    have h2 := control_psi2 hY hYC
    have hsub := h1.sub h2 (reg_linPsi2 hX (hV.sub hY)).atPt (reg_psi2 hY).atPt
    refine (hsub.congr hstep.symm).mono le_rfl ?_
    have h1' : 2 * (q : ℝ) * (2 ^ k * B * D) ≤ M * D := by
      dsimp only [M]
      have : 0 ≤ 2 * (q : ℝ) * 2 ^ k * D := by positivity
      nlinarith
    have h2' : (q : ℝ) * (2 ^ k * C * C) ≤ M * C ^ 2 := by
      dsimp only [M]
      have : 0 ≤ (q : ℝ) * 2 ^ k * C ^ 2 := by positivity
      nlinarith
    linarith
  limit_phi := fun {X u u_lim x} hX hu hulim htend => by
    have hd1_tend (r : Fin q) (i : Fin n) :
        Tendsto (fun m => d1 i (X + u m) x r) atTop (𝓝 (d1 i (X + u_lim) x r)) := by
      have hf1 := htend 1 (by decide)
      have hconv : Tendsto (fun m => iteratedFDeriv ℝ 1 (u m) x ![basisVector i] r) atTop
          (𝓝 (iteratedFDeriv ℝ 1 u_lim x ![basisVector i] r)) :=
        ((continuous_apply r).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => R n) (R q)
          ![basisVector i]).continuous).continuousAt.tendsto.comp hf1
      have heq (v : R n → R q) (hv : ContDiff ℝ ∞ v) :
          d1 i (X + v) x r = d1 i X x r + iteratedFDeriv ℝ 1 v x ![basisVector i] r := by
        rw [d1_add (hX.atPt.differentiableAt (by simp)) (hv.contDiffAt.differentiableAt (by simp)),
          Pi.add_apply]
        congr 1; unfold d1; rw [iteratedFDeriv_one_apply]; rfl
      simp_rw [fun m => heq (u m) (hu m), heq u_lim hulim]
      exact tendsto_const_nhds.add hconv
    have hd2_tend (r : Fin q) (i l : Fin n) :
        Tendsto (fun m => d2 i l (X + u m) x r) atTop (𝓝 (d2 i l (X + u_lim) x r)) := by
      have hf2 := htend 2 le_rfl
      have hconv : Tendsto (fun m => iteratedFDeriv ℝ 2 (u m) x ![basisVector i, basisVector l] r) atTop
          (𝓝 (iteratedFDeriv ℝ 2 u_lim x ![basisVector i, basisVector l] r)) :=
        ((continuous_apply r).comp (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => R n) (R q)
          ![basisVector i, basisVector l]).continuous).continuousAt.tendsto.comp hf2
      have heq (v : R n → R q) (hv : ContDiff ℝ ∞ v) :
          d2 i l (X + v) x r = d2 i l X x r + iteratedFDeriv ℝ 2 v x ![basisVector i, basisVector l] r := by
        rw [d2_add hX (Reg.of_global hv), Pi.add_apply]
        congr 1
        rw [d2_eq_fderiv2 hv.contDiffAt, iteratedFDeriv_two_apply]; rfl
      simp_rw [fun m => heq (u m) (hu m), heq u_lim hulim]
      exact tendsto_const_nhds.add hconv
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · rw [tendsto_pi_nhds]; intro i
      rw [tendsto_pi_nhds]; intro l
      unfold metric2
      induction (Finset.univ : Finset (Fin q)) using Finset.cons_induction with
      | empty => simp
      | cons r s hr ih =>
        simp only [Finset.sum_cons]
        exact ((hd1_tend r i).mul (hd1_tend r l)).add ih
    · rw [tendsto_pi_nhds]; intro I
      have hG (J : Fin 4 → Fin n) :
          Tendsto (fun m => gram2 (X + u m) x J) atTop (𝓝 (gram2 (X + u_lim) x J)) := by
        unfold gram2
        induction (Finset.univ : Finset (Fin q)) using Finset.cons_induction with
        | empty => simp
        | cons r s hr ih =>
          simp only [Finset.sum_cons]
          exact ((hd2_tend r (J 0) (J 1)).mul (hd2_tend r (J 2) (J 3))).add ih
      unfold extrinsic4
      exact tendsto_const_nhds.mul (((hG I).add (hG ![I 0, I 2, I 1, I 3])).add
        (hG ![I 0, I 3, I 1, I 2]))

end NonlinearOperator

section MachineAndOpenness

variable {n q : ℕ}

private lemma partialD_d1_eq {O : Set (R n)} (hO : IsOpen O) (pt : O)
    {X : R n → R q} (hX : OnPatch O X) (i j : Fin n) (r : Fin q) :
    partialD pt i (partialD pt j (fun y => X y.val r)) pt = d2 i j X pt.val r := by
  have heq : partialD pt j (fun y => X y.val r) = fun y : O => d1 j X y.val r :=
    funext fun y => partial_eq hO pt y hX j r
  have hd1X : OnPatch O (d1 j X) := fun y =>
    ((hX y).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rw [heq]
  exact partial_eq hO pt pt hd1X i r

/-- Compile any universal polynomial multiplier `b ∈ idealPsi2 n q` into a finite-order smooth
right-inverse `GenMachine (psi2Op n q) d` on `{z | denom b d z ≠ 0}`! -/
theorem higher_isometric_machine_of_multiplier {b : RingX n q} (hb : b ∈ idealPsi2 n q) :
    ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d),
      Expr.weight b ≤ d ∧ S.domain = {z : Tower n d (R q) | denom b d z ≠ 0} := by
  obtain ⟨A, hA⟩ := of_multiplierT hb
  let d := ExprT.budgetT A b
  refine ⟨d, machineOfPlanT (psi2Op n q) slot2 (F_Psi2 n q) A b d le_rfl hA
    slot2_separates (fun hX hV => linPsi2_valid hX.atPt hV.atPt) ?_, le_max_left _ _, rfl⟩
  intro O hO pt X V hX hV
  let P := Expr.fieldModel hO (fields hO pt hX)
  refine ⟨linPsi2_op P, fun s h r => adjT_F_Psi2 P s h r, fun s => ?_⟩
  have hev_U (r : Fin q) (i : Fin n) : (P.ev (U r i)).val pt = d1 i X pt.val r :=
    (model_U hO (underlying (fields hO pt hX)) (fun a => (fields hO pt hX a).property) r i pt).trans
      (partial_eq hO pt pt hX i r)
  have hev_H (r : Fin q) (i j : Fin n) :
      (P.ev (MvPolynomial.X (r, unitMI i + unitMI j))).val pt = d2 i j X pt.val r := by
    have h1 := model_eval hO (underlying (fields hO pt hX))
      (fun a => (fields hO pt hX a).property) (MvPolynomial.X (r, unitMI i + unitMI j)) pt
    refine h1.trans ?_
    unfold RealChart.evaluate
    rw [MvPolynomial.aeval_X]
    exact (lift_second hO (fields hO pt hX r).property i j pt).trans
      (partialD_d1_eq hO pt hX i j r)
  have hev_D1 (r : Fin q) (i : Fin n) : (P.D i (fields hO pt hV r)).val pt = d1 i V pt.val r :=
    partial_eq hO pt pt hV i r
  have hev_D2 (r : Fin q) (i j : Fin n) :
      (P.D i (P.D j (fields hO pt hV r))).val pt = d2 i j V pt.val r :=
    partialD_d1_eq hO pt hV i j r
  have hfn_sum {ι : Type} (T : Finset ι) (g : ι → Fn pt) :
      ((∑ x ∈ T, g x : Fn pt) : O → ℝ) pt = ∑ x ∈ T, ((g x : Fn pt) : O → ℝ) pt := by
    induction T using Finset.cons_induction with
    | empty => rfl
    | cons x t hx ih => rw [Finset.sum_cons, Finset.sum_cons, Subalgebra.coe_add, Pi.add_apply, ih]
  cases s with
  | inl t2 =>
    change ((∑ r : Fin q,
      (P.ev (U r (repT t2 0)) * P.D (repT t2 1) (fields hO pt hV r) +
       P.ev (U r (repT t2 1)) * P.D (repT t2 0) (fields hO pt hV r)) : Fn pt) : O → ℝ) pt =
      linMetric2 X V pt.val (repT t2 0) (repT t2 1)
    rw [hfn_sum]
    unfold linMetric2
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply,
      hev_U, hev_D1]
    ring
  | inr t4 =>
    have hLG (J : Fin 4 → Fin n) :
        ((linGram2_op P J (fields hO pt hV) : Fn pt) : O → ℝ) pt = linGram2 X V pt.val J := by
      unfold linGram2_op linGram2
      rw [hfn_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply,
        hev_H, hev_D2]
      ring
    change (((1 / 3 : ℝ) •
      (linGram2_op P (repT t4) (fields hO pt hV) +
       linGram2_op P ![repT t4 0, repT t4 2, repT t4 1, repT t4 3] (fields hO pt hV) +
       linGram2_op P ![repT t4 0, repT t4 3, repT t4 1, repT t4 2] (fields hO pt hV)) : Fn pt) : O → ℝ) pt =
      linExtrinsic4 X V pt.val (repT t4)
    unfold linExtrinsic4
    simp only [Subalgebra.coe_smul, Subalgebra.coe_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul, hLG]

/-- **Main Gromov 73–74 (`l = 2`) Sharp Threshold, Generic Infinitesimal Invertibility,
and Smooth Local Openness Theorem**:
for EVERY `n ≥ 1`, EVERY `q > qThreshold n = s_{n,2} + s_{n,4}`, and EVERY point `x₀ ∈ ℝ^n`:
1. There exist a finite-order smooth linear differential right inverse
   `S : GenMachine (psi2Op n q) d` for `linPsi2` (proving generic infinitesimal invertibility)
   and a strong Whitney open-dense set `U ⊆ C^∞(ℝ^n, ℝ^q)` (`StrongGeneric n q U`).
2. For EVERY `X ∈ U`, there is a compact neighborhood `L` of `x₀` (`x₀ ∈ interior L`) on which
   `Ψ₂(f) = (g(f), K⁺(f))` is uniformly compactly open
   (`UniformCompactOpen Psi2 ValidTarget2 X K L`) for EVERY compact `K ⊆ interior L`! -/
theorem higher_isometric_sharp_openness {n q : ℕ} (hn : 0 < n) (hq : qThreshold n < q)
    (x₀ : R n) :
    ∃ (d : ℕ) (S : GenMachine (psi2Op n q) d) (U : Set (R n → R q)),
      StrongGeneric n q U ∧
      ∀ X ∈ U,
        ∃ L : Set (R n), IsCompact L ∧ x₀ ∈ interior L ∧
          (∀ x ∈ L, jet d X x ∈ S.domain) ∧
          ∀ K : Set (R n), IsCompact K → K ⊆ interior L →
            UniformCompactOpen (Psi2 (n := n) (q := q)) ValidTarget2 X K L := by
  obtain ⟨b, hb_mem, hb_ne⟩ := higher_isometric_universal_seed hn hq
  obtain ⟨d, S, hd_w, hdom_eq⟩ := higher_isometric_machine_of_multiplier hb_mem
  let U : Set (R n → R q) := {X | ContDiff ℝ ∞ X ∧ denom b d (jet d X x₀) ≠ 0}
  refine ⟨d, S, U, strongGeneric_nonzero_at hb_ne hd_w x₀, ?_⟩
  intro X ⟨hsm, hne⟩
  have hcont : ContinuousAt (fun x => jet d X x) x₀ := (jet_smooth hsm.contDiffAt d).continuousAt
  have hnhds : (fun x => jet d X x) ⁻¹' S.domain ∈ 𝓝 x₀ :=
    hcont (S.isOpen.mem_nhds (by rw [hdom_eq]; exact hne))
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let L : Set (R n) := Metric.closedBall x₀ (ρ / 2)
  have hLcomp : IsCompact L := isCompact_closedBall x₀ (ρ / 2)
  have hx₀L : x₀ ∈ interior L := by
    apply interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    exact Metric.mem_ball_self (by positivity)
  have hLdom : ∀ x ∈ L, jet d X x ∈ S.domain := fun x hx =>
    hball (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hx) (by linarith)))
  refine ⟨L, hLcomp, hx₀L, hLdom, fun K hK hKL => ?_⟩
  exact uniformCompactOpen_of_machine S hK hLcomp hKL (fun x _ => Reg.of_global hsm) hLdom

end MachineAndOpenness

end HigherOrderPDE.HigherIsometric
end
