import ym_mass_gap.rotation_shear.dgtg_weitzenbock_4d

/-!
Independent statement audit for `ym_mass_gap.rotation_shear.dgtg_weitzenbock_4d`.
-/
noncomputable section
set_option autoImplicit false

open Finset Real
open Gromov.Physics Gromov.Physics.YangMills
open YMMassGap YMMassGap.RotationShear YMMassGap.RotationShear.DGTGWeitzenbock4D
open scoped BigOperators

example {d : ℕ} (L : MetricLieAlg d) (E B : Fin 3 → Vec d) :
    weitzenbock4DPlus L E B =
      6 * Real.sqrt 2 *
        (lieTripleVol L (sdField E B 0) (sdField E B 1) (sdField E B 2) +
         lieTripleVol L (asdField E B 0) (asdField E B 1) (asdField E B 2)) :=
  weitzenbock4DPlus_selfDual_factor L E B

example (E B : Fin 3 → Vec 8)
    (hE : ∀ a : Fin 3, ∃ c₁ c₂ : ℝ, E a = c₁ • eVec 2 + c₂ • eVec 7)
    (hB : ∀ a : Fin 3, ∃ c₁ c₂ : ℝ, B a = c₁ • eVec 2 + c₂ • eVec 7) :
    weitzenbock4DPlus su3 E B = 0 ∧ weitzenbock4DMinus su3 E B = 0 :=
  su3_cartan_weitzenbock4D_zero E B hE hB

example (E B : Fin 3 → Vec 3) :
    let rP := Real.sqrt (fieldEnergy3 (sdField E B))
    let rM := Real.sqrt (fieldEnergy3 (asdField E B))
    let rF := Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)
    |weitzenbock4DPlus su2 E B| ≤ (2 * Real.sqrt 2 / Real.sqrt 3) * (rP ^ 3 + rM ^ 3) ∧
    (2 * Real.sqrt 2 / Real.sqrt 3) * (rP ^ 3 + rM ^ 3) ≤
      (2 * Real.sqrt 2 / Real.sqrt 3) * rF ^ 3 :=
  su2_weitzenbock4D_hadamard_ceiling E B

example {c : ℝ} (hc : 0 ≤ c) :
    let E : Fin 3 → Vec 3 := fun a => c • eVec a
    let B : Fin 3 → Vec 3 := fun a => c • eVec a
    weitzenbock4DPlus su2 E B =
      (2 * Real.sqrt 2 / Real.sqrt 3) * (Real.sqrt (fieldEnergy3 E + fieldEnergy3 B)) ^ 3 :=
  su2_weitzenbock4D_instanton_saturation hc

example {K_cov V4 I3 E C4 : ℝ}
    (hE : 0 ≤ E) (hC4 : 0 < C4) (hK : 0 < K_cov)
    (hcrit : (0 : ℝ) = (1 / 2 : ℝ) * K_cov + V4)
    (hhad : |V4| ≤ (2 * Real.sqrt 2 / Real.sqrt 3) * I3)
    (hsob : I3 ≤ C4 * Real.sqrt E * K_cov) :
    Real.sqrt 3 / (4 * Real.sqrt 2 * C4) ≤ Real.sqrt E :=
  ym4d_instanton_energy_gap hE hC4 hK hcrit hhad hsob

example (P₁ P₂ P₃ : SU2) :
    SU2.normTrace (P₁ * P₃ * P₂) - SU2.normTrace (P₁ * P₂ * P₃) =
      2 * lieTripleVol su2 (su2Im P₁) (su2Im P₂) (su2Im P₃) :=
  su2_three_plaq_normTrace_chiral_diff P₁ P₂ P₃

example {P₁ P₂ P₃ P₄ P₅ P₆ : SU2} (hcube : (P₁ * P₂ * P₃) * (P₄ * P₅ * P₆) = 1) :
    SU2.normTrace (P₁ * P₂ * P₃) = SU2.normTrace (P₄ * P₅ * P₆) ∧
    SU2.normTrace (P₁ * P₃ * P₂) - SU2.normTrace (P₄ * P₅ * P₆) =
      2 * lieTripleVol su2 (su2Im P₁) (su2Im P₂) (su2Im P₃) :=
  su2_six_face_cube_bianchi_trace hcube

example {L T : ℕ} [NeZero L] [NeZero T]
    (g : Site4 L T → SU2) (U : Config4 L T) (x : Site4 L T) :
    su2Weitzenbock4DPlus (gaugeTransform4 g U) x = su2Weitzenbock4DPlus U x ∧
    su2Weitzenbock4DMinus (gaugeTransform4 g U) x = su2Weitzenbock4DMinus U x :=
  su2Weitzenbock4D_gauge_invariant g U x

example (L T : ℕ) [NeZero L] [NeZero T] (β : ℝ) (x : Site4 L T) :
    wilsonExpect4 L T β (fun U => su2Weitzenbock4DMinus U x) = 0 :=
  wilson4D_weitzenbock4DMinus_expect_zero L T β x

example {L T : ℕ} [NeZero L] [NeZero T]
    {n : Vec 3} {U : Config4 L T} (hU : ∀ e, InAbelianAxis n (U e)) (x : Site4 L T) :
    su2Weitzenbock4DPlus U x = 0 ∧ su2Weitzenbock4DMinus U x = 0 :=
  abelian_weitzenbock4D_zero hU x
