import killing_data.smooth_bridge

open Wave3.KID Gromov.Physics
open scoped ContDiff

/-!
# Audit for `killing_data.smooth_bridge`

Verifies exact theorem signatures and confirms that every exported theorem depends ONLY
on the standard Lean foundations `[propext, Classical.choice, Quot.sound]`.
-/

-- 1. Smooth Chart-to-Jet Extraction Bridge (`extract_vacuum_jet` & `smooth_kid_implies_jet_kid`)
example {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hv : SmoothVacuumAtZero Λ g K) :
    Vacuum Λ (extractJet g K) :=
  extract_vacuum_jet hd hn hv

example {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hv : SmoothVacuumOn Λ O g K) :
    Vacuum Λ (extractJet g K) :=
  extract_vacuum_jet_of_on hd hn hv

example {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {X : Vec 3 → Vec 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hkid : SmoothKID Λ g K O N X) :
    Compatible Λ (extractJet g K) (kidJetState N X) :=
  smooth_kid_implies_jet_kid hd hn hkid

example {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    {N : Vec 3 → ℝ} {X : Vec 3 → Vec 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g) (hconn : IsPreconnected O)
    (hkid : SmoothKID Λ g K O N X) (hz : kidJetState N X = 0) :
    ∀ x ∈ O, N x = 0 ∧ X x = 0 :=
  smooth_kid_zero_of_jet_zero hd hn hconn hkid hz

-- 2. Genuine Smooth Non-KID Realization (`exists_smooth_no_kid_data`) & `C³` Openness
example (Λ : ℝ) :
    ∃ g K : Vec 3 → SMat 3,
      IsMetric g ∧ NormalAtZero g ∧ ContDiff ℝ ∞ K ∧ (∀ x, IsSymm (K x)) ∧
      SmoothVacuumAtZero Λ g K ∧
      extractJet g K = seed Λ ∧
      score Λ (extractJet g K) ≠ 0 ∧
      ∀ O : Set (Vec 3), IsOpen O → (0 : Vec 3) ∈ O → IsPreconnected O →
        ∀ N X, SmoothKID Λ g K O N X → ∀ x ∈ O, N x = 0 ∧ X x = 0 :=
  exists_smooth_no_kid_data Λ

example {Λ : ℝ} {O : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (hd : SmoothDataOn O g K) (hn : NormalAtZero g)
    (hscore : score Λ (extractJet g K) ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (O' : Set (Vec 3)) (g' K' : Vec 3 → SMat 3),
        SmoothDataOn O' g' K' → NormalAtZero g' → C3CloseAtZero g K g' K' ε →
        score Λ (extractJet g' K') ≠ 0 ∧
        (∀ N X, SmoothKID Λ g' K' O' N X → kidJetState N X = 0) ∧
        (IsPreconnected O' → ∀ N X, SmoothKID Λ g' K' O' N X → ∀ x ∈ O', N x = 0 ∧ X x = 0) :=
  smooth_vacuum_perturbation_no_kid hd hn hscore

example (Λ : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (O' : Set (Vec 3)) (g' K' : Vec 3 → SMat 3),
        SmoothDataOn O' g' K' → NormalAtZero g' → C3CloseAtZero (seedMetric Λ) seedK g' K' ε →
        score Λ (extractJet g' K') ≠ 0 ∧
        (∀ N X, SmoothKID Λ g' K' O' N X → kidJetState N X = 0) ∧
        (IsPreconnected O' → ∀ N X, SmoothKID Λ g' K' O' N X → ∀ x ∈ O', N x = 0 ∧ X x = 0) :=
  smooth_seed_perturbation_no_kid Λ

-- 3. Direct Bridge to Exact Smooth Vacuum Family `(vacMetric3, vacK3 t)`
open Gromov.Physics.Einstein.Augmented in
example (t : ℝ) : Vacuum 0 (extractJet vacMetric3 (vacK3 t)) :=
  vacK3_extract_vacuum_jet t

open Gromov.Physics.Einstein.Augmented in
example {t : ℝ} (ht : t ≠ 0) :
    score 0 (extractJet vacMetric3 (vacK3 t)) ≠ 0 :=
  vacK3_extract_score_ne_zero ht

open Gromov.Physics.Einstein.Augmented in
example {t : ℝ} (ht : t ≠ 0) :
    (∀ N X, SmoothKID 0 vacMetric3 (vacK3 t) vacPatch3 N X →
      ∀ x ∈ vacPatch3, N x = 0 ∧ X x = 0) ∧
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (O' : Set (Vec 3)) (g' K' : Vec 3 → SMat 3),
        SmoothDataOn O' g' K' → NormalAtZero g' → C3CloseAtZero vacMetric3 (vacK3 t) g' K' ε →
        score 0 (extractJet g' K') ≠ 0 ∧
        (∀ N X, SmoothKID 0 g' K' O' N X → kidJetState N X = 0) ∧
        (IsPreconnected O' → ∀ N X, SmoothKID 0 g' K' O' N X → ∀ x ∈ O', N x = 0 ∧ X x = 0) :=
  vacK3_no_smooth_kid ht

#print axioms Wave3.KID.extract_vacuum_jet
#print axioms Wave3.KID.extract_vacuum_jet_of_on
#print axioms Wave3.KID.smooth_kid_implies_jet_kid
#print axioms Wave3.KID.smooth_kid_zero_of_jet_zero
#print axioms Wave3.KID.smooth_no_kid_of_score_ne_zero
#print axioms Wave3.KID.seedMetric_isMetric
#print axioms Wave3.KID.extractJet_seedMetric_seedK
#print axioms Wave3.KID.exists_smooth_no_kid_data
#print axioms Wave3.KID.smooth_vacuum_perturbation_no_kid
#print axioms Wave3.KID.smooth_seed_perturbation_no_kid
#print axioms Wave3.KID.vacK3_extract_vacuum_jet
#print axioms Wave3.KID.vacK3_extract_score_ne_zero
#print axioms Wave3.KID.vacK3_no_smooth_kid
