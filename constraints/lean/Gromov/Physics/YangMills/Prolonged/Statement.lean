module

public import Gromov.Physics.YangMills.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory
open Gromov.Targets Gromov.Nash Gromov.Lifting Gromov.Physics Gromov.Physics.YangMills

namespace Gromov.Physics.YangMills.Prolonged

structure DiffOp3 (n : ℕ) (ι κ : Type*) where
  c0 : Vec n → Matrix κ ι ℝ
  c1 : Fin n → Vec n → Matrix κ ι ℝ
  c2 : Fin n → Fin n → Vec n → Matrix κ ι ℝ
  c3 : Fin n → Fin n → Fin n → Vec n → Matrix κ ι ℝ

namespace DiffOp3

variable {n : ℕ} {ι κ μ : Type*}

def apply [Fintype ι] (P : DiffOp3 n ι κ) (u : Vec n → (ι → ℝ)) (x : Vec n) (b : κ) : ℝ :=
  ∑ a : ι,
    (P.c0 x b a * u x a +
     ∑ i : Fin n, P.c1 i x b a * pderiv i (fun y => u y a) x +
     ∑ i : Fin n, ∑ j : Fin n, P.c2 i j x b a *
       pderiv i (fun y => pderiv j (fun z => u z a) y) x +
     ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n, P.c3 i j l x b a *
       pderiv i (fun y => pderiv j (fun z => pderiv l (fun w => u w a) z) y) x)

def SmoothOn (P : DiffOp3 n ι κ) (U : Set (Vec n)) : Prop :=
  ∀ x ∈ U,
    (∀ b a, ContDiffAt ℝ ∞ (fun y => P.c0 y b a) x) ∧
    (∀ i b a, ContDiffAt ℝ ∞ (fun y => P.c1 i y b a) x) ∧
    (∀ i j b a, ContDiffAt ℝ ∞ (fun y => P.c2 i j y b a) x) ∧
    (∀ i j l b a, ContDiffAt ℝ ∞ (fun y => P.c3 i j l y b a) x)

def adj (P : DiffOp3 n ι κ) : DiffOp3 n κ ι where
  c0 x a b :=
    P.c0 x b a -
    (∑ i : Fin n, pderiv i (fun y => P.c1 i y b a) x) +
    (∑ i : Fin n, ∑ j : Fin n,
      pderiv j (fun y => pderiv i (fun z => P.c2 i j z b a) y) x) -
    (∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
      pderiv l (fun y => pderiv j (fun z => pderiv i (fun w => P.c3 i j l w b a) z) y) x)
  c1 p x a b :=
    -P.c1 p x b a +
    (∑ j : Fin n, pderiv j (fun y => P.c2 j p y b a) x) +
    (∑ i : Fin n, pderiv i (fun y => P.c2 p i y b a) x) -
    (∑ i : Fin n, ∑ j : Fin n,
      pderiv j (fun y => pderiv i (fun z => P.c3 i j p z b a) y) x) -
    (∑ i : Fin n, ∑ l : Fin n,
      pderiv l (fun y => pderiv i (fun z => P.c3 i p l z b a) y) x) -
    (∑ j : Fin n, ∑ l : Fin n,
      pderiv l (fun y => pderiv j (fun z => P.c3 p j l z b a) y) x)
  c2 p q x a b :=
    P.c2 q p x b a -
    (∑ i : Fin n, pderiv i (fun y => P.c3 i q p y b a) x) -
    (∑ j : Fin n, pderiv j (fun y => P.c3 q j p y b a) x) -
    (∑ l : Fin n, pderiv l (fun y => P.c3 q p l y b a) x)
  c3 p q r x a b :=
    -P.c3 r q p x b a

def ofDiffOp2 (P : DiffOp2 n ι κ) : DiffOp3 n ι κ where
  c0 := P.c0
  c1 := P.c1
  c2 := P.c2
  c3 _ _ _ _ := 0

def zero : DiffOp3 n ι κ where
  c0 _ := 0
  c1 _ _ := 0
  c2 _ _ _ := 0
  c3 _ _ _ _ := 0

def add (P Q : DiffOp3 n ι κ) : DiffOp3 n ι κ where
  c0 x := P.c0 x + Q.c0 x
  c1 i x := P.c1 i x + Q.c1 i x
  c2 i j x := P.c2 i j x + Q.c2 i j x
  c3 i j l x := P.c3 i j l x + Q.c3 i j l x

def neg (P : DiffOp3 n ι κ) : DiffOp3 n ι κ where
  c0 x := -P.c0 x
  c1 i x := -P.c1 i x
  c2 i j x := -P.c2 i j x
  c3 i j l x := -P.c3 i j l x

def sub (P Q : DiffOp3 n ι κ) : DiffOp3 n ι κ := P.add Q.neg

def leftMul [Fintype κ] (A : Vec n → Matrix μ κ ℝ) (P : DiffOp3 n ι κ) : DiffOp3 n ι μ where
  c0 x := A x * P.c0 x
  c1 i x := A x * P.c1 i x
  c2 i j x := A x * P.c2 i j x
  c3 i j l x := A x * P.c3 i j l x

def sumFinset {α : Type*} (s : Finset α) (P : α → DiffOp3 n ι κ) : DiffOp3 n ι κ where
  c0 x := ∑ a ∈ s, (P a).c0 x
  c1 i x := ∑ a ∈ s, (P a).c1 i x
  c2 i j x := ∑ a ∈ s, (P a).c2 i j x
  c3 i j l x := ∑ a ∈ s, (P a).c3 i j l x

def pderivLeftOfDiffOp2 (d : Fin n) (P : DiffOp2 n ι κ) : DiffOp3 n ι κ where
  c0 x b a := pderiv d (fun y => P.c0 y b a) x
  c1 i x b a := (if i = d then P.c0 x b a else 0) + pderiv d (fun y => P.c1 i y b a) x
  c2 i j x b a := (if i = d then P.c1 j x b a else 0) + pderiv d (fun y => P.c2 i j y b a) x
  c3 i j l x b a := if i = d then P.c2 j l x b a else 0

end DiffOp3

variable {n d : ℕ}

def ymCurvatureDeriv2 (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) (s r m k : Fin n) : Vec d :=
  pderiv s (fun y => ymCurvatureDeriv L A y r m k) x +
    L.bracket (A x s) (ymCurvatureDeriv L A x r m k)

def ymGram2 (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Matrix (Fin d) (Fin d) ℝ :=
  ymGram L A x +
  ∑ s : Fin n, ∑ r : Fin n, ∑ m : Fin n, ∑ k : Fin n,
    (L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ * L.adMat (ymCurvatureDeriv2 L A x s r m k)

structure YMProlongedIrreducible (L : MetricLieAlg d) (A : YMField n d) (x : Vec n) : Prop where
  det_pos : 0 < (ymGram2 L A x).det

def ymCurvDeriv2Op (L : MetricLieAlg d) (A : YMField n d) (s r m k : Fin n) :
    DiffOp3 n (Fin n × Fin d) (Fin d) :=
  ((DiffOp3.pderivLeftOfDiffOp2 s (ymCurvDerivOp L A r m k)).add
    (DiffOp3.leftMul (fun x => L.adMat (A x s))
      (DiffOp3.ofDiffOp2 (ymCurvDerivOp L A r m k)))).sub
    (DiffOp3.leftMul (fun x => L.adMat (ymCurvatureDeriv L A x r m k))
      (DiffOp3.ofDiffOp2 (ymExtract s)))

def ymGram2Op (L : MetricLieAlg d) (A : YMField n d) : DiffOp3 n (Fin n × Fin d) (Fin d) :=
  (DiffOp3.ofDiffOp2 (ymGramOp L A)).add
    (DiffOp3.sumFinset Finset.univ fun s : Fin n =>
      DiffOp3.sumFinset Finset.univ fun r : Fin n =>
        DiffOp3.sumFinset Finset.univ fun m : Fin n =>
          DiffOp3.sumFinset Finset.univ fun k : Fin n =>
            DiffOp3.leftMul (fun x => (L.adMat (ymCurvatureDeriv2 L A x s r m k))ᵀ)
              (ymCurvDeriv2Op L A s r m k))

def ymLeftInv2 (L : MetricLieAlg d) (A : YMField n d) : DiffOp3 n (Fin n × Fin d) (Fin d) :=
  DiffOp3.leftMul (fun x => (ymGram2 L A x).det⁻¹ • (ymGram2 L A x).adjugate) (ymGram2Op L A)

def ymRightInv2 (L : MetricLieAlg d) (A : YMField n d) (ρ : YMGauge n d) : YMField n d :=
  ymUnflat ((ymLeftInv2 L A).adj.apply ρ)

structure YMGaugeTransform {n d : ℕ} (L : MetricLieAlg d) (U : Set (Vec n)) where
  g : Vec n → Matrix (Fin d) (Fin d) ℝ
  θ : YMField n d
  g_smooth : ∀ x ∈ U, ∀ a b : Fin d, ContDiffAt ℝ ∞ (fun y => g y a b) x
  θ_smooth : ∀ x ∈ U, ContDiffAt ℝ ∞ θ x
  g_orth : ∀ x ∈ U, (g x)ᵀ * g x = 1
  g_bracket : ∀ x ∈ U, ∀ X Y : Vec d, g x *ᵥ L.bracket X Y = L.bracket (g x *ᵥ X) (g x *ᵥ Y)
  g_pderiv : ∀ x ∈ U, ∀ (i : Fin n) (v : Vec d),
    pderiv i (fun y => g y *ᵥ v) x = -L.bracket (θ x i) (g x *ᵥ v)
  θ_mc : ∀ x ∈ U, ∀ (i j : Fin n),
    pderiv i (fun y => θ y j) x - pderiv j (fun y => θ y i) x + L.bracket (θ x i) (θ x j) = 0

namespace YMGaugeTransform

def actGauge {L : MetricLieAlg d} {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    (φ : YMGauge n d) : YMGauge n d :=
  fun x => gt.g x *ᵥ φ x

def actField {L : MetricLieAlg d} {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    (E : YMField n d) : YMField n d :=
  fun x i => gt.g x *ᵥ E x i

def actConn {L : MetricLieAlg d} {U : Set (Vec n)} (gt : YMGaugeTransform L U)
    (A : YMField n d) : YMField n d :=
  fun x i => gt.g x *ᵥ A x i + gt.θ x i

end YMGaugeTransform

def ymCubicConn (e₁ e₂ : Vec 3) : YMField 3 3 := fun x i =>
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0 • e₁
  | ⟨2, _⟩ => (x 0) ^ 3 • e₂

abbrev ymCubicWitness : YMField 3 3 := ymCubicConn (eVec 0) (eVec 1)

def ymReducibleConn (e₁ : Vec 3) : YMField 3 3 := fun x i =>
  match i with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => x 0 • e₁
  | ⟨2, _⟩ => 0

abbrev ymReducibleWitness : YMField 3 3 := ymReducibleConn (eVec 0)

def TargetInhomogeneousIdentity : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (_hU : IsOpen U)
    {A : YMField n d} {φ : YMGauge n d} (_hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    {x : Vec n} (_hx : x ∈ U) (_hφ : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ φ y),
    (∀ s r m k : Fin n,
      L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) =
        pderiv s (fun y => L.bracket (ymCurvatureDeriv L A y r m k) (φ y)) x +
        L.bracket (A x s) (L.bracket (ymCurvatureDeriv L A x r m k) (φ x)) -
        L.bracket (ymCurvatureDeriv L A x r m k) (ymCovDeriv L A φ x s)) ∧
    (∀ s r m k : Fin n,
      let η : YMField n d := ymCovDeriv L A φ
      let B : Vec n → Vec d := fun y =>
        ymCovDeriv L A (fun z => η z k) y m - ymCovDeriv L A (fun z => η z m) y k
      L.bracket (ymCurvatureDeriv2 L A x s r m k) (φ x) =
        ymCovDeriv L A (fun y => ymCovDeriv L A B y r) x s -
        L.bracket (ymCurvatureDeriv L A x s m k) (η x r) -
        L.bracket (ymCurvature L A x m k) (ymCovDeriv L A (fun y => η y r) x s) -
        L.bracket (ymCurvatureDeriv L A x r m k) (η x s)) ∧
    (∀ s r m k : Fin n,
      (ymCurvDeriv2Op L A s r m k).apply (ymFlat (ymCovDeriv L A φ)) x =
        L.adMat (ymCurvatureDeriv2 L A x s r m k) *ᵥ φ x) ∧
    ((ymGram2Op L A).apply (ymFlat (ymCovDeriv L A φ)) x = ymGram2 L A x *ᵥ φ x)

def TargetCovariance : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (_hU : IsOpen U)
    (gt : YMGaugeTransform L U) {A : YMField n d} (_hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x),
    (∀ x ∈ U, ∀ s r m k : Fin n,
      ymCurvatureDeriv2 L (gt.actConn A) x s r m k = gt.g x *ᵥ ymCurvatureDeriv2 L A x s r m k) ∧
    (∀ x ∈ U, ymGram2 L (gt.actConn A) x = gt.g x * ymGram2 L A x * (gt.g x)ᵀ) ∧
    (∀ x ∈ U, (ymGram2 L (gt.actConn A) x).det = (ymGram2 L A x).det) ∧
    (∀ x ∈ U, YMProlongedIrreducible L (gt.actConn A) x ↔ YMProlongedIrreducible L A x) ∧
    (∀ {η : YMField n d}, (∀ x ∈ U, ContDiffAt ℝ ∞ η x) → ∀ x ∈ U, ∀ s r m k : Fin n,
      (ymCurvDeriv2Op L (gt.actConn A) s r m k).apply (ymFlat (gt.actField η)) x =
        gt.g x *ᵥ (ymCurvDeriv2Op L A s r m k).apply (ymFlat η) x) ∧
    (∀ (_hirr : ∀ x ∈ U, YMProlongedIrreducible L A x) {ρ : YMGauge n d},
      (∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) → ∀ x ∈ U,
        ymRightInv2 L (gt.actConn A) (gt.actGauge ρ) x = gt.actField (ymRightInv2 L A ρ) x)

def TargetLinearRightInverse : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {U : Set (Vec n)} (_hU : IsOpen U)
    {A : YMField n d} (_hA : ∀ x ∈ U, ContDiffAt ℝ ∞ A x)
    (_hirr : ∀ x ∈ U, YMProlongedIrreducible L A x),
    YMIrreducibleOn L U A ∧
    ∀ {ρ : YMGauge n d}, (∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) →
      let e := ymRightInv2 L A ρ
      (∀ x ∈ U, ContDiffAt ℝ ∞ e x) ∧
      (∀ {K : Set (Vec n)}, IsClosed K → Off K ρ → Off K e) ∧
      (∀ {ρ' : YMGauge n d} {x : Vec n}, ContDiffAt ℝ ∞ ρ x → ContDiffAt ℝ ∞ ρ' x →
        jet 3 ρ x = jet 3 ρ' x → ymRightInv2 L A ρ x = ymRightInv2 L A ρ' x) ∧
      (∀ x ∈ U, ymGauss L A e x = ρ x)

def TargetCubicWitness : Prop :=
  (∀ (e₁ e₂ : Vec 3), su2.bracket e₁ e₂ ≠ 0 →
    ContDiff ℝ ∞ (ymCubicConn e₁ e₂) ∧
    ymCurvature su2 (ymCubicConn e₁ e₂) 0 0 1 = e₁ ∧
    ymCurvatureDeriv2 su2 (ymCubicConn e₁ e₂) 0 0 0 0 2 = (6 : ℝ) • e₂ ∧
    (∀ w : Vec 3, ymGram su2 (ymCubicConn e₁ e₂) 0 *ᵥ w = 0 ↔ su2.bracket e₁ w = 0) ∧
    (ymGram su2 (ymCubicConn e₁ e₂) 0).det = 0 ∧
    ¬ YMInfinitesimallyIrreducible su2 (ymCubicConn e₁ e₂) 0 ∧
    (ymGram2 su2 (ymCubicConn e₁ e₂) 0).det =
      288 * euclInner (su2.bracket e₁ e₂) (su2.bracket e₁ e₂) *
        (euclInner e₁ e₁ + 36 * euclInner e₂ e₂) ∧
    YMProlongedIrreducible su2 (ymCubicConn e₁ e₂) 0) ∧
  ((ymGram2 su2 ymCubicWitness 0).det = 10656 ∧
   (∀ x : Vec 3, YMProlongedIrreducible su2 ymCubicWitness x))

def TargetReducibleObstruction : Prop :=
  ContDiff ℝ ∞ ymReducibleWitness ∧
  (∀ x : Vec 3, ymCurvature su2 ymReducibleWitness x 0 1 = eVec 0 ∧
    ymCurvature su2 ymReducibleWitness x 0 1 ≠ 0) ∧
  (∀ x : Vec 3, (ymGram2 su2 ymReducibleWitness x).det = 0 ∧
    ¬ YMProlongedIrreducible su2 ymReducibleWitness x) ∧
  (∀ U : Set (Vec 3), IsOpen U → U.Nonempty →
    ¬ YMIrreducibleOn su2 U ymReducibleWitness ∧
    ¬ (∀ ρ : YMGauge 3 3, ContDiff ℝ ∞ ρ → HasCompactSupport ρ → tsupport ρ ⊆ U →
        ∃ e : YMField 3 3, ContDiff ℝ ∞ e ∧ HasCompactSupport e ∧ tsupport e ⊆ U ∧
          ∀ x ∈ U, ymGauss su2 ymReducibleWitness e x = ρ x))

def TargetNonlinearLocalized : Prop :=
  ∀ {n d : ℕ} (L : MetricLieAlg d) {K Lset : Set (Vec n)},
    IsClosed K → IsCompact Lset → K ⊆ interior Lset →
    ∀ {A : YMField n d}, ContDiff ℝ ∞ A →
    (∀ x ∈ Lset, YMProlongedIrreducible L A x) →
    ∃ ε > 0, ∀ (E a : YMField n d) (ρ : YMGauge n d),
      ContDiff ℝ ∞ E → ContDiff ℝ ∞ a → ContDiff ℝ ∞ ρ →
      Off K a → Small 3 a ε → Off K ρ →
      ∃ e : YMField n d,
        ContDiff ℝ ∞ e ∧
        Off K e ∧
        (∀ x : Vec n, ymGauss L (A + a) (E + e) x = ymGauss L A E x + ρ x) ∧
        (a = 0 → ρ = 0 → e = 0)

end Gromov.Physics.YangMills.Prolonged
end
