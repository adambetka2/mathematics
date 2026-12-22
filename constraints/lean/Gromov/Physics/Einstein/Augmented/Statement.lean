module

public import Gromov.Physics.Einstein.Nonlinear

@[expose] public section

set_option autoImplicit false
noncomputable section

open scoped ContDiff BigOperators Matrix Topology
open Filter Topology Set MeasureTheory Gromov.Targets Gromov.Nash Gromov.Lifting
open Gromov.Physics Gromov.Physics.ScalarCurvature Gromov.Physics.Einstein

namespace Gromov.Physics.Einstein.Augmented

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

def pderivLeftOfDiffOp2 (d : Fin n) (P : DiffOp2 n ι κ) : DiffOp3 n ι κ where
  c0 x b a := pderiv d (fun y => P.c0 y b a) x
  c1 i x b a := (if i = d then P.c0 x b a else 0) + pderiv d (fun y => P.c1 i y b a) x
  c2 i j x b a := (if i = d then P.c1 j x b a else 0) + pderiv d (fun y => P.c2 i j y b a) x
  c3 i j l x b a := if i = d then P.c2 j l x b a else 0

def restrictInlToDiffOp2 {ι₁ ι₂ : Type*} (P : DiffOp3 n (ι₁ ⊕ ι₂) κ) : DiffOp2 n ι₁ κ where
  c0 x b a := P.c0 x b (Sum.inl a)
  c1 i x b a := P.c1 i x b (Sum.inl a)
  c2 i j x b a := P.c2 i j x b (Sum.inl a)

end DiffOp3

def kidIdxOfFin10 : Fin 10 → KIDIdx 3
  | ⟨0, _⟩ => Sum.inl ()
  | ⟨1, _⟩ => Sum.inr (Sum.inl 0)
  | ⟨2, _⟩ => Sum.inr (Sum.inl 1)
  | ⟨3, _⟩ => Sum.inr (Sum.inl 2)
  | ⟨4, _⟩ => Sum.inr (Sum.inr (Sum.inl 0))
  | ⟨5, _⟩ => Sum.inr (Sum.inr (Sum.inl 1))
  | ⟨6, _⟩ => Sum.inr (Sum.inr (Sum.inl 2))
  | ⟨7, _⟩ => Sum.inr (Sum.inr (Sum.inr ⟨(0, 1), by decide⟩))
  | ⟨8, _⟩ => Sum.inr (Sum.inr (Sum.inr ⟨(0, 2), by decide⟩))
  | ⟨9, _⟩ => Sum.inr (Sum.inr (Sum.inr ⟨(1, 2), by decide⟩))

def fin10OfKidIdx : KIDIdx 3 → Fin 10
  | Sum.inl () => ⟨0, by decide⟩
  | Sum.inr (Sum.inl i) =>
      match i with
      | ⟨0, _⟩ => ⟨1, by decide⟩
      | ⟨1, _⟩ => ⟨2, by decide⟩
      | ⟨2, _⟩ => ⟨3, by decide⟩
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      match i with
      | ⟨0, _⟩ => ⟨4, by decide⟩
      | ⟨1, _⟩ => ⟨5, by decide⟩
      | ⟨2, _⟩ => ⟨6, by decide⟩
  | Sum.inr (Sum.inr (Sum.inr ⟨(i, j), hlt⟩)) =>
      if i = 0 ∧ j = 1 then ⟨7, by decide⟩
      else if i = 0 ∧ j = 2 then ⟨8, by decide⟩
      else ⟨9, by decide⟩

def kidIdxEquiv3 : Fin 10 ≃ KIDIdx 3 where
  toFun := kidIdxOfFin10
  invFun := fin10OfKidIdx
  left_inv i := by fin_cases i <;> rfl
  right_inv r := by
    rcases r with ⟨⟩ | i | i | ⟨⟨i, j⟩, hlt⟩
    · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> fin_cases j <;> first | exact absurd hlt (by decide) | rfl

def curvPair3 : Fin 3 → Fin 3 × Fin 3
  | ⟨0, _⟩ => (0, 1)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (1, 2)

def kidState3 (g : Vec 3 → SMat 3) (N : Vec 3 → ℝ) (Y : Vec 3 → Vec 3) (x : Vec 3) : Fin 10 → ℝ :=
  fun i => kidState g N Y x (kidIdxEquiv3 i)

def kidConnMat3 (g K : Vec 3 → SMat 3) (x : Vec 3) (k : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidConnMat g K x k (kidIdxEquiv3 r) (kidIdxEquiv3 c)

def kidCurvMat3 (g K : Vec 3 → SMat 3) (x : Vec 3) (m k : Fin 3) : Matrix (Fin 10) (Fin 10) ℝ :=
  fun r c => kidCurvMat g K x m k (kidIdxEquiv3 r) (kidIdxEquiv3 c)

def origStack3 (g K : Vec 3 → SMat 3) (x : Vec 3) : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r c =>
    let blk : Fin 3 := ⟨r.val / 10, by omega⟩
    let idx : Fin 10 := ⟨r.val % 10, by omega⟩
    let mk := curvPair3 blk
    kidCurvMat3 g K x mk.1 mk.2 idx c

def diffStack3 (g K : Vec 3 → SMat 3) (x : Vec 3) : Matrix (Fin 30) (Fin 10) ℝ :=
  fun r c =>
    pderiv 0 (fun y => origStack3 g K y r c) x +
      (origStack3 g K x * kidConnMat3 g K x 0) r c

def augStack3 (g K : Vec 3 → SMat 3) (x : Vec 3) : Matrix (Fin 60) (Fin 10) ℝ :=
  fun r c =>
    if h : r.val < 30 then
      origStack3 g K x ⟨r.val, h⟩ c
    else
      diffStack3 g K x ⟨r.val - 30, by omega⟩ c

def augMinor3 (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) (x : Vec 3) :
    Matrix (Fin 10) (Fin 10) ℝ :=
  fun i c => augStack3 g K x (rows i) c

def AugNoKIDJet (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) (x : Vec 3) : Prop :=
  IsSymm (g x) ∧ PosDef (g x) ∧ IsSymm (K x) ∧ (augMinor3 g K rows x).det ≠ 0

def augCurvOp (g K : Vec 3 → SMat 3) (m k : Fin 3) : DiffOp2 3 (EAdjIdx 3) (KIDIdx 3) :=
  (kidCurvOp g K m k).neg

def augDiffCurvOp (g K : Vec 3 → SMat 3) (m k : Fin 3) : DiffOp3 3 (EAdjIdx 3) (KIDIdx 3) :=
  DiffOp3.sub
    (DiffOp3.pderivLeftOfDiffOp2 0 (augCurvOp g K m k))
    (DiffOp3.ofDiffOp2 (DiffOp2.leftMul (fun x => kidCurvMat g K x m k) (kidSourceOp g K 0)))

def augStackOp (g K : Vec 3 → SMat 3) : DiffOp3 3 (EAdjIdx 3) (Fin 60) where
  c0 x r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOp g K mk.1 mk.2).c0 x idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c0 x idx e
  c1 i x r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOp g K mk.1 mk.2).c1 i x idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c1 i x idx e
  c2 i j x r e :=
    if h : r.val < 30 then
      let mk := curvPair3 ⟨r.val / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r.val % 10, by omega⟩
      (augCurvOp g K mk.1 mk.2).c2 i j x idx e
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c2 i j x idx e
  c3 i j l x r e :=
    if h : r.val < 30 then
      0
    else
      let r' := r.val - 30
      let mk := curvPair3 ⟨r' / 10, by omega⟩
      let idx := kidIdxEquiv3 ⟨r' % 10, by omega⟩
      (augDiffCurvOp g K mk.1 mk.2).c3 i j l x idx e

def augMinorOp (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp3 3 (EAdjIdx 3) (Fin 10) where
  c0 x i e := (augStackOp g K).c0 x (rows i) e
  c1 a x i e := (augStackOp g K).c1 a x (rows i) e
  c2 a b x i e := (augStackOp g K).c2 a b x (rows i) e
  c3 a b c x i e := (augStackOp g K).c3 a b c x (rows i) e

def enyIdxFin10 : ENYIdx 3 → Fin 10
  | Sum.inl () => ⟨0, by decide⟩
  | Sum.inr a =>
      match a with
      | ⟨0, _⟩ => ⟨4, by decide⟩
      | ⟨1, _⟩ => ⟨5, by decide⟩
      | ⟨2, _⟩ => ⟨6, by decide⟩

def augStateRecoverOp (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp3 3 (EAdjIdx 3) (Fin 10) :=
  DiffOp3.leftMul
    (fun x => (augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate)
    (augMinorOp g K rows)

def augLeftInv (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp3 3 (EAdjIdx 3) (ENYIdx 3) :=
  DiffOp3.leftMul
    (fun x u j =>
      ((augMinor3 g K rows x).det⁻¹ • (augMinor3 g K rows x).adjugate) (enyIdxFin10 u) j)
    (augMinorOp g K rows)

def augLeftInvH (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60) :
    DiffOp2 3 (Fin 3 × Fin 3) (ENYIdx 3) :=
  (augLeftInv g K rows).restrictInlToDiffOp2

def augRightInv (g K : Vec 3 → SMat 3) (rows : Fin 10 → Fin 60)
    (ρ : Vec 3 → ℝ) (J : Vec 3 → Vec 3) : Vec 3 → SMat 3 × SMat 3 :=
  let w := (augLeftInv g K rows).adj.apply (einsteinInputWeight g ρ J)
  fun x => (scalarMetricWeight g (fun y p => w y (Sum.inl p)) x,
            scalarMetricWeight g (fun y p => w y (Sum.inr p)) x)

def vacPatch3 : Set (Vec 3) := { x : Vec 3 | -1 < x 0 }

def vacA (x : Vec 3) : ℝ := Real.sqrt ((1 + x 0) ^ 2 + (x 1) ^ 2)

def vacV (x : Vec 3) : ℝ := -(x 1) / vacA x

def vacW (x : Vec 3) : ℝ := (1 + x 0) / vacA x

def vacMetric3 : Vec 3 → SMat 3 := fun _ => matOne 3

def vacK3 (t : ℝ) (x : Vec 3) : SMat 3 :=
  ![ ![t * x 2, x 2, vacV x],
     ![x 2, -2 - t * x 2, vacW x],
     ![vacV x, vacW x, -((1 + t * x 2) ^ 2 + (x 2) ^ 2) / 2] ]

def vacRows : Fin 10 → Fin 60 :=
  ![ ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨9, by decide⟩, ⟨11, by decide⟩,
     ⟨19, by decide⟩, ⟨32, by decide⟩, ⟨33, by decide⟩, ⟨39, by decide⟩, ⟨41, by decide⟩ ]

def vacDetPoly (t : ℝ) : ℝ := 96 * (3 * t ^ 2 + 11) * (t ^ 4 + 9 * t ^ 2 + 12)

def vacCutoffBump (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h2 : r₁ < r₂) : ContDiffBump (0 : Vec 3) :=
  ⟨r₁, r₂, h1, h2⟩

def vacK3Global (r₁ r₂ : ℝ) (h1 : 0 < r₁) (h2 : r₁ < r₂) (t : ℝ) (x : Vec 3) : SMat 3 :=
  vacCutoffBump r₁ r₂ h1 h2 x • vacK3 t x

def TargetSources : Prop :=
  (∀ {U : Set (Vec 3)} (_hU : IsOpen U) {g K : Vec 3 → SMat 3}
      {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3}
      (_hg : ∀ x ∈ U, IsMetricAt g x)
      (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
      {x : Vec 3} (_hx : x ∈ U)
      (_hN : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) (_hY : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y),
      (∀ m k, (kidCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        -(kidCurvMat g K x m k *ᵥ kidState g N Y x)) ∧
      (∀ m k, (augCurvOp g K m k).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        kidCurvMat g K x m k *ᵥ kidState g N Y x) ∧
      (augStackOp g K).apply (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        augStack3 g K x *ᵥ kidState3 g N Y x) ∧
  (∀ (g K : Vec 3 → SMat 3) (i j l : Fin 3) (x : Vec 3) (r : Fin 60) (p : Fin 3 × Fin 3),
      (augStackOp g K).c3 i j l x r (Sum.inl p) = 0)

def TargetLinearRecovery : Prop :=
  ∀ {U : Set (Vec 3)} (_hU : IsOpen U) {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (_hg : ∀ x ∈ U, IsMetricAt g x)
    (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (_haug : ∀ x ∈ U, AugNoKIDJet g K rows x),
    (augLeftInv g K rows).SmoothOn U ∧
    (∀ i j l x u p, (augLeftInv g K rows).c3 i j l x u (Sum.inl p) = 0) ∧
    (∀ {N : Vec 3 → ℝ} {Y : Vec 3 → Vec 3} {x : Vec 3}, x ∈ U →
      (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ N y) → (∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ Y y) →
      (augStateRecoverOp g K rows).apply
          (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x =
        kidState3 g N Y x ∧
      ∀ u : ENYIdx 3,
        (augLeftInv g K rows).apply
            (einsteinFlat (adjEinsteinH g K N Y) (adjEinsteinK g K N Y)) x u =
          match u with | Sum.inl () => N x | Sum.inr a => Y x a) ∧
    NoKIDOn g K U

def TargetLinearRightInverse : Prop :=
  ∀ {U : Set (Vec 3)} (_hU : IsOpen U) {g K : Vec 3 → SMat 3} (rows : Fin 10 → Fin 60)
    (_hg : ∀ x ∈ U, IsMetricAt g x)
    (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (_haug : ∀ x ∈ U, AugNoKIDJet g K rows x)
    {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3}
    (_hρ : ∀ x ∈ U, ContDiffAt ℝ ∞ ρ x) (_hJ : ∀ x ∈ U, ContDiffAt ℝ ∞ J x),
    let h := fun y => (augRightInv g K rows ρ J y).1
    let k := fun y => (augRightInv g K rows ρ J y).2
    (∀ x ∈ U, ContDiffAt ℝ ∞ h x ∧ ContDiffAt ℝ ∞ k x) ∧
    (∀ x, IsSymm (h x) ∧ IsSymm (k x)) ∧
    (∀ {Kset : Set (Vec 3)}, IsClosed Kset → Off Kset ρ → Off Kset J → Off Kset h ∧ Off Kset k) ∧
    (∀ x, h x = scalarMetricWeight g ((augLeftInvH g K rows).adj.apply (einsteinInputWeight g ρ J)) x) ∧
    (∀ i j l x p u, (augLeftInv g K rows).adj.c3 i j l x (Sum.inl p) u = 0) ∧
    (∀ x ∈ U, linEinstein g K h k x = (ρ x, J x))

def TargetNonlinearLocalizedOn : Prop :=
  ∀ (rows : Fin 10 → Fin 60) {U Kset L : Set (Vec 3)} {g K : Vec 3 → SMat 3}
    (_hU : IsOpen U) (_hKset : IsCompact Kset) (_hL : IsCompact L)
    (_hKL : Kset ⊆ interior L) (_hLU : L ⊆ U)
    (_hg : ∀ x ∈ U, IsMetricAt g x)
    (_hK : ∀ x ∈ U, ContDiffAt ℝ ∞ K x ∧ IsSymm (K x))
    (_haug : ∀ x ∈ L, AugNoKIDJet g K rows x)
    {r : ℝ} (_hr : 0 < r),
    ∃ ε : ℝ, 0 < ε ∧ ∀ {g' K' : Vec 3 → SMat 3} {ρ : Vec 3 → ℝ} {J : Vec 3 → Vec 3},
      (∀ x ∈ U, IsMetricAt g' x) →
      (∀ x ∈ U, ContDiffAt ℝ ∞ K' x ∧ IsSymm (K' x)) →
      (∀ x ∈ L, Control (loss 9 + 2) (fun y => (g' y - g y, K' y - K y)) x ε) →
      ContDiff ℝ ∞ ρ → ContDiff ℝ ∞ J →
      Off Kset ρ → Off Kset J →
      Small (loss 9) (fun y => (ρ y, J y)) ε →
      ∃ h k : Vec 3 → SMat 3,
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ k ∧
        Off L h ∧ Off L k ∧
        (∀ x, IsSymm (h x)) ∧ (∀ x, IsSymm (k x)) ∧
        (∀ x ∈ U, IsMetricAt (g' + h) x) ∧
        Small 9 (fun y => (h y, k y)) r ∧
        (∀ x ∈ U, einsteinMap (g' + h) (K' + k) x =
          (hamiltonian g' K' x + ρ x, momentum g' K' x + J x)) ∧
        (ρ = 0 → J = 0 → h = 0 ∧ k = 0)

def TargetVacuumApplication : Prop :=
  (∀ t : ℝ, ∀ x ∈ vacPatch3,
    ContDiffAt ℝ ∞ (vacK3 t) x ∧ IsSymm (vacK3 t x) ∧
    einsteinMap vacMetric3 (vacK3 t) x = (0, 0)) ∧
  (∀ t : ℝ, (augMinor3 vacMetric3 (vacK3 t) vacRows 0).det = vacDetPoly t) ∧
  ((origStack3 vacMetric3 (vacK3 0) 0).rank = 6 ∧
    (kidGram vacMetric3 (vacK3 0) 0).det = 0 ∧
    ¬ NoKIDJet vacMetric3 (vacK3 0) 0) ∧
  (∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
    Metric.closedBall (0 : Vec 3) δ ⊆ vacPatch3 ∧
    ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Metric.closedBall (0 : Vec 3) δ,
      AugNoKIDJet vacMetric3 (vacK3 t) vacRows x)

end Gromov.Physics.Einstein.Augmented
end
