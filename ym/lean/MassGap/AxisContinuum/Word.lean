module

public import MassGap.AxisContinuum.Density
public import MassGap.AxisContinuum.Schwartz
public import MassGap.AxisContinuum.Boost

@[expose] public section
noncomputable section
set_option autoImplicit false
open Set Filter Topology Gromov.Physics
open YMMassGap.ContinuumTarget

namespace YMMassGap.AxisContinuum

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {g : Gauge} {S : Sector H} {F : Fields g S}

def op (F : Fields g S) : (n : ℕ) → (Fin n → g.Label) → (Fin n → Test) → End F
  | 0,_,_ => LinearMap.id
  | n+1,B,f => (F.Φ (B 0) (f 0)).comp (op F n (fun i => B i.succ) (fun i => f i.succ))

theorem op_apply (F : Fields g S) (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test)
    (w : F.D) : op F n B f w = word F.Φ n B f w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [word,op,LinearMap.comp_apply,ih]

def slot {n : ℕ} (f : Fin n → Test) (i j : Fin n) : Test :=
  if j = i then -partialTest 1 (f j) else f j

def tangent (F : Fields g S) (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test) : End F :=
  ∑ i, op F n B (slot f i)

theorem product_word (F : Fields g S) (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test)
    (hf : ∀ i, HasCompactSupport (f i)) : Product F (op F n B f) (tangent F n B f) := by
  induction n with
  | zero => simpa [op,tangent] using Product.unit (F := F)
  | succ n ih =>
    have h := (Product.field (F := F) (B 0) (f 0) (hf 0)).comp
      (ih (fun i => B i.succ) (fun i => f i.succ) (fun i => hf i.succ))
    rw [op]
    convert h using 1
    apply LinearMap.ext
    intro w
    unfold tangent
    rw [Fin.sum_univ_succ]
    have hz (x : Fin n) : (0 : Fin (n+1)) ≠ x.succ := (Fin.succ_ne_zero x).symm
    simp [slot,op,LinearMap.sum_apply,map_sum,hz]
    rfl

theorem Product.prepend {A a : End F} (h : Product F A a) (n : ℕ) (B : Fin n → g.Label)
    (f : Fin n → Test) (hf : ∀ i, HasCompactSupport (f i)) :
    ∃ (m : ℕ) (C : Fin m → g.Label) (k : Fin m → Test),
      (∀ i, HasCompactSupport (k i)) ∧ A.comp (op F n B f) = op F m C k := by
  induction h generalizing n with
  | unit => exact ⟨_,_,_,hf,rfl⟩
  | field L t ht =>
    refine ⟨n+1,Fin.cons L B,Fin.cons t f,?_,?_⟩
    · rw [Fin.forall_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact ⟨ht,hf⟩
    · simp [op]
  | comp _ _ ha hb =>
    obtain ⟨m,C,k,hk,e⟩ := hb n B f hf
    rw [LinearMap.comp_assoc,e]
    exact ha m C k hk

theorem Product.represent {A a : End F} (h : Product F A a) :
    ∃ (n : ℕ) (B : Fin n → g.Label) (f : Fin n → Test),
      (∀ i, HasCompactSupport (f i)) ∧ A = op F n B f :=
  h.prepend 0 Fin.elim0 Fin.elim0 (fun i => Fin.elim0 i)

theorem translate_letter (F : Fields g S) (A : g.Label) (f : Test) (a : X)
    (v w : F.D) (hw : S.U a v = (w : H)) :
    S.U a (F.Φ A f v) = (F.Φ A (move f (-a)) w : H) := by
  obtain ⟨B,h,_,hb,ht,e⟩ := F.covariant a Lorentz.id A f
  obtain ⟨C,k,_,hc,hk,u⟩ := F.covariant 0 Lorentz.id A (move f (-a))
  have eh : h = move f (-a) := by
    ext x
    have r := ht (x + -a)
    change h (x + -a + a) = _ at r
    simpa [move_apply] using r
  have ek : k = move f (-a) := by
    ext x
    have r := hk x
    change k (x + 0) = _ at r
    simpa using r
  subst h k
  have eq : F.Φ B (move f (-a)) w = F.Φ C (move f (-a)) w := by
    have el := F.linear C C B 1 0 (fun _ _ _ => by simp [hb,hc]) (move f (-a)) w
    simpa using el
  have hv : (⟨_,F.invariant a Lorentz.id v⟩ : F.D) = w :=
    Subtype.ext (by simp [F.v_id,hw])
  have h0 : (⟨_,F.invariant 0 Lorentz.id w⟩ : F.D) = w :=
    Subtype.ext (by simp [F.v_id,S.u_zero])
  have e1 := e v
  have e0 := u w
  rw [hv,eq,F.v_id] at e1
  rw [h0,F.v_id,S.u_zero] at e0
  exact e1.trans e0.symm

theorem translate_word (F : Fields g S) (n : ℕ) (B : Fin n → g.Label)
    (f : Fin n → Test) (a : X) :
    S.U a (op F n B f F.vacuum) =
      (op F n B (fun i => move (f i) (-a)) F.vacuum : H) := by
  induction n with
  | zero => exact S.u_vac a
  | succ n ih =>
    rw [op,op,LinearMap.comp_apply,LinearMap.comp_apply]
    exact translate_letter F _ _ a _ _ (ih _ _)

end YMMassGap.AxisContinuum
