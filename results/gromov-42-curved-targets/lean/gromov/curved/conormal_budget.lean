module

public import gromov.curved.conormal_rank

@[expose] public section

/-! Eliminate one pivot polynomial at a time. If triangular tests run out, at most n equations control every positive-jet variation. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal
open MvPolynomial

namespace Ambient
open Gromov.Jets
variable {n q : ℕ}

variable {K : Type} [Field K] (p : Pol n q →+* K)
abbrev Index (n q : ℕ) := Universal.Index n q

def TowerTest (P : Ideal (Pol n q)) (S : Set (Index n q)) (k : ℕ) :=
  ∃ (f : Fin k → Pol n q) (t : Fin k → Index n q),
    (∀ i, (t i).2 ≠ 0 ∧ f i ∈ P ∧ diff (t i) (f i) ∉ P ∧ ∀ u ∈ S, diff u (f i) ∈ P) ∧
    ∀ i j, i < j → diff (t j) (f i) ∈ P

def Tests (P : Ideal (Pol n q)) := TowerTest P ∅ (n+1)

lemma Conditions.tests {P : Ideal (Pol n q)} (h : Conditions P (n+1)) : Tests P := by
  obtain ⟨f,t,hf,ht⟩ := h
  refine ⟨f,t,fun i => ⟨?_,(hf i).2.1,(hf i).2.2,by simp⟩,ht⟩
  intro he
  have hh := (hf i).1
  simp [he,deg] at hh

def Valid (D : Pol n q → K) :=
  (∀ a b, D (a*b) = p a * D b + p b * D a) ∧ (∀ a b, D (a-b) = D a - D b) ∧
    (∀ f, (∀ t : Index n q, t.2 ≠ 0 → p (diff t f) = 0) → D f = 0)

def Active (S : Set (Index n q)) (g : Pol n q) :=
  p g = 0 ∧ ∀ u ∈ S, p (diff u g) = 0

def Control (S : Set (Index n q)) (k : ℕ) :=
  ∃ f : Fin k → Pol n q, ∀ D, Valid p D → (∀ i, D (f i) = 0) → ∀ g, Active p S g → D g = 0

lemma clears (S : Set (Index n q)) {f g : Pol n q} (hf : Active p S f) (hg : Active p S g)
    (t : Index n q) :
    Active p (insert t S) (diff t f * g - diff t g * f) := by
  refine ⟨by simp [hf.1,hg.1],fun u hu => ?_⟩
  have H (u : Index n q) :
      p (diff u (diff t f * g - diff t g * f)) =
      p (diff t f) * p (diff u g) - p (diff t g) * p (diff u f) := by
    unfold diff
    simp [hg.1,hf.1]
  rw [H]
  rcases hu with rfl|hu
  · ring
  · simp [hg.2 _ hu,hf.2 _ hu]

lemma control_or_test (k : ℕ) (S : Set (Index n q)) :
    TowerTest (RingHom.ker p) S (k+1) ∨ Control p S k := by
  classical
  by_cases hh : ∃ f, Active p S f ∧ ∃ t : Index n q, t.2 ≠ 0 ∧ p (diff t f) ≠ 0
  case neg =>
    push Not at hh
    exact .inr ⟨0,fun _ hD _ g hg => hD.2.2 _ (hh g hg)⟩
  obtain ⟨f,hf,t,ht,hne⟩ := hh
  have h0 : t.2 ≠ 0 ∧ f ∈ RingHom.ker p ∧ diff t f ∉ RingHom.ker p ∧
      ∀ u ∈ S, diff u f ∈ RingHom.ker p := ⟨ht,hf.1,hne,hf.2⟩
  cases k with
  | zero =>
    exact .inl ⟨fun _ => f,fun _ => t,fun _ => h0,fun i j h => by omega⟩
  | succ k =>
    rcases control_or_test k (insert t S) with ⟨a,b,ha,hb⟩|⟨a,ha⟩
    · left
      refine ⟨Fin.snoc a f,Fin.snoc b t,?_,?_⟩
      · intro i
        cases i using Fin.lastCases with
        | last => simpa only [Fin.snoc_last] using h0
        | cast j =>
          rw [Fin.snoc_castSucc,Fin.snoc_castSucc]
          exact ⟨(ha j).1,(ha j).2.1,(ha j).2.2.1,
            fun u hu => (ha j).2.2.2 u (Set.mem_insert_of_mem _ hu)⟩
      · intro i j hij
        cases i using Fin.lastCases with
        | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
        | cast i =>
          cases j using Fin.lastCases with
          | last =>
            rw [Fin.snoc_last,Fin.snoc_castSucc]
            exact (ha i).2.2.2 _ (Set.mem_insert _ _)
          | cast j => rw [Fin.snoc_castSucc,Fin.snoc_castSucc]; exact hb i j (by simpa using hij)
    · right
      refine ⟨Fin.snoc a f,fun D hD hz g hg => ?_⟩
      have he := ha D hD (fun i => by simpa using hz i.castSucc) _ (clears p S hf hg t)
      have hd : D f = 0 := by simpa using hz (Fin.last k)
      simp only [hD.2.1,hD.1,hf.1,hg.1,hd,zero_mul,mul_zero,add_zero,sub_zero] at he
      exact (mul_eq_zero.mp he).resolve_left hne
termination_by k

lemma control (h : ¬Tests (RingHom.ker p)) :
    ∃ f : Fin n → Pol n q, ∀ D, Valid p D → (∀ i, D (f i) = 0) → ∀ g, p g = 0 → D g = 0 := by
  obtain ⟨f,hf⟩ := (control_or_test p n ∅).resolve_left h
  exact ⟨f,fun D hD he g hg => hf D hD he g ⟨hg,by simp⟩⟩

open Matrix
variable [CharZero K] {ν σ : Type} [Fintype ν] [Fintype σ]

def Prescribe (M : ν → σ → Pol n q) :=
  ∃ L : Pol n q → Module.Dual K (Matrix ν σ K), ∀ B,
    Valid p (fun g => L g B) ∧ ∀ l s, L (M l s) B = B l s

omit [CharZero K] in
theorem prescribe (M : ν → σ → Pol n q)
    (t : ν → σ → Index n q) (ht : ∀ i j, (t i j).2 ≠ 0)
    (diag : ν → σ → K) (hn : ∀ i j, diag i j ≠ 0)
    [DecidableEq ν] [DecidableEq σ]
    (he : ∀ i j l s, p (diff (t i j) (M l s)) =
      (if (i,j) = (l,s) then diag l s else 0)) :
    Prescribe p M := by
  classical
  let L : Pol n q → Module.Dual K (Matrix ν σ K) := fun g => {
    toFun := fun B => ∑ i, ∑ j, B i j * (diag i j)⁻¹ * p (diff (t i j) g)
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [mul_assoc,Finset.mul_sum] }
  refine ⟨L,fun B => ?_⟩
  let D := fun g => L g B
  have hv : Valid p D := by
    refine ⟨?_,?_,?_⟩
    · intro a b
      simp only [D,L,LinearMap.coe_mk,AddHom.coe_mk,diff,pderiv_mul,map_add,map_mul,
        Finset.mul_sum,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · intros
      simp [D,L,diff,mul_sub,Finset.sum_sub_distrib]
    · intro g hg
      simp [D,L,fun i j => hg _ (ht i j)]
  refine ⟨hv,fun l s => ?_⟩
  simp [L,he,ite_and,mul_ite,mul_assoc,inv_mul_cancel₀ (hn l s)]

theorem descend {D : Pol n q → K} (hv : Valid p D) (h : ∀ g, p g = 0 → D g = 0) :
    ∃ δ : Derivation ℚ K K, ∀ g, δ (p g) = D g := by
  have ha (x y) : D (x+y) = D x + D y := by
    have := hv.2.1 (x+y) y
    rw [add_sub_cancel_right] at this
    exact (eq_sub_iff_add_eq.mp this).symm
  let β : Pol n q →ₐ[ℚ] K := { p with
    commutes' := fun c => DFunLike.congr_fun (RingHom.ext_rat (p.comp (algebraMap ℚ (Pol n q))) (algebraMap ℚ K)) c }
  exact Extension.extend β D ha hv.1
    (by intro r; exact hv.2.2 _ (by intro i _; simp [diff,Algebra.algebraMap_eq_smul_one]))
    h

omit [Fintype ν] [Fintype σ] in
theorem Prescribe.budget {k : ℕ} {M : ν → σ → Pol n q} (H : Prescribe p M)
    (h : Control p ∅ k) : Budget k (Matrix.of fun l s => p (M l s)) := by
  obtain ⟨L,hL⟩ := H
  obtain ⟨f,hf⟩ := h
  refine ⟨LinearMap.pi (fun i => L (f i)),fun B hB => ?_⟩
  obtain ⟨δ,hδ⟩ := descend p (hL B).1
    (fun g hg => hf _ (hL B).1 (fun i => congrFun hB i) g ⟨hg,by simp⟩)
  exact ⟨δ,fun l s => (hδ _).trans ((hL B).2 l s)⟩

theorem budget_of_control {k : ℕ} (h : Control p ∅ k) (M : ν → σ → Pol n q)
    (t : ν → σ → Index n q) (ht : ∀ i j, (t i j).2 ≠ 0)
    (diag : ν → σ → K) (hn : ∀ i j, diag i j ≠ 0)
    [DecidableEq ν] [DecidableEq σ]
    (he : ∀ i j l s, p (diff (t i j) (M l s)) =
      (if (i,j) = (l,s) then diag l s else 0)) :
    Budget k (Matrix.of fun l s => p (M l s)) :=
  Prescribe.budget p (prescribe p M t ht diag hn he) h

theorem budget_of (h : ¬Tests (RingHom.ker p)) (M : ν → σ → Pol n q)
    (t : ν → σ → Index n q) (ht : ∀ i j, (t i j).2 ≠ 0)
    (diag : ν → σ → K) (hn : ∀ i j, diag i j ≠ 0)
    [DecidableEq ν] [DecidableEq σ]
    (he : ∀ i j l s, p (diff (t i j) (M l s)) =
      (if (i,j) = (l,s) then diag l s else 0)) :
    Budget n (Matrix.of fun l s => p (M l s)) :=
  budget_of_control p ((control_or_test p n ∅).resolve_left h) M t ht diag hn he

end Ambient

end Gromov.Curved.Conormal
end
