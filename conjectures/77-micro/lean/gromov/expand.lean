module

public import gromov.array_basis

@[expose] public section

/-! Every smooth rule linear on tensor jets has an ordinary finite list of coefficients and derivative words. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets Gromov.Jets Gromov.Jets.RealChart

namespace Gromov.Compare

variable {n q k : ℕ}

variable {O : Set (R n)} {L : R n → Nash.Coef n q k} {X : R n → R q}

def matrix (p : O) (h : SymSlot n → O → ℝ) (x : R n) : Mat n :=
  fun i j => h (Sym2.mk i j) (retract p x)

lemma matrix_regular {p : O} {h : SymSlot n → O → ℝ} (hh : ∀ t, Smooth p (h t)) :
    OnPatch O (matrix p h) :=
  fun x => contDiffAt_pi.mpr fun i => contDiffAt_pi.mpr fun j => hh (Sym2.mk i j) x

lemma sample_partial (hO : IsOpen O) {p : O} {h : SymSlot n → O → ℝ}
    (hh : ∀ t, Smooth p (h t)) (x : O) (a : Addr n k) :
    samples n k (jet k (matrix p h) x.val) a =
    iterD p (List.ofFn a.1.2) (h (Sym2.mk a.2.1 a.2.2)) x := by
  have he : (fun y : O => cell a.2.1 a.2.2 (matrix p h y.val)) =
      h (Sym2.mk a.2.1 a.2.2) := by
    funext y
    change h _ (retract p y.val) = _
    rw [retract_val]
  rw [← he]
  exact probe_apply hO p (matrix_regular hh) (cell a.2.1 a.2.2) _
    (by rw [List.length_ofFn]; omega) x

theorem expand (hO : IsOpen O) (p : O) (hL : OnPatch O L) :
    ∃ T : Fin q → List (Term p), ∀ h : SymSlot n → O → ℝ, (∀ t, Smooth p (h t)) →
      ∀ r x, row p (T r) h x = L x.val (jet k (matrix p h) x.val) r := by
  classical
  obtain ⟨B,hB⟩ := reconstruct n k
  let c : Fin q → Addr n k → R n → ℝ := fun r a x => L x (B a) r
  have hs (r a) : OnPatch O (c r a) :=
    fun x => contDiffAt_pi.mp ((hL x).clm_apply (contDiffAt_const (c := B a))) r
  let T (r : Fin q) (a : Addr n k) : Term p :=
    ⟨fun x => c r a x.val,restrict_smooth hO p (hs r a),List.ofFn a.1.2,
      Sym2.mk a.2.1 a.2.2⟩
  refine ⟨fun r => Finset.univ.toList.map (T r),fun h hh r x => ?_⟩
  let z := jet k (matrix p h) x.val
  have he : L x.val (∑ a, samples n k z a • B a) r = L x.val z r := by rw [hB]
  rw [map_sum,Finset.sum_apply] at he
  refine Eq.trans ?_ he
  rw [row,List.map_map,← List.sum_toFinset _ (Finset.nodup_toList _),Finset.toList_toFinset]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Function.comp_apply,T,c,map_smul,Pi.smul_apply,smul_eq_mul,z,sample_partial hO hh,
    mul_comm]

lemma threshold_of_rule (hO : IsOpen O) (p : O) (hn : 0 < n)
    (hX : OnPatch O X) (hL : OnPatch O L)
    (he : ∀ h : SymSlot n → O → ℝ, (∀ t, Smooth p (h t)) →
      ∀ x ∈ O, Targets.variation X (fun y => L y (jet k (matrix p h) y)) x = matrix p h x) :
    slots n < q := by
  obtain ⟨T,hT⟩ := expand hO p hL
  refine necessary_dimension hO p hn (fun r y => X y.val r)
    (fun r => restrict_smooth hO p (f := fun x => X x r) (fun x => contDiffAt_pi.mp (hX x) r)) T ?_
  intro h hh x i j
  let Y : R n → R q := fun y => L y (jet k (matrix p h) y)
  have hy : OnPatch O Y := fun y => (hL y).clm_apply (jet_smooth (matrix_regular hh y) k)
  have hu : (fun r => row p (T r) h) = fun r y => Y y.val r :=
    funext fun r => funext (hT h hh r)
  rw [hu,← Targets.variation_eq hO p x hX hy,show Targets.variation X Y x.val =
    matrix p h x.val from he h hh x.val x.property,matrix,retract_val]

end Gromov.Compare
end
