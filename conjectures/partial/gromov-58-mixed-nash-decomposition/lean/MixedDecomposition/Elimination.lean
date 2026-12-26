module

public import MixedDecomposition.Equations

@[expose] public section
noncomputable section
set_option autoImplicit false

open Finset Filter Topology

namespace Wave3.Mixed.Adjoint

open Gromov Gromov.Jets Gromov.Jets.RealChart HigherOrderPDE HigherOrderPDE.Waring Wave3.Pullbacks Module LinearMap
open scoped ContDiff
variable {n a b d k : ℕ}

open Gromov.Universal MvPolynomial Matrix

variable {m : ℕ} (U : Fin a → Direction n) (f : Fin m → Density n k)
    (π : Rows n a (a+b) k →ₗ[ℝ] (Fin m → ℝ))

def relations (U : Fin a → Direction n) (b k : ℕ) :=
  Submodule.span (RingX n (a+b)) (Set.range (readRow (k := k) U b))

def compressed (i : Fin m) : Row n (a+b) :=
  ∑ t : Vars a (a+b) × Box n k, (C (π (Pi.single t 1) i) : RingX n (a+b)) • readRow U b t

lemma compressed_mem (i : Fin m) : compressed U π i ∈ relations U b k :=
  (relations U b k).sum_mem fun t _ => (relations U b k).smul_mem _
    (Submodule.subset_span (Set.mem_range_self t))

lemma compressed_test (Z : Jet n (Fin (a+b)) ℝ) (u : Slot n → ℝ) (i : Fin m) :
    atJet Z (test (a+b) u (compressed U π i)) =
      π (pencil U b k (1,Z) (restrictDensity k u)) i := by
  have hc (s : ℝ) : atJet Z (C s) = s := MvPolynomial.eval_C _
  simp only [compressed,map_sum,map_smul,smul_eq_mul,map_mul,hc,read_test]
  exact coordinates π _ i

def tableau : Matrix (Fin m) (Fin m) (RingX n (a+b)) :=
  Matrix.of fun i j => test (a+b) (fun t => extend (f j) t.1 t.2) (compressed U π i)

lemma tableau_test (Z : Jet n (Fin (a+b)) ℝ) :
    (atJet Z).mapMatrix (tableau U f π) = Pencil.minor (pencil U b k) f π (1,Z) := by
  ext i j
  change atJet Z (test (a+b) (fun t => extend (f j) t.1 t.2) (compressed U π i)) = _
  rw [compressed_test,restrict_extend]
  rfl

def solve (i : Fin m) : Row n (a+b) :=
  ∑ j, (tableau U f π).adjugate i j • compressed U π j

lemma solve_test (Z : Jet n (Fin (a+b)) ℝ) (u : Slot n → ℝ) (i : Fin m) :
    atJet Z (test (a+b) u (solve U f π i)) =
      ((Pencil.minor (pencil U b k) f π (1,Z)).adjugate *ᵥ
        π (pencil U b k (1,Z) (restrictDensity k u))) i := by
  rw [← tableau_test,← RingHom.map_adjugate]
  simp only [solve,map_sum,map_smul,smul_eq_mul,map_mul,compressed_test,mulVec,dotProduct,
    RingHom.mapMatrix_apply,Matrix.map_apply]

def rowValue (t : SymSlot n) : Row n (a+b) :=
  (tableau U f π).det •
    ∑ i, (C (valueMap n k (f i) t) : RingX n (a+b)) • solve U f π i

lemma rowValue_mem (t : SymSlot n) : rowValue U f π t ∈ relations U b k :=
  (relations U b k).smul_mem _ ((relations U b k).sum_mem fun _ _ =>
    (relations U b k).smul_mem _ ((relations U b k).sum_mem fun j _ =>
      (relations U b k).smul_mem _ (compressed_mem U π j)))

lemma rowValue_test (Z : Jet n (Fin (a+b)) ℝ) (u : Slot n → ℝ) (t : SymSlot n) :
    let M := Pencil.minor (pencil U b k) f π (1,Z)
    let w := pencil U b k (1,Z) (restrictDensity k u)
    atJet Z (test (a+b) u (rowValue U f π t)) =
      (M.det • valueMap n k (∑ i, (M.adjugate *ᵥ π w) i • f i)) t := by
  dsimp only
  have hc (s : ℝ) : atJet Z (C s) = s := MvPolynomial.eval_C _
  simp only [rowValue,map_smul,map_sum,smul_eq_mul,map_mul,RingHom.map_det,tableau_test,
    hc,solve_test,Pi.smul_apply,Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

def factor (n a b : ℕ) : RingX n (a+b) := ∏ i : Fin a, X (Fin.castAdd b i,0)

lemma factor_ne (a b : ℕ) (Z : Jet n (Fin (a+b)) ℝ) :
    atJet Z (factor n a b) ≠ 0 ↔ Nonzero a b Z := by
  simp [factor,atJet,Finset.prod_ne_zero_iff,Nonzero]

theorem eliminate {U : Fin a → Direction n} {l : Fin n} (h : Position l U)
    (ha : a ≤ slots n) (hd : slots n < 2*a+b) :
    ∃ (D : RingX n (a+b)) (Y : Jet n (Fin (a+b)) ℝ), Positive a b Y ∧
      atJet Y D ≠ 0 ∧ ∀ t : SymSlot n, D • valueRow (a+b) t ∈ relations U b (side n) := by
  obtain ⟨m,f,π,Y,hm,hY,hd'⟩ := positive_minor U b (side n)
  let L := factor n a b
  let M := tableau U f π
  refine ⟨L * M.det^2,Y,hY,?_,fun t => ?_⟩
  · rw [map_mul,map_pow,RingHom.map_det,tableau_test]
    exact mul_ne_zero ((factor_ne a b Y).mpr fun i => (hY i).ne') (pow_ne_zero _ hd')
  have he : (L * M.det^2) • valueRow (a+b) t = L • rowValue U f π t := by
    apply row_ext
    intro Z u
    simp only [mul_smul,map_smul,smul_eq_mul,map_mul]
    by_cases hz : atJet Z L = 0
    · rw [hz,zero_mul,zero_mul]
    congr 1
    have hh := congrFun (recover_det h ha hd (f := f) π hm ((factor_ne a b Z).mp hz)
      (restrictDensity (side n) u)) t
    rw [rowValue_test,map_pow,RingHom.map_det,tableau_test,valueRow,test_single,one_mul]
    have hc (s : ℝ) : atJet Z (C s) = s := MvPolynomial.eval_C _
    rw [hc,← restrict_value (k := side n) u t]
    exact hh
  rw [he]
  exact (relations U b (side n)).smul_mem _ (rowValue_mem U f π t)

end Wave3.Mixed.Adjoint
end
