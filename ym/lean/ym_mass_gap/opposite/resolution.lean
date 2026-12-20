module

public import ym_mass_gap.opposite.product

/-! Compactness gives a finite link observation for every positive local
step tolerance. No assumptions on the partition function are needed. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open MeasureTheory Real Set
open Gromov.Quantum.ThermalScale YMMassGap.RigidityStep

namespace YMMassGap.Opposite
open Torus
open scoped Classical
variable {G V I J : Type} [Group G] [TopologicalSpace G] [Fintype V] [Fintype I] [Fintype J] [DecidableEq J]

def tensor (M : Observation G I) (J : Type) [Fintype J] [DecidableEq J] : Observation (J → G) (J → I) where
  mask i x := ∏ j, M.mask (i j) (x j)
  cont i := continuous_finsetProd _ fun j _ => (M.cont _).comp (continuous_apply _)
  nn i x := Finset.prod_nonneg fun j _ => M.nn _ _
  total x := by rw [← Fintype.prod_sum (fun j i => M.mask i (x j))]; simp [M.total]

omit [Group G] in
theorem tensor_pos (M : Observation G I) {i : J → I} {x : J → G}
    (h : 0 < (tensor M J).mask i x) (j : J) : 0 < M.mask (i j) (x j) := by
  apply lt_of_le_of_ne (M.nn _ _)
  intro e
  exact h.ne' (Finset.prod_eq_zero (Finset.mem_univ j) e.symm)

omit [Group G] in
theorem tensor_exchange (M : Observation G I) (i : J → I) (j : J) (x y : J → G) :
    (tensor M J).mask i (replaceOn {j} x y) * (tensor M J).mask i (replaceOn {j} y x)
    = (tensor M J).mask i x * (tensor M J).mask i y := by
  dsimp only [tensor]
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro k _
  by_cases a : k = j <;> simp [replaceOn,a,mul_comm]

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  (A : Action G) (s : Fin 3 → V → V)

def put (j : V × Fin 3) (x : Slice G V) (z : G) : Slice G V :=
  fun i => if i = j then z else x i

omit [Group G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [Fintype V] in
theorem put_cont (j : V × Fin 3) :
    Continuous (fun p : G × Slice G V × Slice G V × Verticals G V => put j p.2.1 p.1) := by
  apply continuous_pi
  intro i
  by_cases h : i = j <;> simp only [put,h,↓reduceIte] <;> fun_prop

theorem finite_tensor [DecidableEq V] {b : ℝ} (hb : 0 < b) :
    ∃ (I : Type) (_ : Fintype I) (M : Observation G I)
      (W : ProductMesh A s (V × Fin 3 → I) (fun _ => b)), W.obs = tensor M (V × Fin 3) := by
  let bad (z : G) (j : V × Fin 3) : Set (G × Slice G V × Slice G V × Verticals G V) :=
    {p | b/2 ≤ |stepEnergy A s (put j p.2.1 p.1) p.2.2.1 p.2.2.2 -
      stepEnergy A s (put j p.2.1 z) p.2.2.1 p.2.2.2|}
  let U (z : G) := ⋂ j, (Prod.fst '' bad z j)ᶜ
  have ho (z) : IsOpen (U z) := by
    refine isOpen_iInter_of_finite fun j => (isClosedMap_fst_of_compactSpace _ ?_).isOpen_compl
    have hc : Continuous (fun p : G × Slice G V × Slice G V × Verticals G V =>
        put j p.2.1 z) := (put_cont j).comp (continuous_const.prodMk continuous_snd)
    exact isClosed_le continuous_const
      (((step_cont A s (put_cont j) (by fun_prop) (by fun_prop)).sub
        (step_cont A s hc (by fun_prop) (by fun_prop))).abs)
  have hc : (univ : Set G) ⊆ ⋃ z, U z := by
    intro x _
    refine mem_iUnion.mpr ⟨x,mem_iInter.mpr fun j => ?_⟩
    rintro ⟨⟨y,u,v,w⟩,h,rfl⟩
    have : 0 < b/2 := by positivity
    exact this.not_ge (by simpa [bad] using h)
  obtain ⟨S,hS⟩ := isCompact_univ.elim_finite_subcover U ho hc
  have cov : (univ : Set G) ⊆ ⋃ i : S, U i.val := by
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hx)
    obtain ⟨a,ha⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,a⟩,ha⟩
  obtain ⟨P,hP⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : S => U i.val) (fun _ => ho _) cov
  let M : Observation G S := ⟨fun i => P i,fun i => (P i).continuous,P.nonneg,
    fun x => by simpa only [finsum_eq_sum_of_fintype] using P.sum_eq_one (mem_univ x)⟩
  refine ⟨S,inferInstance,M,⟨tensor M (V × Fin 3),tensor_exchange (J := V × Fin 3) M,?_⟩,rfl⟩
  intro i j x y hx hy a g
  have aux (w : Slice G V) (hw : 0 < (tensor M _).mask i w) :
      |stepEnergy A s (put j x (w j)) a g - stepEnergy A s (put j x (i j).val) a g| ≤ b/2 := by
    have mem : w j ∈ U (i j).val := hP (i j) (subset_tsupport _ (tensor_pos M hw j).ne')
    exact le_of_not_ge fun h => mem_iInter.mp mem j ⟨(w j,x,a,g),h,rfl⟩
  have ex : put j x (x j) = x := by funext k; by_cases h : k = j <;> simp [put,h]
  have ey : put j x (y j) = replaceOn {j} x y := by
    funext k; by_cases h : k = j <;> simp [put,replaceOn,h]
  have u := aux x hx
  have v := aux y hy
  rw [ex] at u
  rw [ey] at v
  exact abs_le.mpr ⟨by linarith [(abs_le.mp u).2,(abs_le.mp v).1],
    by linarith [(abs_le.mp u).1,(abs_le.mp v).2]⟩

theorem finite_product {b : ℝ} (hb : 0 < b) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (ProductMesh A s I (fun _ => b)) := by
  obtain ⟨I,inst,M,W,_⟩ := finite_tensor A s hb
  exact ⟨_,inferInstance,⟨W⟩⟩

end YMMassGap.Opposite
