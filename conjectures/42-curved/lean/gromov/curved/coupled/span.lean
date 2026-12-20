module

public import gromov.curved.coupled.realize

@[expose] public section

/-! The unrestricted fourth-order image is exactly the trace-zero subspace. The cubic response can be prescribed independently. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Coupled

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)

open Many (Room)
open Mixed
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

omit [CharZero K] in
lemma generate (S : Submodule K (Block K)) (h : ∀ i v, dyad i v ∈ S)
    {T : Block K} (ht : traceless T) : T ∈ S := by
  let e : H → H → K := Mixed.unit
  have hh (i j k : H) := S.sub_mem (S.sub_mem (h i (e j + e k)) (h i (e j))) (h i (e k))
  have hm := S.sub_mem (S.add_mem
    (S.add_mem (S.sub_mem (S.smul_mem (T 0 1) (h 2 (e 1))) (S.smul_mem (T 0 2) (h 1 (e 2))))
      (S.sub_mem (S.smul_mem (T 1 2) (h 0 (e 2))) (S.smul_mem (T 1 0) (h 2 (e 0)))))
    (S.add_mem (S.sub_mem (S.smul_mem (T 2 0) (h 1 (e 0))) (S.smul_mem (T 2 1) (h 0 (e 1))))
      (S.smul_mem (T 1 1) (hh 0 1 2)))) (S.smul_mem (T 0 0) (hh 1 0 2))
  convert hm using 1
  funext i j
  unfold traceless at ht
  fin_cases i <;> fin_cases j <;> simp [dyad,e,Mixed.unit,nxt,prv]
  linear_combination ht

theorem image_eq (h : Room A.mat ξ b c t 3) (hn : 9 ≤ n) {T : Block K} :
    T ∈ attainable B k r ↔ traceless T := by
  constructor
  · rintro ⟨v,⟨hv,_⟩,rfl⟩
    exact read_trace B k r hv
  exact generate _ (fun m => have_dyad B k r m h hn)

theorem prescribe (h : Room A.mat ξ b c t 3) (hn : 9 ≤ n) (U : Data K)
    {T : Block K} (ht : traceless T) :
    ∃ v ∈ raw A, readData B k v = U ∧ readT B k r v = T := by
  obtain ⟨v,hv,he⟩ := raw_data B k hn h U
  have hd : traceless (T - readT B k r v) := by
    have hh := read_trace B k r hv
    simp only [traceless,Pi.sub_apply] at ht hh ⊢
    linear_combination ht - hh
  obtain ⟨w,⟨hw,hw'⟩,hw''⟩ := (image_eq B k r h hn).mpr hd
  refine ⟨v+w,(raw A).add_mem hv hw,?_,?_⟩
  · rw [map_add,he,LinearMap.mem_ker.mp hw',add_zero]
  rw [map_add,hw'',add_sub_cancel]

end Gromov.Curved.Conormal.Coupled
end
