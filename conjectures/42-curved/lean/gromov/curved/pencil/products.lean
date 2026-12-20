module

public import gromov.curved.pencil.motion

@[expose] public section

/-! A single extra restriction still cannot force a nontrivial relation between the two quadratic probes. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Pencil

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

omit [Fintype ν] in
lemma product_change {v w : Vec n K}
    (hh : ∀ u : Dir n K, quad b u.val * (u.val ⬝ᵥ v) +
      quad c u.val * (u.val ⬝ᵥ w) = 0)
    {y z : Sym n K} (hm : ShiftPair M ξ b c y z) :
    products v y + products w z ∈ range (pairForm b c) := by
  obtain ⟨δ,_,_,⟨a,d,he⟩,⟨e,f,hf⟩⟩ := hm
  have ha := (eq_sub_iff_add_eq.mp he).symm
  have hb := (eq_sub_iff_add_eq.mp hf).symm
  refine ⟨(δ ∘ v - a • v - e • w,δ ∘ w - d • v - f • w),funext fun u => ?_⟩
  have hu := congrArg δ (hh u)
  simp only [map_add,map_zero,Derivation.leibniz,smul_eq_mul,rate_quad,rate_dot,
    ha,hb,quad_plus,quad_scale] at hu
  simp only [products,pairForm,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination hu

lemma probe_bound (hξ : ξ ≠ 0) (hn : 7 ≤ n) {v : Vec n K}
    (hs : Combo (range ((products v).domRestrict (LinearMap.ker (Adapter.contract ξ)))) (range (pairForm b c))) :
    v = 0 := by
  by_contra hv
  let L := (products v).domRestrict (LinearMap.ker (Adapter.contract ξ))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (detect hv (fun u => congrFun hx u))
  have ha : finrank K (range L) ≤ finrank K (range (pairForm b c)) + 1 := hs.cost
  rw [finrank_range_of_inj hi] at ha
  have hb := (pairForm b c).finrank_range_le
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at hb
  have hc := ker_size hξ
  have hd := Nat.mul_le_mul_left n (show 8 ≤ n+1 from by omega)
  rw [mul_comm n 8] at hd
  unfold slots at hc
  omega


theorem Almost.no_relation (h : Almost M ξ b c t budget) (hn : 7 ≤ n) {v w : Vec n K}
    (hh : ∀ u : Dir n K, quad b u.val * (u.val ⬝ᵥ v) +
      quad c u.val * (u.val ⬝ᵥ w) = 0) : v = 0 ∧ w = 0 := by
  constructor
  · apply probe_bound (b := b) (c := c) h.ne hn
    rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    obtain ⟨a,d,ha,hm⟩ := h.move y.val 0 z.val 0 y.property (map_zero _) z.property (map_zero _)
    refine ⟨a,d,ha,?_⟩
    simpa only [smul_zero,add_zero,map_zero,map_add,map_smul,LinearMap.domRestrict_apply] using product_change hh hm
  · apply probe_bound (b := b) (c := c) h.ne hn
    rintro _ ⟨y,rfl⟩ _ ⟨z,rfl⟩
    obtain ⟨a,d,ha,hm⟩ := h.move 0 y.val 0 z.val (map_zero _) y.property (map_zero _) z.property
    refine ⟨a,d,ha,?_⟩
    simpa only [smul_zero,add_zero,map_zero,zero_add,map_add,map_smul,LinearMap.domRestrict_apply] using product_change hh hm

end Gromov.Curved.Conormal.Pencil
end
