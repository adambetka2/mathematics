module

public import gromov.curved.quadratic.move

@[expose] public section

/-! An integral rank-one probe detects the product of any nonzero linear and symmetric quadratic form. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

abbrev Vec (n : ℕ) (K : Type) := Fin n → K
abbrev Dir (n : ℕ) (K : Type) [Field K] := {u : Vec n K // Integral u}

def quad (z : Sym n K) (u : Vec n K) := u ⬝ᵥ vary z u

omit [CharZero K] in
lemma quad_plus (b c : Sym n K) (u : Vec n K) :
    quad (b+c) u = quad b u + quad c u := by
  change u ⬝ᵥ Adapter.contract u (b+c) = _
  rw [map_add,dotProduct_add]
  rfl

omit [CharZero K] in
lemma quad_scale (a : K) (b : Sym n K) (u : Vec n K) :
    quad (a • b) u = a * quad b u := by
  change u ⬝ᵥ Adapter.contract u (a • b) = _
  rw [map_smul,dotProduct_smul]
  rfl

omit [CharZero K] in
lemma quad_par (b : Sym n K) (u v : Vec n K) :
    quad b (u+v) + quad b (u-v) = 2 * quad b u + 2 * quad b v := by
  simp only [quad,map_add,map_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub]
  ring

omit [CharZero K] in
lemma probe_entry (b : Sym n K) (i j : Fin n) :
    unitRows K i ⬝ᵥ vary b (unitRows K j) = b (Sym2.mk j i) := by
  simp [unitRows,vary,Adapter.contract,Pi.single_apply,ite_mul]

theorem detect {v : Vec n K} (hv : v ≠ 0)
    (h : ∀ u : Dir n K, quad b u.val * (u.val ⬝ᵥ v) = 0) : b = 0 := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hv
  let e := unitRows K k
  have he : e ⬝ᵥ v ≠ 0 := by simpa [e,unitRows] using hk
  have hz (u : Vec n K) (hu : Integral u) (hn : u ⬝ᵥ v ≠ 0) : quad b u = 0 :=
    (mul_eq_zero.mp (h ⟨u,hu⟩)).resolve_right hn
  have ha (u : Vec n K) (hu : Integral u) : quad b u = 0 := by
    by_cases hn : u ⬝ᵥ v = 0
    · have hp := quad_par b u e
      rw [hz _ (hu.add (integral_unit k)) (by rw [add_dotProduct,hn,zero_add]; exact he),
        hz _ (hu.sub (integral_unit k)) (by rw [sub_dotProduct,hn,zero_sub]; exact neg_ne_zero.mpr he),
        hz _ (integral_unit k) he,zero_add,mul_zero,add_zero] at hp
      exact (mul_eq_zero.mp hp.symm).resolve_left two_ne_zero
    exact hz u hu hn
  ext s
  induction s using Sym2.ind with
  | _ i j =>
    have hp := ha _ ((integral_unit i).add (integral_unit j))
    have hi := ha _ (integral_unit i)
    have hj := ha _ (integral_unit j)
    unfold quad at hp hi hj
    rw [map_add,add_dotProduct,dotProduct_add,dotProduct_add,hi,hj,probe_entry,probe_entry,
      Sym2.eq_swap (a := j),zero_add,add_zero,← two_mul] at hp
    exact (mul_eq_zero.mp hp).resolve_left two_ne_zero

def products (v : Vec n K) : Sym n K →ₗ[K] (Dir n K → K) where
  toFun := fun b u => quad b u.val * (u.val ⬝ᵥ v)
  map_add' := by intros; ext; simp [quad_plus,add_mul]
  map_smul' := by intros; ext; simp [quad_scale,mul_assoc]

def pairForm (b c : Sym n K) :
    Vec n K × Vec n K →ₗ[K] (Dir n K → K) where
  toFun := fun x u => quad b u.val * (u.val ⬝ᵥ x.1) + quad c u.val * (u.val ⬝ᵥ x.2)
  map_add' := by intros; ext; simp [dotProduct_add,mul_add]; ring
  map_smul' := by intros; ext; simp [dotProduct_smul]; ring

lemma rate_dot (δ : Derivation ℚ K K) (u : Dir n K) (v : Vec n K) :
    δ (u.val ⬝ᵥ v) = u.val ⬝ᵥ (δ ∘ v) := by
  have hh (i) : δ (u.val i) = 0 := by obtain ⟨a,ha⟩ := u.property i; simp [ha]
  simp [dotProduct,Derivation.leibniz,hh]

lemma rate_quad (δ : Derivation ℚ K K) (u : Dir n K) (b : Sym n K) :
    δ (quad b u.val) = -quad (fun i => -δ (b i)) u.val := by
  have hh (i) : δ (u.val i) = 0 := by obtain ⟨a,ha⟩ := u.property i; simp [ha]
  simp [quad,dotProduct,vary,Adapter.contract,Derivation.leibniz,hh,mul_neg,
    Finset.sum_neg_distrib]

lemma Tight.product_change (h : Tight M ξ b c t budget) {v w : Vec n K}
    (hh : ∀ u : Dir n K, quad b u.val * (u.val ⬝ᵥ v) +
      quad c u.val * (u.val ⬝ᵥ w) = 0)
    (y z : Sym n K) (hy : Adapter.contract ξ y = 0) (hz : Adapter.contract ξ z = 0) :
    products v y + products w z ∈ range (pairForm b c) := by
  obtain ⟨δ,_,_,⟨a,d,he⟩,⟨e,f,hf⟩⟩ := h.move y z hy hz
  have ha := (eq_sub_iff_add_eq.mp he).symm
  have hb := (eq_sub_iff_add_eq.mp hf).symm
  refine ⟨(δ ∘ v - a • v - e • w,δ ∘ w - d • v - f • w),funext fun u => ?_⟩
  have hu := congrArg δ (hh u)
  simp only [map_add,map_zero,Derivation.leibniz,smul_eq_mul,rate_quad,rate_dot,
    ha,hb,quad_plus,quad_scale] at hu
  simp only [products,pairForm,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,
    dotProduct_sub,dotProduct_smul,smul_eq_mul]
  linear_combination hu

lemma probe_cost (hξ : ξ ≠ 0) (hn : 6 ≤ n) {v : Vec n K}
    (hs : ∀ y, Adapter.contract ξ y = 0 → products v y ∈ range (pairForm b c)) :
    v = 0 := by
  by_contra hv
  let L := (products v).domRestrict (LinearMap.ker (Adapter.contract ξ))
  have hi : Function.Injective L := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact Subtype.ext (detect hv (fun u => congrFun hx u))
  have he : range L ≤ range (pairForm b c) := by
    rintro _ ⟨y,rfl⟩
    exact hs y.val y.property
  have ha := Submodule.finrank_mono he
  rw [finrank_range_of_inj hi] at ha
  have hb := (pairForm b c).finrank_range_le
  rw [finrank_prod,finrank_pi,Fintype.card_fin] at hb
  have hc := ker_size hξ
  have hd := Nat.mul_le_mul_left n (show 7 ≤ n+1 from by omega)
  rw [mul_comm n 7] at hd
  unfold slots at hc
  omega

theorem Tight.no_relation (h : Tight M ξ b c t budget) (hn : 6 ≤ n) {v w : Vec n K}
    (hh : ∀ u : Dir n K, quad b u.val * (u.val ⬝ᵥ v) +
      quad c u.val * (u.val ⬝ᵥ w) = 0) : v = 0 ∧ w = 0 := by
  constructor
  · apply probe_cost (b := b) (c := c) h.ne hn
    intro y hy
    simpa only [map_zero,add_zero] using h.product_change hh y 0 hy (map_zero _)
  · apply probe_cost (b := b) (c := c) h.ne hn
    intro z hz
    simpa only [map_zero,zero_add] using h.product_change hh 0 z (map_zero _) hz

end Gromov.Curved.Conormal.Quadratic
end
