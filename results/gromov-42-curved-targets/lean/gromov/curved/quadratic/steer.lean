module

public import gromov.curved.quadratic.gradients
public import gromov.curved.quadratic.eliminate

@[expose] public section

/-! Independent cubic variations of the three rows can move the bracket matrix in any skew direction. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Quadratic


open Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q budget : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

def unit (K : Type) [Field K] (i j : I) : Form K :=
  Pi.single i (Pi.single j 1)

def atom (K : Type) [Field K] (i j : I) := unit K i j - unit K j i

def pulse (v : I → Vec n K) (i : I) (u : Vec n K) : Form K :=
  ∑ j, (u ⬝ᵥ v j) • atom K i j

omit [CharZero K] in
lemma pulse_apply (v : I → Vec n K) (i : I) (u : Vec n K) (a b : I) :
    pulse v i u a b =
      (if a = i then u ⬝ᵥ v b else 0) - (if b = i then u ⬝ᵥ v a else 0) := by
  simp only [pulse,atom,unit,Finset.sum_apply,Pi.smul_apply,Pi.sub_apply,Pi.single_apply,
    smul_eq_mul,ite_apply,Pi.zero_apply,mul_sub,mul_ite,mul_one,mul_zero,
    Finset.sum_sub_distrib]
  split_ifs <;> simp_all

def weights (L : Dual K (Form K)) : Form K := fun i j => L (atom K i j)

omit [CharZero K] in
lemma weights_skew (L : Dual K (Form K)) : skew (weights L) := by
  intro i j
  simp [weights,atom]

omit [CharZero K] in
lemma read_pulse (v : I → Vec n K) (L : Dual K (Form K)) (i : I) (u : Vec n K) :
    L (pulse v i u) = u ⬝ᵥ ∑ j, weights L i j • v j := by
  simp only [pulse,map_sum,map_smul,weights,dotProduct_sum,dotProduct_smul,smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

lemma weights_zero {L : Dual K (Form K)} (hz : weights L = 0)
    {G : Form K} (hg : skew G) : L G = 0 := by
  have he : (∑ i, ∑ j, G i j • atom K i j) = (2 : K) • G := by
    funext a b
    simp only [Finset.sum_apply,Pi.smul_apply,atom,unit,Pi.sub_apply,smul_eq_mul,Pi.single_apply,
      ite_apply,Pi.zero_apply,mul_sub,mul_ite,mul_one,mul_zero,Finset.sum_sub_distrib]
    simp
    rw [hg b a]
    ring
  have hh (i j) : L (atom K i j) = 0 := congrFun (congrFun hz i) j
  apply (mul_eq_zero.mp _).resolve_left (two_ne_zero (α := K))
  rw [← smul_eq_mul,← map_smul,← he]
  simp [hh]

def directions (Ω : Form K) : Submodule K (Form K) where
  carrier := {G | ∃ δ : Derivation ℚ K K, ∀ i j, δ (Ω i j) = G i j}
  zero_mem' := ⟨0,fun _ _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨δ,h⟩ ⟨ε,k⟩
    exact ⟨δ+ε,fun i j => congrArg₂ (· + ·) (h i j) (k i j)⟩
  smul_mem' := by
    rintro a X ⟨δ,h⟩
    exact ⟨a • δ,fun i j => congrArg (a • ·) (h i j)⟩

def Movable (v : I → Vec n K) (b c : Sym n K) (Ω : Form K) :=
  ∀ (i : Cut) (u : Dir n K),
    quad b u.val • pulse v (fstCol i) u.val + quad c u.val • pulse v (sndCol i) u.val ∈ directions Ω

theorem steer (F : Frame M ξ) (h : Tight M ξ b c t budget) (hn : 6 ≤ n)
    {Ω : Form K} (hs : skew Ω) (hm : Movable (F.gradients b c) b c Ω) :
    sparse K - Ω ∈ directions Ω := by
  by_contra ht
  obtain ⟨L,hL,hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ht inferInstance
  let v := F.gradients b c
  let w (a : I) : Vec n K := ∑ j, weights L a j • v j
  have hh (i : Cut) : w (fstCol i) = 0 ∧ w (sndCol i) = 0 := by
    apply h.no_relation hn
    intro u
    have hu : L (quad b u.val • pulse v (fstCol i) u.val +
        quad c u.val • pulse v (sndCol i) u.val) ∈ (directions Ω).map L :=
      ⟨_,hm i u,rfl⟩
    rw [hz,Submodule.mem_bot,map_add,map_smul,map_smul,read_pulse,read_pulse] at hu
    exact hu
  apply hL
  apply weights_zero (skew_zero v (F.rank h hn) (weights_skew L) ?_)
  · intro i j
    simp only [Pi.sub_apply]
    rw [sparse_skew i j,hs i j]
    ring
  intro i
  obtain ⟨a,rfl|rfl⟩ := columns i
  · exact (hh a).1
  exact (hh a).2

end Gromov.Curved.Conormal.Quadratic
end
