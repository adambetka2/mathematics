module

public import gromov.curved.mixed.nested

@[expose] public section

/-! The quartic response factors through the three projected coordinates. The second coordinate vector yields exactly the required elementary matrix. -/

set_option autoImplicit false
noncomputable section

namespace Gromov.Curved.Conormal.Mixed

open Quadratic Ambient Ambient.Adapter Matrix LinearMap Module Gromov.Jets
variable {n q : ℕ} {K ν : Type} [Field K] [CharZero K] [Fintype ν]
    {p : Pol n q →+* K} {ξ : Fin n → K}
    {M : Matrix ν (SymSlot n) K} {b c : Sym n K} {t : SymSlot n}

open MvPolynomial
variable {d : ℕ} {A : Adapter p ν} (B : Board A ξ d)
open Gromov.Curved.Conormal.Pencil (raw reads brackets atSymbol_field samples)

variable (k : Bool) (r : K)

def elementary (v : H → K) : Block K :=
  fun i j => v j * (v (nxt i) * unit 2 (prv i) - v (prv i) * unit 2 (nxt i))

omit [CharZero K] in
lemma elementary_unit : elementary (unit 1 : H → K) = sampleT K := by
  funext i j
  fin_cases i <;> fin_cases j <;> simp [elementary,unit,sampleT,nxt,prv]

lemma momentum_delta (w : Vec n K) (j : H) :
    momentum B w (index k j) - r * momentum B w (index (!k) j) =
      projection B.F (member B k r) w j := (read_projection B k r w j).symm

lemma response_fourth {w : Vec n K} {δ : Derivation ℚ K K} (hr : δ r = 0)
    (hd : ChangesNest B w δ) (i j : H) :
    δ (blockT B k r i j) =
    p A.scale * quad (member B k r) w * elementary (projection B.F (member B k r) w) i j := by
  have he (a b c) :
      δ (eval₂Hom p ξ (poisson (horizontal q) (B.six a)
        (poisson (horizontal q) (B.six b) (B.six c)))) =
      momentum B w a * (momentum B w b * responseAt B w c - momentum B w c * responseAt B w b) :=
    hd a b c
  simp only [blockT,atBlock,triple,pulse,← view,map_sub,map_mul,send_X,send_C,
    Derivation.leibniz,smul_eq_mul,hr,mul_zero,add_zero,he]
  rw [elementary,← momentum_delta,← momentum_delta,← momentum_delta]
  have h₁ := delta_response B k r w (prv i)
  have h₂ := delta_response B k r w (nxt i)
  linear_combination
    (momentum B w (index k j) - r * momentum B w (index (!k) j)) *
       (momentum B w (index k (nxt i)) - r * momentum B w (index (!k) (nxt i))) * h₁ -
    (momentum B w (index k j) - r * momentum B w (index (!k) j)) *
       (momentum B w (index k (prv i)) - r * momentum B w (index (!k) (prv i))) * h₂

def variations (B T : Block K) : Submodule K (Block K) where
  carrier := {U | ∃ δ : Derivation ℚ K K,
    (∀ i j, δ (B i j) = 0) ∧ ∀ i j, δ (T i j) = U i j}
  zero_mem' := ⟨0,fun _ _ => rfl,fun _ _ => rfl⟩
  add_mem' := by
    rintro u v ⟨d,hb,h⟩ ⟨e,hc,h'⟩
    exact ⟨d+e,by simp [hb,hc],by simp [h,h']⟩
  smul_mem' := by
    rintro x u ⟨d,hb,h⟩
    exact ⟨x • d,by simp [hb],by simp [h]⟩

theorem integral_response (hn : 8 ≤ n) (hq : 0 < q)
    (h : Gap A.mat ξ b c t) (hf : Slice.Freedom p ξ)
    (hz : ∀ j, quadLine (info B k) r j = 0)
    (w : Vec n K) (hw : Integral w) :
    quad (member B k r) w • elementary (projection B.F (member B k r) w) ∈
      variations (blockB B k r) (blockT B k r) := by
  choose z hz' using hw
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w := by ext j; simp [u,hz']
  obtain ⟨δ,hr,hb,hd⟩ := realize_fourth B k r hn hq h hf hz u (fun i => ⟨z i,rfl⟩)
  rw [he] at hd
  refine ⟨(p A.scale)⁻¹ • δ,by simp [hb],fun i j => ?_⟩
  rw [_root_.smul_apply,response_fourth B k r hr hd,smul_eq_mul, mul_assoc,
    inv_mul_cancel_left₀ A.unit]
  rfl

end Gromov.Curved.Conormal.Mixed
end
