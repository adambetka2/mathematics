module

public import gromov.curved.coupled.trace_result

@[expose] public section

/-! Each omitted row gives a rank-one traceless fourth-derivative response while keeping the cubic response fixed. -/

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

variable (m : H)

def amplitude (w : Vec n K) (a : Quadratic.I) :=
  p A.scale * B.amp m w a

lemma fourth (u : Fin n → Pol n q) (hu : Integral u) (a b c : Quadratic.I) :
    eval₂Hom p ξ (dx (B.V m u 2) (nest B a b c)) =
      momentum B (p ∘ u) a * (momentum B (p ∘ u) b * amplitude B m (p ∘ u) c -
        momentum B (p ∘ u) c * amplitude B m (p ∘ u) b) := by
  have he : Shift (horizontal q) (B.V m u) u := shifts _ hu
  rw [nest,leading (k := 1) he (still_six₂ B m u a) (still_bracket B m u hu b c),
    B.still_six,mul_zero,sub_zero,brackets,leading (k := 0) he (B.still_six m u b)
      (B.still_six m u c)]
  simp only [map_mul,map_sub,B.speed_eq,B.shift_six,momentum,amplitude]
  ring

lemma row_entry (w : Vec n K) (j : H) :
    amplitude B m w (index k j) = p A.scale * quad (B.vec k) w * (Mixed.unit m : H → K) j := by
  cases k <;> fin_cases m <;> fin_cases j <;> simp [amplitude,Board.amp,Mixed.index,Mixed.unit,fstCol,sndCol]

lemma diff_entry (w : Vec n K) (j : H) :
    amplitude B m w (index k j) - r * amplitude B m w (index (!k) j) =
      p A.scale * quad (member B k r) w * (Mixed.unit m : H → K) j := by
  rw [row_entry,row_entry,quad_member]
  ring


def dyad (v : H → K) : Block K :=
  fun i j => v j * (v (nxt i) * Mixed.unit m (prv i) - v (prv i) * Mixed.unit m (nxt i))

lemma fourth_dyad (u : Fin n → Pol n q) (hu : Integral u) (i j : H) :
    readT B k r (p ∘ B.V m u 2) i j =
      p A.scale * quad (member B k r) (p ∘ u) * dyad m (projection B.F (member B k r) (p ∘ u)) i j := by
  let w := p ∘ u
  change tri k r (fun a b c => Pencil.atSymbol ξ (nest B a b c) (p ∘ B.V m u 2)) i j = _
  simp only [tri,Pencil.atSymbol_push,fourth B m u hu]
  rw [dyad,← momentum_delta,← momentum_delta,← momentum_delta]
  have h₁ := diff_entry B k r m w (prv i)
  have h₂ := diff_entry B k r m w (nxt i)
  dsimp [w] at h₁ h₂
  linear_combination
    (momentum B (p ∘ u) (index k j) - r * momentum B (p ∘ u) (index (!k) j)) *
       (momentum B (p ∘ u) (index k (nxt i)) - r * momentum B (p ∘ u) (index (!k) (nxt i))) * h₁ -
    (momentum B (p ∘ u) (index k j) - r * momentum B (p ∘ u) (index (!k) j)) *
       (momentum B (p ∘ u) (index k (prv i)) - r * momentum B (p ∘ u) (index (!k) (prv i))) * h₂


def attainable : Submodule K (Block K) :=
  (raw A ⊓ LinearMap.ker (readData B k)).map (readT B k r)

lemma from_integral (hn : 9 ≤ n) (w : Vec n K) (hw : Integral w) :
    quad (member B k r) w • dyad m (projection B.F (member B k r) w) ∈ attainable B k r := by
  choose z hz using hw
  let u := fun j => (z j : Pol n q)
  have he : p ∘ u = w := by ext j; simp [u,hz]
  have hi : Integral u := fun j => ⟨z j,rfl⟩
  have hh : p A.scale • (quad (member B k r) w • dyad m (projection B.F (member B k r) w))
      ∈ attainable B k r := by
    refine ⟨p ∘ B.V m u 2,⟨raw_fourth _ _ (by omega),?_⟩,?_⟩
    · change extract k (reads B (p ∘ B.V m u 2)) = 0
      rw [fourth_zero B m u hi]; rfl
    funext i j
    rw [fourth_dyad B k r m u hi,he,mul_assoc]
    rfl
  have ht := (attainable B k r).smul_mem (p A.scale)⁻¹ hh
  rwa [inv_smul_smul₀ A.unit] at ht

end Gromov.Curved.Conormal.Coupled
end
