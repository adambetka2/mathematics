module

public import gromov.curved.mixed.family
public import gromov.curved.mixed.steer
public import gromov.curved.mixed.lift

@[expose] public section

/-! Write arbitrary alternating blocks in either column order and realize the resulting data before imposing the two remaining restrictions. -/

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

def index (k : Bool) : H → Quadratic.I := if k then sndCol else fstCol

def pack (k : Bool) (U : Data K) : Form K :=
  let combine := fun x y : H → K => if k then Quadratic.join y x else Quadratic.join x y
  let r := fun i => combine (skewOf U.1 i) (U.2.1 i)
  let s := fun i => combine (fun j => -U.2.1 j i) (skewOf U.2.2 i)
  if k then Quadratic.join s r else Quadratic.join r s

omit [CharZero K] in
lemma unpack (k : Bool) (U : Data K) (i j : H) :
    pack k U (index k i) (index k j) = skewOf U.1 i j ∧
    pack k U (index k i) (index (!k) j) = U.2.1 i j ∧
    pack k U (index (!k) i) (index k j) = -U.2.1 j i ∧
    pack k U (index (!k) i) (index (!k) j) = skewOf U.2.2 i j := by
  cases k <;> simp [pack,index]

lemma cover (k : Bool) (i : Quadratic.I) : ∃ j, i = index k j ∨ i = index (!k) j := by
  obtain ⟨j,h⟩ := columns i
  cases k
  · exact ⟨j,h⟩
  exact ⟨j,h.symm⟩

omit [CharZero K] in
lemma pack_skew (k : Bool) (U : Data K) : skew (pack k U) := by
  intro i j
  obtain ⟨i,rfl|rfl⟩ := cover k i <;> obtain ⟨j,rfl|rfl⟩ := cover k j
  · rw [(unpack k U i j).1,(unpack k U j i).1,skewOf_anti]
  · rw [(unpack k U i j).2.1,(unpack k U j i).2.2.1,neg_neg]
  · rw [(unpack k U i j).2.2.1,(unpack k U j i).2.1]
  rw [(unpack k U i j).2.2.2,(unpack k U j i).2.2.2,skewOf_anti]

def column (k : Bool) := fun i => B.out i k

def info (k : Bool) := encode (poisson (horizontal q)) (eval₂Hom p ξ) (column B k) (column B (!k))

def extract (k : Bool) (F : Form K) : Data K :=
  (fun i => F (index k (nxt i)) (index k (prv i)),
   fun i j => F (index k i) (index (!k) j),
   fun i => F (index (!k) (nxt i)) (index (!k) (prv i)))

omit [CharZero K] in
lemma extract_pack (k : Bool) (U : Data K) : extract k (pack k U) = U := by
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => funext fun j => ?_)
    (funext fun i => ?_))
  · exact (unpack k U _ _).1.trans (skewOf_read _ _)
  · exact (unpack k U i j).2.1
  exact (unpack k U _ _).2.2.2.trans (skewOf_read _ _)

lemma view (k : Bool) (i : H) : B.six (index k i) = column B k i := by
  cases k <;> simp [Board.six,index,column]

lemma extract_info (k : Bool) : extract k B.omegaForm = info B k := by
  simp only [extract,Board.omegaForm,form,view,info,encode]

def readData (k : Bool) : (Pol n q → K) →ₗ[K] Data K where
  toFun := fun v => extract k (reads B v)
  map_add' := by intros; rw [map_add]; rfl
  map_smul' := by intros; rw [map_smul]; rfl

theorem raw_data (k : Bool) (hn : 8 ≤ n) (h : Gap A.mat ξ b c t) (U : Data K) :
    ∃ v ∈ raw A, readData B k v = U := by
  obtain ⟨v,hv,he⟩ := steer B h hn (pack_skew k U)
  exact ⟨v,hv,(congrArg (extract k) he).trans (extract_pack k U)⟩

end Gromov.Curved.Conormal.Mixed
end
