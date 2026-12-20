module

public import gromov.curved.uniform_recipe

@[expose] public section

/-! Compile a universal multiplier identity into a single finite simultaneous inverse. The denominator is inside the signed derivatives. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Conormal.Ambient
open Gromov.Jets
variable {n q k : ℕ}

open Recipe
abbrev Program (n q : ℕ) := Fin q → Recipe n q

variable {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S)
    (g : SymSlot n → S) {b : Pol n q} {c : S}

def execute (c : S) (Y : Program n q) := fun r => run P g c (Y r)

def Represents (b : Pol n q) (w : Row n q) :=
  ∀ x : Recipe n q, ∃ Y : Program n q,
    ∀ {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S) (g : SymSlot n → S)
      (c : S), P.read b * c = 1 → ∀ i j, P.op i j (execute P g c Y) =
        algebraMap ℝ S (Model.factor (Sym2.mk i j)) *
        P.adj (Sym2.mk i j) (run P g c x) w

lemma represents (b : Pol n q) (w : Row n q) (hw : w ∈ equations row) :
    Represents b w := by
  unfold equations at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨r,l,rfl⟩ := hw
    intro x
    refine ⟨fun u => if u = r then negative (signed b l x) else zero,?_⟩
    intro S _ _ P g c hc i j
    rw [Model.adj_word,← Model.basic]
    congr 1
    funext u
    by_cases h : u = r <;> simp [execute,h,minus,read_signed P g hc,run]
  | zero =>
    intro x
    refine ⟨fun _ => zero,?_⟩
    intro S _ _ P g c hc i j
    change P.op i j 0 = _
    simp
  | add v w _ _ hv hw =>
    intro x
    obtain ⟨Y,hY⟩ := hv x
    obtain ⟨Z,hZ⟩ := hw x
    refine ⟨fun r => plus (Y r) (Z r),?_⟩
    intro S _ _ P g c hc i j
    change P.op i j (execute P g c Y + execute P g c Z) = _
    rw [map_add,hY _ _ _ hc,hZ _ _ _ hc,map_add,mul_add]
  | smul a v hv ih =>
    intro x
    obtain ⟨Y,hY⟩ := ih (scale a x)
    refine ⟨Y,?_⟩
    intro S _ _ P g c hc i j
    rw [hY _ _ _ hc,run,Model.adj_scale]

def Inverts (b : Pol n q) (Y : Program n q) :=
  ∀ {S : Type} [CommRing S] [Algebra ℝ S] (P : Model n q S) (g : SymSlot n → S)
    (c : S), P.read b * c = 1 → ∀ i j, P.op i j (execute P g c Y) = g (Sym2.mk i j)

def combine (Y : SymSlot n → Program n q) : Program n q := fun r =>
  (Finset.univ.toList.map fun s => Y s r).foldr plus zero

lemma combine_eq (Y : SymSlot n → Program n q) (c : S) :
    execute P g c (combine Y) = ∑ s, execute P g c (Y s) := by
  funext r
  have he (l : List (SymSlot n)) : run P g c ((l.map fun s => Y s r).foldr plus zero) =
      (l.map fun s => run P g c (Y s r)).sum := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [run,ih]
  simp only [combine,execute,he,Finset.sum_apply,Finset.sum_map_toList]

theorem inverses (h : b ∈ I n q) : ∃ Y, Inverts b Y := by
  let input : SymSlot n → Recipe n q := fun s => divide (scale (MvPolynomial.C ((Model.factor s)⁻¹)) (datum s []))
  choose Y hY using fun s => represents b _ (h s) (input s)
  refine ⟨combine Y,?_⟩
  intro S _ _ P g c hc i j
  rw [combine_eq,map_sum,Finset.sum_eq_single_of_mem (Sym2.mk i j) (Finset.mem_univ _)]
  · rw [hY _ _ _ _ hc,Model.adj_value,ite_eq_left rfl]
    simp only [input,run,Recipe.seq,← mul_assoc,hc,one_mul]
    have hn : Model.factor (Sym2.mk i j) ≠ 0 := by unfold Model.factor; split <;> norm_num
    rw [show P.read (MvPolynomial.C ((Model.factor (Sym2.mk i j))⁻¹)) =
      algebraMap ℝ S ((Model.factor (Sym2.mk i j))⁻¹) from P.read.commutes _,
      ← map_mul,mul_inv_cancel₀ hn,map_one,one_mul]
  · intro s _ hs
    rw [hY _ _ _ _ hc,Model.adj_value,ite_eq_right hs,mul_zero]

structure Certificate (n q : ℕ) where
  den : Pol n q
  Y : Program n q
  G : Finset (Piece n q)
  inverse : Inverts den Y
  cover : ∀ p : Pol n q →+* ℝ, p den = 0 → ∃ z ∈ G, z.holds (RingHom.ker p)

def certificate (h : FiniteTests n q) : Certificate n q := Classical.choice (by
  obtain ⟨B,G,H⟩ := h
  let b := ∑ x ∈ B, (x.val : Pol n q)^2
  have hb : b ∈ I n q := (I n q).sum_mem fun x _ => by rw [sq]; exact (I n q).mul_mem_left _ x.property
  obtain ⟨Y,hy⟩ := inverses hb
  refine ⟨⟨b,Y,G,hy,fun p he => H (RingHom.ker p) (RingHom.ker_isPrime p) ?_⟩⟩
  simp only [b,map_sum,map_pow,Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => sq_nonneg _),sq_eq_zero_iff] at he
  exact he)

end Gromov.Curved.Conormal.Ambient
end
