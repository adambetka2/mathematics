module

public import gromov.curved.surface_trace

@[expose] public section

/-! A common finite order for the normalized input, denominator and the transverse test functions. -/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold
open Filter Topology Set Gromov.Targets

namespace Gromov.Curved.Surface.ChartRing

open Gromov.Jets Gromov.Universal Gromov.Curved.FreeMap

variable {Ω : Region} {ι κ : Type} [Fintype ι] [Fintype κ] {z : Seq}
    {K : Param} {a : ι → Key} {g : Param → (ι → ℝ) → ℝ}

open Gromov.Jets.RealChart

variable {O : Set (R 2)} {o : O} {p : Pair} {X : Fields o 4} {hO : IsOpen O} {k : ℕ}

structure Reader (f : Obs Ω) where
  I : Type
  [finite : Fintype I]
  addr : I → Key
  run : Param → (I → ℝ) → ℝ
  spec : ReadsAt Ω f.val addr run

attribute [instance] Reader.finite

def reader (f : Obs Ω) : Reader f := Classical.choice (by
  obtain ⟨ι,hi,a,g,h⟩ := has_reader f
  exact ⟨⟨ι,a,g,h⟩⟩)

def depth (f : Obs Ω) := Finset.univ.sup fun i => deg ((reader f).addr i).2

lemma below (f : Obs Ω) (i : (reader f).I) : deg ((reader f).addr i).2 ≤ depth f :=
  Finset.le_sup (f := fun i => deg ((reader f).addr i).2) (Finset.mem_univ _)

def Same (k : ℕ) (z w : Seq) := ∀ t : Key, deg t.2 ≤ k → z t = w t

variable {w : Seq}

lemma Same.draw_eq (he : Same k z w) (f : Obs Ω) (hf : depth f ≤ k) :
    draw (reader f).addr z = draw (reader f).addr w :=
  funext fun i => he _ ((below f i).trans hf)

lemma Same.agree (he : Same k z w) (f : Obs Ω) (hf : depth f ≤ k)
    (K : Param) (hz : z ∈ Ω.dom) (hw : w ∈ Ω.dom) : point K hz f = point K hw f := by
  rw [point_eq,point_eq,((reader f).spec K z hz).1,((reader f).spec K w hw).1,he.draw_eq f hf]

lemma Same.block_eq (he : Same k z w) (hk : 2 ≤ k) : twoJet z = twoJet w := by
  funext a r
  exact he (r,FreeMap.code a) ((code_deg _).trans hk)

lemma word_deg (α : MI 2) : (word_exists α).choose.length = deg α := by
  have hh (l : List (Fin 2)) : l.length = deg (order l) := by
    induction l with
    | nil => simp [order,deg]
    | cons i l hi => rw [List.length_cons,order_cons,deg_step,hi]
  rw [hh,show order (word_exists α).choose = α from funext (word_exists α).choose_spec]

lemma same_jet {F : R 2 → R 4} (hO : IsOpen O) (o x : O) (hF : OnPatch O F) (k : ℕ) :
    Same k (gather k (jet k F x.val)) (stream hO (fields hO o hF) x) := by
  intro t ht
  rw [stream,sample_apply]
  exact gather_reads hO o x hF k t (by rwa [word_deg])

def budget (p : Pair) := Expr.budget (scheme p).Y (scheme p).b

def level (p : Pair) := (Poly.indices 2 12 (budget p)).sup fun t => depth (letter p t)

abbrev Check (p : Pair) := ↥(scheme p).G

def cost (p : Pair) (t : Check p) :=
  max (depth t.val.f) (max (depth t.val.g) (depth t.val.h))

def bound : ℕ :=
  max 3 (Finset.univ.sup (fun p => max (budget p) (max (level p)
    (Finset.univ.sup (cost p)))))

lemma three : 3 ≤ bound := le_max_left _ _

lemma overall (p : Pair) :
    max (budget p) (max (level p) (Finset.univ.sup (cost p))) ≤ bound :=
  le_trans (Finset.le_sup (f := fun p => max (budget p) (max (level p)
    (Finset.univ.sup (cost p)))) (Finset.mem_univ _)) (le_max_right _ _)

lemma budget_le (p : Pair) : budget p ≤ bound := (le_max_left _ _).trans (overall p)

lemma depth_le (p : Pair) (t : Addr) (ht : deg t.2 ≤ budget p) :
    depth (letter p t) ≤ bound :=
  (Finset.le_sup (f := fun t => depth (letter p t)) (Poly.included.mpr ht)).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans (overall p)))

lemma cost_le (p : Pair) (t : Check p) : cost p t ≤ bound :=
  (Finset.le_sup (f := cost p) (Finset.mem_univ _)).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (overall p)))

def address (p : Pair) (K : Param) (z : Seq) (t : Addr) :=
  val (letter p t) K z

lemma letters_read (h : Inside (region p) hO X) (K : Param) (x : O)
    (hz : z ∈ (region p).dom) (he : Same bound z (stream hO X x)) :
    Expr.Reads (budget p) (coefficients h K) x (address p K z) := by
  intro t ht
  rw [word_deg] at ht
  rw [address,val_eq _ _ hz,he.agree _ (depth_le p t ht) K hz (h x)]
  exact trace_jet h K (profile p t.1) t.2 x

end Gromov.Curved.Surface.ChartRing
end
