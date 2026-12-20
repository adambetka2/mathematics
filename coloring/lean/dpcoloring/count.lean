import dpcoloring.forest

namespace DP.Cube
open scoped Classical
open Finset
noncomputable section
variable {q : ℕ}

def sign (es : List Edge) : ℝ := (-1:ℝ)^es.length

def indicator (P : Prop) : ℝ := if P then 1 else 0

def summand (p : Cover q) (x : Assignment q) (s : List Edge) :=
  sign s * indicator (allMatch p s x)

theorem cancellation (p : Cover q) (x : Assignment q) (es : List Edge) :
    (es.sublists'.map (summand p x)).sum = indicator (proper p es x) := by
  induction es with
  | nil => simp [summand,indicator,allMatch,proper,sign]
  | cons e es ih =>
    rw [List.sublists'_cons, List.map_append,List.sum_append,ih,List.map_map]
    have hpr : proper p (e::es) x ↔ ¬ matchEdge p e x ∧ proper p es x := by simp [proper]
    have hma (s : List Edge) : allMatch p (e::s) x ↔ matchEdge p e x ∧ allMatch p s x := by
      simp [allMatch]
    by_cases h : matchEdge p e x
    · have h' : (summand p x ∘ List.cons e) = (fun s => - summand p x s) := by
        funext s
        simp [summand,hma,h,sign,pow_succ]
      have neg (ss : List (List Edge)) :
          (ss.map fun s => -summand p x s).sum = -(ss.map (summand p x)).sum := by
        induction ss <;> simp_all only [List.map_nil,List.sum_nil,neg_zero,List.map_cons,
          List.sum_cons,neg_add]
      rw [h',neg,ih]
      simp [indicator,hpr,h]
    · have h' : (summand p x ∘ List.cons e) = fun _ => 0 := by
        funext s
        simp [summand,hma,h,indicator]
      rw [h']
      simp [indicator,hpr,h]

lemma count_indicator {α : Type} [Fintype α] (P : α → Prop) :
    ∑ x, indicator (P x) = (Fintype.card {x // P x} : ℝ) := by
  simp [indicator, Fintype.card_subtype]

lemma exchange (p : Cover q) (ss : List (List Edge)) :
    ∑ x, (ss.map (summand p x)).sum =
      (ss.map fun s => sign s * product p (components s)).sum := by
  induction ss with
  | nil => simp
  | cons s ss ih =>
    simp only [List.map_cons,List.sum_cons,sum_add_distrib,ih]
    simp only [summand, ← mul_sum,count_indicator,forest_count]

/-- Number of proper color assignments in the given frame. -/
def cardinality (p : Cover q) (es : List Edge) : ℝ :=
  Fintype.card {x : Assignment q // proper p es x}

/-- Full inclusion-exclusion measured by joint loop constraints. -/
theorem whitney (p : Cover q) (es : List Edge) :
    cardinality p es =
    (es.sublists.map fun s => sign s * product p (components s)).sum := by
  rw [((List.sublists_perm_sublists' es).map _).sum_eq,← exchange]
  simp_rw [cancellation]
  exact (count_indicator (proper p es)).symm

def small (p : Cover q) (s : List Edge) : ℝ :=
  if (components s).length ≤ 16 then 0 else sign s * product p (components s)

theorem divide (p : Cover q) (ss : List (List Edge)) :
    (ss.map fun s => sign s * product p (components s)).sum =
    (ss.map (small p)).sum + evalTerms p (ss.filterMap high) := by
  induction ss with
  | nil => simp [evalTerms]
  | cons s ss ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.filterMap_cons]
    by_cases h : (components s).length ≤ 16
    · simp [high,h,small,evalTerms,sign,neg_one_pow_eq_ite,Nat.even_iff]
      ring
    · simp [high,h,small,add_assoc]

theorem ranked_count (p : Cover q) (es : List Edge) :
    cardinality p es = (es.sublists.map (small p)).sum + evalTerms p (tailTerms es) := by
  rw [whitney,divide]; rfl

end
end DP.Cube
