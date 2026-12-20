import ShiftCommon

/-!
# Reflection positivity of padded Euclidean words

A block carries strictly increasing positive heights. Its boundary
vectors are tested with a single shrinking radius and a real translation
of the individual entries by the corresponding heights.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate

namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {χ : T.Character} {H : HilbertSpace} {A : WightmanTheory H T.labels}
    {m n : ℕ} (P : PhaseSource T χ H A)

theorem rev_list {α : Type*} (w : Fin n → α) :
    (List.ofFn w).reverse = List.ofFn (fun i => w i.rev) := by
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_reverse,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.val_rev]
  omega

theorem list_parts {α : Type*} {w : Fin (m+n) → α} {l : Fin m → α} {r : Fin n → α}
    (hl : ∀ i, w (i.castAdd n) = l i) (hr : ∀ j, w (Fin.natAdd m j) = r j) :
    List.ofFn w = List.ofFn l ++ List.ofFn r := by
  rw [List.ofFn_add]
  exact congrArg₂ List.append (congrArg List.ofFn (funext hl)) (congrArg List.ofFn (funext hr))

theorem append_mono {l : Fin m → ℝ} {r : Fin n → ℝ} (hl : Monotone l) (hr : Monotone r)
    (h : ∀ i j, l i ≤ r j) : Monotone (Fin.append l r) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Fin.le_def,Fin.val_castAdd,Fin.val_natAdd]
  · exact fun hij => hl hij
  · exact fun _ => h _ _
  · omega
  · exact fun hij => hr (Nat.le_of_add_le_add_left hij)

theorem append_strict {l : Fin m → ℝ} {r : Fin n → ℝ} (hl : StrictMono l) (hr : StrictMono r)
    (h : ∀ i j, l i < r j) : StrictMono (Fin.append l r) := by
  intro i j
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [Fin.append_left,Fin.append_right,Fin.lt_def,Fin.val_castAdd,Fin.val_natAdd]
  · exact fun hij => hl hij
  · exact fun _ => h _ _
  · omega
  · exact fun hij => hr (Nat.lt_of_add_lt_add_left hij)

structure Block (T : Hierarchy C) where
  n : ℕ
  v : Fin n → T.labels.carrier
  x : Points n
  flat : ∀ i, time (x i) = 0
  h : Fin n → ℝ
  pos : ∀ i, 0 < h i
  ordered : StrictMono h

namespace Block

variable (U V : Block T)

def labels : Fin (U.n+V.n) → T.labels.carrier :=
  Fin.append (fun i => T.theory.adjointLabel (U.v i.rev)) V.v

def points : Points (U.n+V.n) :=
  WithLp.toLp 2 (Fin.append (fun i => U.x i.rev) V.x.ofLp)

def left : Fin (U.n+V.n) → ℝ :=
  Fin.append (fun i => -U.h i.rev) (fun _ => 0)

def right : Fin (U.n+V.n) → ℝ :=
  Fin.append (fun _ => 0) V.h

def heights : Fin (U.n+V.n) → ℝ := Fin.append (fun i => -U.h i.rev) V.h

theorem neg_ordered : StrictMono (fun i : Fin U.n => -U.h i.rev) :=
  fun _ _ h => neg_lt_neg (U.ordered (Fin.rev_lt_rev.mpr h))

theorem left_mono : Monotone (U.left V) :=
  append_mono U.neg_ordered.monotone monotone_const (fun _ _ => neg_nonpos.mpr (U.pos _).le)

theorem right_mono : Monotone (U.right V) :=
  append_mono monotone_const V.ordered.monotone (fun _ _ => (V.pos _).le)

theorem height_ordered : StrictMono (U.heights V) :=
  append_strict U.neg_ordered V.ordered
    (fun _ _ => (neg_neg_of_pos (U.pos _)).trans (V.pos _))

theorem sum_heights : U.left V + U.right V = U.heights V := by
  funext i
  induction i using Fin.addCases <;> simp [left,right,heights]

theorem times_zero (i) : time (U.points V i) = 0 := by
  induction i using Fin.addCases <;> simp [points,U.flat,V.flat]

def letter (r t : ℝ) (i : Fin U.n) : Letter T.labels :=
  (U.v i,atom (U.x i + clock (U.h i * (-t))) r)

def boundary (A : WightmanTheory H T.labels) (r t : ℝ) : H.carrier :=
  (A.fields.vector (List.ofFn (U.letter r t))).1

include P in
theorem word_pair (r s t : ℝ) :
    List.ofFn (atomWord (U.labels V) r
      (U.points V + offset (U.left V) (U.right V) s t)) =
      adj A (List.ofFn (U.letter r s)) ++ List.ofFn (V.letter r t) := by
  rw [adj,rev_list,List.map_ofFn]
  apply list_parts
  · intro i
    have e : -U.h i.rev * s = U.h i.rev * -s := by ring
    simp [atomWord,labels,points,offset,delay_apply,left,right,letter,e,
      P.commonAdjoint,atom_adj,show clock 0 = 0 by ext j; simp [clock]]
  · intro j
    simp [atomWord,labels,points,offset,delay_apply,left,right,letter,
      show clock 0 = 0 by ext k; simp [clock]]

theorem pairing (r : ℝ) :
    Wave.Pairing (U.boundary A r) (V.boundary A r)
      (insideValue P (U.labels V) (U.heights V) (pointTest P (U.labels V) (U.points V) r)) := by
  have p := profile_lift P (U.labels V) (U.left_mono V) (U.right_mono V)
    (by rw [sum_heights]; exact U.height_ordered V)
    (pointTest P (U.labels V) (U.points V) r)
  have e : edgeValue P (U.labels V) (U.left V) (U.right V)
      (pointTest P (U.labels V) (U.points V) r) =
      fun s t => inner ℂ (U.boundary A r s) (V.boundary A r t) := by
    funext s t
    rw [atoms_edge]
    change inner ℂ A.fields.vacuum.val (A.fields.vector (List.ofFn
      (atomWord (U.labels V) r (U.points V+offset (U.left V) (U.right V) s t)))).val = _
    rw [word_pair P,adj_pair A P.axioms.w1]
    rfl
  rw [e,sum_heights] at p
  exact p

def kernel := center P (U.labels V) (U.heights V) (U.points V)

theorem gram : Wave.Gram (U.boundary A) (V.boundary A) (kernel P U V) :=
  ⟨_,point_limit P _ _ (U.height_ordered V),pairing P U V⟩

end Block

end YMMassGap.Shift.OpenAI.TubeWave

#print axioms YMMassGap.Shift.OpenAI.TubeWave.Block.gram
