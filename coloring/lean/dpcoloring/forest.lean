import dpcoloring.cube

namespace DP.Cube
open scoped Classical
noncomputable section
variable {q : ℕ}

abbrev Assignment (q : ℕ) := Vertex → Lab q
def matchEdge (p : Cover q) (e : Edge) (x : Assignment q) : Prop :=
  (letter e.2.2).run p (x e.1) = x e.2.1
def allMatch (p : Cover q) (es : List Edge) (x : Assignment q) : Prop :=
  ∀ e ∈ es, matchEdge p e x
def proper (p : Cover q) (es : List Edge) (x : Assignment q) : Prop :=
  ∀ e ∈ es, ¬ matchEdge p e x

def respects (p : Cover q) (f : Forest) (x : Assignment q) : Prop :=
  ∀ v, (f v).2.run p (x (f v).1) = x v

def rooted (f : Forest) : Prop := ∀ v, f (f v).1 = ((f v).1,.one)

def link (f : Forest) (e : Edge) := (f e.1).1 = (f e.2.1).1

lemma close_iff (p : Cover q) (f : Forest) (e : Edge) (x : Assignment q) (h : respects p f x) :
    (close f e).run p (x (f e.1).1) = x (f e.2.1).1 ↔ matchEdge p e x := by
  simp only [close, Word.run, Equiv.Perm.mul_apply, Equiv.symm_apply_eq, h e.1, h e.2.1, matchEdge]

lemma join_root (f : Forest) (e : Edge) (hf : rooted f) : rooted (join f e) := by
  by_cases he : (f e.1).1 = (f e.2.1).1
  · simpa [join,he] using hf
  intro v
  by_cases h : (f v).1 = (f e.2.1).1 <;> simp [join,he,h,hf e.1,hf v]

lemma join_respects (p : Cover q) (f : Forest) (e : Edge) (x : Assignment q)
    (hx : respects p f x) (he : matchEdge p e x) : respects p (join f e) x := by
  have ha := (close_iff p f e x hx).mpr he
  intro v
  by_cases hv : (f v).1 = (f e.2.1).1
  · have hh := hx v
    rw [hv] at hh
    by_cases h : (f e.1).1 = (f e.2.1).1
    · simpa [join,h] using hx v
    simp only [join,h,hv,↓reduceIte,Word.run,Equiv.Perm.mul_apply,ha,hh]
  · by_cases h : (f e.1).1 = (f e.2.1).1 <;> simpa [join,h,hv] using hx v

lemma join_link (f : Forest) (e d : Edge) (h : d = e ∨ link f d) : link (join f e) d := by
  rcases h with rfl|h
  · unfold link join
    split_ifs <;> simp_all
  · unfold link at *
    by_cases h₁ : (f e.1).1 = (f e.2.1).1 <;> by_cases h₂ : (f d.2.1).1 = (f e.2.1).1 <;> simp_all [join]

def forest (es : List Edge) := es.foldl join (fun v => (v,.one))

lemma forest_spec (p : Cover q) (es : List Edge) (x : Assignment q) (h : allMatch p es x) :
    rooted (forest es) ∧ respects p (forest es) x ∧ ∀ e ∈ es, link (forest es) e := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨fun _ => rfl,fun _ => rfl,by simp⟩
  | append_singleton es e ih =>
    obtain ⟨a,b,c⟩ := ih (fun d hd => h d (by simp [hd]))
    have he := h e (by simp)
    rw [show forest (es++[e]) = join (forest es) e by simp [forest]]
    refine ⟨join_root _ _ a,join_respects p _ _ x b he,?_⟩
    intro d hd
    apply join_link
    simp at hd
    exact hd.elim (fun h => .inr (c d h)) Or.inl

def roots (f : Forest) := (List.finRange 20).filter (fun v => (f v).1 == v)
def loops (es : List Edge) (f : Forest) (a : Vertex) :=
  (es.filter (fun e => (f e.1).1 == a)).map (close f)

lemma root_mem (f : Forest) (v : Vertex) : v ∈ (roots f).toFinset ↔ (f v).1 = v := by
  simp [roots]

abbrev Root (f : Forest) := ↥(roots f).toFinset

def rootOf (f : Forest) (h : rooted f) (v : Vertex) : Root f :=
  ⟨(f v).1, (root_mem f _).mpr (by rw [h v])⟩

abbrev solutions (p : Cover q) (es : List Edge) (f : Forest) :=
  (a : Root f) → {z : Lab q // passes p (loops es f a) z}

def propagate (p : Cover q) (es : List Edge) (f : Forest) (h : rooted f)
    (z : solutions p es f) : Assignment q :=
  fun v => (f v).2.run p (z (rootOf f h v)).val

lemma prop_root (p : Cover q) (es : List Edge) (f : Forest) (h : rooted f)
    (z : solutions p es f) (a : Root f) : propagate p es f h z a = (z a).val := by
  have ha := (root_mem f a).mp a.property
  have hb : rootOf f h a = a := Subtype.ext ha
  have hc : f a = (a.val,Word.one) := by simpa only [ha] using h a
  unfold propagate
  rw [hb,hc]
  rfl

def splitRoots (p : Cover q) (es : List Edge) (f : Forest)
    (h : rooted f) (hl : ∀ e ∈ es, link f e)
    (hr : ∀ x, allMatch p es x → respects p f x) :
    {x : Assignment q // allMatch p es x} ≃ solutions p es f where
  toFun x a := ⟨x.val a,by
    intro w hw
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hm,hv⟩ := List.mem_filter.mp he
    have hu := (close_iff p f e x.val (hr x.val x.property)).mpr (x.property e hm)
    rw [← show (f e.1).1 = (f e.2.1).1 from hl e hm,beq_iff_eq.mp hv] at hu
    exact hu⟩
  invFun z := ⟨propagate p es f h z,by
    have hr' : respects p f (propagate p es f h z) := by
      intro v
      rw [show propagate p es f h z (f v).1 = _ from prop_root p es f h z (rootOf f h v)]
      rfl
    intro e he
    apply (close_iff p f e _ hr').mp
    rw [← show (f e.1).1 = (f e.2.1).1 from hl e he,
      show propagate p es f h z (f e.1).1 = _ from prop_root p es f h z (rootOf f h e.1)]
    exact (z (rootOf f h e.1)).property _ (List.mem_map.mpr
      ⟨e,List.mem_filter.mpr ⟨he,beq_iff_eq.mpr rfl⟩,rfl⟩)⟩
  left_inv x := Subtype.ext (funext fun v => hr x.val x.property v)
  right_inv z := funext fun a => Subtype.ext (prop_root p es f h z a)

lemma product_eq (p : Cover q) (bs : List Block) : product p bs = (bs.map (weight p)).prod := by
  induction bs <;> simp_all [product]

/-- Joint root tests count the assignments satisfying every forbidden edge in the subset. -/
theorem forest_count (p : Cover q) (es : List Edge) :
    (Fintype.card {x : Assignment q // allMatch p es x} : ℝ) = product p (components es) := by
  have easy := forest_spec (fun _ => 1 : Cover 1) es (fun _ => 0) (by
    intro e _
    exact Subsingleton.elim _ _)
  let f := forest es
  have he := splitRoots p es f easy.1 easy.2.2 (fun x hx => (forest_spec p es x hx).2.1)
  rw [Fintype.card_congr he,product_eq]
  change ((Fintype.card ((a : Root f) → {z : Lab q // passes p (loops es f a) z})) : ℝ) =
    (((roots f).map (loops es f)).map (weight p)).prod
  rw [Fintype.card_pi, Nat.cast_prod,List.map_map,← List.prod_toFinset _
    (show (roots f).Nodup from (List.nodup_finRange 20).filter _),← Finset.prod_attach (roots f).toFinset]
  change (∏ a : Root f, (Fintype.card {z : Lab q // passes p (loops es f a) z} : ℝ)) =
    ∏ a : Root f, weight p (loops es f a)
  apply Finset.prod_congr rfl
  intro a _
  rw [Fintype.card_subtype]
  rfl

end
end DP.Cube
