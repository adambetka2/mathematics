module
public import wave3.center_symmetry.wilson
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap MeasureTheory Filter Topology Set


namespace FiniteBox

def faces (S : Set LinkZ4) : Set Face :=
  {p | p.2.1 < p.2.2 ∧ ∃ l ∈ edges p, l ∈ S}

lemma finite_faces (S : Set LinkZ4) [Fintype S] : (faces S).Finite := by
  let L : Set SiteZ4 := Prod.fst '' S
  have hL : L.Finite := (Set.toFinite S).image _
  have ht := hL.union (Set.finite_iUnion (fun i : Fin 4 => hL.image (fun z => backSiteZ4 z i)))
  refine (ht.prod (Set.finite_univ (α := Fin 4 × Fin 4))).subset ?_
  rintro ⟨z,i,j⟩ ⟨_,l,hl,ha⟩
  refine ⟨?_,Set.mem_univ _⟩
  have h : l.1 ∈ L := ⟨l,ha,rfl⟩
  simp only [edges,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl
  · exact Or.inl h
  · exact Or.inr (Set.mem_iUnion.mpr ⟨i,_,h,backSiteZ4_stepSiteZ4 z i⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨j,_,h,backSiteZ4_stepSiteZ4 z j⟩)
  · exact Or.inl h

def action (β : ℝ) (S : Set LinkZ4) [Fintype S] (U : ConfigZ4) : ℝ :=
  ∑ p ∈ (finite_faces S).toFinset, faceWeight β p U

open Classical in
def paste (S : Set LinkZ4) (U : ConfigZ4) (X : S → SU2) (l : LinkZ4) : SU2 :=
  if h : l ∈ S then X ⟨l,h⟩ else U l

def conditional (β : ℝ) (S : Set LinkZ4) [Fintype S] (F : Obs) (U : ConfigZ4) : ℝ :=
  (∫ X, F (paste S U X) * Real.exp (action β S (paste S U X)) ∂piHaar S) /
  (∫ X, Real.exp (action β S (paste S U X)) ∂piHaar S)

end FiniteBox

/-- Dobrushin–Lanford–Ruelle identities on arbitrary finite link sets,
in the continuous test function formulation. The conditional kernel
uses the input field on all links outside the sampled set. -/
def DLR (β : ℝ) (μ : Law) : Prop :=
  ∀ (S : Set LinkZ4) [Fintype S] (F : Obs), Continuous F →
    mean μ F = mean μ (FiniteBox.conditional β S F)

namespace FiniteBox

def move (a : ℤ) (z : SiteZ4) : SiteZ4 := (z.1,z.2.1,z.2.2.1,z.2.2.2+a)
def link (a : ℤ) (l : LinkZ4) : LinkZ4 := (move a l.1,l.2)
def face (a : ℤ) (p : Face) : Face := (move a p.1,p.2)

lemma cancel (a : ℤ) (z : SiteZ4) : move (-a) (move a z) = z := by simp [move]
lemma unmove (a : ℤ) (z : SiteZ4) : move a (move (-a) z) = z := by simp [move]
lemma cancel_link (a : ℤ) (l : LinkZ4) : link (-a) (link a l) = l := by simp [link,cancel]
lemma unmove_link (a : ℤ) (l : LinkZ4) : link a (link (-a) l) = l := by simp [link,unmove]

lemma step (a : ℤ) (z : SiteZ4) (i : Fin 4) :
    stepSiteZ4 (move a z) i = move a (stepSiteZ4 z i) := by
  fin_cases i <;> simp [stepSiteZ4,move]; omega

lemma touches (a : ℤ) (p : Face) : edges (face a p) = (edges p).image (link a) := by
  simp [face,edges,link,step]

def window (t N R : ℕ) : Set LinkZ4 := {l | active t N R l}

lemma shifted (t N R : ℕ) (l : LinkZ4) :
    link t l ∈ window t N R ↔ active 0 N R l := by
  simp only [window,mem_ofPred_eq,active,interior,link,step,spatial,time]
  simp only [move]
  split <;> omega

def relabel (t N R : ℕ) : Box.Inside N R ≃ window t N R where
  toFun i := ⟨link t i.val,(shifted _ _ _ _).mpr i.property⟩
  invFun l := ⟨link (-(t:ℤ)) l.val,(shifted t _ _ _).mp (by rw [unmove_link]; exact l.property)⟩
  left_inv _ := Subtype.ext (cancel_link ..)
  right_inv _ := Subtype.ext (unmove_link ..)

instance windowFintype (t N R : ℕ) : Fintype (window t N R) := Fintype.ofEquiv _ (relabel t N R)

lemma face_iff (t N R : ℕ) (p : Face) :
    face t p ∈ faces (window t N R) ↔ p ∈ touched N R := by
  change (_ ∧ ∃ l ∈ edges (face t p), l ∈ window t N R) ↔ _
  rw [touches]
  constructor
  · rintro ⟨h,l,hl,ha⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hl
    exact ⟨h,k,hk,(shifted _ _ _ _).mp ha⟩
  · rintro ⟨h,k,hk,ha⟩
    exact ⟨h,_,Finset.mem_image_of_mem _ hk,(shifted _ _ _ _).mpr ha⟩

lemma translate_action (β : ℝ) (t N R : ℕ) (U : ConfigZ4) :
    wilsonAction β N R (shift t U) = action β (window t N R) U := by
  unfold wilsonAction action
  apply Finset.sum_bij (fun p _ => face t p)
  · exact fun p hp => (finite_faces _).mem_toFinset.mpr
      ((face_iff _ _ _ _).mpr ((touched_finite _ _).mem_toFinset.mp hp))
  · intro p _ q _ h
    simpa [face,cancel] using congrArg (face (-(t:ℤ))) h
  · intro p hp
    have hu : face t (face (-(t:ℤ)) p) = p := by simp [face,unmove]
    refine ⟨face (-(t:ℤ)) p,(touched_finite _ _).mem_toFinset.mpr ((face_iff t _ _ _).mp ?_),hu⟩
    rw [hu]
    exact (finite_faces _).mem_toFinset.mp hp
  · intro p _
    change faceWeight β p (fun l => U (link t l)) = _
    simp [faceWeight,plaquetteHolZ4,link,face,step]

def sampleShift (t N R : ℕ) : Box.Sample N R ≃ᵐ (window t N R → SU2) :=
  MeasurableEquiv.piCongrLeft (fun _ => SU2) (relabel t N R)

lemma mp (t N R : ℕ) : MeasurePreserving (sampleShift t N R)
    (piHaar (Box.Inside N R)) (piHaar (window t N R)) :=
  measurePreserving_piCongrLeft (α := fun _ => SU2)
    (fun _ => su2Haar) (relabel t N R)

lemma shift_paste (t N R : ℕ) (U : ConfigZ4) (X : Box.Sample N R) :
    shift t (paste (window t N R) U (sampleShift t N R X)) =
      Box.fill (shift t U) X := by
  funext l
  change paste _ _ _ (link t l) = _
  by_cases h : active 0 N R l
  · have hh := (shifted t N R l).mpr h
    rw [Box.fill_of _ _ _ h,paste,dite_eq_left hh]
    change sampleShift t N R X (relabel t N R ⟨l,h⟩) = _
    exact MeasurableEquiv.piCongrLeft_apply_apply _ _ _
  · have hh := mt (shifted t N R l).mp h
    rw [Box.fill_off _ _ _ h,paste,dite_eq_right hh]
    rfl

lemma exterior_paste {t N R : ℕ} {g : Obs} (he : Exterior t N R g)
    (U : ConfigZ4) (Y : window t N R → SU2) :
    g (paste (window t N R) U Y) = g U := by
  apply he
  intro l h
  rw [paste,dite_eq_right (show l ∉ window t N R from h)]

lemma conditional_eq (β : ℝ) (t N R : ℕ) (U : ConfigZ4) {f g : Obs}
    (hf : Continuous f) (he : Exterior t N R g) :
    conditional β (window t N R) (fun W => f (shift t W) * g W) U =
      mean ((wilson β N).K R (shift t U)) f * g U := by
  rw [wilson_mean β N R _ hf]
  unfold conditional
  rw [← (mp t N R).integral_comp',← (mp t N R).integral_comp']
  simp only [exterior_paste he,← translate_action,shift_paste]
  have hm (a b : ℝ) : a * g U * b = a * b * g U := by ring
  simp only [hm,integral_mul_const]
  ring

end FiniteBox

theorem DLR.bulk {β : ℝ} {μ : Law} (h : DLR β μ) (N : ℕ) : Bulk (wilson β N) μ := by
  intro t R f g hf _ hg he
  have hc : Continuous (shift t) := continuous_pi fun l => continuous_apply (FiniteBox.link t l)
  have hc' : Continuous (fun U => f (shift t U)*g U) := (hf.comp hc).mul hg
  rw [h (FiniteBox.window t N R) _ hc']
  exact congrArg (mean μ) (funext fun U => FiniteBox.conditional_eq β t N R U hf he)

end Wave3.Center
