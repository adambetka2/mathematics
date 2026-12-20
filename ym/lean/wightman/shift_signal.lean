import ShiftFrame

/-!
# Calculus of finite marked words on the periodic Wilson tape

All identities at mesh N involve the original insertions, including
the supplied adjoint and reality operations. No bounds are used.
-/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
open YangMills YangMills.Wilson YangMills.Reconstruction MeasureTheory Filter Set Real
open scoped Topology
open YMMassGap.Torus YMMassGap.Shift.Cycle
namespace YMMassGap.Shift.OpenAI.TubeWave

variable {g : GaugeGroup} {C : WilsonFamily g} {T : Hierarchy C}
    {B : Maxwell.Reference g}
    {p : ℕ → ℕ} {m n : ℕ} {D : WilsonData B C}
    {e : EvenPeriods C}

abbrev Reel (C : WilsonFamily g) (p : ℕ → ℕ) (u : ℕ × ℕ) :=
  Loop g.image (ticks C p u)

abbrev Film (C : WilsonFamily g) (p : ℕ → ℕ) := ∀ u, Reel C p u → ℂ

abbrev nz (e : EvenPeriods C) (p : ℕ → ℕ) (u : ℕ × ℕ) : NeZero (ticks C p u) :=
  ⟨((model C e p).tp u.1 u.2).ne'⟩

def reader (e : EvenPeriods C) (p : ℕ → ℕ) (u : ℕ × ℕ) : Reel C p u → Config C p u :=
  let := nz e p u
  decode (twice C e (p u.1) u.2)

namespace Film

def bar (A : Film C p) : Film C p := fun u U => star (A u U)
def os (A : Film C p) : Film C p := fun u U => star (A u (back 0 U))
def delay (A : Film C p) (d : Length C) : Film C p :=
  fun u U => A u (advance (d.steps u.2) U)
def slide (A : Film C p) (d : Length C) : Film C p :=
  fun u U => A u (Cycle.translate (d.steps u.2) U)
def scale (c : ℂ) (A : Film C p) : Film C p := fun u U => c * A u U

end Film

namespace Frame

variable (f : Frame C n) (v : Fin n → C.Token)

def showOn (e : EvenPeriods C) (p : ℕ → ℕ) : Film C p :=
  fun u U => f.word p v u (reader e p u U)

theorem show_cont (D : WilsonData B C) (u : ℕ × ℕ) :
    Continuous (f.showOn v e p u) := by
  let := nz e p u
  exact (f.word_cont D v u).comp (decode_cont _)

theorem show_local (D : WilsonData B C) (d : Length C) (h : f.Inside 0 d.unit) :
    ∀ᶠ u in iterated, Local (d.steps u.2) (f.showOn v e p u) := by
  filter_upwards [inner (f.word_local D v d h e)] with u h
  let := nz e p u
  exact @h (p u.1) (nz e p u)

theorem show_bar (D : WilsonData B C) :
    ∀ᶠ u in iterated, Film.bar (f.showOn v e p) u = f.showOn (D.conjugate ∘ v) e p u := by
  filter_upwards [inner (eventually_all.mpr fun i => D.reality (v i))] with u hu
  funext U
  simp only [Film.bar,showOn,word,star_prod,Function.comp_apply,hu]

theorem show_os (D : WilsonData B C) :
    ∀ᶠ u in iterated, Film.os (f.showOn v e p) u =
      f.turn.showOn (fun i => D.starToken (v i.rev)) e p u := by
  filter_upwards [inner (eventually_all.mpr fun i => D.reflection (v i))] with u hu
  let := nz e p u
  funext U
  simp only [Film.os,showOn,word,star_prod,turn,Track.site_turn,reader,decode_back]
  rw [← Equiv.prod_comp (Fin.revPerm (n:=n))]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (hu i.rev (p u.1) _ _).symm

theorem show_delay (D : WilsonData B C) (d : Length C) :
    Film.delay (f.showOn v e p) d = (f.later d).showOn v e p := by
  funext u U
  let := nz e p u
  simp only [Film.delay,showOn,word,later,Track.site_time,reader,decode_advance]
  exact Finset.prod_congr rfl fun i _ => (D.translate _ _ _ _ _ _).symm

theorem show_slide (D : WilsonData B C) (d : Length C) :
    Film.slide (f.showOn v e p) d = (f.aside d).showOn v e p := by
  funext u U
  let := nz e p u
  simp only [Film.slide,showOn,word,aside,Track.site_space,reader,decode_translate]
  exact Finset.prod_congr rfl fun i _ => (D.translate _ _ _ _ _ _).symm

theorem show_append (k : Frame C m) (h : f.Before k) (w : Fin m → C.Token) :
    (f.append k h).showOn (Fin.append v w) e p = f.showOn v e p * k.showOn w e p := by
  funext u U
  simp only [showOn,word,append,Pi.mul_apply]
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right]

end Frame

/-- Finite linear combinations on the same separated frame. -/
inductive Poly (e : EvenPeriods C) (p : ℕ → ℕ) (f : Frame C n) : Film C p → Prop
  | atom (c : ℂ) (v : Fin n → C.Token) : Poly e p f (Film.scale c (f.showOn v e p))
  | add {A B} : Poly e p f A → Poly e p f B → Poly e p f (A+B)
  | congr {A B : Film C p} : Poly e p f A → (∀ᶠ u in iterated, A u = B u) → Poly e p f B

namespace Poly

variable {f : Frame C n} {k : Frame C m} {A A' : Film C p}

theorem simple (f : Frame C n) (v : Fin n → C.Token) : Poly e p f (f.showOn v e p) :=
  (Poly.atom 1 v).congr (Eventually.of_forall fun _ => funext fun _ => one_mul _)

theorem scale (a : Poly e p f A) (c : ℂ) : Poly e p f (Film.scale c A) := by
  induction a with
  | atom z v =>
    exact (Poly.atom (c*z) v).congr (Eventually.of_forall fun _ => funext fun _ => mul_assoc _ _ _)
  | add _ _ h k =>
    exact (h.add k).congr (Eventually.of_forall fun _ => funext fun _ => (mul_add _ _ _).symm)
  | congr _ eq ih =>
    apply ih.congr
    filter_upwards [eq] with u hu
    funext V
    simp [Film.scale,hu]

theorem bar (D : WilsonData B C) (a : Poly e p f A) : Poly e p f (Film.bar A) := by
  induction a with
  | atom c v =>
    apply (Poly.atom (star c) (D.conjugate ∘ v)).congr
    filter_upwards [f.show_bar (e:=e) (p:=p) v D] with u hu
    funext U
    simp only [Film.scale,← hu,Film.bar,star_mul']
  | add _ _ h k =>
    exact (h.add k).congr (Eventually.of_forall fun _ => funext fun _ => (star_add _ _).symm)
  | congr _ eq ih =>
    apply ih.congr
    filter_upwards [eq] with u hu
    funext V
    simp [Film.bar,hu]

theorem os (D : WilsonData B C) (a : Poly e p f A) : Poly e p f.turn (Film.os A) := by
  induction a with
  | atom c v =>
    apply (Poly.atom (star c) (fun i => D.starToken (v i.rev))).congr
    filter_upwards [f.show_os (e:=e) (p:=p) v D] with u hu
    funext U
    simp only [Film.scale,← hu,Film.os,star_mul']
  | add _ _ h k =>
    exact (h.add k).congr (Eventually.of_forall fun _ => funext fun _ => (star_add _ _).symm)
  | congr _ eq ih =>
    apply ih.congr
    filter_upwards [eq] with u hu
    funext V
    simp [Film.os,hu]

theorem delay (D : WilsonData B C) (a : Poly e p f A) (d : Length C) :
    Poly e p (f.later d) (Film.delay A d) := by
  induction a with
  | atom c v =>
    have h := Poly.atom (e:=e) (p:=p) (f:=f.later d) c v
    rw [← f.show_delay (D:=D) v d] at h
    exact h
  | add _ _ h k => exact h.add k
  | congr _ eq ih =>
    apply ih.congr
    filter_upwards [eq] with u hu
    funext V
    simp [Film.delay,hu]

theorem product (h : f.Before k) (a : Poly e p f A) (b : Poly e p k A') :
    Poly e p (f.append k h) (A*A') := by
  induction a with
  | atom c v =>
    induction b with
    | atom d w =>
      apply (Poly.atom (c*d) (Fin.append v w)).congr
      exact Eventually.of_forall fun u => funext fun U => by
        simp only [Film.scale,Frame.show_append,Pi.mul_apply]
        ring
    | add _ _ ih jh => rw [mul_add]; exact ih.add jh
    | congr _ eq ih =>
      apply ih.congr
      filter_upwards [eq] with u hu
      simp only [Pi.mul_apply,hu]
  | add _ _ ih jh => rw [add_mul]; exact ih.add jh
  | congr _ eq ih =>
    apply ih.congr
    filter_upwards [eq] with u hu
    simp only [Pi.mul_apply,hu]

end Poly
end YMMassGap.Shift.OpenAI.TubeWave
