module

public import ym_mass_gap.holonomy.flat

/-! A flat lattice connection with one chosen initial value is a potential
on the sites and a homomorphism on the period lattice. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace YMMassGap.Holonomy
open Function
variable {W A : Type} [AddCommGroup W] [AddCommGroup A]
    {p : Cover →+ W} {s : W → Cover} (hs : RightInverse s p)

def wrap (hs : RightInverse s p) (z : Cover) : p.ker :=
  ⟨z - s (p z), by rw [AddMonoidHom.mem_ker, map_sub, hs, sub_self]⟩

abbrev Data (p : Cover →+ W) (A : Type) [AddCommGroup A] := (W → A) × Period p A

def potential (d : Data p A) (z : Cover) := d.1 (p z) + d.2 (wrap hs z)

theorem atSite (d : Data p A) (x : W) : potential hs d (s x) = d.1 x := by
  have h : wrap hs (s x) = 0 := Subtype.ext (by simp [wrap,hs x])
  simp [potential, h, hs x]

theorem translate (d : Data p A) (z : Cover) (k : p.ker) :
    potential hs d (z + k.val) = potential hs d z + d.2 k := by
  have hp : p (z + k.val) = p z := by rw [map_add, k.property, add_zero]
  have hw : wrap hs (z+k.val) = wrap hs z + k := by
    apply Subtype.ext
    change z + k.val - s (p (z + k.val)) = z - s (p z) + k.val
    rw [hp]
    abel
  unfold potential
  rw [hp, hw, map_add, add_assoc]

theorem recover : Injective (potential hs (A:=A)) := by
  intro d d' eq
  apply Prod.ext
  · funext x
    rw [← atSite hs, ← atSite hs d', eq]
  · apply LinearMap.ext
    intro k
    exact add_left_cancel ((translate hs d 0 k).symm.trans (by rw [eq, translate]))

def field (d : Data p A) : Links W A :=
  fun x i => potential hs d (s x + e i) - potential hs d (s x)

theorem gradient (d : Data p A) (z : Cover) (i : Axis) :
    potential hs d (z + e i) = potential hs d z + field hs d (p z) i := by
  have decomp : s (p z) + (wrap hs z).val = z := by
    change s (p z) + (z - s (p z)) = z
    abel
  have w := translate hs d (s (p z)) (wrap hs z)
  have w' := translate hs d (s (p z) + e i) (wrap hs z)
  rw [decomp] at w
  rw [add_right_comm, decomp] at w'
  rw [w, w', field]
  abel

theorem closed (d : Data p A) : Flat p (field hs d) := by
  intro x i j
  have h := congrArg (potential hs d) (add_right_comm (s x) (e i) (e j))
  rw [gradient,gradient,gradient,gradient, map_add, map_add, hs x, add_assoc, add_assoc] at h
  exact add_left_cancel h

/-- Translation along a period changes a primitive by a constant. -/
theorem period_map {u : Links W A} {F : Cover → A}
    (h : ∀ z i, F (z+e i) = F z + u (p z) i) :
    ∃ c : Period p A, ∀ z (k : p.ker), F (z + k.val) = F z + c k := by
  have eq (z : Cover) (k : p.ker) : F (z+k.val) - F z = F k.val - F 0 := by
    have d := steps (f:=fun y => F (y+k.val)-F y) (by
      intro y i
      rw [add_right_comm, h, h, map_add, k.property, add_zero]
      abel) z
    simpa only [zero_add] using d
  let c : p.ker →+ A :=
    { toFun := fun k => F k.val - F 0
      map_zero' := by simp
      map_add' := by
        intro a b
        change F (a.val+b.val) - F 0 = _
        rw [← eq a.val b]
        abel }
  refine ⟨c.toIntLinearMap, fun z k => ?_⟩
  change F (z + k.val) = F z + (F k.val - F 0)
  rw [← eq z k]
  abel

def pack (d : Data p A) : {u : Links W A // Flat p u} × A :=
  (⟨field hs d, closed hs d⟩, potential hs d 0)

theorem pack_bijective : Bijective (pack hs (A:=A)) := by
  constructor
  · intro d d' eq
    have hu : field hs d = field hs d' := congrArg (fun x => x.1.val) eq
    have hz : potential hs d 0 = potential hs d' 0 := congrArg Prod.snd eq
    apply recover hs
    funext z
    have v := steps (f:= fun x => potential hs d x - potential hs d' x) (by
      intro x i
      rw [gradient, gradient, hu]
      abel) z
    exact sub_eq_zero.mp (v.trans (sub_eq_zero.mpr hz))
  · rintro ⟨⟨u,hu⟩,a⟩
    obtain ⟨F, hF, h⟩ := hu.develop a
    obtain ⟨c,hc⟩ := period_map h
    let d : Data p A := (fun x => F (s x), c)
    have hd : potential hs d = F := by
      funext z
      change F (s (p z)) + c (wrap hs z) = F z
      rw [← hc]
      congr 1
      change s (p z) + (z - s (p z)) = z
      abel
    refine ⟨d, Prod.ext (Subtype.ext ?_) ?_⟩
    · change field hs d = u
      funext x i
      rw [field, hd, h, hs x]
      abel
    · change potential hs d 0 = a
      rw [hd,hF]

/-- Every periodic lattice, including skew periods. The factor |A| on
the left fixes the additive constant of the primitive. -/
theorem flat_card [Finite W] [Finite A] (hp : Surjective p) :
    Nat.card {u : Links W A // Flat p u} * Nat.card A =
      Nat.card A ^ Nat.card W * Nat.card A ^ 4 := by
  obtain ⟨sec,hsec⟩ := hp.hasRightInverse
  obtain ⟨eP⟩ := fourPeriods (A:=A) p
  let eqv := Equiv.ofBijective (pack hsec (A:=A)) (pack_bijective hsec)
  have h := Nat.card_congr (((Equiv.refl (W → A)).prodCongr eP).trans eqv)
  rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun] at h
  simpa [Axis] using h.symm

end YMMassGap.Holonomy
