module

public import Gromov.Physics.Antipodal.Prism

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace Gromov.Physics.Antipodal

abbrev Chain (X : Type) := Form X →+ Bit
variable {X Y : Type}

def vertex (x : X) : Chain X := AddMonoidHom.mk' (fun c : Form X => c [x]) (by intros; rfl)

def Carried (z : Chain X) (Q : List X → Prop) : Prop :=
  ∀ c b : Form X, (∀ l, Q l → c l = b l) → z c = z b

def Cycle (z : Chain X) : Prop := ∀ c, z (d c) = 0

def Joins (z : Chain X) (R : List Y → Prop) (g h : X → Y) : Prop :=
  ∃ a : Chain Y, Carried a R ∧ ∀ c, a (d c) = z (pull g c) + z (pull h c)

variable {z : Chain X} {Q : List X → Prop} {R : List Y → Prop} {g h k : X → Y}

theorem Joins.refl (z : Chain X) (R : List Y → Prop) (g : X → Y) : Joins z R g g :=
  ⟨0,fun _ _ _ => rfl,fun _ => (twice _).symm⟩

theorem Joins.trans (hg : Joins z R g h) (hh : Joins z R h k) : Joins z R g k := by
  obtain ⟨a,ha,ha'⟩ := hg
  obtain ⟨b,hb,hb'⟩ := hh
  refine ⟨a+b,fun c e he => congrArg₂ (·+·) (ha _ _ he) (hb _ _ he),fun c => ?_⟩
  rw [AddMonoidHom.add_apply,ha',hb',← add_assoc,add_assoc _ (z (pull h c)) (z (pull h c)),
    twice,add_zero]

theorem step (hc : Carried z Q) (hz : Cycle z)
    (he : ∀ l, Q l → ∀ k : List Y, (∀ y ∈ k, ∃ x ∈ l, y = g x ∨ y = h x) → R k) :
    Joins z R g h := by
  let a := AddMonoidHom.mk' (fun c : Form Y => z (prism g h c))
    (fun c b => by rw [prism_add,map_add])
  refine ⟨a,fun c b hb => hc _ _ (fun l hl =>
    prism_agree g h fun k hk => hb k (he l hl k hk)),fun c => ?_⟩
  have hh := congrArg (fun u => z u) (prism_law g h c)
  rw [map_add,map_add,hz,add_zero] at hh
  exact hh

def both [Neg X] (z : Chain X) : Chain X :=
  AddMonoidHom.mk' (fun c : Form X => z (c + pull Neg.neg c)) (fun c b => by
    change z (c + b + (pull Neg.neg c + pull Neg.neg b)) = _
    rw [add_add_add_comm,map_add])

theorem both_apply [Neg X] (z : Chain X) (c : Form X) : both z c = z c + z (pull Neg.neg c) :=
  map_add z _ _

theorem both_carried [Neg X] (hc : Carried z Q) (hq : ∀ l, Q l → Q (l.map Neg.neg)) :
    Carried (both z) Q := by
  intro c b hb
  rw [both_apply,both_apply]
  exact congrArg₂ (·+·) (hc c b hb) (hc _ _ fun l hl => hb _ (hq l hl))

theorem both_const [Neg X] (z : Chain X) (y : Y) (c : Form Y) :
    both z (pull (fun _ => y) c) = 0 := by
  have he : pull Neg.neg (pull (fun _ : X => y) c) = pull (fun _ : X => y) c := by
    funext l
    simp only [pull,List.map_map]; rfl
  rw [both_apply,he,twice]

theorem both_cycle [InvolutiveNeg X] {z a : Chain X} (ha : ∀ c, a (d c) = both z c) :
    Cycle (both a) := by
  intro c
  have he : pull Neg.neg (pull Neg.neg c) = c := by
    funext l
    simp [pull,List.map_map]
  rw [both_apply,← d_pull,ha,ha,both_apply,both_apply,he,add_comm (z (pull _ _)),twice]

end Gromov.Physics.Antipodal
