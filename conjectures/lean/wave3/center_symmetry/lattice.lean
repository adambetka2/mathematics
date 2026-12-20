module
public import ym_mass_gap.strings.loops
@[expose] public section
noncomputable section
namespace Wave3.Center
open YMMassGap

def vertical (t : ℕ) : LinkZ4 := ((0,0,0,t),3)

def line (t : ℕ) : ℕ → ConfigZ4 → SU2
  | 0, _ => 1
  | n+1, U => line t n U * U (vertical (t+n))

def time (l : LinkZ4) : ℤ := l.1.2.2.2

def strip (t N : ℕ) (l : LinkZ4) : Prop :=
  (t:ℤ) ≤ time l ∧ (if l.2 = 3 then time l < (t:ℤ)+N else time l ≤ (t:ℤ)+N)

def interior (t N : ℕ) (l : LinkZ4) : Prop :=
  if l.2 = 3 then (t:ℤ) ≤ time l ∧ time l < (t:ℤ)+N
  else (t:ℤ) < time l ∧ time l < (t:ℤ)+N

def spatial (R : ℕ) (z : SiteZ4) : Prop :=
  |z.1| < (R:ℤ) ∧ |z.2.1| < (R:ℤ) ∧ |z.2.2.1| < (R:ℤ)

def active (t N R : ℕ) (l : LinkZ4) : Prop :=
  interior t N l ∧ spatial R l.1 ∧ spatial R (stepSiteZ4 l.1 l.2)

def Exterior {Y : Type} (t N R : ℕ) (f : ConfigZ4 → Y) : Prop :=
  ∀ U V, (∀ l, ¬active t N R l → U l = V l) → f U = f V

def Local {Y : Type} (t N : ℕ) (f : ConfigZ4 → Y) : Prop :=
  ∀ U V, (∀ l, strip t N l → U l = V l) → f U = f V

end Wave3.Center
