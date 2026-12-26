module

public import Conway99.AxisDiagrams

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

def cyclic : List ℕ := [126,116,120,114,0,0,0]

def blockRows : List ℕ := [124,124,120,0,0,0,0]

def code (a b t : ℕ) := 112 * a + 16 * b + t

def credit (c : List ℕ) (a b t : ℕ) := c.count (code a b t)

def balance (c : List ℕ) (a b k d : ℕ) :=
  credit c a b 0 + credit c a b (2+k) + credit c a b (9+d)

def reverse (c : List ℕ) (a b k d : ℕ) :=
  credit c a b 1 + credit c k b (2+a) + credit c a d (9+b)

def amount (c : List ℕ) (j : ℕ) :=
  (c.filter fun p => Nat.beq (p % 16) j).length

def cost (rs : List ℕ) (b k d : ℕ) : ℕ :=
  let m := entry rs d
  bif Nat.beq k d then 3 else 3 + bit m b + bit m k - size m

def scale (i j : ℕ) := bif Nat.blt j i then 5 else bif Nat.blt i j then 3 else 4

def weighted (rs : List ℕ) (b k d : ℕ) :=
  scale (size (entry rs b)) (size (entry rs d)) * cost rs b k d

def present (rs : List ℕ) (a b : ℕ) := Nat.beq (bit (entry rs b) a) 1

def checks (rs c : List ℕ) (a b : ℕ) : Bool :=
  Nat.blt a 7 && present rs a b &&
    range7.all fun k => !(present rs k b) || Nat.beq k a ||
      range7.all fun d => !(present rs a d) || Nat.beq d b ||
        Nat.ble (balance c a b k d) (weighted rs b k d + reverse c a b k d)

def certified (ds rs c : List ℕ) : Bool :=
  rs == cyclic || rs == blockRows ||
    ((Nat.ble (4 * ds.sum + 3 * amount c 1) (50 + 3 * amount c 0) ||
        (Nat.beq ds.sum 17 && Nat.ble (5 + amount c 1) (amount c 0))) &&
      (c.map (· / 16)).eraseDups.all fun p => checks rs c (p/7) (p%7))

def verify (ds : List ℕ) : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | r :: rs, c :: cs => certified ds r c && verify ds rs cs
  | _, _ => false

def checked (ds : List ℕ) (cs : List (List ℕ)) : Bool :=
  verify ds (labelled ds) cs

end Conway99.Axis
