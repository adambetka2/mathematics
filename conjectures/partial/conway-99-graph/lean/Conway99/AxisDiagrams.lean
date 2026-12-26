module

public import Mathlib.Data.Finset.Card

@[expose] public section
set_option autoImplicit false

namespace Conway99.Axis

def range7 : List ℕ := [0,1,2,3,4,5,6]

def bit (m i : ℕ) := Nat.land 1 (Nat.shiftRight m i)

def size (m : ℕ) : ℕ :=
  bit m 0 + bit m 1 + bit m 2 + bit m 3 + bit m 4 + bit m 5 + bit m 6

def column : List ℕ → ℕ → ℕ
  | [], _ => 0
  | m :: ms, i => bit m i + 2 * column ms i

def choices (i d : ℕ) : List ℕ :=
  (List.range 128).filter fun m => Nat.beq (size m) d && Nat.beq (bit m i) 0

def options (i d : ℕ) : List ℕ :=
  match d with
  | 0 => [0]
  | 1 => choices i 1
  | 2 => choices i 2
  | 3 =>
    match i with
    | 0 => [14,22,26,28,38,42,44,50,52,56,70,74,76,82,84,88,98,100,104,112]
    | 1 => [13,21,25,28,37,41,44,49,52,56,69,73,76,81,84,88,97,100,104,112]
    | 2 => [11,19,25,26,35,41,42,49,50,56,67,73,74,81,82,88,97,98,104,112]
    | 3 => [7,19,21,22,35,37,38,49,50,52,67,69,70,81,82,84,97,98,100,112]
    | 4 => [7,11,13,14,35,37,38,41,42,44,67,69,70,73,74,76,97,98,100,104]
    | 5 => [7,11,13,14,19,21,22,25,26,28,67,69,70,73,74,76,81,82,84,88]
    | 6 => [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56]
    | _ => []
  | 4 =>
    match i with
    | 0 => [30,46,54,58,60,78,86,90,92,102,106,108,114,116,120]
    | 1 => [29,45,53,57,60,77,85,89,92,101,105,108,113,116,120]
    | 2 => [27,43,51,57,58,75,83,89,90,99,105,106,113,114,120]
    | 3 => [23,39,51,53,54,71,83,85,86,99,101,102,113,114,116]
    | 4 => [15,39,43,45,46,71,75,77,78,99,101,102,105,106,108]
    | 5 => [15,23,27,29,30,71,75,77,78,83,85,86,89,90,92]
    | 6 => [15,23,27,29,30,39,43,45,46,51,53,54,57,58,60]
    | _ => []
  | 5 =>
    match i with
    | 0 => [62,94,110,118,122,124]
    | 1 => [61,93,109,117,121,124]
    | 2 => [59,91,107,115,121,122]
    | 3 => [55,87,103,115,117,118]
    | 4 => [47,79,103,107,109,110]
    | 5 => [31,79,87,91,93,94]
    | 6 => [31,47,55,59,61,62]
    | _ => []
  | 6 =>
    match i with
    | 0 => [126]
    | 1 => [125]
    | 2 => [123]
    | 3 => [119]
    | 4 => [111]
    | 5 => [95]
    | 6 => [63]
    | _ => []
  | _ => []

def degreeLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | l + 1, n => [0,2,3,4,5,6].flatMap fun d =>
      bif Nat.ble d n then (degreeLists l d).map (d :: ·) else []

def casesByDegree : List (List ℕ) :=
  (degreeLists 7 6).filter fun ds =>
    Nat.ble 13 ds.sum && Nat.ble ds.sum 21 && (Nat.beq ds.sum 21 || !(ds.contains 2))

def entry (l : List ℕ) (n : ℕ) : ℕ := l[n]?.getD 0

def canonical (ds rs : List ℕ) (i m : ℕ) : Bool :=
  [1,2,3,4,5].all fun j =>
    !(Nat.blt i j && Nat.blt (bit m j) (bit m (j+1)) &&
      Nat.beq (entry ds j) (entry ds (j+1)) && Nat.beq (column rs j) (column rs (j+1)))

def admissible (rs : List ℕ) : Bool :=
  range7.all fun i => !(Nat.beq (size (column rs i)) 1)

def diagrams (ds : List ℕ) : List ℕ → List ℕ → List (List ℕ)
  | [], rs => bif admissible rs then [rs] else []
  | d :: rest, rs =>
      let i := rs.length
      let avoid := column rs i
      (options i d).flatMap fun m =>
        bif Nat.beq (Nat.land m avoid) 0 && canonical ds rs i m then
          diagrams ds rest (rs ++ [m])
        else []

def labelled (ds : List ℕ) := diagrams ds ds []

end Conway99.Axis
