module

public import SU2U1Separation.Beta1045

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

open SU2Separation

namespace YM3DDecimation

def linkId3D (x y z ax : Nat) : Nat :=
  if ax == 0 then x * 16 + y * 4 + z
  else if ax == 1 then 48 + y * 16 + x * 4 + z
  else 96 + z * 16 + x * 4 + y

def decodeLink3D (lid : Nat) : Nat × Nat × Nat × Nat :=
  let ax := lid / 48
  let r := lid % 48
  let c := r / 16
  let rem := r % 16
  let a := rem / 4
  let b := rem % 4
  if ax == 0 then (c, a, b, 0)
  else if ax == 1 then (a, c, b, 1)
  else (a, b, c, 2)

def isBdryLink3D (lid : Nat) : Bool :=
  let (x, y, z, ax) := decodeLink3D lid
  if ax == 0 then y == 0 || y == 3 || z == 0 || z == 3
  else if ax == 1 then x == 0 || x == 3 || z == 0 || z == 3
  else x == 0 || x == 3 || y == 0 || y == 3

def ownedPlaqs3D : List (Nat × Nat × Nat × Nat) :=
  (List.range 3).flatMap fun x =>
  (List.range 3).flatMap fun y =>
  (List.range 3).flatMap fun z =>
    [ (linkId3D x y z 0, linkId3D (x + 1) y z 1, linkId3D x (y + 1) z 0, linkId3D x y z 1),
      (linkId3D x y z 0, linkId3D (x + 1) y z 2, linkId3D x y (z + 1) 0, linkId3D x y z 2),
      (linkId3D x y z 1, linkId3D x (y + 1) z 2, linkId3D x y (z + 1) 1, linkId3D x y z 2) ]

def linkInPlaq (lid : Nat) (p : Nat × Nat × Nat × Nat) : Bool :=
  lid == p.1 || lid == p.2.1 || lid == p.2.2.1 || lid == p.2.2.2

def linkOwnedPlaqs (lid : Nat) : List Nat :=
  (ownedPlaqs3D.zipIdx).filterMap fun (p, pid) => if linkInPlaq lid p then some pid else none

def staplesForAxis (lid nu : Nat) : List (Nat × Nat × Nat) :=
  let (x, y, z, ax) := decodeLink3D lid
  if nu == ax then []
  else
    let incPlaqs := ownedPlaqs3D.filter (linkInPlaq lid)
    [0, 1].filterMap fun sgn =>
      let cu := if nu == 0 then x else if nu == 1 then y else z
      if (sgn == 0 && cu > 0) || (sgn == 1 && cu < 3) then
        let x2 := if nu == 0 then (if sgn == 0 then x - 1 else x + 1) else x
        let y2 := if nu == 1 then (if sgn == 0 then y - 1 else y + 1) else y
        let z2 := if nu == 2 then (if sgn == 0 then z - 1 else z + 1) else z
        let vx := if ax == 0 then x + 1 else x
        let vy := if ax == 1 then y + 1 else y
        let vz := if ax == 2 then z + 1 else z
        let vx2 := if nu == 0 then (if sgn == 0 then vx - 1 else vx + 1) else vx
        let vy2 := if nu == 1 then (if sgn == 0 then vy - 1 else vy + 1) else vy
        let vz2 := if nu == 2 then (if sgn == 0 then vz - 1 else vz + 1) else vz
        let lu := linkId3D (min x x2) (min y y2) (min z z2) nu
        let lo := linkId3D x2 y2 z2 ax
        let lv := linkId3D (min vx vx2) (min vy vy2) (min vz vz2) nu
        if incPlaqs.any fun p => linkInPlaq lu p && linkInPlaq lo p && linkInPlaq lv p then
          some (lu, lo, lv)
        else none
      else none

def istarBlocks3D (lid : Nat) : List (List Nat) :=
  let (_, _, _, ax) := decodeLink3D lid
  let nus := ([0, 1, 2].filter (· != ax)).map fun nu => (nu, staplesForAxis lid nu)
  let nusAct := nus.filter fun p => p.2.length > 0
  let ordered :=
    match nusAct with
    | [p1, p2] => if p2.2.length > p1.2.length then [p2, p1] else [p1, p2]
    | other => other
  let deg := (ordered.map fun p => p.2.length).foldl (· + ·) 0
  (ordered.zipIdx).flatMap fun (p, idx) =>
    p.2.map fun (lu, lo, lv) =>
      if deg == 1 then [lu, lo, lv]
      else if idx == 0 then [lu, lo]
      else [lv, lo]

def stapleLinks3D (lid : Nat) : List Nat :=
  ([0, 1, 2].flatMap (staplesForAxis lid)).flatMap fun (lu, lo, lv) => [lu, lo, lv]

def geomColP (lid : Nat) : Nat :=
  let (x, y, z, ax) := decodeLink3D lid
  if ax == 0 then (y + z) % 2
  else if ax == 1 then 2 + (x + z) % 2
  else 4 + (x + y) % 2

def geomColK (lid : Nat) : Nat :=
  let (x, y, z, ax) := decodeLink3D lid
  if ax == 0 then
    if x == 1 then 4
    else ((x / 2) * 2 + (y / 2)) % 4
  else if ax == 1 then
    if y == 1 then 4
    else ((y / 2) * 2 + (x / 2)) % 4
  else
    if z == 1 then 4
    else ((z / 2) * 2 + (x / 2)) % 4

def listsOverlap (a b : List Nat) : Bool :=
  a.any fun x => b.contains x

def checkHalfOpen3DGeometry : Bool :=
  ownedPlaqs3D.length == 81 &&
  let allIds := List.range 144
  let lpTable := allIds.map linkOwnedPlaqs
  let degs := lpTable.map List.length
  let isBs := allIds.map isBdryLink3D
  let nInt := (allIds.filter fun i => !isBs[i]!).length
  let n0b := (allIds.filter fun i => isBs[i]! && degs[i]! == 0).length
  let n1 := (allIds.filter fun i => isBs[i]! && degs[i]! == 1).length
  let n2 := (allIds.filter fun i => isBs[i]! && degs[i]! == 2).length
  let n3 := (allIds.filter fun i => isBs[i]! && degs[i]! == 3).length
  let active := allIds.filter fun i => isBs[i]! && degs[i]! > 0
  let blocksOk := active.all fun lid =>
    let deg := degs[lid]!
    let blks := istarBlocks3D lid
    let flat := blks.flatten
    let sizesOk :=
      if deg == 1 then blks.length == 1 && blks.all (fun b => b.length == 3)
      else blks.length == deg && blks.all (fun b => b.length == 2)
    let noSelf := !flat.contains lid
    let bPlaqs := blks.map fun b => b.flatMap fun lk => lpTable[lk]!
    let disj := (bPlaqs.zipIdx).all fun (pi, i) =>
      (bPlaqs.zipIdx).all fun (pj, j) => i >= j || !listsOverlap pi pj
    sizesOk && noSelf && disj
  let colPOk := ownedPlaqs3D.all fun (a, b, c, d) =>
    let ps := [a, b, c, d]
    (ps.zipIdx).all fun (u, i) =>
      (ps.zipIdx).all fun (w, j) => i >= j || geomColP u != geomColP w
  nInt == 36 && n0b == 9 && n1 == 54 && n2 == 9 && n3 == 36 && active.length == 99 &&
  blocksOk && colPOk

theorem halfOpen3D_geometry_cert : checkHalfOpen3DGeometry = true := by decide

def ownedLinkDeg3D (x y z : Nat) : Nat :=
  let outDeg := if x < 3 && y < 3 && z < 3 then 3 else 0
  let inX := if x > 0 && x <= 3 && y < 3 && z < 3 then 1 else 0
  let inY := if y > 0 && y <= 3 && x < 3 && z < 3 then 1 else 0
  let inZ := if z > 0 && z <= 3 && x < 3 && y < 3 then 1 else 0
  outDeg + inX + inY + inZ

def checkLayer2HalfOpenVertexDeg : Bool :=
  let sumDeg :=
    ((List.range 4).flatMap fun x =>
     (List.range 4).flatMap fun y =>
     (List.range 4).map fun z => ownedLinkDeg3D x y z).foldl (· + ·) 0
  let allOk :=
    (List.range 4).all fun x =>
    (List.range 4).all fun y =>
    (List.range 4).all fun z =>
      let d := ownedLinkDeg3D x y z
      let n3 := (if x == 3 then 1 else 0) + (if y == 3 then 1 else 0) + (if z == 3 then 1 else 0)
      let n0 := (if x == 0 then 1 else 0) + (if y == 0 then 1 else 0) + (if z == 0 then 1 else 0)
      if n3 >= 2 then d == 0
      else if n3 == 1 then d == 1
      else d == 6 - n0
  sumDeg == 162 && allOk

theorem halfOpen3D_layer2_vertex_cert : checkLayer2HalfOpenVertexDeg = true := by decide

def skel2DVerts : List (Nat × Nat × Nat) :=
  ((List.range 3).flatMap fun x =>
   (List.range 3).flatMap fun y =>
   (List.range 3).map fun z => (x, y, z)).filter fun (x, y, z) => x == 0 || y == 0 || z == 0

def skel2DKv (v : Nat × Nat × Nat) : Nat :=
  (if v.1 == 0 then 1 else 0) + (if v.2.1 == 0 then 1 else 0) + (if v.2.2 == 0 then 1 else 0)

def skel2DOrbit (ku kv : Nat) : Fin 6 :=
  if ku == 1 && kv == 1 then 0
  else if ku == 1 && kv == 2 then 1
  else if ku == 2 && kv == 1 then 2
  else if ku == 2 && kv == 2 then 3
  else if ku == 2 && kv == 3 then 4
  else 5

def skel2DOrbitSOwn : Fin 6 → Nat
  | 0 => 5
  | 1 => 4
  | 2 => 5
  | 3 => 4
  | 4 => 3
  | 5 => 4

def skel2DQuotMat : Fin 6 → Fin 6 → Nat
  | 0, 0 => 1 | 0, 1 => 2 | 0, _ => 0
  | 1, 2 => 3 | 1, 3 => 1 | 1, 4 => 1 | 1, _ => 0
  | 2, 0 => 2 | 2, 1 => 1 | 2, _ => 0
  | 3, 2 => 4 | 3, 4 => 1 | 3, _ => 0
  | 4, 5 => 5 | 4, _ => 0
  | 5, 2 => 4 | 5, 3 => 1 | 5, _ => 0

def skel2DDirEdges : List ((Nat × Nat × Nat) × (Nat × Nat × Nat)) :=
  skel2DVerts.flatMap fun (x, y, z) =>
    [ ((x + 1) % 3, y, z), ((x + 2) % 3, y, z),
      (x, (y + 1) % 3, z), (x, (y + 2) % 3, z),
      (x, y, (z + 1) % 3), (x, y, (z + 2) % 3) ].filterMap fun w =>
        if w.1 == 0 || w.2.1 == 0 || w.2.2 == 0 then some ((x, y, z), w) else none

def checkSkel2DEquitableQuotient : Bool :=
  skel2DVerts.length == 19 &&
  skel2DDirEdges.length == 90 &&
  skel2DDirEdges.all fun (u1, v1) =>
    let ku := skel2DKv u1
    let kv := skel2DKv v1
    let validOrb := (ku == 1 && kv == 1) || (ku == 1 && kv == 2) || (ku == 2 && kv == 1) ||
                    (ku == 2 && kv == 2) || (ku == 2 && kv == 3) || (ku == 3 && kv == 2)
    let o1 := skel2DOrbit ku kv
    let sOwnOk := 6 - kv == skel2DOrbitSOwn o1
    let nexts := skel2DDirEdges.filter fun (u2, v2) => u2 == v1 && v2 != u1
    let quotOk := ([0, 1, 2, 3, 4, 5] : List (Fin 6)).all fun fk =>
      let cnt := (nexts.filter fun (u2, v2) =>
        skel2DOrbit (skel2DKv u2) (skel2DKv v2) == fk).length
      cnt == skel2DQuotMat o1 fk
    validOrb && sOwnOk && quotOk

theorem skel2D_equitable_quotient_cert : checkSkel2DEquitableQuotient = true := by decide

abbrev Box3DVert (L : ℕ) := Fin L × Fin L × Fin L

def box3DParity {L : ℕ} (v : Box3DVert L) : Bool :=
  (v.1.val + v.2.1.val + v.2.2.val) % 2 == 0

def box3DAdj {L : ℕ} (u v : Box3DVert L) : Prop :=
  (u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2 ∨
  u.1 = v.1 ∧ (u.2.1.val + 1 = v.2.1.val ∨ v.2.1.val + 1 = u.2.1.val) ∧ u.2.2 = v.2.2 ∨
  u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ (u.2.2.val + 1 = v.2.2.val ∨ v.2.2.val + 1 = u.2.2.val)

def box3DBdryCount {L : ℕ} (v : Box3DVert L) : ℕ :=
  (if v.1.val = 0 ∨ v.1.val + 1 = L then 1 else 0) +
  (if v.2.1.val = 0 ∨ v.2.1.val + 1 = L then 1 else 0) +
  (if v.2.2.val = 0 ∨ v.2.2.val + 1 = L then 1 else 0)

theorem box3D_K4_free (L : ℕ) (v : Box3DVert L) : box3DBdryCount v ≤ 3 := by
  unfold box3DBdryCount
  split_ifs <;> omega

theorem box3D_isBipartite (L : ℕ) : IsBipartite (box3DAdj (L := L)) (box3DParity (L := L)) := by
  intro u v hadj
  unfold box3DParity
  have hneq : ∀ a b : ℕ, (a + 1 = b ∨ b + 1 = a) → ((a % 2 == 0) ≠ (b % 2 == 0)) := by
    intro a b hab heq
    have hiff : a % 2 = 0 ↔ b % 2 = 0 := by
      simpa [beq_iff_eq] using congrArg (fun x => x = true) heq
    omega
  rcases hadj with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h2, h3]; exact hneq _ _ (by omega)
  · rw [h1, h3]; exact hneq _ _ (by omega)
  · rw [h1, h2]; exact hneq _ _ (by omega)

theorem box3D_bfs_zero_chords (L : ℕ) :
    (∀ v : Box3DVert L, box3DBdryCount v ≤ 3) ∧
    IsBipartite (box3DAdj (L := L)) (box3DParity (L := L)) ∧
    (∀ (edgeH T : Box3DVert L → Box3DVert L → Prop) (lt : Box3DVert L → Box3DVert L → Prop)
       (r w₁ : Box3DVert L) (dist : Box3DVert L → ℕ),
      IsLexBFSTree box3DAdj edgeH T box3DParity lt r dist →
      edgeH r w₁ →
      (∀ w', dist w' = 1 → w' = w₁ ∨ lt w₁ w') →
      (∀ w, edgeH r w → T r w) ∧ (∀ x, edgeH w₁ x → T w₁ x)) ∧
    (∀ (edgeH T : Box3DVert L → Box3DVert L → Prop) (u₀ v₀ : Box3DVert L) (dist : Box3DVert L → ℕ),
      IsTwoSourceBFSTree box3DAdj edgeH T u₀ v₀ dist →
      (∀ w, edgeH u₀ w → T u₀ w) ∧ (∀ w, edgeH v₀ w → T v₀ w)) := by
  have hbip := box3D_isBipartite L
  refine ⟨box3D_K4_free L, hbip, ?_, ?_⟩
  · intro edgeH T lt r w₁ dist hbfs hrw1 hmin
    exact ⟨fun w hw => bfs_zero_root_chord hbip hbfs hw,
           fun x hx => bfs_zero_first_child_chord hbip hbfs hrw1 hmin hx⟩
  · intro edgeH T u₀ v₀ dist h2
    have h := bfs_two_source_zero_endpoint_chord hbip h2
    exact ⟨h.2.1, h.2.2⟩

end YM3DDecimation
