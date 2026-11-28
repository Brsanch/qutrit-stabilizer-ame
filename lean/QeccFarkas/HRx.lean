import QeccFarkas.Core
import QeccFarkas.Krawtchouk

/-!
# Pure Lean 4 Formalization of the Qutrit `S_0`-Enhanced `H × R_X(u)` LP (`u ∈ {1, 2, 3, 4}`)

Eliminates the Python-encoder TCB gap for all 27 `S_0`-enhanced `H × R_X(u)`
Farkas certificates (`Cert02`–`Cert28`).

Directly from the cyclotomic `Z[ω_3]` polynomial expansion of the single-qutrit
`R_X` MacWilliams/shadow linear forms (`f_0, f_1, f_2, f_l1, f_l2`) and the
exact `H_t` Krawtchouk/shadow matrices from `QeccFarkas.Krawtchouk`, we compute
`computeHRxSystem u` for `u ∈ {1, 2, 3, 4}` in pure Lean 4 core (zero Mathlib,
zero `native_decide`, zero `sorry`) and verify `computeHRxSystem u = sysULit`
once per `u` via kernel `decide`.
-/

namespace QeccFarkas.HRx

open QeccFarkas
open QeccFarkas.Krawtchouk

/-- Exact cyclotomic integer `a + b * ω_3` (`ω_3^2 = -1 - ω_3`). -/
structure Cyc3 where
  a : Int
  b : Int
  deriving BEq, DecidableEq, Repr

def cycAdd (x y : Cyc3) : Cyc3 := ⟨x.a + y.a, x.b + y.b⟩
def cycMul (x y : Cyc3) : Cyc3 :=
  let ac := x.a * y.a
  let bd := x.b * y.b
  let adbc := x.a * y.b + x.b * y.a
  ⟨ac - bd, adbc - bd⟩
def cycScale (c : Int) (x : Cyc3) : Cyc3 := ⟨c * x.a, c * x.b⟩
def cycIsZero (x : Cyc3) : Bool := x.a == 0 && x.b == 0

/-- 5-tuple composition `(j0, j1, j2, l1, l2)` with sum `u`. -/
abbrev Comp := Nat × Nat × Nat × Nat × Nat

def compLt (x y : Comp) : Bool :=
  let (a0, a1, a2, a3, a4) := x
  let (b0, b1, b2, b3, b4) := y
  if a0 != b0 then a0 < b0
  else if a1 != b1 then a1 < b1
  else if a2 != b2 then a2 < b2
  else if a3 != b3 then a3 < b3
  else a4 < b4

def compAdd (x y : Comp) : Comp :=
  let (a0, a1, a2, a3, a4) := x
  let (b0, b1, b2, b3, b4) := y
  (a0 + b0, a1 + b1, a2 + b2, a3 + b3, a4 + b4)

/-- Sorted association list for 5-variable `Z[ω_3]` polynomials. -/
abbrev Poly5 := List (Comp × Cyc3)

def poly5Insert (k : Comp) (v : Cyc3) : Poly5 → Poly5
  | [] => if cycIsZero v then [] else [(k, v)]
  | (k', v') :: rest =>
    if k == k' then
      let s := cycAdd v' v
      if cycIsZero s then rest else (k', s) :: rest
    else if compLt k k' then
      if cycIsZero v then (k', v') :: rest else (k, v) :: (k', v') :: rest
    else
      (k', v') :: poly5Insert k v rest

def poly5Merge (p q : Poly5) : Poly5 :=
  q.foldl (fun acc (k, v) => poly5Insert k v acc) p

def poly5Mul (p q : Poly5) : Poly5 :=
  p.foldl (fun acc (k1, v1) =>
    q.foldl (fun acc2 (k2, v2) =>
      poly5Insert (compAdd k1 k2) (cycMul v1 v2) acc2) acc) []

def poly5Pow (base : Poly5) : Nat → Poly5
  | 0 => [((0, 0, 0, 0, 0), ⟨1, 0⟩)]
  | e + 1 => poly5Mul base (poly5Pow base e)

def poly5Lookup (k : Comp) : Poly5 → Cyc3
  | [] => ⟨0, 0⟩
  | (k', v') :: rest => if k == k' then v' else poly5Lookup k rest

/-- Insert `c` into a sorted deduplicated list of `Comp`. -/
def insertSortedUnique (c : Comp) : List Comp → List Comp
  | [] => [c]
  | x :: xs =>
    if c == x then x :: xs
    else if compLt c x then c :: x :: xs
    else x :: insertSortedUnique c xs

/-- All 5-tuple compositions `(j0, j1, j2, l1, l2)` summing to `u`. -/
def rxCompositions (u : Nat) : List Comp :=
  (List.range (u + 1)).flatMap fun j0 =>
    (List.range (u - j0 + 1)).flatMap fun j1 =>
      (List.range (u - j0 - j1 + 1)).flatMap fun j2 =>
        (List.range (u - j0 - j1 - j2 + 1)).map fun l1 =>
          let l2 := u - j0 - j1 - j2 - l1
          (j0, j1, j2, l1, l2)

/-- Orbit of `(j0, j1, j2, l1, l2)` under `⟨g⟩` (cyclic shifts of `j0,j1,j2`) and conjugation. -/
def rxOrbit (c : Comp) : List Comp :=
  let (j0, j1, j2, l1, l2) := c
  let pts : List Comp := [
    (j0, j1, j2, l1, l2),
    (j2, j0, j1, l1, l2),
    (j1, j2, j0, l1, l2),
    (j0, j2, j1, l2, l1),
    (j1, j0, j2, l2, l1),
    (j2, j1, j0, l2, l1)
  ]
  pts.foldl (fun acc p => insertSortedUnique p acc) []

def dedupPreserveOrder [BEq α] (xs : List α) : List α :=
  (xs.foldl (fun acc x => if acc.contains x then acc else x :: acc) []).reverse

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

def chooseNat (n k : Nat) : Nat :=
  if k > n then 0 else factNat n / (factNat k * factNat (n - k))

def rxCellSize (c : Comp) (u : Nat) : Nat :=
  let (j0, j1, j2, l1, l2) := c
  let multinom := factNat u / (factNat j0 * factNat j1 * factNat j2 * factNat l1 * factNat l2)
  multinom * (3 ^ (l1 + l2))

/-- Precomputed exact integer `U`-side `R_X(u)` data (`uSh2u = 2^u * U_sh`). -/
structure HRxData where
  commOrbits : List (List Comp)
  allOrbits : List (List Comp)
  uMw : List (List Int)
  uSh2u : List (List Int)
  deriving BEq, DecidableEq, Repr

/-- Compute the exact `R_X(u)` orbits and integer transform matrices directly from the
    single-qutrit cyclotomic `Z[ω_3]` linear forms (`uSh2u = 2^u * U_sh`). -/
def computeHRxSystem (u : Nat) : HRxData :=
  let k0 : Comp := (1, 0, 0, 0, 0)
  let k1 : Comp := (0, 1, 0, 0, 0)
  let k2 : Comp := (0, 0, 1, 0, 0)
  let k3 : Comp := (0, 0, 0, 1, 0)
  let k4 : Comp := (0, 0, 0, 0, 1)
  let mkLin (ts : List (Comp × Cyc3)) : Poly5 :=
    ts.foldl (fun acc (k, v) => poly5Insert k v acc) []
  let f0 := mkLin [(k0, ⟨1, 0⟩), (k1, ⟨1, 0⟩), (k2, ⟨1, 0⟩), (k3, ⟨3, 0⟩), (k4, ⟨3, 0⟩)]
  let f1 := mkLin [(k0, ⟨1, 0⟩), (k1, ⟨1, 0⟩), (k2, ⟨1, 0⟩), (k3, ⟨0, 3⟩), (k4, ⟨-3, -3⟩)]
  let f2 := mkLin [(k0, ⟨1, 0⟩), (k1, ⟨1, 0⟩), (k2, ⟨1, 0⟩), (k3, ⟨-3, -3⟩), (k4, ⟨0, 3⟩)]
  let fl1 := mkLin [(k0, ⟨1, 0⟩), (k1, ⟨-1, -1⟩), (k2, ⟨0, 1⟩)]
  let fl2 := mkLin [(k0, ⟨1, 0⟩), (k1, ⟨0, 1⟩), (k2, ⟨-1, -1⟩)]
  let pf0 := (List.range (u + 1)).map (poly5Pow f0)
  let pf1 := (List.range (u + 1)).map (poly5Pow f1)
  let pf2 := (List.range (u + 1)).map (poly5Pow f2)
  let pfl1 := (List.range (u + 1)).map (poly5Pow fl1)
  let pfl2 := (List.range (u + 1)).map (poly5Pow fl2)
  let allOrbs := dedupPreserveOrder ((rxCompositions u).map rxOrbit)
  let commOrbs := allOrbs.filter fun orb =>
    match orb with
    | (_, _, _, l1, l2) :: _ => l1 % 3 == l2 % 3
    | [] => false
  -- Compute per-input-orbit summed polynomials (skip identity factor when exponent == 0)
  let mulIf (p : Poly5) (pows : List Poly5) (e : Nat) : Poly5 :=
    if e == 0 then p else poly5Mul p (pows.getD e [])
  let inPolys : List (Poly5 × Poly5) := commOrbs.map fun inOrb =>
    inOrb.foldl (fun (accMw, accSh) (j0, j1, j2, l1, l2) =>
      let p := mulIf (pf0.getD j0 []) pf1 j1
      let p := mulIf p pf2 j2
      let p := mulIf p pfl1 l1
      let p := mulIf p pfl2 l2
      -- 2^u * (-1/2)^{u - j0} = (-1)^{u - j0} * 2^{j0}
      let sign : Int := if (u - j0) % 2 == 0 then 1 else -1
      let shInt : Int := sign * ((2 : Int) ^ j0)
      let pSh : Poly5 := p.map fun (mon, val) => (mon, cycScale shInt val)
      (poly5Merge accMw p, poly5Merge accSh pSh)) ([], [])
  let uMw : List (List Int) := allOrbs.map fun outOrb =>
    let rep := outOrb.headD (0, 0, 0, 0, 0)
    inPolys.map fun (pMw, _) => (poly5Lookup rep pMw).a
  let uSh2u : List (List Int) := allOrbs.map fun outOrb =>
    let rep := outOrb.headD (0, 0, 0, 0, 0)
    inPolys.map fun (_, pSh) => (poly5Lookup rep pSh).a
  { commOrbits := commOrbs, allOrbits := allOrbs, uMw := uMw, uSh2u := uSh2u }

def findIndexOf [BEq α] (x : α) (xs : List α) : Option Nat :=
  let rec go (i : Nat) : List α → Option Nat
    | [] => none
    | y :: ys => if x == y then some i else go (i + 1) ys
  go 0 xs

/-- Exact `D = 3^{n-k} * 2^n`-cleared integer LP for the `S_0`-enhanced `H × R_X(u)` system. -/
def buildS0HRxLP (sys : HRxData) (n k d u rT : Nat)
    (minAS0Lb : Option (Nat × Int))
    (fixedAS0 : Option (List Int))
    (addS0Cuts : Bool) :
    List (List Int × Int) × List (List Int × Int) :=
  let t := n - u
  let nComm := sys.commOrbits.length
  let nVars := (t + 1) * nComm
  let dPow2n : Int := (2 : Int) ^ n
  let dPow2u : Int := (2 : Int) ^ u
  let dPow3nk : Int := (3 : Int) ^ (n - k)
  let dPow3rT : Int := (3 : Int) ^ rT
  let dPow3diff : Int := (3 : Int) ^ (n - k - rT)
  let D : Int := dPow3nk * dPow2n
  let originOrb := rxOrbit (u, 0, 0, 0, 0)
  let origC := (findIndexOf originOrb sys.commOrbits).getD 0
  let origAll := (findIndexOf originOrb sys.allOrbits).getD 0
  let vidx (i cIdx : Nat) : Nat := i * nComm + cIdx
  -- 1. Origin == 1
  let eq1 : List Int × Int := (unitRow nVars (vidx 0 origC) D, D)
  -- 2. Total sum == 3^{n-k}
  let row2 : List Int :=
    (List.range (t + 1)).flatMap fun _ =>
      sys.commOrbits.map fun orb => (orb.length : Int) * D
  let eq2 : List Int × Int := (row2, D * dPow3nk)
  -- 3. Zero below minimum stabilizer weight u
  let eq3 : List (List Int × Int) :=
    (List.range (t + 1)).flatMap fun i =>
      (List.range nComm).flatMap fun cIdx =>
        let orb := sys.commOrbits.getD cIdx []
        if orb.any (fun (j0, _, _, _, _) => 0 < i + (u - j0) && i + (u - j0) < u) then
          [(unitRow nVars (vidx i cIdx) D, 0)]
        else []
  -- 4. Exact |S_0| = 3^{r_T}
  let row4 : List Int :=
    (List.range (t + 1)).flatMap fun _ =>
      (List.range nComm).map fun cIdx => if cIdx == origC then D else 0
  let eq4 : List Int × Int := (row4, D * dPow3rT)
  -- 4b. Uniform coset counts when n - k - 1 - r_T == 2u - 2 (i.e. rT + 2u == n - k + 1)
  let eq4b : List (List Int × Int) :=
    if rT + 2 * u == n - k + 1 then
      (List.range nComm).map fun cIdx =>
        let orb := sys.commOrbits.getD cIdx []
        let cs : Int := (rxCellSize (orb.headD (0, 0, 0, 0, 0)) u : Int)
        let r : List Int :=
          (List.range (t + 1)).flatMap fun _ =>
            (List.range nComm).map fun c2 => if c2 == cIdx then D else 0
        (r, D * cs * dPow3rT)
    else []
  -- Optional lower bound A_{S0}[w] >= lb (i.e. -A_{S0}[w] <= -lb)
  let ubMinAS0 : List (List Int × Int) :=
    match minAS0Lb with
    | none => []
    | some (wLb, valLb) => [(unitRow nVars (vidx wLb origC) (-D), -(D * valLb))]
  -- Optional fixed A_{S0}
  let eqFixedAS0 : List (List Int × Int) :=
    match fixedAS0 with
    | none => []
    | some vals =>
      (List.range t).map fun idx =>
        let i := idx + 1
        (unitRow nVars (vidx i origC) D, D * vals.getD i 0)
  -- 5. Phase-space upper bounds
  let ub5 : List (List Int × Int) :=
    (List.range (t + 1)).flatMap fun i =>
      let tSz : Int := (chooseNat t i * (8 ^ i) : Int)
      (List.range nComm).map fun cIdx =>
        let orb := sys.commOrbits.getD cIdx []
        let minUSz : Int :=
          match orb with
          | [] => 0
          | c0 :: cs => Int.ofNat (cs.foldl (fun m c => Nat.min m (rxCellSize c u)) (rxCellSize c0 u))
        (unitRow nVars (vidx i cIdx) D, D * tSz * minUSz)
  -- 6. MacWilliams + Shadow on H_t × R_X(u)
  let hMwCols := (List.range (t + 1)).map (mwColPoly t)
  let hShCols := (List.range (t + 1)).map (shColPolyScaled t)
  let hMw (j r : Nat) : Int := polyCoeff (hMwCols.getD r []) j
  let hSh2t (j r : Nat) : Int := polyCoeff (hShCols.getD r []) j
  let brRow (iOut outIdx : Nat) : List Int :=
    let uRow := sys.uMw.getD outIdx []
    (List.range (t + 1)).flatMap fun iIn =>
      let hc := hMw iOut iIn * dPow2n
      if hc == 0 then List.replicate nComm 0
      else (List.range nComm).map fun cIn => hc * uRow.getD cIn 0
  let srNegRow (iOut outIdx : Nat) : List Int :=
    let uRow := sys.uSh2u.getD outIdx []
    (List.range (t + 1)).flatMap fun iIn =>
      let hc := hSh2t iOut iIn
      if hc == 0 then List.replicate nComm 0
      else (List.range nComm).map fun cIn => -(hc * uRow.getD cIn 0)
  let nAll := sys.allOrbits.length
  let allToComm : List (Option Nat) := sys.allOrbits.map fun orb => findIndexOf orb sys.commOrbits
  let eq6 : List (List Int × Int) :=
    (List.range (t + 1)).flatMap fun iOut =>
      (List.range nAll).flatMap fun outIdx =>
        match allToComm.getD outIdx none with
        | none => [(brRow iOut outIdx, 0)]
        | some cIdx =>
          let orb := sys.allOrbits.getD outIdx []
          let minWt :=
            match orb with
            | [] => 0
            | (j0, _, _, _, _) :: rest =>
              rest.foldl (fun m (j0', _, _, _, _) => Nat.min m (iOut + (u - j0'))) (iOut + (u - j0))
          if minWt < d then
            let br := brRow iOut outIdx
            let idx := vidx iOut cIdx
            let diff := br.set idx (br.getD idx 0 - D)
            [(diff, 0)]
          else []
  let ub6 : List (List Int × Int) :=
    (List.range (t + 1)).flatMap fun iOut =>
      (List.range nAll).flatMap fun outIdx =>
        let shC : List Int × Int := (srNegRow iOut outIdx, 0)
        match allToComm.getD outIdx none with
        | none => [shC]
        | some cIdx =>
          let orb := sys.allOrbits.getD outIdx []
          let minWt :=
            match orb with
            | [] => 0
            | (j0, _, _, _, _) :: rest =>
              rest.foldl (fun m (j0', _, _, _, _) => Nat.min m (iOut + (u - j0'))) (iOut + (u - j0))
          if minWt < d then [shC]
          else
            let br := brRow iOut outIdx
            let idx := vidx iOut cIdx
            let diff := br.set idx (br.getD idx 0 - D)
            [(diff.map (fun v => -v), 0), shC]
  -- 7. Self-orthogonal subcode S_0 cuts
  let ub7 : List (List Int × Int) :=
    if addS0Cuts then
      (List.range (t + 1)).flatMap fun j =>
        let rSh : List Int :=
          (List.range (t + 1)).flatMap fun rr =>
            let val := -(hSh2t j rr) * dPow2u * dPow3diff
            (List.range nComm).map fun cIdx => if cIdx == origC then val else 0
        let bOrig := brRow j origAll
        let rMw : List Int :=
          (List.range (t + 1)).flatMap fun rr =>
            let sub := hMw j rr * dPow2n * dPow3diff
            (List.range nComm).map fun cIdx =>
              let cur := bOrig.getD (vidx rr cIdx) 0
              if cIdx == origC then cur - sub else cur
        [(rSh, 0), (rMw, 0)]
    else []
  ([eq1, eq2] ++ eq3 ++ [eq4] ++ eq4b ++ eqFixedAS0 ++ eq6,
   ubMinAS0 ++ ub5 ++ ub6 ++ ub7)

-- ---------------------------------------------------------------------------
-- Precomputed & Kernel-Verified `HRxData` Literals for `u = 1, 2, 3, 4`
-- ---------------------------------------------------------------------------

def sys1Lit : HRxData := {
  commOrbits := [[(0, 0, 1, 0, 0), (0, 1, 0, 0, 0), (1, 0, 0, 0, 0)]],
  allOrbits := [[(0, 0, 0, 0, 1), (0, 0, 0, 1, 0)], [(0, 0, 1, 0, 0), (0, 1, 0, 0, 0), (1, 0, 0, 0, 0)]],
  uMw := [[0], [3]],
  uSh2u := [[9], [0]]
}

def sys2Lit : HRxData := {
  commOrbits := [[(0, 0, 0, 1, 1)], [(0, 0, 2, 0, 0), (0, 2, 0, 0, 0), (2, 0, 0, 0, 0)], [(0, 1, 1, 0, 0), (1, 0, 1, 0, 0), (1, 1, 0, 0, 0)]],
  allOrbits := [[(0, 0, 0, 0, 2), (0, 0, 0, 2, 0)], [(0, 0, 0, 1, 1)], [(0, 0, 1, 0, 1), (0, 0, 1, 1, 0), (0, 1, 0, 0, 1), (0, 1, 0, 1, 0), (1, 0, 0, 0, 1), (1, 0, 0, 1, 0)], [(0, 0, 2, 0, 0), (0, 2, 0, 0, 0), (2, 0, 0, 0, 0)], [(0, 1, 1, 0, 0), (1, 0, 1, 0, 0), (1, 1, 0, 0, 0)]],
  uMw := [[0, 0, 0], [0, 54, -27], [0, 0, 0], [1, 3, 3], [-1, 6, 6]],
  uSh2u := [[0, 27, 27], [0, 108, 27], [0, 18, -9], [1, 6, -3], [-1, 12, -6]]
}

def sys3Lit : HRxData := {
  commOrbits := [[(0, 0, 0, 0, 3), (0, 0, 0, 3, 0)], [(0, 0, 1, 1, 1), (0, 1, 0, 1, 1), (1, 0, 0, 1, 1)], [(0, 0, 3, 0, 0), (0, 3, 0, 0, 0), (3, 0, 0, 0, 0)], [(0, 1, 2, 0, 0), (0, 2, 1, 0, 0), (1, 0, 2, 0, 0), (1, 2, 0, 0, 0), (2, 0, 1, 0, 0), (2, 1, 0, 0, 0)], [(1, 1, 1, 0, 0)]],
  allOrbits := [[(0, 0, 0, 0, 3), (0, 0, 0, 3, 0)], [(0, 0, 0, 1, 2), (0, 0, 0, 2, 1)], [(0, 0, 1, 0, 2), (0, 0, 1, 2, 0), (0, 1, 0, 0, 2), (0, 1, 0, 2, 0), (1, 0, 0, 0, 2), (1, 0, 0, 2, 0)], [(0, 0, 1, 1, 1), (0, 1, 0, 1, 1), (1, 0, 0, 1, 1)], [(0, 0, 2, 0, 1), (0, 0, 2, 1, 0), (0, 2, 0, 0, 1), (0, 2, 0, 1, 0), (2, 0, 0, 0, 1), (2, 0, 0, 1, 0)], [(0, 0, 3, 0, 0), (0, 3, 0, 0, 0), (3, 0, 0, 0, 0)], [(0, 1, 1, 0, 1), (0, 1, 1, 1, 0), (1, 0, 1, 0, 1), (1, 0, 1, 1, 0), (1, 1, 0, 0, 1), (1, 1, 0, 1, 0)], [(0, 1, 2, 0, 0), (0, 2, 1, 0, 0), (1, 0, 2, 0, 0), (1, 2, 0, 0, 0), (2, 0, 1, 0, 0), (2, 1, 0, 0, 0)], [(1, 1, 1, 0, 0)]],
  uMw := [[0, 0, 81, -81, 27], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 162, 0, -27], [0, 0, 0, 0, 0], [2, 3, 3, 6, 1], [0, 0, 0, 0, 0], [-3, 0, 9, 18, 3], [12, -9, 18, 36, 6]],
  uSh2u := [[0, 0, 162, 81, 54], [0, 0, 729, 486, 0], [0, 0, 243, -81, 0], [0, 0, 324, 0, -54], [0, 9, 81, -27, 0], [-2, 0, 6, -6, 2], [0, -9, 162, -54, 0], [3, 0, 18, -18, 6], [-12, 0, 36, -36, 12]]
}

def sys4Lit : HRxData := {
  commOrbits := [[(0, 0, 0, 2, 2)], [(0, 0, 1, 0, 3), (0, 0, 1, 3, 0), (0, 1, 0, 0, 3), (0, 1, 0, 3, 0), (1, 0, 0, 0, 3), (1, 0, 0, 3, 0)], [(0, 0, 2, 1, 1), (0, 2, 0, 1, 1), (2, 0, 0, 1, 1)], [(0, 0, 4, 0, 0), (0, 4, 0, 0, 0), (4, 0, 0, 0, 0)], [(0, 1, 1, 1, 1), (1, 0, 1, 1, 1), (1, 1, 0, 1, 1)], [(0, 1, 3, 0, 0), (0, 3, 1, 0, 0), (1, 0, 3, 0, 0), (1, 3, 0, 0, 0), (3, 0, 1, 0, 0), (3, 1, 0, 0, 0)], [(0, 2, 2, 0, 0), (2, 0, 2, 0, 0), (2, 2, 0, 0, 0)], [(1, 1, 2, 0, 0), (1, 2, 1, 0, 0), (2, 1, 1, 0, 0)]],
  allOrbits := [[(0, 0, 0, 0, 4), (0, 0, 0, 4, 0)], [(0, 0, 0, 1, 3), (0, 0, 0, 3, 1)], [(0, 0, 0, 2, 2)], [(0, 0, 1, 0, 3), (0, 0, 1, 3, 0), (0, 1, 0, 0, 3), (0, 1, 0, 3, 0), (1, 0, 0, 0, 3), (1, 0, 0, 3, 0)], [(0, 0, 1, 1, 2), (0, 0, 1, 2, 1), (0, 1, 0, 1, 2), (0, 1, 0, 2, 1), (1, 0, 0, 1, 2), (1, 0, 0, 2, 1)], [(0, 0, 2, 0, 2), (0, 0, 2, 2, 0), (0, 2, 0, 0, 2), (0, 2, 0, 2, 0), (2, 0, 0, 0, 2), (2, 0, 0, 2, 0)], [(0, 0, 2, 1, 1), (0, 2, 0, 1, 1), (2, 0, 0, 1, 1)], [(0, 0, 3, 0, 1), (0, 0, 3, 1, 0), (0, 3, 0, 0, 1), (0, 3, 0, 1, 0), (3, 0, 0, 0, 1), (3, 0, 0, 1, 0)], [(0, 0, 4, 0, 0), (0, 4, 0, 0, 0), (4, 0, 0, 0, 0)], [(0, 1, 1, 0, 2), (0, 1, 1, 2, 0), (1, 0, 1, 0, 2), (1, 0, 1, 2, 0), (1, 1, 0, 0, 2), (1, 1, 0, 2, 0)], [(0, 1, 1, 1, 1), (1, 0, 1, 1, 1), (1, 1, 0, 1, 1)], [(0, 1, 2, 0, 1), (0, 2, 1, 1, 0), (1, 0, 2, 1, 0), (1, 2, 0, 0, 1), (2, 0, 1, 0, 1), (2, 1, 0, 1, 0)], [(0, 1, 2, 1, 0), (0, 2, 1, 0, 1), (1, 0, 2, 0, 1), (1, 2, 0, 1, 0), (2, 0, 1, 1, 0), (2, 1, 0, 0, 1)], [(0, 1, 3, 0, 0), (0, 3, 1, 0, 0), (1, 0, 3, 0, 0), (1, 3, 0, 0, 0), (3, 0, 1, 0, 0), (3, 1, 0, 0, 0)], [(0, 2, 2, 0, 0), (2, 0, 2, 0, 0), (2, 2, 0, 0, 0)], [(1, 1, 1, 0, 1), (1, 1, 1, 1, 0)], [(1, 1, 2, 0, 0), (1, 2, 1, 0, 0), (2, 1, 1, 0, 0)]],
  uMw := [[0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1458, 0, -1458, 729, 0], [0, 0, 0, 324, 0, -81, -162, 81], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 54, 324, -27, 162, 0, -81], [0, 0, 0, 0, 0, 0, 0, 0], [1, 6, 3, 3, 3, 6, 3, 3], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, -54, 648, 27, 324, 0, -162], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [-2, -3, 3, 12, 3, 24, 12, 12], [3, -18, 0, 18, 0, 36, 18, 18], [0, 0, 0, 0, 0, 0, 0, 0], [0, 18, -9, 36, -9, 72, 36, 36]],
  uSh2u := [[0, 0, 0, 1215, 0, 243, -243, 486], [0, 0, 0, 4860, 0, 3159, 486, 486], [0, 0, 0, 8748, 0, 4374, 2187, 0], [0, 0, 0, 1944, 0, 243, -486, 0], [0, 0, 0, 4860, 0, 243, 0, -486], [0, 0, 27, 810, 27, -81, -81, 0], [0, 0, 108, 1944, 27, -486, 0, 0], [0, -18, 18, 180, -9, -126, 18, 18], [1, 0, 6, 18, -3, -18, 9, 0], [0, 0, -27, 1620, -27, -162, -162, 0], [0, 0, -108, 3888, -27, -972, 0, 0], [0, 27, 0, 540, 0, -378, 54, 54], [0, 27, 0, 540, 0, -378, 54, 54], [-2, 0, 6, 72, -3, -72, 36, 0], [3, 0, 0, 108, 0, -108, 54, 0], [0, -108, -54, 1080, 27, -756, 108, 108], [0, 0, -18, 216, 9, -216, 108, 0]]
}

theorem hsys_u1 : computeHRxSystem 1 = sys1Lit := by decide
theorem hsys_u2 : computeHRxSystem 2 = sys2Lit := by decide
set_option maxRecDepth 16384 in
theorem hsys_u3 : computeHRxSystem 3 = sys3Lit := by decide
set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem hsys_u4 : computeHRxSystem 4 = sys4Lit := by decide

/-- Bridge lemma: combine `computeHRxSystem u = sys`, active-row subset membership,
    and a verified Farkas certificate to prove mathematical LP infeasibility. -/
theorem hrx_infeasible_of_cert
    {u : Nat} {sys : HRxData} (hsys : computeHRxSystem u = sys)
    {n k d rT : Nat} {minAS0Lb : Option (Nat × Int)} {fixedAS0 : Option (List Int)} {addS0Cuts : Bool}
    {s : Int} (hs : 0 < s)
    {certEqs certUbs : List (List Int × Int)}
    (hinfeas : ∀ (q : Int), 0 < q → ∀ (x : Nat → Int), (∀ j, 0 ≤ x j) →
      (∀ c ∈ certEqs, evalRow c.1 x = q * c.2) →
      (∀ c ∈ certUbs, evalRow c.1 x ≤ q * c.2) → False)
    (heqSub : allMem (certEqs.map (scaleConstraint s))
      (buildS0HRxLP sys n k d u rT minAS0Lb fixedAS0 addS0Cuts).1 = true)
    (hubSub : allMem (certUbs.map (scaleConstraint s))
      (buildS0HRxLP sys n k d u rT minAS0Lb fixedAS0 addS0Cuts).2 = true)
    (q : Int) (hq : 0 < q) (x : Nat → Int) (hx : ∀ j, 0 ≤ x j)
    (heq : ∀ c ∈ (buildS0HRxLP (computeHRxSystem u) n k d u rT minAS0Lb fixedAS0 addS0Cuts).1,
      evalRow c.1 x = q * c.2)
    (hub : ∀ c ∈ (buildS0HRxLP (computeHRxSystem u) n k d u rT minAS0Lb fixedAS0 addS0Cuts).2,
      evalRow c.1 x ≤ q * c.2) : False := by
  rw [hsys] at heq hub
  exact hinfeas q hq x hx
    (eq_of_scaled_subset hs heqSub q x heq)
    (ub_of_scaled_subset hs hubSub q x hub)

end QeccFarkas.HRx
