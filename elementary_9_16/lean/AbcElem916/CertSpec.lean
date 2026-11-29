module

/-!
# Exact Integer-Scaled Certificate Specification (`AbcElem916.CertSpec`)

Pure functional Lean 4 kernel checker (with **zero Mathlib imports**, **zero `Array`s**, and
**zero `Id.run` monads**) for the 8,463-leaf exact rational dual proof tree `elem_9_16_pruned.json`
certifying the elementary `9/16` bound at cutoff `d₀ = 6`.

Every data structure (`List Int`, `Nat`, `Int`, `Bool`) uses pure inductive types and structural
recursion so both:
1. Lean's kernel reducer (`by decide`, with zero `native_decide`) evaluates every subtree cleanly;
2. Inductive soundness proofs in `CertSoundness.lean` follow directly by structural induction.
-/

@[expose] public section

namespace AbcElem916

/-- Number of variables in the `d₀ = 6` model (`3 * 6 + 13 = 31`). -/
def numVars : Nat := 31

/-- Variable index of block `u_h(l)` (`l ∈ {0,1,2}`, `1 ≤ h ≤ 6`). -/
@[inline] def blockIdx (l h : Nat) : Nat := 7 * l + (h - 1)

/-- Variable index of tail radical `l_r` (`l ∈ {0,1,2}`). -/
@[inline] def remIdx (l : Nat) : Nat := 7 * l + 6

/-- Variable index of total radical `l_V` (`l ∈ {0,1,2}`). -/
@[inline] def vIdx (l : Nat) : Nat := 21 + l

/-- Variable index of additive-energy saving `F_l` (`A, B, C` for `l = 0, 1, 2`). -/
@[inline] def fIdx (l : Nat) : Nat := 24 + l

/-- Variable index of cell triple exponent `D` (`27`). -/
@[inline] def dIdx : Nat := 27

/-- Variable index of tail excess `W_l` (`l ∈ {0,1,2}`). -/
@[inline] def wIdx (l : Nat) : Nat := 28 + l

/-- A `60`-scaled linear inequality `(coeffs, rhs)` representing `∑_{j=0}^{30} coeffs[j] * x_j ≤ rhs`. -/
abbrev LinRow := List Int × Int

/-- Zero vector of length 31. -/
def zeroVec : List Int := List.replicate numVars 0

/-- Pure structural addition of `delta` at position `idx` in a list of integers. -/
def addTerm : List Int → Nat → Int → List Int
  | [], _, _ => []
  | c :: cs, 0, delta => (c + delta) :: cs
  | c :: cs, k + 1, delta => c :: addTerm cs k delta

/-- Add multiple `(idx, delta)` terms to `vec`. -/
def addTerms (vec : List Int) (terms : List (Nat × Int)) : List Int :=
  terms.foldl (fun v p => addTerm v p.1 p.2) vec

/-- Construct a row from sparse `(idx, coeff)` pairs and `rhs`. -/
def mkRow (terms : List (Nat × Int)) (rhs : Int) : LinRow :=
  (addTerms zeroVec terms, rhs)

/-- Add `coeff * σ_l` (`∑_{h=1}^6 h * l_h + l_r + W_l`) to `vec`. -/
def addSigmaTerms (vec : List Int) (l : Nat) (coeff : Int) : List Int :=
  let v := [1, 2, 3, 4, 5, 6].foldl (fun acc h =>
    addTerm acc (blockIdx l h) (coeff * (h : Int))) vec
  let v := addTerm v (remIdx l) coeff
  addTerm v (wIdx l) coeff

/-- Check whether bit `b` of `mask` is `1` using pure arithmetic `(mask / 2^b) % 2 == 1`. -/
@[inline] def testBitNat (mask b : Nat) : Bool :=
  (mask / (2 ^ b)) % 2 == 1

/-- Add `cm * M_l(mask) + cq * S_l(mask)` to `vec`. -/
def addMaskTerms (vec : List Int) (l mask : Nat) (cm cq : Int) : List Int :=
  let v := [1, 2, 3, 4, 5, 6].foldl (fun acc h =>
    if testBitNat mask (h - 1) then
      addTerm acc (blockIdx l h) (cm + cq * (h : Int))
    else acc) vec
  if testBitNat mask 6 then
    let v := addTerm v (remIdx l) (cm + cq)
    addTerm v (wIdx l) cq
  else v

/-- Per-letter 7 base rows (scaled by `60`) for letter `l ∈ {0, 1, 2}`. -/
def letterBaseRows60 (l : Nat) : List LinRow :=
  let idPosTerms := ([1, 2, 3, 4, 5, 6].map fun h => (blockIdx l h, (60 : Int))) ++
    [(remIdx l, 60), (vIdx l, -60)]
  let idNegTerms := ([1, 2, 3, 4, 5, 6].map fun h => (blockIdx l h, (-60 : Int))) ++
    [(remIdx l, -60), (vIdx l, 60)]
  let szRow : LinRow := (addSigmaTerms zeroVec l 60, 60)
  let tailRow : LinRow := mkRow [(remIdx l, 360), (wIdx l, -60)] 0
  let pRows : List LinRow := [2, 3, 5].map fun p =>
    let pTerms := (([1, 2, 3, 4, 5, 6].filter fun h => h % p == 0).map fun h =>
      (blockIdx l h, (60 : Int))) ++ [(fIdx l, -60)]
    mkRow pTerms 0
  [mkRow idPosTerms 0, mkRow idNegTerms 0, szRow, tailRow] ++ pRows

/-- All 30 integer-scaled base rows (scaled by `60`) at `d₀ = 6`, `(α, λ) = (1, 1)`, `S₃`. -/
def baseRows60 : List LinRow :=
  [mkRow [(vIdx 0, 60), (vIdx 1, 60), (vIdx 2, 60)] 60] ++
  letterBaseRows60 0 ++
  letterBaseRows60 1 ++
  letterBaseRows60 2 ++
  [ mkRow [(dIdx, 60), (vIdx 0, -60), (vIdx 1, -60)] 0,
    mkRow [(dIdx, 60), (vIdx 0, -60), (vIdx 2, -60)] 0,
    mkRow [(dIdx, 60), (vIdx 1, -60), (vIdx 2, -60)] 0,
    mkRow [(dIdx, 240), (fIdx 0, 60), (fIdx 1, 60), (vIdx 0, -180), (vIdx 1, -180), (vIdx 2, -120)] 0,
    mkRow [(dIdx, 240), (fIdx 0, 60), (fIdx 2, 60), (vIdx 0, -180), (vIdx 2, -180), (vIdx 1, -120)] 0,
    mkRow [(dIdx, 240), (fIdx 1, 60), (fIdx 2, 60), (vIdx 1, -180), (vIdx 2, -180), (vIdx 0, -120)] 0,
    mkRow [(vIdx 1, 60), (vIdx 2, -60)] 0,
    mkRow [(vIdx 0, 60), (vIdx 1, -60)] 0 ]

/-- Check that `el` has no duplicates and every element is a valid multiplicity for degree `div`. -/
def checkMultListAux : List Nat → List Nat → Nat → Bool
  | [], _, _ => true
  | m :: rest, seen, div =>
    if seen.contains m then false
    else
      let ok :=
        if m == 0 then div == 1
        else div ≤ m && m ≤ 6 && m % div == 0
      ok && checkMultListAux rest (m :: seen) div

def checkMultList (el : List Nat) (div : Nat) (nonempty : Bool) : Bool :=
  if nonempty && el.isEmpty then false
  else checkMultListAux el [] div

/-- Check that `qMask ≤ 127` is disjoint from all multiples of prime `p` in `1..6`. -/
def checkQMaskDisjoint (qMask p : Nat) : Bool :=
  qMask ≤ 127 &&
    ([1, 2, 3, 4, 5, 6].all fun h =>
      if h % p == 0 then !testBitNat qMask (h - 1) else true)

/-- The four elementary disjunction families retained in the standalone `9/16` proof. -/
inductive SplitSpec where
  | gon (ma mb mc : Nat)
  | cl (tau k : Nat) (e1 e2 : List Nat) (jMask : Nat)
  | diffcl (tau h ell : Nat) (e1 e2 : List Nat) (jMask : Nat)
  | qcoll (isAc : Bool) (i j k p qMask m : Nat) (ek : List Nat)
  deriving Repr, DecidableEq

/-- Ordered pair `(l₁, l₂)` of letters `{0, 1, 2} \ {tau}` for `tau ∈ {0, 1, 2}`. -/
def otherLetters (tau : Nat) : Option (Nat × Nat) :=
  match tau with
  | 0 => some (1, 2)
  | 1 => some (0, 2)
  | 2 => some (0, 1)
  | _ => none

/-- Reconstruct the exact `60`-scaled child inequalities of a valid `SplitSpec`. -/
def splitBranches60 (sp : SplitSpec) : Option (List LinRow) :=
  match sp with
  | .gon ma mb mc =>
    let masks := [ma, mb, mc]
    if !(masks.all fun m => 1 ≤ m && m ≤ 127 && m % 2 == 1) then none
    else
      let init := addTerms zeroVec [(dIdx, 60), (vIdx 0, -60), (vIdx 1, -60), (vIdx 2, -60)]
      let t0 := [(0, ma), (1, mb), (2, mc)].foldl (fun acc (l, mask) =>
        let acc := [1, 2, 3, 4, 5, 6].foldl (fun v h =>
          if testBitNat mask (h - 1) then addTerm v (blockIdx l h) 60 else v) acc
        if testBitNat mask 6 then addTerm acc (remIdx l) 60 else acc) init
      let t1 := [(0, ma), (1, mb), (2, mc)].foldl (fun acc (l, mask) =>
        let acc := [2, 3, 4, 5, 6].foldl (fun v h =>
          if testBitNat mask (h - 1) then
            addTerm v (blockIdx l h) (-60 * ((h - 1 : Nat) : Int))
          else v) acc
        if testBitNat mask 6 then addTerm acc (wIdx l) (-60) else acc) init
      some [(t0, 0), (t1, -60)]

  | .cl tau k e1 e2 jMask =>
    match otherLetters tau with
    | none => none
    | some (l1, l2) =>
      if !(1 ≤ k && k ≤ 6 && jMask ≤ 127 && !(e1.isEmpty && e2.isEmpty)) then none
      else if !(checkMultList e1 k false && checkMultList e2 k false) then none
      else
        let qk : Int := 60 / (k : Int)
        let init := addTerms zeroVec [(dIdx, 60), (vIdx l1, -60), (vIdx l2, -60)]
        let addCl0 (vec : List Int) (l : Nat) (el : List Nat) : List Int :=
          el.foldl (fun v m =>
            if m == 0 then addTerm v (remIdx l) 60 else addTerm v (blockIdx l m) 60) vec
        let addCl1 (vec : List Int) (l : Nat) (el : List Nat) : List Int :=
          el.foldl (fun v m =>
            if m == 0 then
              addTerm (addTerm v (remIdx l) (60 - qk)) (wIdx l) (-qk)
            else
              addTerm v (blockIdx l m) (60 - (m : Int) * qk)) vec
        let t0 := addMaskTerms (addCl0 (addCl0 init l1 e1) l2 e2) tau jMask (-60) 0
        let t1 := addSigmaTerms
          (addMaskTerms (addCl1 (addCl1 init l1 e1) l2 e2) tau jMask (-60) 60) tau (-60)
        some [(t0, 0), (t1, -60)]

  | .diffcl tau h ell e1 e2 jMask =>
    match otherLetters tau with
    | none => none
    | some (l1, l2) =>
      if !(1 ≤ h && h ≤ 6 && 1 ≤ ell && ell ≤ 6 && h != ell && jMask ≤ 127) then none
      else if !(checkMultList e1 h true && checkMultList e2 ell true) then none
      else
        let g := Nat.gcd h ell
        let s := h / g
        let d := ell / g
        let q2g : Int := 30 / (g : Int)
        let qg : Int := 60 / (g : Int)
        let addM (vec : List Int) (l : Nat) (el : List Nat) : List Int :=
          el.foldl (fun v m =>
            addTerm v (if m == 0 then remIdx l else blockIdx l m) 60) vec
        let baseF := addMaskTerms
          (addM (addM (addTerms zeroVec [(dIdx, 60), (vIdx l1, -60), (vIdx l2, -60)]) l1 e1) l2 e2)
          tau jMask (-60) 0
        let addSz (vec : List Int) (l : Nat) (el : List Nat) (cf : Int) : List Int :=
          el.foldl (fun v m =>
            if m == 0 then addTerm (addTerm v (remIdx l) cf) (wIdx l) cf
            else addTerm v (blockIdx l m) (cf * (m : Int))) vec
        let b1 := addSigmaTerms
          (addMaskTerms (addSz (addSz baseF l1 e1 (-q2g)) l2 e2 (-q2g)) tau jMask 0 30) tau (-30)
        if s == 1 || d == 1 then
          let b2Sz :=
            if s == 1 then addSz (addSz baseF l1 e1 (-qg)) l2 e2 (-q2g)
            else addSz (addSz baseF l1 e1 (-q2g)) l2 e2 (-qg)
          let b2 := addSigmaTerms (addMaskTerms b2Sz tau jMask 0 60) tau (-60)
          some [(baseF, 0), (b1, -30), (b2, -60)]
        else
          some [(baseF, 0), (b1, -30)]

  | .qcoll isAc i j k p qMask m ek =>
    let permOk := i < 3 && j < 3 && k < 3 && i != j && i != k && j != k
    let primeOk := p == 2 || p == 3 || p == 5
    if !(permOk && primeOk && checkQMaskDisjoint qMask p && 1 ≤ m && m ≤ 6 && checkMultList ek m true) then
      none
    else
      let pMults := [1, 2, 3, 4, 5, 6].filter fun h => h % p == 0
      let addRp (vec : List Int) (cf : Int) : List Int :=
        pMults.foldl (fun v h => addTerm v (blockIdx i h) (-cf)) (addTerm vec (vIdx i) cf)
      let addMkU (vec : List Int) (cm cu : Int) : List Int :=
        ek.foldl (fun v h =>
          if h == 0 then addTerm (addTerm v (remIdx k) (cm + cu)) (wIdx k) cu
          else addTerm v (blockIdx k h) (cm + cu * ((h / m : Nat) : Int))) vec
      let qb0 := addRp (addTerms zeroVec [(dIdx, 60), (vIdx j, -60)]) (-60)
      if isAc then
        let qb1 := addMkU (addMaskTerms (addRp
          (addTerms zeroVec [(dIdx, 120), (vIdx j, -60), (vIdx k, -120)]) (-60)) i qMask (-60) 60) 120 (-120)
        let qb2Init := pMults.foldl (fun v h => addTerm v (blockIdx i h) 60)
          (addTerms zeroVec [(dIdx, 240), (vIdx i, -180), (vIdx j, -120), (vIdx k, -180)])
        let qb2 := addMkU (addMaskTerms qb2Init i qMask (-60) 0) 180 (-60)
        some [(qb0, 0), (qb1, 0), (qb2, 0)]
      else
        let qb1 := addMkU (addMaskTerms (addRp
          (addTerms zeroVec [(dIdx, 120), (vIdx j, -60), (vIdx k, -120)]) (-60)) i qMask (-60) 0) 60 0
        let qb2 := addMkU (addMaskTerms (addRp
          (addTerms zeroVec [(dIdx, 120), (vIdx j, -60), (vIdx k, -120)]) (-60)) i qMask (-60) 60) 60 (-60)
        some [(qb0, 0), (qb1, 0), (qb2, 0)]

/-- Proof-tree node with cleared positive integer dual weights. -/
inductive CertNode where
  | branch (sp : SplitSpec) (children : List CertNode)
  | dual (denom : Nat) (weights : List (Nat × Nat))
  deriving Repr

/-- Pure structural linear combination `acc + w * coeffs`. -/
def addScaledVec : List Int → Int → List Int → List Int
  | [], _, _ => []
  | _, _, [] => []
  | a :: as, w, c :: cs => (a + w * c) :: addScaledVec as w cs

/-- Single-pass accumulation over `rows` along strictly-increasing `weights` `(rIdx, wNat)`. -/
def accumSortedWeights :
    List LinRow → Nat → List (Nat × Nat) → List Int → Int → Nat → Option (List Int × Int × Nat)
  | _, _, [], total, rhsSum, l1Sum => some (total, rhsSum, l1Sum)
  | [], _, _ :: _, _, _, _ => none
  | (coeffs, rRhs) :: restRows, curIdx, (rIdx, wNat) :: restW, total, rhsSum, l1Sum =>
    if rIdx < curIdx then none
    else if rIdx == curIdx then
      if coeffs.length != numVars then none
      else
        let w : Int := (wNat : Int)
        -- Require strictly increasing indices: next weight (if any) must have index > curIdx
        match restW with
        | (nextIdx, _) :: _ =>
          if !(curIdx < nextIdx) then none
          else
            accumSortedWeights restRows (curIdx + 1) restW
              (addScaledVec total w coeffs) (rhsSum + w * rRhs) (l1Sum + wNat)
        | [] =>
          some (addScaledVec total w coeffs, rhsSum + w * rRhs, l1Sum + wNat)
    else
      accumSortedWeights restRows (curIdx + 1) ((rIdx, wNat) :: restW) total rhsSum l1Sum

/-- Check coordinatewise dual dominance `total[j] ≥ (if j == 27 then 60 * denom else 0)`. -/
def checkDualCoords : List Int → Nat → Int → Bool
  | [], idx, _ => idx == numVars
  | t :: ts, idx, dInt =>
    let req : Int := if idx == dIdx then 60 * dInt else 0
    decide (req ≤ t) && checkDualCoords ts (idx + 1) dInt

/-- Verify a cleared integer dual leaf against `rows`, target bound `9/16`, and `ℓ¹` cap `6`. -/
def checkDualLeaf (rows : List LinRow) (denom : Nat) (weights : List (Nat × Nat)) : Bool :=
  if denom == 0 then false
  else
    match accumSortedWeights rows 0 weights zeroVec 0 0 with
    | none => false
    | some (total, rhsSum, l1Sum) =>
      let dInt : Int := (denom : Int)
      checkDualCoords total 0 dInt &&
        decide (16 * rhsSum ≤ 540 * dInt) &&
        decide (l1Sum ≤ 6 * denom)

/-- Recursively verify a proof subtree starting from accumulated `rows`. -/
def checkCertNode (rows : List LinRow) (node : CertNode) : Bool :=
  match node with
  | .dual denom weights => checkDualLeaf rows denom weights
  | .branch sp children =>
    match splitBranches60 sp with
    | none => false
    | some brs =>
      let rec checkPairs (cs : List CertNode) (bs : List LinRow) : Bool :=
        match cs, bs with
        | [], [] => true
        | c :: cs', b :: bs' => checkCertNode (rows ++ [b]) c && checkPairs cs' bs'
        | _, _ => false
      checkPairs children brs

/-- Lookup `bIdx`-th element of a list cleanly without `GetElem?`. -/
def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, k + 1 => listGetOpt xs k

/-- Append child rows along a path `(split, childIdx)` starting from `rows`. -/
def pushPath (rows : List LinRow) (steps : List (SplitSpec × Nat)) : List LinRow :=
  match steps with
  | [] => rows
  | (sp, bIdx) :: rest =>
    match splitBranches60 sp with
    | none => []
    | some brs =>
      match listGetOpt brs bIdx with
      | none => []
      | some b => pushPath (rows ++ [b]) rest

theorem checkCertNode_branch2 {rows : List LinRow} {sp : SplitSpec} {c0 c1 : CertNode}
    (h : match splitBranches60 sp with
         | some [b0, b1] =>
           checkCertNode (rows ++ [b0]) c0 = true ∧ checkCertNode (rows ++ [b1]) c1 = true
         | _ => False) :
    checkCertNode rows (.branch sp [c0, c1]) = true := by
  unfold checkCertNode
  cases hsp : splitBranches60 sp with
  | none => rw [hsp] at h; exact False.elim h
  | some brs =>
    rw [hsp] at h
    match brs with
    | [b0, b1] =>
      simp only [checkCertNode.checkPairs, Bool.and_eq_true]
      exact ⟨h.1, h.2, trivial⟩
    | [] => exact False.elim h
    | [_] => exact False.elim h
    | _ :: _ :: _ :: _ => exact False.elim h

theorem checkCertNode_branch3 {rows : List LinRow} {sp : SplitSpec} {c0 c1 c2 : CertNode}
    (h : match splitBranches60 sp with
         | some [b0, b1, b2] =>
           checkCertNode (rows ++ [b0]) c0 = true ∧
           checkCertNode (rows ++ [b1]) c1 = true ∧
           checkCertNode (rows ++ [b2]) c2 = true
         | _ => False) :
    checkCertNode rows (.branch sp [c0, c1, c2]) = true := by
  unfold checkCertNode
  cases hsp : splitBranches60 sp with
  | none => rw [hsp] at h; exact False.elim h
  | some brs =>
    rw [hsp] at h
    match brs with
    | [b0, b1, b2] =>
      simp only [checkCertNode.checkPairs, Bool.and_eq_true]
      exact ⟨h.1, h.2.1, h.2.2, trivial⟩
    | [] => exact False.elim h
    | [_] => exact False.elim h
    | [_, _] => exact False.elim h
    | _ :: _ :: _ :: _ :: _ => exact False.elim h

end AbcElem916
