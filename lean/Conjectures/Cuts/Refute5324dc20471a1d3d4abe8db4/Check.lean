namespace Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4

def P_coeffs : List Int := [2, 2, 1, -1, -2, -1, -1, -1, -2, -1, 1, 2, 2]

def l1List : List Int → Int
  | [] => 0
  | c :: cs => (c.natAbs : Int) + l1List cs

def addList : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addList xs ys

def convList : List Int → List Int → List Int
  | [], _ => []
  | c :: cs, p => addList (p.map (fun x => c * x)) (0 :: convList cs p)

abbrev PStream := List (Nat × Nat)

def dotBase6Rev : List Int → Nat → Int
  | [], _ => 0
  | c :: cs, m => c * (6 * ((m % 6 : Nat) : Int) - 15) + dotBase6Rev cs (m / 6)

inductive QTree where
  | nil : QTree
  | n : Nat → List Int → Nat → Int → QTree → QTree → QTree

def P48 : Nat := 281474976710656
def P24 : Nat := 16777216
def P20 : Nat := 1048576

def pow256 : Nat → Nat
  | 0 => 1
  | 1 => 256
  | 2 => 65536
  | 3 => 16777216
  | 4 => 4294967296
  | _ => 1099511627776

def absDiff (a b : Nat) : Nat :=
  if Nat.ble a b then Nat.sub b a else Nat.sub a b

def convPNGo (p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 p8 n8 p9 n9 p10 n10 p11 n11 acc : Nat) :
    List Int → Nat
  | [] => acc
  | x :: xs =>
    match x with
    | .ofNat px =>
      let pos := Nat.add (Nat.mul 2 (Nat.add (Nat.add px p0) (Nat.add p10 p11)))
                 (Nat.add (Nat.add p1 p9)
                 (Nat.add (Nat.add (Nat.add n2 n4) (Nat.add n5 (Nat.add n6 n8)))
                          (Nat.mul 2 (Nat.add n3 n7))))
      let neg := Nat.add (Nat.mul 2 (Nat.add n0 (Nat.add n10 n11)))
                 (Nat.add (Nat.add n1 n9)
                 (Nat.add (Nat.add (Nat.add p2 p4) (Nat.add p5 (Nat.add p6 p8)))
                          (Nat.mul 2 (Nat.add p3 p7))))
      convPNGo px 0 p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 p8 n8 p9 n9 p10 n10
        (Nat.add acc (absDiff pos neg)) xs
    | .negSucc k =>
      let nx := Nat.add k 1
      let pos := Nat.add (Nat.mul 2 (Nat.add p0 (Nat.add p10 p11)))
                 (Nat.add (Nat.add p1 p9)
                 (Nat.add (Nat.add (Nat.add n2 n4) (Nat.add n5 (Nat.add n6 n8)))
                          (Nat.mul 2 (Nat.add n3 n7))))
      let neg := Nat.add (Nat.mul 2 (Nat.add (Nat.add nx n0) (Nat.add n10 n11)))
                 (Nat.add (Nat.add n1 n9)
                 (Nat.add (Nat.add (Nat.add p2 p4) (Nat.add p5 (Nat.add p6 p8)))
                          (Nat.mul 2 (Nat.add p3 p7))))
      convPNGo 0 nx p0 n0 p1 n1 p2 n2 p3 n3 p4 n4 p5 n5 p6 n6 p7 n7 p8 n8 p9 n9 p10 n10
        (Nat.add acc (absDiff pos neg)) xs

def convPN (q : List Int) : Nat :=
  convPNGo 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
    (q.reverse ++ [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])

def qFind (t : QTree) (k : Nat) : Option (List Int × Nat × Int) :=
  match t with
  | .nil => none
  | .n tk q ql b l r =>
    if Nat.ble (Nat.add k 1) tk then qFind l k
    else if Nat.ble (Nat.add tk 1) k then qFind r k
    else some (q, ql, b)

def checkQTree : QTree → Bool
  | .nil => true
  | .n _ qrev ql bnd l r =>
    match bnd with
    | .negSucc _ => false
    | .ofNat b =>
      Nat.beq qrev.length ql && Nat.ble (convPN qrev) b &&
        checkQTree l && checkQTree r

def stPeek (base : Nat) : PStream → Option Nat
  | [] => none
  | (0, _) :: t => stPeek base t
  | (_, x) :: _ => some (x % base)

def stPop (base : Nat) : PStream → PStream
  | [] => []
  | (0, _) :: t => stPop base t
  | (1, _) :: t => t
  | (k + 1, x) :: t => (k, x / base) :: t

def checkStrictBlk1 (base divK : Nat) : Nat → Nat → Nat → Option Nat
  | 0, _, prev => some prev
  | n + 1, x, prev =>
    let k1 := Nat.add (Nat.div (Nat.mod x base) divK) 1
    if Nat.ble (Nat.add prev 1) k1 then checkStrictBlk1 base divK n (Nat.div x base) k1 else none

def checkStrict1 (base divK : Nat) : PStream → Nat → Bool
  | [], _ => true
  | (n, x) :: t, prev =>
    match checkStrictBlk1 base divK n x prev with
    | none => false
    | some prev' => checkStrict1 base divK t prev'

def checkPrefSkip (bPref target : Nat) : Nat → PStream → PStream
  | 0, ps => ps
  | _ + 1, [] => []
  | fuel + 1, (0, _) :: t => checkPrefSkip bPref target fuel t
  | fuel + 1, (1, x) :: t =>
    if Nat.ble (Nat.add (Nat.div (Nat.mod x bPref) P48) 1) target then
      checkPrefSkip bPref target fuel t
    else (1, x) :: t
  | fuel + 1, (k + 1, x) :: t =>
    if Nat.ble (Nat.add (Nat.div (Nat.mod x bPref) P48) 1) target then
      checkPrefSkip bPref target fuel ((k, Nat.div x bPref) :: t)
    else (k + 1, x) :: t

def checkPrefBlk (c pow6Wm1 bB bPref : Nat) : Nat → Nat → PStream → Option PStream
  | 0, _, ps => some ps
  | n + 1, x, ps =>
    let e := Nat.mod x bB
    let suf := Nat.div e 256
    let pu := Nat.mod e 256
    if Nat.ble (Nat.add suf 1) pow6Wm1 && Nat.ble (Nat.add pu 1) 255 then
      let v := Nat.add (Nat.mul c pow6Wm1) suf
      let vp := Nat.div v 6
      let va := Nat.mod v 6
      match checkPrefSkip bPref vp 4 ps with
      | [] => none
      | (0, _) :: _ => none
      | (pk + 1, px) :: pt =>
        let pe := Nat.mod px bPref
        if Nat.beq (Nat.div pe P48) vp &&
            Nat.beq (Nat.mod (Nat.div (Nat.mod pe P48) (pow256 va)) 256) (Nat.add pu 1) then
          checkPrefBlk c pow6Wm1 bB bPref n (Nat.div x bB) ((pk + 1, px) :: pt)
        else none
    else none

def checkPrefStream (c pow6Wm1 bB bPref : Nat) : PStream → PStream → Option PStream
  | [], ps => some ps
  | (n, x) :: bs, ps =>
    match checkPrefBlk c pow6Wm1 bB bPref n x ps with
    | none => none
    | some ps' => checkPrefStream c pow6Wm1 bB bPref bs ps'

def checkPrefAll (pow6Wm1 bB bPref : Nat) (B : Fin 6 → PStream) (ps : PStream) : Bool :=
  match checkPrefStream 0 pow6Wm1 bB bPref (B 0) ps with
  | none => false
  | some ps1 => match checkPrefStream 1 pow6Wm1 bB bPref (B 1) ps1 with
    | none => false
    | some ps2 => match checkPrefStream 2 pow6Wm1 bB bPref (B 2) ps2 with
      | none => false
      | some ps3 => match checkPrefStream 3 pow6Wm1 bB bPref (B 3) ps3 with
        | none => false
        | some ps4 => match checkPrefStream 4 pow6Wm1 bB bPref (B 4) ps4 with
          | none => false
          | some ps5 => (checkPrefStream 5 pow6Wm1 bB bPref (B 5) ps5).isSome

def dotExceedsAux (p n : Nat) : List Int → Nat → Nat → Bool
  | [], _, b => Nat.ble (Nat.add b 1) (absDiff p n)
  | c :: cs, m, b =>
    let d := Nat.mod m 6
    let m' := Nat.div m 6
    match c with
    | .ofNat k =>
      match d with
      | 0 => dotExceedsAux p (Nat.add n (Nat.mul k 15)) cs m' b
      | 1 => dotExceedsAux p (Nat.add n (Nat.mul k 9)) cs m' b
      | 2 => dotExceedsAux p (Nat.add n (Nat.mul k 3)) cs m' b
      | 3 => dotExceedsAux (Nat.add p (Nat.mul k 3)) n cs m' b
      | 4 => dotExceedsAux (Nat.add p (Nat.mul k 9)) n cs m' b
      | _ => dotExceedsAux (Nat.add p (Nat.mul k 15)) n cs m' b
    | .negSucc k =>
      let ak := Nat.add k 1
      match d with
      | 0 => dotExceedsAux (Nat.add p (Nat.mul ak 15)) n cs m' b
      | 1 => dotExceedsAux (Nat.add p (Nat.mul ak 9)) n cs m' b
      | 2 => dotExceedsAux (Nat.add p (Nat.mul ak 3)) n cs m' b
      | 3 => dotExceedsAux p (Nat.add n (Nat.mul ak 3)) cs m' b
      | 4 => dotExceedsAux p (Nat.add n (Nat.mul ak 9)) cs m' b
      | _ => dotExceedsAux p (Nat.add n (Nat.mul ak 15)) cs m' b

def checkDigits (W c suf pu pow6W bR bN : Nat) (qTree : QTree) :
    Nat → Nat → Nat → PStream → PStream → Option (PStream × PStream)
  | 0, _, _, rs, ns => some (rs, ns)
  | rem + 1, a, info, rs, ns =>
    let code := Nat.mod info 256
    let info' := Nat.div info 256
    if Nat.beq code 0 then checkDigits W c suf pu pow6W bR bN qTree rem (Nat.add a 1) info' rs ns
    else
      let pv := Nat.sub code 1
      let tail := Nat.add (Nat.mul suf 6) a
      let w := Nat.add (Nat.mul c pow6W) tail
      let matchRej := match rs with
        | [] => none
        | (0, _) :: _ => none
        | (_, rx) :: _ =>
          let e := Nat.mod rx bR
          let rsuf := Nat.div e P24
          let rv := Nat.mod e P24
          let ra := Nat.div rv P20
          if Nat.beq rsuf suf && Nat.beq ra a then some (Nat.mod rv P20) else none
      match matchRej with
      | some qo =>
        let qi := Nat.div qo 256
        let off := Nat.mod qo 256
        match qFind qTree qi with
        | none => none
        | some (qrev, qlen, bnd) =>
          if Nat.ble (Nat.add off qlen) (Nat.add W 1) then
            match bnd with
            | .negSucc _ => none
            | .ofNat b =>
              if dotExceedsAux 0 0 qrev
                  (Nat.div w (Nat.pow 6 (Nat.sub (Nat.sub (Nat.add W 1) off) qlen))) b then
                let rs' := match rs with
                  | (1, _) :: rt => rt
                  | (rk + 1, rx) :: rt => (rk, Nat.div rx bR) :: rt
                  | _ => []
                checkDigits W c suf pu pow6W bR bN qTree rem (Nat.add a 1) info' rs' ns
              else none
          else none
      | none =>
        let okSink :=
          if !Nat.beq pu 0 && Nat.beq (Nat.mod pu 2) 1 then
            !Nat.beq pv 0 && Nat.ble (Nat.add (Nat.div (Nat.sub pv 1) 2) 1) (Nat.div (Nat.sub pu 1) 2)
          else true
        let okSrc :=
          if !Nat.beq pv 0 && Nat.beq (Nat.mod pv 2) 0 then
            !Nat.beq pu 0 && Nat.ble (Nat.add (Nat.div (Nat.sub pu 1) 2) 1) (Nat.div (Nat.sub pv 1) 2)
          else true
        if !(okSink && okSrc) then none
        else if Nat.beq pu 0 && Nat.beq pv 0 then
          match ns with
          | (1, nx) :: nt =>
            if Nat.beq (Nat.div (Nat.mod nx bN) 256) tail then
              checkDigits W c suf pu pow6W bR bN qTree rem (Nat.add a 1) info' rs nt
            else none
          | (nk + 1, nx) :: nt =>
            if Nat.beq (Nat.div (Nat.mod nx bN) 256) tail then
              checkDigits W c suf pu pow6W bR bN qTree rem (Nat.add a 1) info' rs
                ((nk, Nat.div nx bN) :: nt)
            else none
          | _ => none
        else checkDigits W c suf pu pow6W bR bN qTree rem (Nat.add a 1) info' rs ns

def skipLtB (bB target : Nat) : Nat → PStream → PStream
  | 0, s => s
  | _ + 1, [] => []
  | j + 1, (0, _) :: t => skipLtB bB target j t
  | j + 1, (1, x) :: t =>
    if Nat.ble (Nat.add (Nat.div (Nat.mod x bB) 256) 1) target then
      skipLtB bB target j t
    else (1, x) :: t
  | j + 1, (k + 1, x) :: t =>
    if Nat.ble (Nat.add (Nat.div (Nat.mod x bB) 256) 1) target then
      skipLtB bB target j ((k, Nat.div x bB) :: t)
    else (k + 1, x) :: t

def mergeBlk (W c pow6W bPref bB bR bN : Nat) (qTree : QTree) :
    Nat → Nat → PStream → PStream → PStream → Option (PStream × PStream × PStream)
  | 0, _, bs, rs, ns => some (bs, rs, ns)
  | k + 1, px, bs, rs, ns =>
    let item := Nat.mod px bPref
    let pref := Nat.div item P48
    let info := Nat.mod item P48
    match skipLtB bB pref 32 bs with
    | [] => some ([], rs, ns)
    | (0, _) :: _ => none
    | (m + 1, bx) :: bs' =>
      let be := Nat.mod bx bB
      let bsuf := Nat.div be 256
      if Nat.beq bsuf pref then
        let pu := Nat.mod be 256
        match checkDigits W c pref pu pow6W bR bN qTree 6 0 info rs ns with
        | none => none
        | some (rs', ns') =>
          let bsNext := match m with | 0 => bs' | _ => (m, Nat.div bx bB) :: bs'
          mergeBlk W c pow6W bPref bB bR bN qTree k (Nat.div px bPref) bsNext rs' ns'
      else if Nat.ble (Nat.add bsuf 1) pref then none
      else mergeBlk W c pow6W bPref bB bR bN qTree k (Nat.div px bPref) ((m + 1, bx) :: bs') rs ns

def mergeStream (W c pow6W bPref bB bR bN : Nat) (qTree : QTree) :
    PStream → PStream → PStream → PStream → Bool
  | [], _, _, _ => true
  | (n, px) :: ps, bs, rs, ns =>
    match mergeBlk W c pow6W bPref bB bR bN qTree n px bs rs ns with
    | none => false
    | some (bs', rs', ns') => mergeStream W c pow6W bPref bB bR bN qTree ps bs' rs' ns'

def checkLayer (W pow6Wm1 pow6W bPref bB bR bN : Nat) (qTree : QTree)
    (prefS : PStream) (B R Bnext : Fin 6 → PStream) : Bool :=
  checkQTree qTree &&
  checkStrict1 bPref P48 prefS 0 &&
  checkPrefAll pow6Wm1 bB bPref B prefS &&
  checkStrict1 bB 256 (B 0) 0 && mergeStream W 0 pow6W bPref bB bR bN qTree prefS (B 0) (R 0) (Bnext 0) &&
  checkStrict1 bB 256 (B 1) 0 && mergeStream W 1 pow6W bPref bB bR bN qTree prefS (B 1) (R 1) (Bnext 1) &&
  checkStrict1 bB 256 (B 2) 0 && mergeStream W 2 pow6W bPref bB bR bN qTree prefS (B 2) (R 2) (Bnext 2) &&
  checkStrict1 bB 256 (B 3) 0 && mergeStream W 3 pow6W bPref bB bR bN qTree prefS (B 3) (R 3) (Bnext 3) &&
  checkStrict1 bB 256 (B 4) 0 && mergeStream W 4 pow6W bPref bB bR bN qTree prefS (B 4) (R 4) (Bnext 4) &&
  checkStrict1 bB 256 (B 5) 0 && mergeStream W 5 pow6W bPref bB bR bN qTree prefS (B 5) (R 5) (Bnext 5)

end Conjectures.Cuts.Refute5324dc20471a1d3d4abe8db4
