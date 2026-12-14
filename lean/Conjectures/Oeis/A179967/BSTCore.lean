noncomputable section

namespace A179967BSTCore

inductive BST where
  | e : BST
  | f : Nat → Nat → BST
  | b : Nat → Nat → BST → BST → BST

noncomputable def BST.getAux (q : Nat) : BST → Nat
  | .e => 0
  | .f k w => match Nat.beq q k with | true => w | false => 0
  | .b k w lt rt =>
    match Nat.beq q k with
    | true => w
    | false =>
      match Nat.blt q k with
      | true => BST.getAux q lt
      | false => BST.getAux q rt

theorem BST.getAux_f (q k w : Nat) :
    BST.getAux q (.f k w) = if q == k then w else 0 := by
  unfold BST.getAux; change (match q == k with | true => w | false => 0) = _; cases q == k <;> rfl

theorem BST.getAux_b (q k w : Nat) (lt rt : BST) :
    BST.getAux q (.b k w lt rt) =
      if q == k then w else if Nat.blt q k then BST.getAux q lt else BST.getAux q rt := by
  change (match q == k with | true => w | false => match Nat.blt q k with | true => BST.getAux q lt | false => BST.getAux q rt) = _
  cases q == k <;> cases Nat.blt q k <;> rfl

noncomputable def BST.get (t : BST) (q : Nat) : Nat :=
  match q with
  | 0 => BST.getAux 0 t
  | m + 1 => BST.getAux (m + 1) t

theorem BST.get_eq (t : BST) (q : Nat) : t.get q = BST.getAux q t := by cases q <;> rfl

noncomputable def BST.checkSortedSum : Bool → Nat → Bool → Nat → BST → Bool × Nat
  | _, _, _, _, .e => (true, 0)
  | hasLo, lo, hasHi, hi, .f k w =>
    ((!hasLo || Nat.blt lo k) && (!hasHi || Nat.blt k hi), w)
  | hasLo, lo, hasHi, hi, .b k w lt rt =>
    let okLo := !hasLo || Nat.blt lo k
    let okHi := !hasHi || Nat.blt k hi
    let (okL, sL) := BST.checkSortedSum hasLo lo true k lt
    let (okR, sR) := BST.checkSortedSum true k hasHi hi rt
    (okLo && okHi && okL && okR, sL + w + sR)

noncomputable def BST.checkAll (P : Nat → Nat → Bool) : BST → Bool
  | .e => true
  | .f k w => P k w
  | .b k w lt rt => P k w && BST.checkAll P lt && BST.checkAll P rt

noncomputable def BST.sumMap (f : Nat → Nat → Nat) : BST → Nat
  | .e => 0
  | .f k w => f k w
  | .b k w lt rt => f k w + BST.sumMap f lt + BST.sumMap f rt

theorem BST.checkAll_node {P : Nat → Nat → Bool} {k w : Nat} {lt rt : BST}
    (hc : P k w = true) (hl : lt.checkAll P = true) (hr : rt.checkAll P = true) :
    (BST.b k w lt rt).checkAll P = true := by simp [BST.checkAll, hc, hl, hr]

theorem BST.sumMap_node {f : Nat → Nat → Nat} {k w sL sR s : Nat} {lt rt : BST}
    (hl : lt.sumMap f = sL) (hr : rt.sumMap f = sR) (hs : f k w + sL + sR = s) :
    (BST.b k w lt rt).sumMap f = s := by simp [BST.sumMap, hl, hr, hs]

theorem BST.checkSortedSum_node {hasLo hasHi : Bool} {lo hi k w sL sR s : Nat} {lt rt : BST}
    (hok : ((!hasLo || Nat.blt lo k) && (!hasHi || Nat.blt k hi)) = true)
    (hl : BST.checkSortedSum hasLo lo true k lt = (true, sL))
    (hr : BST.checkSortedSum true k hasHi hi rt = (true, sR))
    (hs : sL + w + sR = s) :
    BST.checkSortedSum hasLo lo hasHi hi (BST.b k w lt rt) = (true, s) := by
  simp only [BST.checkSortedSum, hl, hr, Bool.and_true]
  cases h1 : (!hasLo || Nat.blt lo k) <;> cases h2 : (!hasHi || Nat.blt k hi) <;> simp [h1, h2] at hok ⊢
  exact hs


noncomputable def Safe9 (k : Nat) : Bool :=
  Nat.blt k 134217728 && Nat.blt (k % 8) 7 && Nat.blt ((k / 8) % 8) 7 &&
  Nat.blt ((k / 64) % 8) 7 && Nat.blt ((k / 512) % 8) 7 && Nat.blt ((k / 4096) % 8) 7 &&
  Nat.blt ((k / 32768) % 8) 7 && Nat.blt ((k / 262144) % 8) 7 &&
  Nat.blt ((k / 2097152) % 8) 7 && Nat.blt (k / 16777216) 7


noncomputable def SafeUC9 (k : Nat) : Bool := Safe9 k && Nat.blt (k % 8) 6


noncomputable def okBound9 (lim k : Nat) : Bool :=
  Nat.ble ((k / 262144) % 8 + (k / 2097152) % 8 + (k / 16777216) % 8) lim &&
  Nat.ble ((k / 64) % 8 + (k / 32768) % 8 + (k / 16777216) % 8) lim


noncomputable def okFinal9 (k : Nat) : Bool :=
  (k / 16777216) % 8 == 0 &&
  Nat.ble ((k / 262144) % 8 + (k / 2097152) % 8) 1 &&
  Nat.ble ((k / 64) % 8 + (k / 32768) % 8) 1


-- Explicit 12-term stepC, stepUC, stepV, stepX predecessors and outgoing masses
noncomputable def predC (prev : BST) (k : Nat) : Nat :=
  let uu := k % 8; let uv := (k / 8) % 8; let uc := (k / 64) % 8
  let vu := (k / 512) % 8; let vv := (k / 4096) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8; let cc := k / 16777216
  (if cc != 0 then prev.get (k - 16777216) else 0) +
  (if uc != 0 && Nat.blt uu 7 then prev.get (k - 63) * (uu + 1) else 0) +
  (if vc != 0 && Nat.blt vu 7 then prev.get (k - 32256) * (vu + 1) else 0) +
  (if cc != 0 && Nat.blt cu 7 then prev.get (k - 16515072) * (cu + 1) else 0) +
  (if cu != 0 && Nat.blt uu 7 then prev.get (k - 262143) * (uu + 1) else 0) +
  (if cv != 0 && Nat.blt uv 7 then prev.get (k - 2097144) * (uv + 1) else 0) +
  (if cc != 0 && Nat.blt uc 7 then prev.get (k - 16777152) * (uc + 1) else 0) +
  (if Nat.blt uu 7 then prev.get (k + 1) * ((uu + 1) * (uu + uv + uc + vu + cu)) else 0) +
  (if vv != 0 && Nat.blt vu 7 && Nat.blt uv 7 then prev.get (k - 3576) * ((vu + 1) * (uv + 1)) else 0) +
  (if vc != 0 && Nat.blt vu 7 && Nat.blt uc 7 then prev.get (k - 32192) * ((vu + 1) * (uc + 1)) else 0) +
  (if cv != 0 && Nat.blt cu 7 && Nat.blt uv 7 then prev.get (k - 1835000) * ((cu + 1) * (uv + 1)) else 0) +
  (if cc != 0 && Nat.blt cu 7 && Nat.blt uc 7 then prev.get (k - 16515008) * ((cu + 1) * (uc + 1)) else 0)


noncomputable def predUC (prev : BST) (k : Nat) : Nat :=
  let uu := k % 8; let uv := (k / 8) % 8; let uc := (k / 64) % 8
  let vu := (k / 512) % 8; let vv := (k / 4096) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8; let cc := k / 16777216
  (if cc != 0 && uu != 0 then prev.get (k - 16777217) else 0) +
  (if uc != 0 && Nat.blt uu 7 then prev.get (k - 64) * (uu + 1) else 0) +
  (if vc != 0 && uu != 0 && Nat.blt vu 7 then prev.get (k - 32257) * (vu + 1) else 0) +
  (if cc != 0 && uu != 0 && Nat.blt cu 7 then prev.get (k - 16515073) * (cu + 1) else 0) +
  (if cu != 0 && Nat.blt uu 7 then prev.get (k - 262144) * (uu + 1) else 0) +
  (if cv != 0 && uu != 0 && Nat.blt uv 7 then prev.get (k - 2097145) * (uv + 1) else 0) +
  (if cc != 0 && uu != 0 && Nat.blt uc 7 then prev.get (k - 16777153) * (uc + 1) else 0) +
  (if Nat.blt uu 7 then prev.get k * ((uu + 1) * (uu + uv + uc + vu + cu)) else 0) +
  (if vv != 0 && uu != 0 && Nat.blt vu 7 && Nat.blt uv 7 then prev.get (k - 3577) * ((vu + 1) * (uv + 1)) else 0) +
  (if vc != 0 && uu != 0 && Nat.blt vu 7 && Nat.blt uc 7 then prev.get (k - 32193) * ((vu + 1) * (uc + 1)) else 0) +
  (if cv != 0 && uu != 0 && Nat.blt cu 7 && Nat.blt uv 7 then prev.get (k - 1835001) * ((cu + 1) * (uv + 1)) else 0) +
  (if cc != 0 && uu != 0 && Nat.blt cu 7 && Nat.blt uc 7 then prev.get (k - 16515009) * ((cu + 1) * (uc + 1)) else 0)


noncomputable def predV (prev : BST) (k : Nat) : Nat :=
  let uu := k % 8; let uv := (k / 8) % 8; let uc := (k / 64) % 8
  let vu := (k / 512) % 8; let vv := (k / 4096) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8; let cc := k / 16777216
  (if vv != 0 then prev.get (k - 4096) else 0) +
  (if cv != 0 && Nat.blt cc 7 then prev.get (k + 14680064) * (cc + 1) else 0) +
  (if uv != 0 && Nat.blt uc 7 then prev.get (k + 56) * (uc + 1) else 0) +
  (if vv != 0 && Nat.blt vc 7 then prev.get (k + 28672) * (vc + 1) else 0) +
  (if vc != 0 && Nat.blt cc 7 then prev.get (k + 16744448) * (cc + 1) else 0) +
  (if vu != 0 && Nat.blt cu 7 then prev.get (k + 261632) * (cu + 1) else 0) +
  (if vv != 0 && Nat.blt cv 7 then prev.get (k + 2093056) * (cv + 1) else 0) +
  (if Nat.blt cc 7 then prev.get (k + 16777216) * ((cc + 1) * (cc + cu + cv + uc + vc)) else 0) +
  (if uu != 0 && Nat.blt uc 7 && Nat.blt cu 7 then prev.get (k + 262207) * ((uc + 1) * (cu + 1)) else 0) +
  (if uv != 0 && Nat.blt uc 7 && Nat.blt cv 7 then prev.get (k + 2097208) * ((uc + 1) * (cv + 1)) else 0) +
  (if vu != 0 && Nat.blt vc 7 && Nat.blt cu 7 then prev.get (k + 294400) * ((vc + 1) * (cu + 1)) else 0) +
  (if vv != 0 && Nat.blt vc 7 && Nat.blt cv 7 then prev.get (k + 2125824) * ((vc + 1) * (cv + 1)) else 0)


noncomputable def predX (prev : BST) (k : Nat) : Nat :=
  let uu := k % 8; let uv := (k / 8) % 8; let uc := (k / 64) % 8
  let vu := (k / 512) % 8; let vv := (k / 4096) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8; let cc := k / 16777216
  (if uv != 0 then prev.get (k - 8) else 0) +
  (if cv != 0 && Nat.blt cc 7 then prev.get (k + 14680064) * (cc + 1) else 0) +
  (if uv != 0 && Nat.blt uc 7 then prev.get (k + 56) * (uc + 1) else 0) +
  (if vv != 0 && Nat.blt vc 7 then prev.get (k + 28672) * (vc + 1) else 0) +
  (if uu != 0 && Nat.blt cu 7 then prev.get (k + 262143) * (cu + 1) else 0) +
  (if uv != 0 && Nat.blt cv 7 then prev.get (k + 2097144) * (cv + 1) else 0) +
  (if uc != 0 && Nat.blt cc 7 then prev.get (k + 16777152) * (cc + 1) else 0) +
  (if Nat.blt cc 7 then prev.get (k + 16777216) * ((cc + 1) * (cc + cu + cv + uc + vc)) else 0) +
  (if uu != 0 && Nat.blt uc 7 && Nat.blt cu 7 then prev.get (k + 262207) * ((uc + 1) * (cu + 1)) else 0) +
  (if uv != 0 && Nat.blt uc 7 && Nat.blt cv 7 then prev.get (k + 2097208) * ((uc + 1) * (cv + 1)) else 0) +
  (if vu != 0 && Nat.blt vc 7 && Nat.blt cu 7 then prev.get (k + 294400) * ((vc + 1) * (cu + 1)) else 0) +
  (if vv != 0 && Nat.blt vc 7 && Nat.blt cv 7 then prev.get (k + 2125824) * ((vc + 1) * (cv + 1)) else 0)


noncomputable def outMassC (lim k w : Nat) : Nat :=
  let uu := k % 8; let uv := (k / 8) % 8; let uc := (k / 64) % 8
  let vu := (k / 512) % 8; let cu := (k / 262144) % 8
  let diag := uu * ((uu - 1) + uv + uc + vu + cu)
  w * (
    (if okBound9 lim (k + 16777216) then 1 else 0) +
    (if uu != 0 && okBound9 lim (k + 63) then uu else 0) +
    (if vu != 0 && okBound9 lim (k + 32256) then vu else 0) +
    (if cu != 0 && okBound9 lim (k + 16515072) then cu else 0) +
    (if uu != 0 && okBound9 lim (k + 262143) then uu else 0) +
    (if uv != 0 && okBound9 lim (k + 2097144) then uv else 0) +
    (if uc != 0 && okBound9 lim (k + 16777152) then uc else 0) +
    (if diag != 0 && okBound9 lim (k - 1) then diag else 0) +
    (if vu != 0 && uv != 0 && okBound9 lim (k + 3576) then vu * uv else 0) +
    (if vu != 0 && uc != 0 && okBound9 lim (k + 32192) then vu * uc else 0) +
    (if cu != 0 && uv != 0 && okBound9 lim (k + 1835000) then cu * uv else 0) +
    (if cu != 0 && uc != 0 && okBound9 lim (k + 16515008) then cu * uc else 0))


noncomputable def outMassUC (lim k w : Nat) : Nat := outMassC lim (k + 1) w


noncomputable def outMassV (isLast : Bool) (lim k w : Nat) : Nat :=
  let uc := (k / 64) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8
  let cc := (k / 16777216) % 8
  let ok := if isLast then okFinal9 else okBound9 lim
  let diag := if cc == 0 then 0 else cc * ((cc - 1) + cu + cv + uc + vc)
  w * (
    (if ok (k + 4096) then 1 else 0) +
    (if cc != 0 && ok (k - 14680064) then cc else 0) +
    (if uc != 0 && ok (k - 56) then uc else 0) +
    (if vc != 0 && ok (k - 28672) then vc else 0) +
    (if cc != 0 && ok (k - 16744448) then cc else 0) +
    (if cu != 0 && ok (k - 261632) then cu else 0) +
    (if cv != 0 && ok (k - 2093056) then cv else 0) +
    (if diag != 0 && ok (k - 16777216) then diag else 0) +
    (if uc != 0 && cu != 0 && ok (k - 262207) then uc * cu else 0) +
    (if uc != 0 && cv != 0 && ok (k - 2097208) then uc * cv else 0) +
    (if vc != 0 && cu != 0 && ok (k - 294400) then vc * cu else 0) +
    (if vc != 0 && cv != 0 && ok (k - 2125824) then vc * cv else 0))


noncomputable def outMassX (k w : Nat) : Nat :=
  let uc := (k / 64) % 8; let vc := (k / 32768) % 8
  let cu := (k / 262144) % 8; let cv := (k / 2097152) % 8
  let cc := (k / 16777216) % 8
  let diag := if cc == 0 then 0 else cc * ((cc - 1) + cu + cv + uc + vc)
  w * (
    (if okFinal9 (k + 8) then 1 else 0) +
    (if cc != 0 && okFinal9 (k - 14680064) then cc else 0) +
    (if uc != 0 && okFinal9 (k - 56) then uc else 0) +
    (if vc != 0 && okFinal9 (k - 28672) then vc else 0) +
    (if cu != 0 && okFinal9 (k - 262143) then cu else 0) +
    (if cv != 0 && okFinal9 (k - 2097144) then cv else 0) +
    (if cc != 0 && okFinal9 (k - 16777152) then cc else 0) +
    (if diag != 0 && okFinal9 (k - 16777216) then diag else 0) +
    (if uc != 0 && cu != 0 && okFinal9 (k - 262207) then uc * cu else 0) +
    (if uc != 0 && cv != 0 && okFinal9 (k - 2097208) then uc * cv else 0) +
    (if vc != 0 && cu != 0 && okFinal9 (k - 294400) then vc * cu else 0) +
    (if vc != 0 && cv != 0 && okFinal9 (k - 2125824) then vc * cv else 0))


-- Fast pure-Nat closure evaluator + definitional match to H2's cls

noncomputable def rfFast (m : Nat) : Nat → Nat
  | 0 => 1
  | r + 1 => (m + r) * rfFast m r


noncomputable def factFast : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factFast n


noncomputable def coreFast (a b c d x y : Nat) : Nat :=
  if a + y == d + x then factFast a * factFast d * rfFast (a + 1 - x) c * rfFast (a + y) b else 0


noncomputable def cwsFast (a b c d x u v : Nat) : Nat :=
  if u + v == 0 then
    if a + b + c + d == 0 then 1
    else a * coreFast (a - 1) b c d x 1 + b * coreFast a (b - 1) c d x 1 +
         c * coreFast a b (c - 1) d x 0 + d * coreFast a b c (d - 1) x 0
  else coreFast a b c d x u


noncomputable def clsKey9 (k : Nat) : Nat :=
  let a := k % 8; let b := (k / 8) % 8; let c := (k / 512) % 8; let d := (k / 4096) % 8
  let su := (k / 262144) % 8; let ut := (k / 64) % 8; let sv := (k / 2097152) % 8; let vt := (k / 32768) % 8
  if a + b + c + d + su + ut + sv + vt == 0 then 0
  else if su + sv == 0 then
    if a + b + c + d + ut + vt == 1 then 1
    else a * cwsFast (a - 1) b c d 0 ut vt + b * cwsFast a (b - 1) c d 1 ut vt +
         c * cwsFast a b (c - 1) d 0 ut vt + d * cwsFast a b c (d - 1) 1 ut vt
  else cwsFast a b c d sv ut vt


end A179967BSTCore
