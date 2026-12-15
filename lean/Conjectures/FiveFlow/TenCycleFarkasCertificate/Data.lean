import Conjectures.FiveFlow.TenCycleFarkasCertificate.DataPart0

namespace Conjectures.FiveFlow.TenCycleFarkasCertificateAux

def C_const : Int := 1236937690122972016230940254809286065938308828108207219844875573399260

def witnessList : List (Nat × Int) := witnessPart0

def nz0Count : Nat → Int
  | 0 => 1
  | 1 => 0
  | 2 => 4
  | 3 => 12
  | 4 => 52
  | 5 => 204
  | 6 => 820
  | 7 => 3276
  | 8 => 13108
  | 9 => 52428
  | 10 => 209716
  | _ => 0

def popK (m : Nat) : Nat := (Nat.land m 1) + (Nat.land (Nat.shiftRight m 1) 1) + (Nat.land (Nat.shiftRight m 2) 1) + (Nat.land (Nat.shiftRight m 3) 1) + (Nat.land (Nat.shiftRight m 4) 1) + (Nat.land (Nat.shiftRight m 5) 1) + (Nat.land (Nat.shiftRight m 6) 1) + (Nat.land (Nat.shiftRight m 7) 1) + (Nat.land (Nat.shiftRight m 8) 1) + (Nat.land (Nat.shiftRight m 9) 1)

def dihMask (d m : Nat) : Nat :=
  (if Nat.beq (Nat.land m 1) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (0 + d) % 10 else 9 - ((0 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 2) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (1 + d) % 10 else 9 - ((1 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 4) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (2 + d) % 10 else 9 - ((2 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 8) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (3 + d) % 10 else 9 - ((3 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 16) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (4 + d) % 10 else 9 - ((4 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 32) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (5 + d) % 10 else 9 - ((5 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 64) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (6 + d) % 10 else 9 - ((6 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 128) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (7 + d) % 10 else 9 - ((7 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 256) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (8 + d) % 10 else 9 - ((8 + (d - 10)) % 10))) +
  (if Nat.beq (Nat.land m 512) 0 then 0 else Nat.shiftLeft 1 (if d < 10 then (9 + d) % 10 else 9 - ((9 + (d - 10)) % 10)))

def rot1Mask (m : Nat) : Nat :=
  Nat.lor (Nat.land (Nat.shiftLeft m 1) 1023) (Nat.shiftRight m 9)

def revMask (m : Nat) : Nat :=
  (if Nat.beq (Nat.land m 1) 0 then 0 else 512) +
  (if Nat.beq (Nat.land m 2) 0 then 0 else 256) +
  (if Nat.beq (Nat.land m 4) 0 then 0 else 128) +
  (if Nat.beq (Nat.land m 8) 0 then 0 else 64) +
  (if Nat.beq (Nat.land m 16) 0 then 0 else 32) +
  (if Nat.beq (Nat.land m 32) 0 then 0 else 16) +
  (if Nat.beq (Nat.land m 64) 0 then 0 else 8) +
  (if Nat.beq (Nat.land m 128) 0 then 0 else 4) +
  (if Nat.beq (Nat.land m 256) 0 then 0 else 2) +
  (if Nat.beq (Nat.land m 512) 0 then 0 else 1)

def minDihAux (m : Nat) : Nat → Nat → Nat
  | 0, best => best
  | d + 1, best =>
    let v := dihMask d m
    minDihAux m d (if v < best then v else best)

def minDihMask (m : Nat) : Nat := minDihAux m 20 m

def firstBitK (m : Nat) : Nat :=
  if !Nat.beq (Nat.land m 1) 0 then 0
  else if !Nat.beq (Nat.land m 2) 0 then 1
  else if !Nat.beq (Nat.land m 4) 0 then 2
  else if !Nat.beq (Nat.land m 8) 0 then 3
  else if !Nat.beq (Nat.land m 16) 0 then 4
  else if !Nat.beq (Nat.land m 32) 0 then 5
  else if !Nat.beq (Nat.land m 64) 0 then 6
  else if !Nat.beq (Nat.land m 128) 0 then 7
  else if !Nat.beq (Nat.land m 256) 0 then 8
  else 9

def checkVecExt (code : Nat) : Bool :=
  let v0 := (code / 262144) % 4 + 1
  let v1 := (code / 65536) % 4 + 1
  let v2 := (code / 16384) % 4 + 1
  let v3 := (code / 4096) % 4 + 1
  let v4 := (code / 1024) % 4 + 1
  let v5 := (code / 256) % 4 + 1
  let v6 := (code / 64) % 4 + 1
  let v7 := (code / 16) % 4 + 1
  let v8 := (code / 4) % 4 + 1
  let v9 := (code / 1) % 4 + 1
  let p0 := 0
  let p1 := (p0 + v0) % 5
  let p2 := (p1 + v1) % 5
  let p3 := (p2 + v2) % 5
  let p4 := (p3 + v3) % 5
  let p5 := (p4 + v4) % 5
  let p6 := (p5 + v5) % 5
  let p7 := (p6 + v6) % 5
  let p8 := (p7 + v7) % 5
  let p9 := (p8 + v8) % 5
  let p10 := (p9 + v9) % 5
  let mask := Nat.lor (Nat.shiftLeft 1 p0) (Nat.lor (Nat.shiftLeft 1 p1) (Nat.lor (Nat.shiftLeft 1 p2) (Nat.lor (Nat.shiftLeft 1 p3) (Nat.lor (Nat.shiftLeft 1 p4) (Nat.lor (Nat.shiftLeft 1 p5) (Nat.lor (Nat.shiftLeft 1 p6) (Nat.lor (Nat.shiftLeft 1 p7) (Nat.lor (Nat.shiftLeft 1 p8) (Nat.shiftLeft 1 p9)))))))))
  Nat.beq p10 0 && !Nat.beq mask 31

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem witness_all_ext : witnessList.all (fun p => checkVecExt p.1) = true := rfl

inductive QTree where
  | empty : QTree
  | leaf4 : Int → Int → Int → Int → QTree
  | node : Nat → Nat → QTree → QTree → QTree → QTree → QTree

def sumQTree (m : Nat) : QTree → Int
  | .empty => 0
  | .leaf4 w0 w1 w2 w3 =>
    (if Nat.beq (Nat.land m 1) 0 then 0 else w0) +
    (if Nat.beq (Nat.land m 2) 0 then 0 else w1) +
    (if Nat.beq (Nat.land m 4) 0 then 0 else w2) +
    (if Nat.beq (Nat.land m 8) 0 then 0 else w3)
  | .node sh lm c0 c1 c2 c3 =>
    let m0 := Nat.land m lm
    let s0 := match Nat.beq m0 0 with | true => 0 | false => sumQTree m0 c0
    let r1 := Nat.shiftRight m sh
    match Nat.beq r1 0 with
    | true => s0
    | false =>
      let m1 := Nat.land r1 lm
      let s1 := match Nat.beq m1 0 with | true => 0 | false => sumQTree m1 c1
      let r2 := Nat.shiftRight r1 sh
      match Nat.beq r2 0 with
      | true => s0 + s1
      | false =>
        let m2 := Nat.land r2 lm
        let s2 := match Nat.beq m2 0 with | true => 0 | false => sumQTree m2 c2
        let r3 := Nat.shiftRight r2 sh
        let s3 := match Nat.beq r3 0 with | true => 0 | false => sumQTree r3 c3
        s0 + s1 + s2 + s3

def split4 (sh : Nat) (ws : List Int) : List Int × List Int × List Int × List Int :=
  let a0 := ws.take sh
  let r1 := ws.drop sh
  let a1 := r1.take sh
  let r2 := r1.drop sh
  let a2 := r2.take sh
  let a3 := r2.drop sh
  (a0, a1, a2, a3)

def mkLeaf4 : List Int → QTree
  | [] => .empty
  | [w0] => .leaf4 w0 0 0 0
  | [w0, w1] => .leaf4 w0 w1 0 0
  | [w0, w1, w2] => .leaf4 w0 w1 w2 0
  | w0 :: w1 :: w2 :: w3 :: _ => .leaf4 w0 w1 w2 w3

def buildQTree : Nat → List Int → QTree
  | 0, ws => mkLeaf4 ws
  | d + 1, ws =>
    match ws with
    | [] => .empty
    | _ :: _ =>
      let sh := 4 ^ (d + 1)
      let lm := Nat.shiftLeft 1 sh - 1
      let (a0, a1, a2, a3) := split4 sh ws
      .node sh lm (buildQTree d a0) (buildQTree d a1) (buildQTree d a2) (buildQTree d a3)

inductive ZTree where
  | leaf : Nat → ZTree
  | node : ZTree → ZTree → ZTree

def zGet (t : ZTree) (b : Nat) : Nat :=
  match t with
  | .leaf m => m
  | .node l r =>
    match Nat.beq (Nat.land b 1) 0 with
    | true => zGet l (Nat.shiftRight b 1)
    | false => zGet r (Nat.shiftRight b 1)

def minDihTree : ZTree := (.node (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 0) (.leaf 1)) (.node (.leaf 1) (.leaf 3))) (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 3) (.leaf 7)))) (.node (.node (.node (.leaf 1) (.leaf 9)) (.node (.leaf 5) (.leaf 11))) (.node (.node (.leaf 3) (.leaf 11)) (.node (.leaf 7) (.leaf 15))))) (.node (.node (.node (.node (.leaf 1) (.leaf 17)) (.node (.leaf 9) (.leaf 19))) (.node (.node (.leaf 5) (.leaf 21)) (.node (.leaf 11) (.leaf 23)))) (.node (.node (.node (.leaf 3) (.leaf 19)) (.node (.leaf 11) (.leaf 27))) (.node (.node (.leaf 7) (.leaf 23)) (.node (.leaf 15) (.leaf 31)))))) (.node (.node (.node (.node (.node (.leaf 1) (.leaf 33)) (.node (.leaf 17) (.leaf 35))) (.node (.node (.leaf 9) (.leaf 37)) (.node (.leaf 19) (.leaf 39)))) (.node (.node (.node (.leaf 5) (.leaf 37)) (.node (.leaf 21) (.leaf 43))) (.node (.node (.leaf 11) (.leaf 45)) (.node (.leaf 23) (.leaf 47))))) (.node (.node (.node (.node (.leaf 3) (.leaf 35)) (.node (.leaf 19) (.leaf 51))) (.node (.node (.leaf 11) (.leaf 43)) (.node (.leaf 27) (.leaf 55)))) (.node (.node (.node (.leaf 7) (.leaf 39)) (.node (.leaf 23) (.leaf 55))) (.node (.node (.leaf 15) (.leaf 47)) (.node (.leaf 31) (.leaf 63))))))) (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 17)) (.node (.leaf 33) (.leaf 35))) (.node (.node (.leaf 17) (.leaf 69)) (.node (.leaf 35) (.leaf 71)))) (.node (.node (.node (.leaf 9) (.leaf 73)) (.node (.leaf 37) (.leaf 75))) (.node (.node (.leaf 19) (.leaf 77)) (.node (.leaf 39) (.leaf 79))))) (.node (.node (.node (.node (.leaf 5) (.leaf 69)) (.node (.leaf 37) (.leaf 83))) (.node (.node (.leaf 21) (.leaf 85)) (.node (.leaf 43) (.leaf 87)))) (.node (.node (.node (.leaf 11) (.leaf 77)) (.node (.leaf 45) (.leaf 91))) (.node (.node (.leaf 23) (.leaf 93)) (.node (.leaf 47) (.leaf 95)))))) (.node (.node (.node (.node (.node (.leaf 3) (.leaf 35)) (.node (.leaf 35) (.leaf 99))) (.node (.node (.leaf 19) (.leaf 83)) (.node (.leaf 51) (.leaf 103)))) (.node (.node (.node (.leaf 11) (.leaf 75)) (.node (.leaf 43) (.leaf 107))) (.node (.node (.leaf 27) (.leaf 91)) (.node (.leaf 55) (.leaf 111))))) (.node (.node (.node (.node (.leaf 7) (.leaf 71)) (.node (.leaf 39) (.leaf 103))) (.node (.node (.leaf 23) (.leaf 87)) (.node (.leaf 55) (.leaf 119)))) (.node (.node (.node (.leaf 15) (.leaf 79)) (.node (.leaf 47) (.leaf 111))) (.node (.node (.leaf 31) (.leaf 95)) (.node (.leaf 63) (.leaf 127)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 9)) (.node (.leaf 17) (.leaf 19))) (.node (.node (.leaf 33) (.leaf 37)) (.node (.leaf 35) (.leaf 39)))) (.node (.node (.node (.leaf 17) (.leaf 73)) (.node (.leaf 69) (.leaf 77))) (.node (.node (.leaf 35) (.leaf 75)) (.node (.leaf 71) (.leaf 79))))) (.node (.node (.node (.node (.leaf 9) (.leaf 73)) (.node (.leaf 73) (.leaf 147))) (.node (.node (.leaf 37) (.leaf 149)) (.node (.leaf 75) (.leaf 151)))) (.node (.node (.node (.leaf 19) (.leaf 147)) (.node (.leaf 77) (.leaf 155))) (.node (.node (.leaf 39) (.leaf 151)) (.node (.leaf 79) (.leaf 159)))))) (.node (.node (.node (.node (.node (.leaf 5) (.leaf 37)) (.node (.leaf 69) (.leaf 83))) (.node (.node (.leaf 37) (.leaf 165)) (.node (.leaf 83) (.leaf 167)))) (.node (.node (.node (.leaf 21) (.leaf 149)) (.node (.leaf 85) (.leaf 171))) (.node (.node (.leaf 43) (.leaf 173)) (.node (.leaf 87) (.leaf 175))))) (.node (.node (.node (.node (.leaf 11) (.leaf 75)) (.node (.leaf 77) (.leaf 179))) (.node (.node (.leaf 45) (.leaf 173)) (.node (.leaf 91) (.leaf 183)))) (.node (.node (.node (.leaf 23) (.leaf 151)) (.node (.leaf 93) (.leaf 187))) (.node (.node (.leaf 47) (.leaf 189)) (.node (.leaf 95) (.leaf 191))))))) (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 19)) (.node (.leaf 35) (.leaf 51))) (.node (.node (.leaf 35) (.leaf 83)) (.node (.leaf 99) (.leaf 103)))) (.node (.node (.node (.leaf 19) (.leaf 147)) (.node (.leaf 83) (.leaf 179))) (.node (.node (.leaf 51) (.leaf 179)) (.node (.leaf 103) (.leaf 207))))) (.node (.node (.node (.node (.leaf 11) (.leaf 77)) (.node (.leaf 75) (.leaf 179))) (.node (.node (.leaf 43) (.leaf 171)) (.node (.leaf 107) (.leaf 215)))) (.node (.node (.node (.leaf 27) (.leaf 155)) (.node (.leaf 91) (.leaf 219))) (.node (.node (.leaf 55) (.leaf 187)) (.node (.leaf 111) (.leaf 223)))))) (.node (.node (.node (.node (.node (.leaf 7) (.leaf 39)) (.node (.leaf 71) (.leaf 103))) (.node (.node (.leaf 39) (.leaf 167)) (.node (.leaf 103) (.leaf 231)))) (.node (.node (.node (.leaf 23) (.leaf 151)) (.node (.leaf 87) (.leaf 215))) (.node (.node (.leaf 55) (.leaf 183)) (.node (.leaf 119) (.leaf 239))))) (.node (.node (.node (.node (.leaf 15) (.leaf 79)) (.node (.leaf 79) (.leaf 207))) (.node (.node (.leaf 47) (.leaf 175)) (.node (.leaf 111) (.leaf 239)))) (.node (.node (.node (.leaf 31) (.leaf 159)) (.node (.leaf 95) (.leaf 223))) (.node (.node (.leaf 63) (.leaf 191)) (.node (.leaf 127) (.leaf 255))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 5)) (.node (.leaf 9) (.leaf 11))) (.node (.node (.leaf 17) (.leaf 21)) (.node (.leaf 19) (.leaf 23)))) (.node (.node (.node (.leaf 33) (.leaf 37)) (.node (.leaf 37) (.leaf 45))) (.node (.node (.leaf 35) (.leaf 43)) (.node (.leaf 39) (.leaf 47))))) (.node (.node (.node (.node (.leaf 17) (.leaf 69)) (.node (.leaf 73) (.leaf 77))) (.node (.node (.leaf 69) (.leaf 85)) (.node (.leaf 77) (.leaf 93)))) (.node (.node (.node (.leaf 35) (.leaf 83)) (.node (.leaf 75) (.leaf 91))) (.node (.node (.leaf 71) (.leaf 87)) (.node (.leaf 79) (.leaf 95)))))) (.node (.node (.node (.node (.node (.leaf 9) (.leaf 37)) (.node (.leaf 73) (.leaf 75))) (.node (.node (.leaf 73) (.leaf 149)) (.node (.leaf 147) (.leaf 151)))) (.node (.node (.node (.leaf 37) (.leaf 165)) (.node (.leaf 149) (.leaf 173))) (.node (.node (.leaf 75) (.leaf 173)) (.node (.leaf 151) (.leaf 189))))) (.node (.node (.node (.node (.leaf 19) (.leaf 83)) (.node (.leaf 147) (.leaf 179))) (.node (.node (.leaf 77) (.leaf 171)) (.node (.leaf 155) (.leaf 187)))) (.node (.node (.node (.leaf 39) (.leaf 167)) (.node (.leaf 151) (.leaf 183))) (.node (.node (.leaf 79) (.leaf 175)) (.node (.leaf 159) (.leaf 191))))))) (.node (.node (.node (.node (.node (.node (.leaf 5) (.leaf 21)) (.node (.leaf 37) (.leaf 43))) (.node (.node (.leaf 69) (.leaf 85)) (.node (.leaf 83) (.leaf 87)))) (.node (.node (.node (.leaf 37) (.leaf 149)) (.node (.leaf 165) (.leaf 173))) (.node (.node (.leaf 83) (.leaf 171)) (.node (.leaf 167) (.leaf 175))))) (.node (.node (.node (.node (.leaf 21) (.leaf 85)) (.node (.leaf 149) (.leaf 171))) (.node (.node (.leaf 85) (.leaf 341)) (.node (.leaf 171) (.leaf 343)))) (.node (.node (.node (.leaf 43) (.leaf 171)) (.node (.leaf 173) (.leaf 347))) (.node (.node (.leaf 87) (.leaf 343)) (.node (.leaf 175) (.leaf 351)))))) (.node (.node (.node (.node (.node (.leaf 11) (.leaf 43)) (.node (.leaf 75) (.leaf 107))) (.node (.node (.leaf 77) (.leaf 171)) (.node (.leaf 179) (.leaf 215)))) (.node (.node (.node (.leaf 45) (.leaf 173)) (.node (.leaf 173) (.leaf 363))) (.node (.node (.leaf 91) (.leaf 347)) (.node (.leaf 183) (.leaf 367))))) (.node (.node (.node (.node (.leaf 23) (.leaf 87)) (.node (.leaf 151) (.leaf 215))) (.node (.node (.leaf 93) (.leaf 343)) (.node (.leaf 187) (.leaf 375)))) (.node (.node (.node (.leaf 47) (.leaf 175)) (.node (.leaf 189) (.leaf 367))) (.node (.node (.leaf 95) (.leaf 351)) (.node (.leaf 191) (.leaf 383)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 11)) (.node (.leaf 19) (.leaf 27))) (.node (.node (.leaf 35) (.leaf 43)) (.node (.leaf 51) (.leaf 55)))) (.node (.node (.node (.leaf 35) (.leaf 75)) (.node (.leaf 83) (.leaf 91))) (.node (.node (.leaf 99) (.leaf 107)) (.node (.leaf 103) (.leaf 111))))) (.node (.node (.node (.node (.leaf 19) (.leaf 77)) (.node (.leaf 147) (.leaf 155))) (.node (.node (.leaf 83) (.leaf 171)) (.node (.leaf 179) (.leaf 187)))) (.node (.node (.node (.leaf 51) (.leaf 179)) (.node (.leaf 179) (.leaf 219))) (.node (.node (.leaf 103) (.leaf 215)) (.node (.leaf 207) (.leaf 223)))))) (.node (.node (.node (.node (.node (.leaf 11) (.leaf 45)) (.node (.leaf 77) (.leaf 91))) (.node (.node (.leaf 75) (.leaf 173)) (.node (.leaf 179) (.leaf 183)))) (.node (.node (.node (.leaf 43) (.leaf 173)) (.node (.leaf 171) (.leaf 347))) (.node (.node (.leaf 107) (.leaf 363)) (.node (.leaf 215) (.leaf 367))))) (.node (.node (.node (.node (.leaf 27) (.leaf 91)) (.node (.leaf 155) (.leaf 219))) (.node (.node (.leaf 91) (.leaf 347)) (.node (.leaf 219) (.leaf 439)))) (.node (.node (.node (.leaf 55) (.leaf 183)) (.node (.leaf 187) (.leaf 439))) (.node (.node (.leaf 111) (.leaf 367)) (.node (.leaf 223) (.leaf 447))))))) (.node (.node (.node (.node (.node (.node (.leaf 7) (.leaf 23)) (.node (.leaf 39) (.leaf 55))) (.node (.node (.leaf 71) (.leaf 87)) (.node (.leaf 103) (.leaf 119)))) (.node (.node (.node (.leaf 39) (.leaf 151)) (.node (.leaf 167) (.leaf 183))) (.node (.node (.leaf 103) (.leaf 215)) (.node (.leaf 231) (.leaf 239))))) (.node (.node (.node (.node (.leaf 23) (.leaf 93)) (.node (.leaf 151) (.leaf 187))) (.node (.node (.leaf 87) (.leaf 343)) (.node (.leaf 215) (.leaf 375)))) (.node (.node (.node (.leaf 55) (.leaf 187)) (.node (.leaf 183) (.leaf 439))) (.node (.node (.leaf 119) (.leaf 375)) (.node (.leaf 239) (.leaf 479)))))) (.node (.node (.node (.node (.node (.leaf 15) (.leaf 47)) (.node (.leaf 79) (.leaf 111))) (.node (.node (.leaf 79) (.leaf 175)) (.node (.leaf 207) (.leaf 239)))) (.node (.node (.node (.leaf 47) (.leaf 189)) (.node (.leaf 175) (.leaf 367))) (.node (.node (.leaf 111) (.leaf 367)) (.node (.leaf 239) (.leaf 495))))) (.node (.node (.node (.node (.leaf 31) (.leaf 95)) (.node (.leaf 159) (.leaf 223))) (.node (.node (.leaf 95) (.leaf 351)) (.node (.leaf 223) (.leaf 479)))) (.node (.node (.node (.leaf 63) (.leaf 191)) (.node (.leaf 191) (.leaf 447))) (.node (.node (.leaf 127) (.leaf 383)) (.node (.leaf 255) (.leaf 511)))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 1) (.leaf 3)) (.node (.leaf 5) (.leaf 7))) (.node (.node (.leaf 9) (.leaf 11)) (.node (.leaf 11) (.leaf 15)))) (.node (.node (.node (.leaf 17) (.leaf 19)) (.node (.leaf 21) (.leaf 23))) (.node (.node (.leaf 19) (.leaf 27)) (.node (.leaf 23) (.leaf 31))))) (.node (.node (.node (.node (.leaf 33) (.leaf 35)) (.node (.leaf 37) (.leaf 39))) (.node (.node (.leaf 37) (.leaf 43)) (.node (.leaf 45) (.leaf 47)))) (.node (.node (.node (.leaf 35) (.leaf 51)) (.node (.leaf 43) (.leaf 55))) (.node (.node (.leaf 39) (.leaf 55)) (.node (.leaf 47) (.leaf 63)))))) (.node (.node (.node (.node (.node (.leaf 17) (.leaf 35)) (.node (.leaf 69) (.leaf 71))) (.node (.node (.leaf 73) (.leaf 75)) (.node (.leaf 77) (.leaf 79)))) (.node (.node (.node (.leaf 69) (.leaf 83)) (.node (.leaf 85) (.leaf 87))) (.node (.node (.leaf 77) (.leaf 91)) (.node (.leaf 93) (.leaf 95))))) (.node (.node (.node (.node (.leaf 35) (.leaf 99)) (.node (.leaf 83) (.leaf 103))) (.node (.node (.leaf 75) (.leaf 107)) (.node (.leaf 91) (.leaf 111)))) (.node (.node (.node (.leaf 71) (.leaf 103)) (.node (.leaf 87) (.leaf 119))) (.node (.node (.leaf 79) (.leaf 111)) (.node (.leaf 95) (.leaf 127))))))) (.node (.node (.node (.node (.node (.node (.leaf 9) (.leaf 19)) (.node (.leaf 37) (.leaf 39))) (.node (.node (.leaf 73) (.leaf 77)) (.node (.leaf 75) (.leaf 79)))) (.node (.node (.node (.leaf 73) (.leaf 147)) (.node (.leaf 149) (.leaf 151))) (.node (.node (.leaf 147) (.leaf 155)) (.node (.leaf 151) (.leaf 159))))) (.node (.node (.node (.node (.leaf 37) (.leaf 83)) (.node (.leaf 165) (.leaf 167))) (.node (.node (.leaf 149) (.leaf 171)) (.node (.leaf 173) (.leaf 175)))) (.node (.node (.node (.leaf 75) (.leaf 179)) (.node (.leaf 173) (.leaf 183))) (.node (.node (.leaf 151) (.leaf 187)) (.node (.leaf 189) (.leaf 191)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 51)) (.node (.leaf 83) (.leaf 103))) (.node (.node (.leaf 147) (.leaf 179)) (.node (.leaf 179) (.leaf 207)))) (.node (.node (.node (.leaf 77) (.leaf 179)) (.node (.leaf 171) (.leaf 215))) (.node (.node (.leaf 155) (.leaf 219)) (.node (.leaf 187) (.leaf 223))))) (.node (.node (.node (.node (.leaf 39) (.leaf 103)) (.node (.leaf 167) (.leaf 231))) (.node (.node (.leaf 151) (.leaf 215)) (.node (.leaf 183) (.leaf 239)))) (.node (.node (.node (.leaf 79) (.leaf 207)) (.node (.leaf 175) (.leaf 239))) (.node (.node (.leaf 159) (.leaf 223)) (.node (.leaf 191) (.leaf 255)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 5) (.leaf 11)) (.node (.leaf 21) (.leaf 23))) (.node (.node (.leaf 37) (.leaf 45)) (.node (.leaf 43) (.leaf 47)))) (.node (.node (.node (.leaf 69) (.leaf 77)) (.node (.leaf 85) (.leaf 93))) (.node (.node (.leaf 83) (.leaf 91)) (.node (.leaf 87) (.leaf 95))))) (.node (.node (.node (.node (.leaf 37) (.leaf 75)) (.node (.leaf 149) (.leaf 151))) (.node (.node (.leaf 165) (.leaf 173)) (.node (.leaf 173) (.leaf 189)))) (.node (.node (.node (.leaf 83) (.leaf 179)) (.node (.leaf 171) (.leaf 187))) (.node (.node (.leaf 167) (.leaf 183)) (.node (.leaf 175) (.leaf 191)))))) (.node (.node (.node (.node (.node (.leaf 21) (.leaf 43)) (.node (.leaf 85) (.leaf 87))) (.node (.node (.leaf 149) (.leaf 173)) (.node (.leaf 171) (.leaf 175)))) (.node (.node (.node (.leaf 85) (.leaf 171)) (.node (.leaf 341) (.leaf 343))) (.node (.node (.leaf 171) (.leaf 347)) (.node (.leaf 343) (.leaf 351))))) (.node (.node (.node (.node (.leaf 43) (.leaf 107)) (.node (.leaf 171) (.leaf 215))) (.node (.node (.leaf 173) (.leaf 363)) (.node (.leaf 347) (.leaf 367)))) (.node (.node (.node (.leaf 87) (.leaf 215)) (.node (.leaf 343) (.leaf 375))) (.node (.node (.leaf 175) (.leaf 367)) (.node (.leaf 351) (.leaf 383))))))) (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 27)) (.node (.leaf 43) (.leaf 55))) (.node (.node (.leaf 75) (.leaf 91)) (.node (.leaf 107) (.leaf 111)))) (.node (.node (.node (.leaf 77) (.leaf 155)) (.node (.leaf 171) (.leaf 187))) (.node (.node (.leaf 179) (.leaf 219)) (.node (.leaf 215) (.leaf 223))))) (.node (.node (.node (.node (.leaf 45) (.leaf 91)) (.node (.leaf 173) (.leaf 183))) (.node (.node (.leaf 173) (.leaf 347)) (.node (.leaf 363) (.leaf 367)))) (.node (.node (.node (.leaf 91) (.leaf 219)) (.node (.leaf 347) (.leaf 439))) (.node (.node (.leaf 183) (.leaf 439)) (.node (.leaf 367) (.leaf 447)))))) (.node (.node (.node (.node (.node (.leaf 23) (.leaf 55)) (.node (.leaf 87) (.leaf 119))) (.node (.node (.leaf 151) (.leaf 183)) (.node (.leaf 215) (.leaf 239)))) (.node (.node (.node (.leaf 93) (.leaf 187)) (.node (.leaf 343) (.leaf 375))) (.node (.node (.leaf 187) (.leaf 439)) (.node (.leaf 375) (.leaf 479))))) (.node (.node (.node (.node (.leaf 47) (.leaf 111)) (.node (.leaf 175) (.leaf 239))) (.node (.node (.leaf 189) (.leaf 367)) (.node (.leaf 367) (.leaf 495)))) (.node (.node (.node (.leaf 95) (.leaf 223)) (.node (.leaf 351) (.leaf 479))) (.node (.node (.leaf 191) (.leaf 447)) (.node (.leaf 383) (.leaf 511))))))))) (.node (.node (.node (.node (.node (.node (.node (.node (.leaf 3) (.leaf 7)) (.node (.leaf 11) (.leaf 15))) (.node (.node (.leaf 19) (.leaf 23)) (.node (.leaf 27) (.leaf 31)))) (.node (.node (.node (.leaf 35) (.leaf 39)) (.node (.leaf 43) (.leaf 47))) (.node (.node (.leaf 51) (.leaf 55)) (.node (.leaf 55) (.leaf 63))))) (.node (.node (.node (.node (.leaf 35) (.leaf 71)) (.node (.leaf 75) (.leaf 79))) (.node (.node (.leaf 83) (.leaf 87)) (.node (.leaf 91) (.leaf 95)))) (.node (.node (.node (.leaf 99) (.leaf 103)) (.node (.leaf 107) (.leaf 111))) (.node (.node (.leaf 103) (.leaf 119)) (.node (.leaf 111) (.leaf 127)))))) (.node (.node (.node (.node (.node (.leaf 19) (.leaf 39)) (.node (.leaf 77) (.leaf 79))) (.node (.node (.leaf 147) (.leaf 151)) (.node (.leaf 155) (.leaf 159)))) (.node (.node (.node (.leaf 83) (.leaf 167)) (.node (.leaf 171) (.leaf 175))) (.node (.node (.leaf 179) (.leaf 183)) (.node (.leaf 187) (.leaf 191))))) (.node (.node (.node (.node (.leaf 51) (.leaf 103)) (.node (.leaf 179) (.leaf 207))) (.node (.node (.leaf 179) (.leaf 215)) (.node (.leaf 219) (.leaf 223)))) (.node (.node (.node (.leaf 103) (.leaf 231)) (.node (.leaf 215) (.leaf 239))) (.node (.node (.leaf 207) (.leaf 239)) (.node (.leaf 223) (.leaf 255))))))) (.node (.node (.node (.node (.node (.node (.leaf 11) (.leaf 23)) (.node (.leaf 45) (.leaf 47))) (.node (.node (.leaf 77) (.leaf 93)) (.node (.leaf 91) (.leaf 95)))) (.node (.node (.node (.leaf 75) (.leaf 151)) (.node (.leaf 173) (.leaf 189))) (.node (.node (.leaf 179) (.leaf 187)) (.node (.leaf 183) (.leaf 191))))) (.node (.node (.node (.node (.leaf 43) (.leaf 87)) (.node (.leaf 173) (.leaf 175))) (.node (.node (.leaf 171) (.leaf 343)) (.node (.leaf 347) (.leaf 351)))) (.node (.node (.node (.leaf 107) (.leaf 215)) (.node (.leaf 363) (.leaf 367))) (.node (.node (.leaf 215) (.leaf 375)) (.node (.leaf 367) (.leaf 383)))))) (.node (.node (.node (.node (.node (.leaf 27) (.leaf 55)) (.node (.leaf 91) (.leaf 111))) (.node (.node (.leaf 155) (.leaf 187)) (.node (.leaf 219) (.leaf 223)))) (.node (.node (.node (.leaf 91) (.leaf 183)) (.node (.leaf 347) (.leaf 367))) (.node (.node (.leaf 219) (.leaf 439)) (.node (.leaf 439) (.leaf 447))))) (.node (.node (.node (.node (.leaf 55) (.leaf 119)) (.node (.leaf 183) (.leaf 239))) (.node (.node (.leaf 187) (.leaf 375)) (.node (.leaf 439) (.leaf 479)))) (.node (.node (.node (.leaf 111) (.leaf 239)) (.node (.leaf 367) (.leaf 495))) (.node (.node (.leaf 223) (.leaf 479)) (.node (.leaf 447) (.leaf 511)))))))) (.node (.node (.node (.node (.node (.node (.node (.leaf 7) (.leaf 15)) (.node (.leaf 23) (.leaf 31))) (.node (.node (.leaf 39) (.leaf 47)) (.node (.leaf 55) (.leaf 63)))) (.node (.node (.node (.leaf 71) (.leaf 79)) (.node (.leaf 87) (.leaf 95))) (.node (.node (.leaf 103) (.leaf 111)) (.node (.leaf 119) (.leaf 127))))) (.node (.node (.node (.node (.leaf 39) (.leaf 79)) (.node (.leaf 151) (.leaf 159))) (.node (.node (.leaf 167) (.leaf 175)) (.node (.leaf 183) (.leaf 191)))) (.node (.node (.node (.leaf 103) (.leaf 207)) (.node (.leaf 215) (.leaf 223))) (.node (.node (.leaf 231) (.leaf 239)) (.node (.leaf 239) (.leaf 255)))))) (.node (.node (.node (.node (.node (.leaf 23) (.leaf 47)) (.node (.leaf 93) (.leaf 95))) (.node (.node (.leaf 151) (.leaf 189)) (.node (.leaf 187) (.leaf 191)))) (.node (.node (.node (.leaf 87) (.leaf 175)) (.node (.leaf 343) (.leaf 351))) (.node (.node (.leaf 215) (.leaf 367)) (.node (.leaf 375) (.leaf 383))))) (.node (.node (.node (.node (.leaf 55) (.leaf 111)) (.node (.leaf 187) (.leaf 223))) (.node (.node (.leaf 183) (.leaf 367)) (.node (.leaf 439) (.leaf 447)))) (.node (.node (.node (.leaf 119) (.leaf 239)) (.node (.leaf 375) (.leaf 479))) (.node (.node (.leaf 239) (.leaf 495)) (.node (.leaf 479) (.leaf 511))))))) (.node (.node (.node (.node (.node (.node (.leaf 15) (.leaf 31)) (.node (.leaf 47) (.leaf 63))) (.node (.node (.leaf 79) (.leaf 95)) (.node (.leaf 111) (.leaf 127)))) (.node (.node (.node (.leaf 79) (.leaf 159)) (.node (.leaf 175) (.leaf 191))) (.node (.node (.leaf 207) (.leaf 223)) (.node (.leaf 239) (.leaf 255))))) (.node (.node (.node (.node (.leaf 47) (.leaf 95)) (.node (.leaf 189) (.leaf 191))) (.node (.node (.leaf 175) (.leaf 351)) (.node (.leaf 367) (.leaf 383)))) (.node (.node (.node (.leaf 111) (.leaf 223)) (.node (.leaf 367) (.leaf 447))) (.node (.node (.leaf 239) (.leaf 479)) (.node (.leaf 495) (.leaf 511)))))) (.node (.node (.node (.node (.node (.leaf 31) (.leaf 63)) (.node (.leaf 95) (.leaf 127))) (.node (.node (.leaf 159) (.leaf 191)) (.node (.leaf 223) (.leaf 255)))) (.node (.node (.node (.leaf 95) (.leaf 191)) (.node (.leaf 351) (.leaf 383))) (.node (.node (.leaf 223) (.leaf 447)) (.node (.leaf 479) (.leaf 511))))) (.node (.node (.node (.node (.leaf 63) (.leaf 127)) (.node (.leaf 191) (.leaf 255))) (.node (.node (.leaf 191) (.leaf 383)) (.node (.leaf 447) (.leaf 511)))) (.node (.node (.node (.leaf 127) (.leaf 255)) (.node (.leaf 383) (.leaf 511))) (.node (.node (.leaf 255) (.leaf 511)) (.node (.leaf 511) (.leaf 1023)))))))))))

def checkMinDihAux : Nat → Bool
  | 0 => true
  | m + 1 =>
    match Nat.beq (zGet minDihTree m) (minDihMask m) with
    | true => checkMinDihAux m
    | false => false

set_option maxRecDepth 8192 in
set_option maxHeartbeats 40000000 in
theorem checkMinDih_ok : checkMinDihAux 1024 = true := rfl

def mkCoordMasksAux (j : Nat) : List Nat → Nat → (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat)
  | [], _, acc => acc
  | code :: rest, bit, (c1, c2, c3, c4) =>
    let v := (code / (4 ^ (9 - j))) % 4 + 1
    let bit2 := Nat.shiftLeft bit 1
    match v with
    | 1 => mkCoordMasksAux j rest bit2 (Nat.lor c1 bit, c2, c3, c4)
    | 2 => mkCoordMasksAux j rest bit2 (c1, Nat.lor c2 bit, c3, c4)
    | 3 => mkCoordMasksAux j rest bit2 (c1, c2, Nat.lor c3 bit, c4)
    | _ => mkCoordMasksAux j rest bit2 (c1, c2, c3, Nat.lor c4 bit)

def buildZTree : List (Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat) → ZTree
  | [], (m0, _, _, _, _) => .leaf m0
  | (c1, c2, c3, c4) :: rest, (m0, m1, m2, m3, m4) =>
    let n0 := Nat.lor (Nat.land m4 c1) (Nat.lor (Nat.land m3 c2) (Nat.lor (Nat.land m2 c3) (Nat.land m1 c4)))
    let n1 := Nat.lor (Nat.land m0 c1) (Nat.lor (Nat.land m4 c2) (Nat.lor (Nat.land m3 c3) (Nat.land m2 c4)))
    let n2 := Nat.lor (Nat.land m1 c1) (Nat.lor (Nat.land m0 c2) (Nat.lor (Nat.land m4 c3) (Nat.land m3 c4)))
    let n3 := Nat.lor (Nat.land m2 c1) (Nat.lor (Nat.land m1 c2) (Nat.lor (Nat.land m0 c3) (Nat.land m4 c4)))
    let n4 := Nat.lor (Nat.land m3 c1) (Nat.lor (Nat.land m2 c2) (Nat.lor (Nat.land m1 c3) (Nat.land m0 c4)))
    .node (buildZTree rest (m0, m1, m2, m3, m4)) (buildZTree rest (n0, n1, n2, n3, n4))

def witnessCodes : List Nat := witnessList.map Prod.fst
def witnessWeights : List Int := witnessList.map Prod.snd

def wTree : QTree := buildQTree 4 witnessWeights

def coordMasks : List (Nat × Nat × Nat × Nat) :=
  (List.range 10).map fun j => mkCoordMasksAux j witnessCodes 1 (0, 0, 0, 0)

def fullRayMask : Nat := Nat.shiftLeft 1 witnessCodes.length - 1

def zTree : ZTree := buildZTree coordMasks (fullRayMask, 0, 0, 0, 0)

def hitMaskRaw (zt : ZTree) (acc : Nat) : List Nat → Nat
  | [] => acc
  | m :: ms =>
    let acc' := Nat.land acc (zGet zt m)
    match Nat.beq acc' 0 with
    | true => 0
    | false => hitMaskRaw zt acc' ms

def addMask5 (b0 b1 b2 b3 b4 h : Nat) : Nat × Nat × Nat × Nat × Nat :=
  match Nat.beq h 0 with
  | true => (b0, b1, b2, b3, b4)
  | false =>
    let c0 := Nat.land b0 h
    let n0 := Nat.xor b0 h
    match Nat.beq c0 0 with
    | true => (n0, b1, b2, b3, b4)
    | false =>
      let c1 := Nat.land b1 c0
      let n1 := Nat.xor b1 c0
      match Nat.beq c1 0 with
      | true => (n0, n1, b2, b3, b4)
      | false =>
        let c2 := Nat.land b2 c1
        let n2 := Nat.xor b2 c1
        let c3 := Nat.land b3 c2
        let n3 := Nat.xor b3 c2
        let n4 := Nat.xor b4 c3
        (n0, n1, n2, n3, n4)

def accumRotK (zt : ZTree) (full : Nat) : Nat → List Nat → (Nat × Nat × Nat × Nat × Nat) → (Nat × Nat × Nat × Nat × Nat)
  | 0, _, acc => acc
  | r + 1, ms, (b0, b1, b2, b3, b4) =>
    let h := hitMaskRaw zt full ms
    accumRotK zt full r (ms.map rot1Mask) (addMask5 b0 b1 b2 b3 b4 h)

def sumSqMask : List Nat → Nat → Nat
  | [], acc => acc
  | m :: ms, acc => sumSqMask ms (acc + m * m)

def hasMask (m0 : Nat) : List Nat → Bool
  | [] => false
  | m :: ms => if Nat.beq m m0 then true else hasMask m0 ms

def checkCanonRot (m0 s2 : Nat) : Nat → List Nat → Bool
  | 0, _ => true
  | r + 1, ms =>
    let ok := if hasMask m0 ms then decide (s2 ≤ sumSqMask ms 0) else true
    match ok with
    | true => checkCanonRot m0 s2 r (ms.map rot1Mask)
    | false => false

def isCanonSq (m0 : Nat) (ms : List Nat) : Bool :=
  let s2 := sumSqMask ms 0
  checkCanonRot m0 s2 10 ms && checkCanonRot m0 s2 10 (ms.map revMask)

def prodNz0 : List Nat → Int → Int
  | [], acc => acc
  | m :: ms, acc => prodNz0 ms (acc * nz0Count (popK m))

def checkOnePartRot (zt : ZTree) (wt : QTree) (full m0 : Nat) (ms : List Nat) : Bool :=
  match isCanonSq m0 ms with
  | false => true
  | true =>
    let tail := ms.tail
    let p1 := accumRotK zt full 10 tail (0, 0, 0, 0, 0)
    let (b0, b1, b2, b3, b4) := accumRotK zt full 10 (tail.map revMask) p1
    let s0 := match Nat.beq b0 0 with | true => 0 | false => sumQTree b0 wt
    let s1 := match Nat.beq b1 0 with | true => 0 | false => sumQTree b1 wt
    let s2 := match Nat.beq b2 0 with | true => 0 | false => sumQTree b2 wt
    let s3 := match Nat.beq b3 0 with | true => 0 | false => sumQTree b3 wt
    let s4 := match Nat.beq b4 0 with | true => 0 | false => sumQTree b4 wt
    let tot := s0 + 2 * s1 + 4 * s2 + 8 * s3 + 16 * s4
    decide (C_const * prodNz0 ms 1 + 4 * tot = 0)

def checkSubMask (go : Nat → List Nat → Bool) (rem m0 fb : Nat) (acc : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | _ + 1, 0 => true
  | fuel + 1, b =>
    let ok :=
      if !Nat.beq (Nat.land b fb) 0 && decide (2 ≤ popK b) && decide (m0 ≤ zGet minDihTree b) then
        let rem' := rem - b
        if Nat.beq rem' 0 || decide (2 ≤ popK rem') then go rem' (b :: acc) else true
      else true
    match ok with
    | true => checkSubMask go rem m0 fb acc fuel (Nat.land (b - 1) rem)
    | false => false

def checkRemFast (zt : ZTree) (wt : QTree) (full : Nat) : Nat → Nat → Nat → List Nat → Bool
  | 0, _, _, _ => false
  | _ + 1, 0, m0, acc => checkOnePartRot zt wt full m0 acc
  | fuel + 1, rem, m0, acc =>
    let fb := Nat.shiftLeft 1 (firstBitK rem)
    checkSubMask (fun rem' acc' => checkRemFast zt wt full fuel rem' m0 acc') rem m0 fb acc (rem + 1) rem

def checkRangeFast (zt : ZTree) (wt : QTree) (full : Nat) (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 =>
    let m0 := lo + len
    let ok :=
      if decide (2 ≤ popK m0) && Nat.beq (zGet minDihTree m0) m0 &&
         (Nat.beq (1023 - m0) 0 || decide (2 ≤ popK (1023 - m0))) then
        checkRemFast zt wt full 7 (1023 - m0) m0 [m0]
      else true
    match ok with
    | true => checkRangeFast zt wt full lo len
    | false => false

end Conjectures.FiveFlow.TenCycleFarkasCertificateAux
