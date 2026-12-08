import Mathlib.Data.Nat.Notation
import Mathlib.Data.Int.Notation

namespace ChenMidRange.SmallArithmetic
def gridLo : ℕ := 72
def gridValues : Array ℕ := #[
  90, 95, 102, 108, 115, 123, 130, 139, 148, 157, 168, 179, 190, 202,
  215, 229, 244, 260, 277, 295, 314, 334, 356, 378, 403, 429, 457, 486,
  518, 551, 586, 624, 665, 708, 753, 802, 854, 909, 967, 1030, 1096, 1167,
  1242, 1322, 1408, 1498, 1595, 1698, 1808, 1924, 2048, 2180, 2321, 2471, 2630, 2800,
  2980, 3173, 3377, 3595, 3827, 4074, 4337, 4616, 4914, 5231, 5569, 5928, 6310, 6717,
  7150, 7612, 8103, 8625, 9181, 9774, 10404, 11075, 11789, 12550, 13359, 14221, 15138, 16114,
  17154, 18260, 19438, 20691, 22026, 23447, 24959, 26568, 28282, 30106, 32048, 34115, 36315, 38657,
  41150, 43804, 46630, 49637, 52838, 56246, 59874, 63735, 67846, 72222, 76879, 81838, 87116, 92734,
  98715, 105082, 111859, 119073, 126753, 134928, 143630, 152893, 162754, 173251, 184425, 196319, 208981, 222459,
  236806, 252079, 268337, 285643, 304065, 323676, 344551, 366773, 390428, 415608, 442413, 470946, 501320, 533652,
  568070, 604707, 643707, 685223, 729416, 776459, 826537, 879844, 936589, 996993, 1061294, 1129742, 1202604, 1280165,
  1362729, 1450617, 1544174, 1643765, 1749778, 1862629, 1982759, 2110636, 2246760, 2391664, 2545913, 2710110, 2884897, 3070957,
  3269017, 3479850, 3704281, 3943187, 4197501, 4468216, 4756392, 5063153, 5389698, 5737304, 6107328, 6501217, 6920509, 7366844,
  7841965, 8347728, 8886110, 9459215, 10069282, 10718695, 11409991, 12145873, 12929214, 13763077, 14650719, 15595609, 16601440, 17672140,
  18811896, 20025159, 21316670, 22691478, 24154952]
def gridCut (k : ℕ) := gridValues[k-gridLo]?.getD 0
end ChenMidRange.SmallArithmetic
namespace SwitchedFold19Proto
def binReqU (upper : Bool) (j r : ℕ) : ℕ :=
  if r = 0 then 0
  else match upper with
  | true => if Nat.mod r 2 = 1 then (r + 2) * j + 1 else (r + 1) * j + 1
  | false => if r = 1 then j else if Nat.mod r 2 = 0 then (r + 2) * j + 1 else (r + 1) * j + 1
end SwitchedFold19Proto
namespace SwitchedHead19TableProto
def smallPrimeAt : ℕ → ℕ
  | 0 => 3
  | 1 => 5
  | 2 => 7
  | 3 => 11
  | 4 => 13
  | 5 => 17
  | 6 => 19
  | _ => 1
def w1PrimeNum : ℕ → ℕ
  | 0 => 10000
  | 1 => 20494
  | 2 => 28031
  | 3 => 39428
  | 4 => 44116
  | 5 => 52301
  | 6 => 55961
  | _ => 10000
def maskW0Nat (m : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => if m.testBit i then acc * (smallPrimeAt i - 2) else acc) 1
def maskW1Num (m : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => if m.testBit i then (acc * w1PrimeNum i + 9999) / 10000 else acc) 10000
def maskDegSum (deg : ℕ → ℕ) (m : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc i => if m.testBit i then acc + deg (smallPrimeAt i) else acc) 0
def maskCoeffInt (m : ℕ) : ℤ :=
  let cnt := (List.range 7).foldl (fun acc i => if m.testBit i then acc + 1 else acc) 0
  let phi := (List.range 7).foldl (fun acc i => if m.testBit i then acc * (smallPrimeAt i - 1) else acc) 1
  (if Nat.mod cnt 2 = 0 then (1 : ℤ) else -1) * ((1658880 / phi : ℕ) : ℤ)
def maskThr19 (deg : ℕ → ℕ) (u : Bool) (m : ℕ) : ℕ :=
  let rec go (i : ℕ) (curU : Bool) (used : ℕ) (need : ℕ) : ℕ :=
    match i with
    | 0 => need
    | j + 1 =>
      if m.testBit j then
        let dj := deg (smallPrimeAt j)
        let need' := if curU then max need (used + 3 * dj + 1) else need
        go j (!curU) (used + dj) need'
      else
        go j curU used need
  go 7 u 0 0
structure Head19Entry where
  m0 : ℕ
  d0 : ℕ
  m1 : ℕ
  d1 : ℕ
  p0 : ℕ
  deriving DecidableEq, Repr
def maxThr19 (deg : ℕ → ℕ) (u : Bool) : ℕ :=
  (List.range 128).foldl (fun acc c => max acc (maskThr19 deg u c)) 0
def condWeights19 (deg : ℕ → ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range 128).map fun r => (maskW0Nat r, maskW1Num r, maskDegSum deg r)
def wordMeta19 (deg : ℕ → ℕ) (u : Bool) : List (ℕ × ℕ × ℤ) :=
  (List.range 128).map fun c => (c, maskThr19 deg u c, maskCoeffInt c)
def snHL (n : ℕ) (k : ℕ → List Head19Entry) : List Head19Entry :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def snHE (n : ℕ) (k : ℕ → Head19Entry) : Head19Entry :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def strictWM : List (ℕ × ℕ × ℤ) → (List (ℕ × ℕ × ℤ) → List Head19Entry) → List Head19Entry
  | [], k => k []
  | (c, thr, coef) :: rest, k => snHL thr fun thr' => strictWM rest fun tl => k ((c, thr', coef) :: tl)
def strictCW : List (ℕ × ℕ × ℕ) → (List (ℕ × ℕ × ℕ) → List Head19Entry) → List Head19Entry
  | [], k => k []
  | (w0, w1, ds) :: rest, k =>
    snHL w0 fun w0' => snHL w1 fun w1' => snHL ds fun ds' =>
    strictCW rest fun tl => k ((w0', w1', ds') :: tl)
def summarizeHead19 (cw : List (ℕ × ℕ × ℕ)) (arr : List ℤ) : Head19Entry :=
  let rec go (wL : List (ℕ × ℕ × ℕ)) (aL : List ℤ) (m0 d0 m1 d1 : ℕ) : Head19Entry :=
    match wL, aL with
    | (w0, w1, ds) :: wt, v :: atail =>
      match v.natAbs with
      | 0 => go wt atail m0 d0 m1 d1
      | avm + 1 =>
        let av := Nat.add avm 1
        snHE (Nat.mul av w0) fun t0 => snHE (Nat.mul av w1) fun t1 =>
        snHE (Nat.add m0 t0) fun m0' => snHE (Nat.add d0 (Nat.mul t0 ds)) fun d0' =>
        snHE (Nat.add m1 t1) fun m1' => snHE (Nat.add d1 (Nat.mul t1 ds)) fun d1' =>
        go wt atail m0' d0' m1' d1'
    | _, _ =>
      { m0 := m0, d0 := d0, m1 := m1, d1 := d1, p0 := (arr.getD 0 0).natAbs }
  go cw arr 0 0 0 0
def updateArr19 (entering : List (ℕ × ℕ × ℤ)) (arr : List ℤ) : List ℤ :=
  if entering.isEmpty then arr
  else
    (List.zip arr (List.range 128)).map fun (old, r) =>
      old + (entering.foldl (fun acc (c, _, coef) => if (c &&& r) = r then acc + coef else acc) 0)
def buildHead19Rec (wm : List (ℕ × ℕ × ℤ)) (cw : List (ℕ × ℕ × ℕ)) :
    ℕ → List ℤ × Head19Entry × List Head19Entry
  | 0 =>
    let ent := wm.filter (fun (_, thr, _) => decide (thr = 0))
    let arr0 := updateArr19 ent (List.replicate 128 0)
    let e0 := summarizeHead19 cw arr0
    (arr0, e0, [e0])
  | k + 1 =>
    let (arr, e, rev) := buildHead19Rec wm cw k
    let ent := wm.filter (fun (_, thr, _) => decide (thr = k + 1))
    if ent.isEmpty then
      (arr, e, e :: rev)
    else
      let arr' := updateArr19 ent arr
      let e' := summarizeHead19 cw arr'
      (arr', e', e' :: rev)
def buildHeadTable19 (deg : ℕ → ℕ) (u : Bool) : List Head19Entry :=
  strictWM (wordMeta19 deg u) fun wm => strictCW (condWeights19 deg) fun cw =>
  (buildHead19Rec wm cw (maxThr19 deg u)).2.2.reverse
def lookupHeadTable19 (tbl : List Head19Entry) (maxT rem : ℕ) : Head19Entry :=
  tbl.getD (min rem maxT) { m0 := 0, d0 := 0, m1 := 0, d1 := 0, p0 := 0 }
end SwitchedHead19TableProto
namespace SwitchedCertCoreProto
def trialDivs : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31]
def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && trialDivs.all (fun p => decide (n ≤ p ∨ Nat.mod n p ≠ 0))
def fastSievePrimes (z : ℕ) : List ℕ :=
  ((List.range (z + 1)).filter (fun p => decide (2 < p) && trialPrime p)).reverse
end SwitchedCertCoreProto
namespace Low25NatLibProto
def S12 : ℕ := 1000000000000
def S8 : ℕ := 100000000
def eStepUB : ℕ := 984496437006
def expPowUB : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, d, acc =>
    if d = 0 then acc
    else
      let acc' := if Nat.mod d 2 = 1 then (acc * base + S12 - 1) / S12 else acc
      expPowUB fuel ((base * base + S12 - 1) / S12) (d / 2) acc'
def expUB64Pow (d : ℕ) : ℕ :=
  expPowUB 12 eStepUB (min d 4095) S12
def eLB0 : ℕ → ℕ
  | 0 => 1000000000000
  | 1 => 984496437005
  | 2 => 969233234475
  | 3 => 954206665967
  | 4 => 939413062810
  | 5 => 924848813212
  | 6 => 910510361375
  | 7 => 896394206629
  | 8 => 882496902578
  | 9 => 868815056255
  | 10 => 855345327299
  | 11 => 842084427135
  | 12 => 829029118171
  | 13 => 816176213012
  | 14 => 803522573678
  | _ => 791065110838
def eLB1 : ℕ → ℕ
  | 0 => 1000000000000
  | 1 => 778800783059
  | 2 => 606530659693
  | 3 => 472366552718
  | 4 => 367879441147
  | 5 => 286504796836
  | 6 => 223130160126
  | 7 => 173773943430
  | 8 => 135335283218
  | 9 => 105399224545
  | 10 => 82084998609
  | 11 => 63927861194
  | 12 => 49787068357
  | 13 => 38774207823
  | 14 => 30197383415
  | _ => 23517745850
def eLB2 : ℕ → ℕ
  | 0 => 1000000000000
  | 1 => 18315638883
  | 2 => 335462627
  | 3 => 6144212
  | 4 => 112535
  | 5 => 2061
  | 6 => 37
  | 7 => 0
  | 8 => 0
  | 9 => 0
  | 10 => 0
  | 11 => 0
  | 12 => 0
  | 13 => 0
  | 14 => 0
  | _ => 0
def eUB0 : ℕ → ℕ
  | 0 => 1000000000000
  | 1 => 984496437006
  | 2 => 969233234478
  | 3 => 954206665972
  | 4 => 939413062817
  | 5 => 924848813221
  | 6 => 910510361386
  | 7 => 896394206642
  | 8 => 882496902592
  | 9 => 868815056271
  | 10 => 855345327317
  | 11 => 842084427153
  | 12 => 829029118191
  | 13 => 816176213034
  | 14 => 803522573702
  | _ => 791065110863
def eUB1 : ℕ → ℕ
  | 0 => 1000000000000
  | 1 => 778800783085
  | 2 => 606530659734
  | 3 => 472366552766
  | 4 => 367879441198
  | 5 => 286504796886
  | 6 => 223130160173
  | 7 => 173773943473
  | 8 => 135335283257
  | 9 => 105399224580
  | 10 => 82084998640
  | 11 => 63927861220
  | 12 => 49787068379
  | 13 => 38774207842
  | 14 => 30197383431
  | _ => 23517745863
def eUB2 : ℕ → ℕ
  | 0 => 1000000000000
  | 1 => 18315638895
  | 2 => 335462629
  | 3 => 6144213
  | 4 => 112536
  | 5 => 2062
  | 6 => 38
  | 7 => 1
  | 8 => 1
  | 9 => 1
  | 10 => 1
  | 11 => 1
  | 12 => 1
  | 13 => 1
  | 14 => 1
  | _ => 1
def expLB64 (d : ℕ) : ℕ :=
  if d < 4096 then
    let r0 := Nat.mod d 16
    let q1 := d / 16
    let r1 := Nat.mod q1 16
    let r2 := q1 / 16
    let p01 := (eLB0 r0 * eLB1 r1) / S12
    if r2 = 0 then p01 else (p01 * eLB2 r2) / S12
  else 0
def expUB64 (d : ℕ) : ℕ :=
  let m := min d 4095
  let r0 := Nat.mod m 16
  let q1 := m / 16
  let r1 := Nat.mod q1 16
  let r2 := q1 / 16
  let p01 := (eUB0 r0 * eUB1 r1 + S12 - 1) / S12
  if r2 = 0 then p01 else (p01 * eUB2 r2 + S12 - 1) / S12
def divCeil (a b : ℕ) : ℕ := (a + b - 1) / b
def errPkNat12Raw (u64 k : ℕ) : ℕ :=
  let e1 := expUB64Pow (u64 / 2)
  let e2 := expUB64Pow ((k + 1) * (u64 - 512))
  divCeil ((4 * k + 1) * u64 * e1) ((2 * k + 1) * 1600) + 2 * e2
def errQkNat12Raw (u64 k : ℕ) : ℕ :=
  let e1 := expUB64Pow (u64 / 2)
  let e2 := expUB64Pow ((k + 1) * (u64 - 512))
  divCeil ((82 * k + 21) * u64 * u64 * e1) (20 * (2 * k + 1) * 4096 * 25) + 2 * e2
def ep1Lut : ℕ → ℕ
  | 0 => 358051877
  | 1 => 287467215
  | 2 => 230627948
  | 3 => 184882753
  | 4 => 148095890
  | 5 => 118539224
  | 6 => 94812878
  | 7 => 75783270
  | 8 => 60533316
  | 9 => 48321947
  | 10 => 38551042
  | 11 => 30738424
  | 12 => 24495831
  | 13 => 19510949
  | 14 => 15532813
  | 15 => 12359945
  | 16 => 9830743
  | 17 => 7815695
  | 18 => 6211092
  | 19 => 4933948
  | 20 => 3917908
  | 21 => 3109949
  | 22 => 2467730
  | 23 => 1957462
  | 24 => 1552190
  | 25 => 1230435
  | 26 => 975075
  | 27 => 772484
  | 28 => 611808
  | 29 => 484418
  | 30 => 383452
  | 31 => 303450
  | _ => 240079
def ep2Lut : ℕ → ℕ
  | 0 => 386453025
  | 1 => 310375187
  | 2 => 249045289
  | 3 => 199661273
  | 4 => 159939110
  | 5 => 128020724
  | 6 => 102397307
  | 7 => 81845711
  | 8 => 65375902
  | 9 => 52187674
  | 10 => 41635115
  | 11 => 33197496
  | 12 => 26455497
  | 13 => 21071825
  | 14 => 16775438
  | 15 => 13348740
  | 16 => 10617203
  | 17 => 8440951
  | 18 => 6707980
  | 19 => 5328664
  | 20 => 4231340
  | 21 => 3358745
  | 22 => 2665149
  | 23 => 2114058
  | 24 => 1676365
  | 25 => 1328869
  | 26 => 1053081
  | 27 => 834282
  | 28 => 660753
  | 29 => 523171
  | 30 => 414128
  | 31 => 327726
  | _ => 259285
def eq1Lut : ℕ → ℕ
  | 0 => 5897210807
  | 1 => 4884180932
  | 2 => 4037792442
  | 3 => 3332320841
  | 4 => 2745625466
  | 5 => 2258737494
  | 6 => 1855477647
  | 7 => 1522103031
  | 8 => 1246984820
  | 9 => 1020317328
  | 10 => 833858791
  | 11 => 680702306
  | 12 => 555075468
  | 13 => 452166199
  | 14 => 367972290
  | 15 => 299172411
  | 16 => 243015915
  | 17 => 197229009
  | 18 => 159935570
  | 19 => 129590086
  | 20 => 104921507
  | 21 => 84885989
  | 22 => 68627518
  | 23 => 55445033
  | 24 => 44765089
  | 25 => 36119346
  | 26 => 29125427
  | 27 => 23471841
  | 28 => 18904808
  | 29 => 15217907
  | 30 => 12243540
  | 31 => 9845370
  | _ => 7912934
def eq2Lut : ℕ → ℕ
  | 0 => 6355004120
  | 1 => 5263445577
  | 2 => 4351374565
  | 3 => 3591129803
  | 4 => 2958873487
  | 5 => 2434171782
  | 6 => 1999591816
  | 7 => 1640324405
  | 8 => 1343837930
  | 9 => 1099565247
  | 10 => 898624512
  | 11 => 733572385
  | 12 => 598188126
  | 13 => 487285904
  | 14 => 396552662
  | 15 => 322409103
  | 16 => 261890937
  | 17 => 212547766
  | 18 => 172357750
  | 19 => 139655336
  | 20 => 113070750
  | 21 => 91479075
  | 22 => 73957811
  | 23 => 59751444
  | 24 => 48241989
  | 25 => 38924731
  | 26 => 31387596
  | 27 => 25294896
  | 28 => 20373142
  | 29 => 16399880
  | 30 => 13194494
  | 31 => 10610058
  | _ => 8527530
def errPkNat12 (u64 k : ℕ) : ℕ :=
  let idx := min 32 ((u64 - 1024) / 32)
  if k = 1 then ep1Lut idx else if k = 2 then ep2Lut idx else errPkNat12Raw u64 k
def errQkNat12 (u64 k : ℕ) : ℕ :=
  let idx := min 32 ((u64 - 1024) / 32)
  if k = 1 then eq1Lut idx else if k = 2 then eq2Lut idx else errQkNat12Raw u64 k
def cubicLB12 (A12 B12 e12 : ℕ) : ℕ :=
  let be := divCeil (B12 * e12) S12
  if A12 ≤ be then 0
  else
    let e2 := (e12 * e12) / S12
    (e2 * (A12 - be)) / S12
end Low25NatLibProto
namespace MidZoneSwarDp
open SwitchedFold19Proto SwitchedHead19TableProto
def S : ℕ := 4294967296
def S_TAIL : ℕ := 2 ^ 64
def B : ℕ := 2 ^ 128
def KEEP_MASK : ℕ := 2 ^ 96 - 1
def guardSlot (p : ℕ) : ℕ := (2 ^ (128 - p) - 1) * 2 ^ p
def slotShift (x k : ℕ) : ℕ := (x >>> (k * 128)) % B
def mkMaskAux (val : ℕ) : ℕ → ℕ → ℕ
  | 0, acc => acc
  | n + 1, acc => mkMaskAux val n ((acc <<< 128) + val)
def mkMask (K val : ℕ) : ℕ := mkMaskAux val (K + 1) 0
def mkOnes (K : ℕ) : ℕ := mkMask K 1
def swarDivCeil (maskLow maskKeep maskAll x : ℕ) : ℕ :=
  Nat.land (Nat.land ((x + maskLow) >>> 32) maskKeep) maskAll
def tailMask (K maskOnes skipTail tVal : ℕ) : ℕ :=
  if tVal == 0 || K < skipTail then 0
  else
    let sh := skipTail * 128
    tVal * ((maskOnes >>> sh) <<< sh)
def rangeMask (K maskOnes lo hi cVal : ℕ) : ℕ :=
  if cVal == 0 || hi ≤ lo || K < lo then 0
  else
    let shLo := lo * 128
    let a := (maskOnes >>> shLo) <<< shLo
    let b := if K < hi then 0 else
      let shHi := hi * 128
      (maskOnes >>> shHi) <<< shHi
    cVal * (a - b)
structure SwarMDMasks where
  K : ℕ
  limMPow : ℕ
  limDPow : ℕ
  maskOnes : ℕ
  maskLow : ℕ
  maskKeep : ℕ
  maskAll : ℕ
  maskLimM : ℕ
  maskLimD : ℕ
  deriving DecidableEq, Repr
def mkSwarMDMasks (K limMPow limDPow : ℕ) : SwarMDMasks :=
  let ones := mkOnes K
  { K := K
    limMPow := limMPow
    limDPow := limDPow
    maskOnes := ones
    maskLow := (S - 1) * ones
    maskKeep := KEEP_MASK * ones
    maskAll := (1 <<< ((K + 1) * 128)) - 1
    maskLimM := guardSlot limMPow * ones
    maskLimD := guardSlot limDPow * ones }
structure SwarMDSpec where
  j : ℕ
  rCap : ℕ
  coeffs : List ℕ
  tailC : ℕ
  deriving DecidableEq, Repr
structure MDQuery where
  u : Bool
  k : ℕ
  limM : ℕ
  limD : ℕ
  deriving DecidableEq, Repr
def coeffsOk : List ℕ → ℕ → Bool
  | [], n => n ≤ 16
  | c :: cs, n => (c < 17179869184) && coeffsOk cs (n + 1)
def checkMDQueries (mT mF dT dF : ℕ) : List MDQuery → Bool
  | [] => true
  | q :: qs =>
    let vm := slotShift (if q.u then mT else mF) q.k
    let vd := slotShift (if q.u then dT else dF) q.k
    (vm ≤ q.limM) && (vd ≤ q.limD) && checkMDQueries mT mF dT dF qs
def swarMDLane (K aw rj c mS dS req aM aD : ℕ) : ℕ × ℕ :=
  match Nat.ble req K with
  | false => (aM, aD)
  | true =>
    let sh := Nat.mul (Nat.sub req rj) 128
    let shL := Nat.mul req 128
    let cap := aw >>> shL
    match Nat.land (mS >>> sh) cap with
    | 0 =>
      match Nat.land (dS >>> sh) cap with
      | 0 => (aM, aD)
      | dmm + 1 => (aM, Nat.add aD ((Nat.mul c (Nat.add dmm 1)) <<< shL))
    | mm + 1 =>
      let mSh := Nat.add mm 1
      let cmv := Nat.mul c mSh
      let dSh := Nat.land (dS >>> sh) cap
      (Nat.add aM (cmv <<< shL), Nat.add aD ((Nat.add (Nat.mul c dSh) (Nat.mul rj cmv)) <<< shL))
def swarMDStepFast (K aw mT mF dT dF j : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ × ℕ × ℕ × ℕ)
  | _, [], aMT, aMF, aDT, aDF => (Nat.land aMT aw, Nat.land aMF aw, Nat.land aDT aw, Nat.land aDF aw)
  | 0, c :: rest, aMT, aMF, aDT, aDF =>
    match c with
    | 0 => swarMDStepFast K aw mT mF dT dF j 1 rest aMT aMF aDT aDF
    | cm + 1 =>
      let c' := Nat.add cm 1
      swarMDStepFast K aw mT mF dT dF j 1 rest
        (Nat.add aMT (Nat.mul c' mT)) (Nat.add aMF (Nat.mul c' mF))
        (Nat.add aDT (Nat.mul c' dT)) (Nat.add aDF (Nat.mul c' dF))
  | r + 1, c :: rest, aMT, aMF, aDT, aDF =>
    let r' := Nat.add r 1
    match c with
    | 0 => swarMDStepFast K aw mT mF dT dF j (Nat.add r' 1) rest aMT aMF aDT aDF
    | cm + 1 =>
      let c' := Nat.add cm 1
      let rj := Nat.mul r' j
      let odd := Nat.beq (Nat.mod r' 2) 1
      match swarMDLane K aw rj c' (if odd then mF else mT) (if odd then dF else dT) (binReqU true j r') aMT aDT,
            swarMDLane K aw rj c' (if odd then mT else mF) (if odd then dT else dF) (binReqU false j r') aMF aDF with
      | (aMT', aDT'), (aMF', aDF') =>
        swarMDStepFast K aw mT mF dT dF j (Nat.add r' 1) rest aMT' aMF' aDT' aDF'
def runMDStreamFast (M : SwarMDMasks) :
    List (SwarMDSpec × List MDQuery) → ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, _, _ => true
  | (sp, qs) :: rest, mT, mF, dT, dF =>
    if !((0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) && (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0) then
      false
    else
      match swarMDStepFast M.K M.maskAll mT mF dT dF sp.j 0 sp.coeffs 0 0 0 0 with
      | (rMT, rMF, rDT, rDF) =>
        let maxM := 1 <<< M.limMPow
        let maxD := 1 <<< M.limDPow
        let tailM := (sp.tailC * maxM + S_TAIL - 1) >>> 64
        let tailD := (sp.tailC * (maxD + M.K * maxM) + S_TAIL - 1) >>> 64
        let skipTail := (sp.rCap + 1) * sp.j
        let tm := tailMask M.K M.maskOnes skipTail tailM
        let td := tailMask M.K M.maskOnes skipTail tailD
        let nMT := swarDivCeil M.maskLow M.maskKeep M.maskAll rMT + tm
        let nMF := swarDivCeil M.maskLow M.maskKeep M.maskAll rMF + tm
        let nDT := swarDivCeil M.maskLow M.maskKeep M.maskAll rDT + td
        let nDF := swarDivCeil M.maskLow M.maskKeep M.maskAll rDF + td
        if (Nat.land nMT M.maskLimM == 0) && (Nat.land nMF M.maskLimM == 0) &&
           (Nat.land nDT M.maskLimD == 0) && (Nat.land nDF M.maskLimD == 0) &&
           checkMDQueries nMT nMF nDT nDF qs then
          runMDStreamFast M rest nMT nMF nDT nDF
        else false
structure SwarGapMasks where
  K : ℕ
  limGPow : ℕ
  maskOnes : ℕ
  maskLow : ℕ
  maskKeep : ℕ
  maskAll : ℕ
  maskLimG : ℕ
  deriving DecidableEq, Repr
def mkSwarGapMasks (K limGPow : ℕ) : SwarGapMasks :=
  let ones := mkOnes K
  { K := K
    limGPow := limGPow
    maskOnes := ones
    maskLow := (S - 1) * ones
    maskKeep := KEEP_MASK * ones
    maskAll := (1 <<< ((K + 1) * 128)) - 1
    maskLimG := guardSlot limGPow * ones }
structure SwarGapSpec where
  j : ℕ
  rCap : ℕ
  coeffs : List ℕ
  tailC : ℕ
  deriving DecidableEq, Repr
structure GapQuery where
  u : Bool
  k : ℕ
  limG : ℕ
  deriving DecidableEq, Repr
def gapRejLo (u : Bool) (j r : ℕ) : ℕ :=
  if u then
    if r == 1 then 0 else r * j + 1
  else
    if r == 2 then j else r * j + 1
def checkGapQueries (gU gL : ℕ) : List GapQuery → Bool
  | [] => true
  | q :: qs =>
    let vg := slotShift (if q.u then gU else gL) q.k
    (vg ≤ q.limG) && checkGapQueries gU gL qs
def swarGapLane (K aw rj c src req a : ℕ) : ℕ :=
  match Nat.ble req K with
  | false => a
  | true =>
    let sh := Nat.mul (Nat.sub req rj) 128
    let shL := Nat.mul req 128
    let cap := aw >>> shL
    match Nat.land (src >>> sh) cap with
    | 0 => a
    | sm + 1 => Nat.add a ((Nat.mul c (Nat.add sm 1)) <<< shL)
def swarGapStepFast (K maskOnes aw gU gL j : ℕ) :
    ℕ → List ℕ → ℕ → ℕ → (ℕ × ℕ)
  | _, [], aU, aL => (Nat.land aU aw, Nat.land aL aw)
  | 0, c :: rest, aU, aL =>
    match c with
    | 0 => swarGapStepFast K maskOnes aw gU gL j 1 rest aU aL
    | cm + 1 =>
      let c' := Nat.add cm 1
      swarGapStepFast K maskOnes aw gU gL j 1 rest
        (Nat.add aU (Nat.mul c' gU)) (Nat.add aL (Nat.mul c' gL))
  | r + 1, c :: rest, aU, aL =>
    let r' := Nat.add r 1
    match c with
    | 0 => swarGapStepFast K maskOnes aw gU gL j (Nat.add r' 1) rest aU aL
    | cm + 1 =>
      let c' := Nat.add cm 1
      let rj := Nat.mul r' j
      let reqT := binReqU true j r'
      let reqF := binReqU false j r'
      let odd := Nat.beq (Nat.mod r' 2) 1
      let aU1 := swarGapLane K aw rj c' (if odd then gL else gU) reqT aU
      let aL1 := swarGapLane K aw rj c' (if odd then gU else gL) reqF aL
      let aU2 := match odd with
        | true => Nat.add aU1 (rangeMask K maskOnes (gapRejLo true j r') reqT (Nat.mul c' S))
        | false => aU1
      let aL2 := match odd with
        | true => aL1
        | false =>
          match Nat.ble 2 r' with
          | true => Nat.add aL1 (rangeMask K maskOnes (gapRejLo false j r') reqF (Nat.mul c' S))
          | false => aL1
      swarGapStepFast K maskOnes aw gU gL j (Nat.add r' 1) rest aU2 aL2
def runGapStreamFast (M : SwarGapMasks) :
    List (SwarGapSpec × List GapQuery) → ℕ → ℕ → Bool
  | [], _, _ => true
  | (sp, qs) :: rest, gU, gL =>
    if !((0 < sp.j) && (sp.coeffs.length == sp.rCap + 1) && (sp.tailC < 18446744073709551616) && coeffsOk sp.coeffs 0) then
      false
    else
      match swarGapStepFast M.K M.maskOnes M.maskAll gU gL sp.j 0 sp.coeffs 0 0 with
      | (rU, rL) =>
        let maxG := 1 <<< M.limGPow
        let tailG := (sp.tailC * maxG + S_TAIL - 1) >>> 64
        let skipTail := (sp.rCap + 1) * sp.j
        let tg := tailMask M.K M.maskOnes skipTail tailG
        let nU := swarDivCeil M.maskLow M.maskKeep M.maskAll rU + tg
        let nL := swarDivCeil M.maskLow M.maskKeep M.maskAll rL + tg
        if (Nat.land nU M.maskLimG == 0) && (Nat.land nL M.maskLimG == 0) &&
           checkGapQueries nU nL qs then
          runGapStreamFast M rest nU nL
        else false
end MidZoneSwarDp
namespace MidZoneBinBounds
open MidZoneSwarDp
def invPowVal (eNum eDen : ℕ) : ℕ → ℕ
  | 0 => 1 <<< 64
  | k + 1 => (invPowVal eNum eDen k * eDen + eNum - 1) / eNum
end MidZoneBinBounds
namespace MidZoneNatLib
open ChenMidRange Low25NatLibProto MidZoneSwarDp MidZoneBinBounds
def sqrtCeil (n : ℕ) : ℕ :=
  let r := Nat.sqrt n
  if r * r = n then r else r + 1
def ePosStepUB : ℕ := 1015747708587
def expPosPowUBAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, d, acc =>
    if d = 0 then acc
    else
      let acc' := if Nat.mod d 2 = 1 then divCeil (acc * base) S12 else acc
      let base' := divCeil (base * base) S12
      expPosPowUBAux fuel base' (d / 2) acc'
def expPos64UB (d : ℕ) : ℕ :=
  expPosPowUBAux 16 ePosStepUB d S12
def expSigned64UB (pos neg : ℕ) : ℕ :=
  if pos ≤ neg then expUB64 (neg - pos)
  else expPos64UB (pos - neg)
def logSmallUB12 (a b : ℕ) : ℕ :=
  if b ≤ a then 0
  else
    let num := b - a
    let den := b + a
    let x1 := divCeil (num * S12) den
    let x2 := divCeil (x1 * x1) S12
    let x3 := divCeil (x1 * x2) S12
    let x5 := divCeil (x3 * x2) S12
    let x7 := divCeil (x5 * x2) S12
    2 * (x1 + divCeil x3 3 + divCeil x5 5 + divCeil x7 6)
def logSmallLB12 (a b : ℕ) : ℕ :=
  if b ≤ a then 0
  else
    let num := b - a
    let den := b + a
    let x1 := (num * S12) / den
    let x2 := (x1 * x1) / S12
    let x3 := (x1 * x2) / S12
    let x5 := (x3 * x2) / S12
    2 * (x1 + x3 / 3 + x5 / 5)
def logMidUB12 (a b : ℕ) : ℕ :=
  let m0 := 4 * a
  let m1 := 3 * a + b
  let m2 := 2 * a + 2 * b
  let m3 := a + 3 * b
  let m4 := 4 * b
  logSmallUB12 m0 m1 + logSmallUB12 m1 m2 + logSmallUB12 m2 m3 + logSmallUB12 m3 m4
def logMidLB12 (a b : ℕ) : ℕ :=
  let m0 := 4 * a
  let m1 := 3 * a + b
  let m2 := 2 * a + 2 * b
  let m3 := a + 3 * b
  let m4 := 4 * b
  logSmallLB12 m0 m1 + logSmallLB12 m1 m2 + logSmallLB12 m2 m3 + logSmallLB12 m3 m4
def log2LB12 : ℕ := 693147180000
def log2UB12 : ℕ := 693147181000
def logRatUB12Aux : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => logMidUB12 a b
  | fuel + 1, a, b =>
    if b ≤ 2 * a then logMidUB12 a b
    else log2UB12 + logRatUB12Aux fuel (2 * a) b
def logRatLB12Aux : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => logMidLB12 a b
  | fuel + 1, a, b =>
    if b ≤ 2 * a then logMidLB12 a b
    else log2LB12 + logRatLB12Aux fuel (2 * a) b
def logRatUB12 (a b : ℕ) : ℕ := logRatUB12Aux 24 a b
def logRatLB12 (a b : ℕ) : ℕ := logRatLB12Aux 24 a b
def rhDensityErr12 (a256 b256 : ℕ) : ℕ :=
  let eA := expUB64 (a256 / 4)
  let eAh := expUB64 (a256 / 8)




  100000 + divCeil eA 16 + divCeil (b256 * eAh) 1278 + 2 * eA
def densityRH_UB12 (a256 b256 : ℕ) : ℕ :=
  if b256 ≤ a256 then 0
  else logRatUB12 a256 b256 + rhDensityErr12 a256 b256
def densityRH_LB12 (a256 b256 : ℕ) : ℕ :=
  if b256 ≤ a256 then 0
  else logRatLB12 a256 b256 - rhDensityErr12 a256 b256
def bmGrp0 : ℕ → ℕ × ℕ × ℕ
  | 0 => (90, 24, 963)
  | 1 => (95, 24, 963)
  | 2 => (102, 26, 1161)
  | 3 => (108, 28, 1371)
  | 4 => (115, 30, 1593)
  | 5 => (123, 30, 1593)
  | 6 => (130, 31, 1720)
  | 7 => (139, 34, 2127)
  | 8 => (148, 34, 2127)
  | 9 => (157, 37, 2584)
  | 10 => (168, 39, 2914)
  | 11 => (179, 41, 3266)
  | 12 => (190, 42, 3447)
  | 13 => (202, 46, 4227)
  | 14 => (215, 47, 4438)
  | 15 => (229, 50, 5117)
  | _ => (0, 0, 0)
def bmGrp1 : ℕ → ℕ × ℕ × ℕ
  | 0 => (244, 53, 5830)
  | 1 => (260, 55, 6338)
  | 2 => (277, 59, 7418)
  | 3 => (295, 62, 8275)
  | 4 => (314, 65, 9206)
  | 5 => (334, 67, 9854)
  | 6 => (356, 71, 11240)
  | 7 => (378, 74, 12339)
  | 8 => (403, 79, 14288)
  | 9 => (429, 82, 15537)
  | 10 => (457, 88, 18189)
  | 11 => (486, 92, 20059)
  | 12 => (518, 97, 22548)
  | 13 => (551, 101, 24680)
  | 14 => (586, 106, 27517)
  | 15 => (624, 114, 32353)
  | _ => (0, 0, 0)
def bmGrp2 : ℕ → ℕ × ℕ × ℕ
  | 0 => (665, 121, 36888)
  | 1 => (708, 126, 40313)
  | 2 => (753, 133, 45434)
  | 3 => (802, 139, 50078)
  | 4 => (854, 147, 56690)
  | 5 => (909, 155, 63704)
  | 6 => (967, 163, 71208)
  | 7 => (1030, 172, 80189)
  | 8 => (1096, 183, 91856)
  | 9 => (1167, 192, 102001)
  | 10 => (1242, 203, 115284)
  | 11 => (1322, 216, 132059)
  | 12 => (1408, 222, 140267)
  | 13 => (1498, 238, 163541)
  | 14 => (1595, 250, 182109)
  | 15 => (1698, 265, 206686)
  | _ => (0, 0, 0)
def bmGrp3 : ℕ → ℕ × ℕ × ℕ
  | 0 => (1808, 279, 231208)
  | 1 => (1924, 293, 257358)
  | 2 => (2048, 309, 289176)
  | 3 => (2180, 327, 327198)
  | 4 => (2321, 344, 365599)
  | 5 => (2471, 365, 415862)
  | 6 => (2630, 381, 456716)
  | 7 => (2800, 407, 527248)
  | 8 => (2980, 429, 590824)
  | 9 => (3173, 449, 652368)
  | 10 => (3377, 476, 740973)
  | 11 => (3595, 503, 835450)
  | 12 => (3827, 531, 939330)
  | 13 => (4074, 561, 1057828)
  | 14 => (4337, 592, 1188117)
  | 15 => (4616, 623, 1326832)
  | _ => (0, 0, 0)
def bmGrp4 : ℕ → ℕ × ℕ × ℕ
  | 0 => (4914, 656, 1483677)
  | 1 => (5231, 695, 1681006)
  | 2 => (5569, 735, 1897458)
  | 3 => (5928, 779, 2150874)
  | 4 => (6310, 820, 2402537)
  | 5 => (6717, 866, 2701979)
  | 6 => (7150, 914, 3034407)
  | 7 => (7612, 967, 3426530)
  | 8 => (8103, 1019, 3835274)
  | 9 => (8625, 1073, 4286748)
  | 10 => (9181, 1138, 4864633)
  | 11 => (9774, 1205, 5499476)
  | 12 => (10404, 1274, 6195501)
  | 13 => (11075, 1342, 6925919)
  | 14 => (11789, 1413, 7737054)
  | 15 => (12550, 1499, 8784084)
  | _ => (0, 0, 0)
def bmGrp5 : ℕ → ℕ × ℕ × ℕ
  | 0 => (13359, 1585, 9897652)
  | 1 => (14221, 1672, 11096789)
  | 2 => (15138, 1768, 12507065)
  | 3 => (16114, 1876, 14194425)
  | 4 => (17154, 1975, 15842624)
  | 5 => (18260, 2093, 17933450)
  | 6 => (19438, 2203, 20007826)
  | 7 => (20691, 2329, 22532858)
  | 8 => (22026, 2466, 25457581)
  | 9 => (23447, 2610, 28728435)
  | 10 => (24959, 2757, 32280834)
  | 11 => (26568, 2915, 36351312)
  | 12 => (28282, 3079, 40846040)
  | 13 => (30106, 3255, 45976474)
  | 14 => (32048, 3436, 51595653)
  | 15 => (34115, 3644, 58466277)
  | _ => (0, 0, 0)
def bmGrp6 : ℕ → ℕ × ℕ × ℕ
  | 0 => (36315, 3854, 65855875)
  | 1 => (38657, 4072, 74020233)
  | 2 => (41150, 4306, 83351441)
  | 3 => (43804, 4564, 94302283)
  | 4 => (46630, 4817, 105740844)
  | 5 => (49637, 5098, 119269577)
  | 6 => (52838, 5392, 134329917)
  | 7 => (56246, 5705, 151402112)
  | 8 => (59874, 6048, 171309263)
  | 9 => (63735, 6391, 192526476)
  | 10 => (67846, 6758, 216693707)
  | 11 => (72222, 7147, 243963738)
  | 12 => (76879, 7558, 274602267)
  | 13 => (81838, 8001, 309759158)
  | 14 => (87116, 8459, 348431204)
  | 15 => (92734, 8958, 393315333)
  | _ => (0, 0, 0)
def bmGrp7 : ℕ → ℕ × ℕ × ℕ
  | 0 => (98715, 9476, 442872709)
  | 1 => (105082, 10029, 499207374)
  | 2 => (111859, 10608, 562014783)
  | 3 => (119073, 11220, 632677473)
  | 4 => (126753, 11885, 714404188)
  | 5 => (134928, 12572, 804285535)
  | 6 => (143630, 13314, 907585989)
  | 7 => (152893, 14100, 1024183101)
  | 8 => (162754, 14912, 1152347113)
  | 9 => (173251, 15773, 1297041718)
  | 10 => (184425, 16697, 1462298232)
  | 11 => (196319, 17684, 1650149459)
  | 12 => (208981, 18716, 1859327771)
  | 13 => (222459, 19815, 2096387726)
  | 14 => (236806, 20967, 2360825648)
  | 15 => (252079, 22209, 2664460850)
  | _ => (0, 0, 0)
def bmGrp8 : ℕ → ℕ × ℕ × ℕ
  | 0 => (268337, 23511, 3003380494)
  | 1 => (285643, 24894, 3386505227)
  | 2 => (304065, 26328, 3809484327)
  | 3 => (323676, 27898, 4302283045)
  | 4 => (344551, 29543, 4851788792)
  | 5 => (366773, 31282, 5470198465)
  | 6 => (390428, 33104, 6160150371)
  | 7 => (415608, 35046, 6942699875)
  | 8 => (442413, 37128, 7835878161)
  | 9 => (470946, 39305, 8830158310)
  | 10 => (501320, 41647, 9968810316)
  | 11 => (533652, 44098, 11237367349)
  | 12 => (568070, 46673, 12655760162)
  | 13 => (604707, 49454, 14286260577)
  | 14 => (643707, 52342, 16088359503)
  | 15 => (685223, 55450, 18153343785)
  | _ => (0, 0, 0)
def bmGrp9 : ℕ → ℕ × ℕ × ℕ
  | 0 => (729416, 58742, 20481792427)
  | 1 => (776459, 62202, 23087112635)
  | 2 => (826537, 65914, 26062272435)
  | 3 => (879844, 69813, 29389276306)
  | 4 => (936589, 73947, 33143827442)
  | 5 => (996993, 78276, 37328755875)
  | 6 => (1061294, 82921, 42107460078)
  | 7 => (1129742, 87866, 47524722613)
  | 8 => (1202604, 93117, 53648446004)
  | 9 => (1280165, 98620, 60480693969)
  | 10 => (1362729, 104455, 68191085478)
  | 11 => (1450617, 110675, 76940613844)
  | 12 => (1544174, 117250, 86784395553)
  | 13 => (1643765, 124198, 97858734071)
  | 14 => (1749778, 131594, 110407476193)
  | 15 => (1862629, 139430, 124562192979)
  | _ => (0, 0, 0)
def bmGrp10 : ℕ → ℕ × ℕ × ℕ
  | 0 => (1982759, 147728, 140514143693)
  | 1 => (2110636, 156549, 158566080254)
  | 2 => (2246760, 165859, 178848416926)
  | 3 => (2391664, 175735, 201752131672)
  | 4 => (2545913, 186189, 227561630378)
  | 5 => (2710110, 197332, 256845487495)
  | 6 => (2884897, 209103, 289775163682)
  | 7 => (3070957, 221525, 326764935228)
  | 8 => (3269017, 234855, 369019691830)
  | 9 => (3479850, 248834, 416189207403)
  | 10 => (3704281, 263686, 469546507505)
  | 11 => (3943187, 279460, 529862936795)
  | 12 => (4197501, 296157, 597827819750)
  | 13 => (4468216, 313862, 674548159609)
  | 14 => (4756392, 332621, 761068680582)
  | 15 => (5063153, 352588, 859100910175)
  | _ => (0, 0, 0)
def bmGrp11 : ℕ → ℕ × ℕ × ℕ
  | 0 => (5389698, 373706, 969475264445)
  | 1 => (5737304, 395993, 1093468674686)
  | 2 => (6107328, 419719, 1233978942538)
  | 3 => (6501217, 444842, 1392352411531)
  | 4 => (6920509, 471594, 1571884172247)
  | 5 => (7366844, 499875, 1773904298102)
  | 6 => (7841965, 529809, 2001530540962)
  | 7 => (8347728, 561615, 2258989509686)
  | 8 => (8886110, 595341, 2549596420950)
  | 9 => (9459215, 631041, 2877046110866)
  | 10 => (10069282, 668904, 3246724612159)
  | 11 => (10718695, 709202, 3665603681637)
  | 12 => (11409991, 751744, 4136299955857)
  | 13 => (12145873, 797001, 4669314546020)
  | 14 => (12929214, 844948, 5270434265573)
  | 15 => (13763077, 895668, 5947365489475)
  | _ => (0, 0, 0)
def bmGrp12 : ℕ → ℕ × ℕ × ℕ
  | 0 => (14650719, 949551, 6712835954750)
  | 1 => (15595609, 1006719, 7577384983774)
  | 2 => (16601440, 1067272, 8552178022683)
  | 3 => (17672140, 1131684, 9655959485999)
  | 4 => (18811896, 1199806, 10898618550101)
  | 5 => (20025159, 1272100, 12302456521995)
  | 6 => (21316670, 1348734, 13886538809071)
  | 7 => (22691478, 1430001, 15674689403592)
  | 8 => (24154952, 1516233, 17694448427360)
  | _ => (0, 0, 0)
def bmEntry (k : ℕ) : ℕ × ℕ × ℕ :=
  if k < 72 then (0, 0, 0)
  else
    let i := k - 72
    let r := Nat.mod i 16
    match i / 16 with
    | 0 => bmGrp0 r
    | 1 => bmGrp1 r
    | 2 => bmGrp2 r
    | 3 => bmGrp3 r
    | 4 => bmGrp4 r
    | 5 => bmGrp5 r
    | 6 => bmGrp6 r
    | 7 => bmGrp7 r
    | 8 => bmGrp8 r
    | 9 => bmGrp9 r
    | 10 => bmGrp10 r
    | 11 => bmGrp11 r
    | 12 => bmGrp12 r
    | _ => (0, 0, 0)
def bitmapDensityUB12 (kA kB : ℕ) : Option ℕ :=
  if 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 then
    let eA := bmEntry kA
    let eB := bmEntry kB
    let A := eA.1
    let cA := eA.2.1
    let sA := eA.2.2
    let B := eB.1
    let cB := eB.2.1
    let sB := eB.2.2
    if cA ≤ cB ∧ sA ≤ sB then
      let C := cB - cA
      let Sp := sB - sA
      if Sp ≤ C * (A + B) then some (divCeil ((C * (A + B) - Sp) * S12) (A * (B - 1)))
      else none
    else none
  else none
def bitmapDensityLB12 (kA kB : ℕ) : Option ℕ :=
  if 72 ≤ kA ∧ kA < kB ∧ kB ≤ 272 then
    let eA := bmEntry kA
    let eB := bmEntry kB
    let cA := eA.2.1
    let sA := eA.2.2
    let cB := eB.2.1
    let sB := eB.2.2
    if cA ≤ cB ∧ sA ≤ sB then
      let C := cB - cA
      let Sp := sB - sA
      if C = 0 then some 0
      else if C < Sp then some ((C * C * S12) / (Sp - C))
      else none
    else none
  else none
def bitmapCard (kA kB : ℕ) : Option ℕ :=
  if 72 ≤ kA ∧ kA ≤ kB ∧ kB ≤ 272 then
    let eA := bmEntry kA
    let eB := bmEntry kB
    if eA.2.1 ≤ eB.2.1 then some (eB.2.1 - eA.2.1) else none
  else none
def sumStep2Aux (f : ℕ → ℕ → Option ℕ) (kB : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => some 0
  | fuel + 1, cur =>
    if kB ≤ cur then some 0
    else
      let nxt := min kB (cur + 2)
      match f cur nxt with
      | none => none
      | some v =>
        match sumStep2Aux f kB fuel nxt with
        | none => none
        | some rest => some (v + rest)
def bitmapDensitySumUB12 (kA kB : ℕ) : Option ℕ :=
  if !(72 ≤ kA ∧ kA < kB ∧ kB ≤ 272) then none
  else sumStep2Aux bitmapDensityUB12 kB (kB - kA) kA
def recipPrimeUB12 (a256 b256 : ℕ) : Option ℕ :=
  if b256 ≤ a256 then some 0
  else if 4352 ≤ a256 then some (densityRH_UB12 a256 b256)
  else if b256 ≤ 4352 then
    if Nat.mod a256 16 = 0 ∧ Nat.mod b256 16 = 0 then
      bitmapDensitySumUB12 (a256 / 16) (b256 / 16)
    else none
  else
    if Nat.mod a256 16 = 0 then
      match bitmapDensitySumUB12 (a256 / 16) 272 with
      | some v1 => some (v1 + densityRH_UB12 4352 b256)
      | none => none
    else none
def gq1DivExpRH12 (kA kB : ℕ) : ℕ :=
  let eB := expUB64 (2 * kB)
  let eA := expUB64 (2 * kA)
  let eDiff := expLB64 (2 * (kB - kA))
  let B_ub := densityRH_UB12 (16 * kA) (16 * kB)

  let t1 := divCeil (B_ub * eB) S12


  let subDiff := (eDiff * 999999) / 1000000
  let oneMinus := S12 - min S12 subDiff
  let r1 := divCeil (32000 * oneMinus) (1000 * kA - 1)

  let r2 := divCeil (eA * eB) (8 * S12)


  let r3 := divCeil (kB * (4 * eA + divCeil ((kB - kA + 32) * eB) 32)) 400

  t1 + divCeil (1414214 * (r1 + r2 + r3)) 1000000
def errPkMid12 (u64 k : ℕ) : ℕ :=
  if u64 < 2048 then errPkNat12 u64 k
  else
    let e1 := expUB64 (u64 / 2)
    let e2 := expUB64 ((k + 1) * (u64 - 512))
    divCeil ((4 * k + 1) * u64 * e1) ((2 * k + 1) * 1600) + 2 * e2
def errQkMid12 (u64 k : ℕ) : ℕ :=
  if u64 < 2048 then errQkNat12 u64 k
  else
    let e1 := expUB64 (u64 / 2)
    let e2 := expUB64 ((k + 1) * (u64 - 512))
    divCeil ((82 * k + 21) * u64 * u64 * e1) (20 * (2 * k + 1) * 4096 * 25) + 2 * e2
def pRemMid12 (u64 : ℕ) : ℕ :=
  let p2 := divCeil (5120 * S12) (9 * u64 * u64)
  let p3 := divCeil (19 * 65536 * S12) (27 * u64 * u64 * u64)
  let p4 := divCeil (23 * 8388608 * S12) (27 * u64 * u64 * u64 * u64)
  let e1 := expUB64 (u64 / 2)
  let e2 := expUB64 (2 * (u64 - 512))
  p2 + p3 + p4 + divCeil (52 * u64 * e1) (375 * 64) + 4 * e2
def qRemMid12 (u64 : ℕ) : ℕ :=
  let e1 := expUB64 (u64 / 2)
  let e2 := expUB64 (2 * (u64 - 512))
  divCeil (107 * u64 * u64 * e1) (750 * 4096) + 4 * e2
def normPkLoBoxNat12 (rLo64 rHi64 : ℕ) : ℕ :=
  let p := (32 * S12) / rHi64 + (1024 * S12) / (rHi64 * rHi64) +
    (65536 * S12) / (rHi64 * rHi64 * rHi64) + (6291456 * S12) / (rHi64 * rHi64 * rHi64 * rHi64)
  p - errPkMid12 rLo64 1
def normPkHi2BoxNat12 (rLo64 : ℕ) : ℕ :=
  let p := divCeil (64 * S12) (3 * rLo64) + divCeil (4096 * S12) (9 * rLo64 * rLo64) +
    divCeil (524288 * S12) (27 * rLo64 * rLo64 * rLo64) +
    divCeil (134217728 * S12) (81 * rLo64 * rLo64 * rLo64 * rLo64)
  p + errPkMid12 rLo64 2
def normQkLo1BoxNat12 (rLo64 : ℕ) : ℕ := (S12 / 2) - errQkMid12 rLo64 1
def normQkHi2BoxNat12 (rLo64 : ℕ) : ℕ := divCeil S12 3 + errQkMid12 rLo64 2
def twinPrefixBoxNat12 (rLo64 rHi64 uMin64 uHi64 hi64 : ℕ) : ℕ :=
  if uHi64 < rLo64 ∨ uHi64 < uMin64 ∨ hi64 < uHi64 ∨ rLo64 + 191 < uHi64 then 0
  else
    let e1 := expLB64 (uHi64 - rLo64)
    let e2 := expUB64 (uMin64 - rHi64)
    let pkA := normPkLoBoxNat12 rLo64 rHi64
    let pkB := normPkHi2BoxNat12 rLo64
    let qkA := normQkLo1BoxNat12 rLo64
    let qkB := normQkHi2BoxNat12 rLo64
    let plain := min (cubicLB12 pkA pkB e1) (cubicLB12 pkA pkB e2)
    let logged := min (cubicLB12 qkA qkB e1) (cubicLB12 qkA qkB e2)
    let t1 := (plain * (hi64 - uHi64)) / hi64
    let t2 := (logged * 64) / hi64
    t1 + t2
def sixLogxBoxNat8 (rLo64 rHi64 cHi64 lo64 hi64 uHi64 : ℕ) : ℕ :=
  if uHi64 < rLo64 then 0
  else
    let uMin64 := max rLo64 (lo64 - cHi64)

    let main12 := S12 + divCeil (cHi64 * S12) uMin64


    let pRem := pRemMid12 uMin64
    let qRem := qRemMid12 uMin64
    let remP12 := if uMin64 < hi64 then divCeil (6 * pRem * (hi64 - uMin64)) 64 else 0
    let remQ12 := 6 * qRem

    let pref12 := twinPrefixBoxNat12 rLo64 rHi64 uMin64 uHi64 hi64
    let sub12 := (6 * lo64 * pref12) / 64
    divCeil (main12 + remP12 + remQ12 - sub12) 10000
def sixLogxFullNat8 (cHi64 uMin64 hi64 : ℕ) : ℕ :=
  let main12 := S12 + divCeil (cHi64 * S12) uMin64
  let pRem := pRemMid12 uMin64
  let qRem := qRemMid12 uMin64
  let remP12 := if uMin64 < hi64 then divCeil (6 * pRem * (hi64 - uMin64)) 64 else 0
  let remQ12 := 6 * qRem
  divCeil (main12 + remP12 + remQ12) 10000
end MidZoneNatLib
namespace MidZoneStreamCheck
open ChenMidRange SwitchedFold19Proto SwitchedCertCoreProto Low25NatLibProto MidZoneSwarDp MidZoneBinBounds MidZoneNatLib
def checkSingleDeg (step16 p j : ℕ) : Bool :=
  (0 < step16) && (2 ≤ p) && (1 ≤ j) &&
  (S12 < p * expLB64 (4 * (j - 1) * step16)) &&
  (p * expUB64 (4 * j * step16) ≤ S12)
def findSingleDegAux (step16 p : ℕ) : ℕ → ℕ → ℕ
  | 0, j => j
  | fuel + 1, j =>
    if p * expUB64 (4 * j * step16) ≤ S12 then j
    else findSingleDegAux step16 p fuel (j + 1)
def findSingleDeg (step16 p : ℕ) : ℕ :=
  findSingleDegAux step16 p 200 1
def smallDeg19 (step16 p : ℕ) : ℕ :=
  if p = 3 then findSingleDeg step16 3
  else if p = 5 then findSingleDeg step16 5
  else if p = 7 then findSingleDeg step16 7
  else if p = 11 then findSingleDeg step16 11
  else if p = 13 then findSingleDeg step16 13
  else if p = 17 then findSingleDeg step16 17
  else if p = 19 then findSingleDeg step16 19
  else 0
def checkSmallDeg19 (step16 : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19].all fun p => checkSingleDeg step16 p (smallDeg19 step16 p)
def expSmallPosUB12 (x12 : ℕ) : ℕ :=
  let x2 := divCeil (x12 * x12) S12
  let x3 := divCeil (x2 * x12) S12
  let x4 := divCeil (x3 * x12) S12
  let x5 := divCeil (x4 * x12) S12
  let x6 := divCeil (x5 * x12) S12
  let x7 := divCeil (x6 * x12) S12
  let x8 := divCeil (x7 * x12) S12
  S12 + x12 + divCeil x2 2 + divCeil x3 6 + divCeil x4 24 +
    divCeil x5 120 + divCeil x6 720 + divCeil x7 5040 + divCeil x8 20000
def expSmallPosLB12 (x12 : ℕ) : ℕ :=
  let x2 := (x12 * x12) / S12
  let x3 := (x2 * x12) / S12
  let x4 := (x3 * x12) / S12
  let x5 := (x4 * x12) / S12
  let x6 := (x5 * x12) / S12
  S12 + x12 + x2 / 2 + x3 / 6 + x4 / 24 + x5 / 120 + x6 / 720
def cardDivExpRH12 (kA kB : ℕ) : ℕ :=
  let eDiff := expLB64 (4 * (kB - kA))
  let subDiff := (eDiff * 999999) / 1000000
  let oneMinus := S12 - min S12 subDiff
  let t1 := divCeil (16000 * oneMinus) (1000 * kA - 1)
  let eBh := expUB64 (2 * kB)
  let t2 := divCeil (kB * eBh) 200
  t1 + t2
def mkGapCoeffsAux (B_ub12 invV12 : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | rem + 1, r, pow12, fac =>
    let c := divCeil (pow12 * invV12 * S) (fac * S12 * S12)
    let powNext := divCeil (pow12 * B_ub12) S12
    c :: mkGapCoeffsAux B_ub12 invV12 rem (r + 1) powNext (fac * (r + 1))
def mkGapSpecFromWt (j rCap B_ub12 invV12 : ℕ) : SwarGapSpec :=
  let coeffs := mkGapCoeffsAux B_ub12 invV12 (rCap + 1) 0 S12 1

  let rec tailAux : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, _, pow12, fac => divCeil (2 * pow12 * invV12 * S_TAIL) (fac * S12 * S12)
    | rem + 1, r, pow12, fac =>
      tailAux rem (r + 1) (divCeil (pow12 * B_ub12) S12) (fac * (r + 1))
  { j := j, rCap := rCap, coeffs := coeffs, tailC := tailAux (rCap + 1) 0 S12 1 }
def snML (n : ℕ) (k : ℕ → List ℕ) : List ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def snMN (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def snMO (n : ℕ) (k : ℕ → Option SwarMDSpec) : Option SwarMDSpec :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def mkMDCoeffsAux (w12 : ℕ) : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | rem + 1, r, pow12, fac =>
    snML (divCeil (pow12 * S) (fac * S12)) fun c =>
    snML (divCeil (pow12 * w12) S12) fun powNext =>
    snML (fac * (r + 1)) fun facNext =>
    c :: mkMDCoeffsAux w12 rem (r + 1) powNext facNext
def mkMDSpecFromWt (j rCap w12 : ℕ) : SwarMDSpec :=
  let coeffs := mkMDCoeffsAux w12 (rCap + 1) 0 S12 1
  let rec tailAux : ℕ → ℕ → ℕ → ℕ → ℕ
    | 0, _, pow12, fac => divCeil (2 * pow12 * S_TAIL) (fac * S12)
    | rem + 1, r, pow12, fac =>
      snMN (divCeil (pow12 * w12) S12) fun powNext =>
      snMN (fac * (r + 1)) fun facNext =>
      tailAux rem (r + 1) powNext facNext
  { j := j, rCap := rCap, coeffs := coeffs, tailC := tailAux (rCap + 1) 0 S12 1 }
def mkSingleGapSpec (step16 p : ℕ) : SwarGapSpec :=
  let j := findSingleDeg step16 p
  { j := j, rCap := 1, coeffs := [divCeil ((p - 1) * S) (p - 2), divCeil S (p - 2)], tailC := 0 }
def mkSingleM0Spec (step16 p : ℕ) : SwarMDSpec :=
  let j := findSingleDeg step16 p
  let w1 := divCeil (expUB64 (4 * j * step16) * S) S12
  { j := j, rCap := 1, coeffs := [S, w1], tailC := 0 }
def mkSingleM1Spec (step16 p : ℕ) : SwarMDSpec :=
  let j := findSingleDeg step16 p

  let gp12 := divCeil S12 (p - 1) + sqrtCeil (divCeil (2 * S12 * S12) (p - 1))
  let w1 := divCeil (gp12 * expUB64 (2 * j * step16) * S) (S12 * S12)
  { j := j, rCap := 1, coeffs := [S, w1], tailC := 0 }
structure BinSeg where
  j : ℕ
  kA : ℕ
  kB : ℕ
  isBitmap : Bool
  deriving DecidableEq, Repr
def mkBmSegs (j kB : ℕ) : ℕ → ℕ → List BinSeg
  | 0, _ => []
  | fuel + 1, cur =>
    if kB ≤ cur then []
    else
      let nxt := min kB (cur + 2)
      { j := j, kA := cur, kB := nxt, isBitmap := true } :: mkBmSegs j kB fuel nxt
def buildBinSegs (step16 jSeed jMax : ℕ) : List BinSeg :=
  let rec go : ℕ → ℕ → List BinSeg
    | 0, _ => []
    | rem + 1, j =>
      let kA := (j - 1) * step16
      let kB := j * step16
      if kB ≤ 272 then
        mkBmSegs j kB (kB - kA) kA ++ go rem (j + 1)
      else if 272 ≤ kA then
        { j := j, kA := kA, kB := kB, isBitmap := false } :: go rem (j + 1)
      else
        mkBmSegs j 272 (272 - kA) kA ++
        ({ j := j, kA := 272, kB := kB, isBitmap := false } :: go rem (j + 1))
  go (jMax - jSeed) (jSeed + 1)
def segDensityUB12 (s : BinSeg) : Option ℕ :=
  if s.isBitmap then bitmapDensityUB12 s.kA s.kB
  else some (densityRH_UB12 (16 * s.kA) (16 * s.kB))
def segDensityLB12 (s : BinSeg) : Option ℕ :=
  if s.isBitmap then bitmapDensityLB12 s.kA s.kB
  else some (densityRH_LB12 (16 * s.kA) (16 * s.kB))
def segToGapSpec (rCap : ℕ) (s : BinSeg) : Option SwarGapSpec :=
  match segDensityUB12 s with
  | none => none
  | some bUB =>
    let aMinus1 := if s.isBitmap then SmallArithmetic.gridCut s.kA - 1 else 24154951
    let arg12 := bUB + divCeil bUB aMinus1
    if arg12 ≤ S12 ∧ 2 * bUB ≤ (rCap + 2) * S12 then
      some (mkGapSpecFromWt s.j rCap bUB (expSmallPosUB12 arg12))
    else none
def segToM0Spec (step16 rCap : ℕ) (s : BinSeg) : Option SwarMDSpec :=
  let w12Opt : Option ℕ :=
    if s.isBitmap then
      match bitmapCard s.kA s.kB with
      | some C => some (C * expUB64 (4 * s.j * step16))
      | none => none
    else


      some (cardDivExpRH12 s.kA s.kB)
  match w12Opt with
  | none => none
  | some w12 =>
    snMO w12 fun w =>
      if 2 * w ≤ (rCap + 2) * S12 then some (mkMDSpecFromWt s.j rCap w)
      else none
def segToM1Spec (step16 rCap : ℕ) (s : BinSeg) : Option SwarMDSpec :=
  let w12Opt : Option ℕ :=
    if s.isBitmap then
      match bitmapDensityUB12 s.kA s.kB, bitmapCard s.kA s.kB with
      | some bUB, some C =>


        let gq12 := bUB + sqrtCeil (2 * C * bUB * S12)
        some (divCeil (gq12 * expUB64 (2 * s.j * step16)) S12)
      | _, _ => none
    else
      some (gq1DivExpRH12 s.kA s.kB)
  match w12Opt with
  | none => none
  | some w12 =>
    snMO w12 fun w =>
      if 2 * w ≤ (rCap + 2) * S12 then some (mkMDSpecFromWt s.j rCap w)
      else none
def seedVolBoundsLoop : List ℕ → ℕ → ℕ → ℕ × ℕ
  | [], vLB, vUB => (vLB, vUB)
  | p :: rest, vLB, vUB =>
    seedVolBoundsLoop rest ((vLB * (p - 2)) / (p - 1)) (divCeil (vUB * (p - 2)) (p - 1))
structure VolSnap where
  jz : ℕ
  volLB12 : ℕ
  volUB12 : ℕ
  deriving DecidableEq, Repr
def volJumpRH (vLB vUB curK targetK : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => if targetK ≤ curK then some (vLB, vUB) else none
  | fuel + 1 =>
    if targetK ≤ curK then some (vLB, vUB)
    else
      let nxtK := min targetK ((3 * curK) / 2)
      let bLB := densityRH_LB12 (16 * curK) (16 * nxtK)
      let bUB := densityRH_UB12 (16 * curK) (16 * nxtK)
      let arg12 := bUB + divCeil bUB 24154951
      if !(arg12 ≤ S12) then none
      else
        let vLB' := (vLB * S12) / expSmallPosUB12 arg12
        let vUB' := divCeil (vUB * S12) (expSmallPosLB12 bLB)
        volJumpRH vLB' vUB' nxtK targetK fuel
def scanBmVol (step16 : ℕ) (snaps : List VolSnap) : List BinSeg → ℕ → ℕ → ℕ → Bool × Option (ℕ × ℕ)
  | segs, curK, vLB, vUB =>
    if curK == 272 then (true, some (vLB, vUB))
    else
      match segs with
      | [] => (true, none)
      | s :: rest =>
        if !s.isBitmap then (true, none)
        else
          match segDensityLB12 s, segDensityUB12 s with
          | some bLB, some bUB =>
            let arg12 := bUB + divCeil bUB (SmallArithmetic.gridCut s.kA - 1)
            if !(arg12 ≤ S12) then (false, none)
            else
              let vLB' := (vLB * S12) / expSmallPosUB12 arg12
              let vUB' := divCeil (vUB * S12) (expSmallPosLB12 bLB)
              let okSnap :=
                if s.kB == s.j * step16 then
                  snaps.all fun sn => if sn.jz == s.j then (sn.volLB12 ≤ vLB') && (vUB' ≤ sn.volUB12) else true
                else true
              let r := scanBmVol step16 snaps rest s.kB vLB' vUB'
              (okSnap && r.1, r.2)
          | _, _ => (false, none)
def checkVolWithRH (step16 : ℕ) (snaps : List VolSnap) (segs : List BinSeg) (kSeed : ℕ) (vSeed : ℕ × ℕ) : Bool :=
  let r := scanBmVol step16 snaps segs kSeed vSeed.1 vSeed.2
  r.1 && snaps.all fun sn =>
    if sn.jz * step16 ≤ 272 then true
    else
      match r.2 with
      | some (v272LB, v272UB) =>
        match volJumpRH v272LB v272UB 272 (sn.jz * step16) 32 with
        | some (lb, ub) => (sn.volLB12 ≤ lb) && (ub ≤ sn.volUB12)
        | none => false
      | none => false
structure SnapCert where
  jz : ℕ
  volLB12 : ℕ
  volUB12 : ℕ
  gapQs : List GapQuery
  m0Qs : List MDQuery
  m1Qs : List MDQuery
  deriving DecidableEq, Repr
structure RegimeStreamCert where
  step16 : ℕ
  jSeed : ℕ
  jMax : ℕ
  K_gap : ℕ
  K_m0 : ℕ
  K_m1 : ℕ
  limG : ℕ
  limM0 : ℕ
  limD0 : ℕ
  limM1 : ℕ
  limD1 : ℕ
  rCap : ℕ
  e0Num : ℕ
  e0Den : ℕ
  e1Num : ℕ
  e1Den : ℕ
  snaps : List SnapCert
  deriving DecidableEq, Repr
def findGapQs (snaps : List SnapCert) (j : ℕ) : List GapQuery :=
  match snaps.find? (fun s => s.jz == j) with
  | some s => s.gapQs
  | none => []
def findM0Qs (snaps : List SnapCert) (j : ℕ) : List MDQuery :=
  match snaps.find? (fun s => s.jz == j) with
  | some s => s.m0Qs
  | none => []
def findM1Qs (snaps : List SnapCert) (j : ℕ) : List MDQuery :=
  match snaps.find? (fun s => s.jz == j) with
  | some s => s.m1Qs
  | none => []
def buildGapSteps (cfg : RegimeStreamCert) : Option (List (SwarGapSpec × List GapQuery)) :=
  let zSeed := SmallArithmetic.gridCut (cfg.jSeed * cfg.step16)
  let singlePs := (fastSievePrimes zSeed).reverse
  let singleSteps := singlePs.map fun p => (mkSingleGapSpec cfg.step16 p, ([] : List GapQuery))
  let segs := buildBinSegs cfg.step16 cfg.jSeed cfg.jMax
  let rec go : List BinSeg → Option (List (SwarGapSpec × List GapQuery))
    | [] => some []
    | s :: rest =>
      match segToGapSpec cfg.rCap s, go rest with
      | some sp, some tl =>
        let qs := if s.kB == s.j * cfg.step16 then findGapQs cfg.snaps s.j else []
        some ((sp, qs) :: tl)
      | _, _ => none
  match go segs with
  | some multiSteps => some (singleSteps ++ multiSteps)
  | none => none
def buildM0Steps (cfg : RegimeStreamCert) : Option (List (SwarMDSpec × List MDQuery)) :=
  let zSeed := SmallArithmetic.gridCut (cfg.jSeed * cfg.step16)
  let singlePs := ((fastSievePrimes zSeed).filter (fun p => decide (19 < p))).reverse
  let singleSteps := singlePs.map fun p => (mkSingleM0Spec cfg.step16 p, ([] : List MDQuery))
  let segs := buildBinSegs cfg.step16 cfg.jSeed cfg.jMax
  let rec go : List BinSeg → Option (List (SwarMDSpec × List MDQuery))
    | [] => some []
    | s :: rest =>
      match segToM0Spec cfg.step16 cfg.rCap s, go rest with
      | some sp, some tl =>
        let qs := if s.kB == s.j * cfg.step16 then findM0Qs cfg.snaps s.j else []
        some ((sp, qs) :: tl)
      | _, _ => none
  match go segs with
  | some multiSteps => some (singleSteps ++ multiSteps)
  | none => none
def buildM1Steps (cfg : RegimeStreamCert) : Option (List (SwarMDSpec × List MDQuery)) :=
  let zSeed := SmallArithmetic.gridCut (cfg.jSeed * cfg.step16)
  let singlePs := ((fastSievePrimes zSeed).filter (fun p => decide (19 < p))).reverse
  let singleSteps := singlePs.map fun p => (mkSingleM1Spec cfg.step16 p, ([] : List MDQuery))
  let segs := buildBinSegs cfg.step16 cfg.jSeed cfg.jMax
  let rec go : List BinSeg → Option (List (SwarMDSpec × List MDQuery))
    | [] => some []
    | s :: rest =>
      match segToM1Spec cfg.step16 cfg.rCap s, go rest with
      | some sp, some tl =>
        let qs := if s.kB == s.j * cfg.step16 then findM1Qs cfg.snaps s.j else []
        some ((sp, qs) :: tl)
      | _, _ => none
  match go segs with
  | some multiSteps => some (singleSteps ++ multiSteps)
  | none => none
def checkVolLoopTuple (step16 : ℕ) (snaps : List VolSnap) (segs : List BinSeg) (kSeed : ℕ)
    (v : ℕ × ℕ) : Bool :=
  checkVolWithRH step16 snaps segs kSeed v
def snD {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def mkDeg7 {α : Type} (step16 : ℕ) (k : (ℕ → ℕ) → α) : α :=
  snD (findSingleDeg step16 3) fun v3 => snD (findSingleDeg step16 5) fun v5 =>
  snD (findSingleDeg step16 7) fun v7 => snD (findSingleDeg step16 11) fun v11 =>
  snD (findSingleDeg step16 13) fun v13 => snD (findSingleDeg step16 17) fun v17 =>
  snD (findSingleDeg step16 19) fun v19 =>
  k (fun p =>
    if p = 3 then v3 else if p = 5 then v5 else if p = 7 then v7
    else if p = 11 then v11 else if p = 13 then v13 else if p = 17 then v17
    else if p = 19 then v19 else 0)
def checkHeadMDFastAux (tbl : List SwitchedHead19TableProto.Head19Entry) (eLast : SwitchedHead19TableProto.Head19Entry)
    (maxT eNum eDen den uM uD : ℕ) (isQ1 : Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | rem + 1, k, uCur =>
    match Nat.ble maxT k && Nat.beq uCur 1 && Nat.ble eDen eNum with
    | true =>
      let mRaw := if isQ1 then eLast.m1 else eLast.m0
      let dRaw := if isQ1 then eLast.d1 else eLast.d0
      Nat.ble (Nat.add (Nat.div (Nat.sub (Nat.add mRaw den) 1) den) 1) uM &&
      Nat.ble (Nat.add (Nat.div (Nat.sub (Nat.add dRaw den) 1) den) 1) uD
    | false =>
      let e := match Nat.ble maxT k with | true => eLast | false => SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k
      let mRaw := if isQ1 then e.m1 else e.m0
      let dRaw := if isQ1 then e.d1 else e.d0
      let mVal := Nat.div (Nat.sub (Nat.add (Nat.mul mRaw uCur) den) 1) den
      let dVal := Nat.div (Nat.sub (Nat.add (Nat.mul dRaw uCur) den) 1) den
      if Nat.ble (Nat.add mVal 1) uM && Nat.ble (Nat.add dVal 1) uD then
        snD (Nat.div (Nat.sub (Nat.add (Nat.mul uCur eDen) eNum) 1) eNum) fun uNext =>
          checkHeadMDFastAux tbl eLast maxT eNum eDen den uM uD isQ1 rem (Nat.add k 1) uNext
      else false
def packHeadMDFastAux (K maskOnes : ℕ) (tbl : List SwitchedHead19TableProto.Head19Entry)
    (eLast : SwitchedHead19TableProto.Head19Entry) (maxT eNum eDen den : ℕ) (isQ1 : Bool) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, accM, accD => (accM, accD)
  | rem + 1, k, uCur, accM, accD =>
    match Nat.ble maxT k && Nat.beq uCur 1 && Nat.ble eDen eNum with
    | true =>
      let mVal := Nat.div (Nat.sub (Nat.add (if isQ1 then eLast.m1 else eLast.m0) den) 1) den
      let dVal := Nat.div (Nat.sub (Nat.add (if isQ1 then eLast.d1 else eLast.d0) den) 1) den
      let sh := Nat.mul k 128
      let tailOnes := (maskOnes >>> sh) <<< sh
      (Nat.add accM (Nat.mul mVal tailOnes), Nat.add accD (Nat.mul dVal tailOnes))
    | false =>
      let e := match Nat.ble maxT k with | true => eLast | false => SwitchedHead19TableProto.lookupHeadTable19 tbl maxT k
      let mVal := Nat.div (Nat.sub (Nat.add (Nat.mul (if isQ1 then e.m1 else e.m0) uCur) den) 1) den
      let dVal := Nat.div (Nat.sub (Nat.add (Nat.mul (if isQ1 then e.d1 else e.d0) uCur) den) 1) den
      let sh := Nat.mul k 128
      snD (Nat.div (Nat.sub (Nat.add (Nat.mul uCur eDen) eNum) 1) eNum) fun uNext =>
        packHeadMDFastAux K maskOnes tbl eLast maxT eNum eDen den isQ1 rem (Nat.add k 1) uNext
          (Nat.add accM (mVal <<< sh)) (Nat.add accD (dVal <<< sh))
def head19EntryEq (a b : SwitchedHead19TableProto.Head19Entry) : Bool :=
  Nat.beq a.m0 b.m0 && Nat.beq a.d0 b.d0 && Nat.beq a.m1 b.m1 && Nat.beq a.d1 b.d1 && Nat.beq a.p0 b.p0
def head19ListEq : List SwitchedHead19TableProto.Head19Entry → List SwitchedHead19TableProto.Head19Entry → Bool
  | [], [] => true
  | a :: as, b :: bs => head19EntryEq a b && head19ListEq as bs
  | _, _ => false
def checkHeadTblCert (cfg : RegimeStreamCert)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ) : Bool :=
  mkDeg7 cfg.step16 fun deg =>
    Nat.beq (SwitchedHead19TableProto.maxThr19 deg true) maxTT &&
    Nat.beq (SwitchedHead19TableProto.maxThr19 deg false) maxTF &&
    head19ListEq (SwitchedHead19TableProto.buildHeadTable19 deg true) tblT &&
    head19ListEq (SwitchedHead19TableProto.buildHeadTable19 deg false) tblF
def checkInitMDBothFast (cfg : RegimeStreamCert)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ) : Bool :=
  let eLT := SwitchedHead19TableProto.lookupHeadTable19 tblT maxTT maxTT
  let eLF := SwitchedHead19TableProto.lookupHeadTable19 tblF maxTF maxTF
  checkHeadMDFastAux tblT eLT maxTT cfg.e0Num cfg.e0Den (1658880 * S) (1 <<< cfg.limM0) (1 <<< cfg.limD0) false (cfg.K_m0 + 1) 0 (invPowVal cfg.e0Num cfg.e0Den 0) &&
  checkHeadMDFastAux tblF eLF maxTF cfg.e0Num cfg.e0Den (1658880 * S) (1 <<< cfg.limM0) (1 <<< cfg.limD0) false (cfg.K_m0 + 1) 0 (invPowVal cfg.e0Num cfg.e0Den 0) &&
  checkHeadMDFastAux tblT eLT maxTT cfg.e1Num cfg.e1Den (16588800000 * S) (1 <<< cfg.limM1) (1 <<< cfg.limD1) true (cfg.K_m1 + 1) 0 (invPowVal cfg.e1Num cfg.e1Den 0) &&
  checkHeadMDFastAux tblF eLF maxTF cfg.e1Num cfg.e1Den (16588800000 * S) (1 <<< cfg.limM1) (1 <<< cfg.limD1) true (cfg.K_m1 + 1) 0 (invPowVal cfg.e1Num cfg.e1Den 0)
def runMDInitFast (K limM limD eNum eDen : ℕ) (isQ1 : Bool)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ)
    (steps : List (SwarMDSpec × List MDQuery)) : Bool :=
  let M := mkSwarMDMasks K limM limD
  let den := if isQ1 then 16588800000 * S else 1658880 * S
  match packHeadMDFastAux K M.maskOnes tblT (SwitchedHead19TableProto.lookupHeadTable19 tblT maxTT maxTT) maxTT eNum eDen den isQ1 (K + 1) 0 (invPowVal eNum eDen 0) 0 0,
        packHeadMDFastAux K M.maskOnes tblF (SwitchedHead19TableProto.lookupHeadTable19 tblF maxTF maxTF) maxTF eNum eDen den isQ1 (K + 1) 0 (invPowVal eNum eDen 0) 0 0 with
  | (mT, dT), (mF, dF) => runMDStreamFast M steps mT mF dT dF
def checkGapStreamCertFast (cfg : RegimeStreamCert) : Bool :=
  match buildGapSteps cfg with
  | some steps => runGapStreamFast (mkSwarGapMasks cfg.K_gap cfg.limG) steps 0 0
  | none => false
def checkM0StreamCertFast (cfg : RegimeStreamCert)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ) : Bool :=
  match buildM0Steps cfg with
  | some steps => runMDInitFast cfg.K_m0 cfg.limM0 cfg.limD0 cfg.e0Num cfg.e0Den false tblT tblF maxTT maxTF steps
  | none => false
def checkM1StreamCertFast (cfg : RegimeStreamCert)
    (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ) : Bool :=
  match buildM1Steps cfg with
  | some steps => runMDInitFast cfg.K_m1 cfg.limM1 cfg.limD1 cfg.e1Num cfg.e1Den true tblT tblF maxTT maxTF steps
  | none => false
def checkRegimeHeader (cfg : RegimeStreamCert) (tblT tblF : List SwitchedHead19TableProto.Head19Entry) (maxTT maxTF : ℕ) : Bool :=
  let kSeed := cfg.jSeed * cfg.step16
  let zSeed := SmallArithmetic.gridCut kSeed
  let singlePs := (fastSievePrimes zSeed).reverse
  let volSnaps := cfg.snaps.map fun s => { jz := s.jz, volLB12 := s.volLB12, volUB12 := s.volUB12 : VolSnap }
  let vSeed := seedVolBoundsLoop (fastSievePrimes zSeed) S12 S12
  let segs := buildBinSegs cfg.step16 cfg.jSeed cfg.jMax
  (0 < cfg.step16) && (72 ≤ kSeed) && (kSeed ≤ 272) && (zSeed ≤ 1368) &&
  (cfg.jSeed < cfg.jMax) && (2 ≤ cfg.rCap) &&
  (cfg.jMax * cfg.step16 ≤ 2 ^ 25 * 72) &&
  (32 ≤ cfg.limG) && (cfg.limG ≤ 64) && (cfg.K_gap < 4096) &&
  (cfg.limM0 ≤ 64) && (cfg.limD0 ≤ 64) && (cfg.K_m0 < 4096) &&
  (cfg.limM1 ≤ 64) && (cfg.limD1 ≤ 64) && (cfg.K_m1 < 4096) &&
  (0 < cfg.e0Num) && (0 < cfg.e0Den) && (cfg.e0Num * expUB64 (4 * cfg.step16) ≤ cfg.e0Den * S12) &&
  (0 < cfg.e1Num) && (0 < cfg.e1Den) && (cfg.e1Num * expUB64 (2 * cfg.step16) ≤ cfg.e1Den * S12) &&
  checkSmallDeg19 cfg.step16 &&
  (singlePs.all fun p => checkSingleDeg cfg.step16 p (findSingleDeg cfg.step16 p)) &&
  (cfg.snaps.map (·.jz)).Nodup &&
  (cfg.snaps.all fun sn =>
    (cfg.jSeed < sn.jz) && (sn.jz ≤ cfg.jMax) &&
    (sn.gapQs.all fun q => (q.k ≤ cfg.K_gap) && (q.u || sn.jz ≤ q.k)) &&
    (sn.m0Qs.all fun q => (q.k ≤ cfg.K_m0) && (q.u || sn.jz ≤ q.k)) &&
    (sn.m1Qs.all fun q => (q.k ≤ cfg.K_m1) && (q.u || sn.jz ≤ q.k))) &&
  checkInitMDBothFast cfg tblT tblF maxTT maxTF &&
  checkVolLoopTuple cfg.step16 volSnaps segs kSeed vSeed
end MidZoneStreamCheck
namespace MidZoneOrdCheck
open ChenMidRange Low25NatLibProto MidZoneSwarDp MidZoneBinBounds MidZoneNatLib MidZoneStreamCheck
def lookupSnap? (cfg : RegimeStreamCert) (jz : ℕ) : Option SnapCert :=
  cfg.snaps.find? (fun s => s.jz == jz)
def lookupGap? (sn : SnapCert) (u : Bool) (k : ℕ) : Option ℕ :=
  match sn.gapQs.find? (fun q => (q.u == u) && (q.k == k)) with
  | some q => some q.limG
  | none => none
def lookupM0? (sn : SnapCert) (u : Bool) (k : ℕ) : Option (ℕ × ℕ) :=
  match sn.m0Qs.find? (fun q => (q.u == u) && (q.k == k)) with
  | some q => some (q.limM, q.limD)
  | none => none
def lookupM1? (sn : SnapCert) (u : Bool) (k : ℕ) : Option (ℕ × ℕ) :=
  match sn.m1Qs.find? (fun q => (q.u == u) && (q.k == k)) with
  | some q => some (q.limM, q.limD)
  | none => none
structure OrdBandCert where
  kA16 : ℕ
  kB16 : ℕ
  K : ℕ
  deriving DecidableEq, Repr
def ordBandDensityAndCard (kA16 kB16 : ℕ) : Option (ℕ × ℕ × ℕ) :=
  if !(72 ≤ kA16 ∧ kA16 < kB16 ∧ kB16 ≤ 2 ^ 25 * 72) then none
  else if kB16 ≤ 272 then
    match bitmapDensitySumUB12 kA16 kB16, bitmapCard kA16 kB16 with
    | some bUB, some C => some (bUB, C * expUB64 (4 * kB16), 4 * kB16)
    | _, _ => none
  else if 272 ≤ kA16 then
    some (densityRH_UB12 (16 * kA16) (16 * kB16), cardDivExpRH12 kA16 kB16, 4 * kB16)
  else none
def evalOrdBandNat (step16 lo16 hi16 V_lb : ℕ) (isSq : Bool) (sn : SnapCert) (b : OrdBandCert) :
    Option (ℕ × ℕ) :=
  match ordBandDensityAndCard b.kA16 b.kB16, lookupGap? sn true b.K, lookupM0? sn true b.K with
  | some (bUB, c12, cExp64), some gU, some (m0, d0) =>
    let kh16 := b.K * step16
    let mLog16 := if isSq then 2 * b.kB16 else b.kB16
    if !(mLog16 + kh16 ≤ 73600) then none
    else if !(cExp64 + 4 * kh16 < 2 * lo16 + 65536) then none
    else
      let aLb := if b.kA16 ≤ 272 then SmallArithmetic.gridCut b.kA16 else 24154952
      let onePlusG12 := S12 + divCeil (gU * S12) S
      let mainRaw12 := divCeil (bUB * onePlusG12) S12
      let main12 := if isSq then divCeil mainRaw12 aLb else mainRaw12

      let cm12 := divCeil (50 * mLog16 * S12) (193 * 16)
      let m0_12 := divCeil (m0 * S12) S
      let hL0_12 := divCeil (50 * step16 * d0 * S12) (193 * 16 * S)
      let denomA := if isSq then aLb * (aLb - 1) else aLb
      let sqCore12 := divCeil (cm12 * m0_12) S12 + hL0_12
      let expSq12 := expSigned64UB (cExp64 + 4 * kh16) (2 * lo16)
      let sqNum12 := divCeil (6 * c12 * sqCore12) S12
      let sqProd12 := divCeil (sqNum12 * expSq12) S12
      let feeSq12 := divCeil (sqProd12 * S12) V_lb

      let delCore12 := divCeil (6 * c12 * (kh16 + 16) * hi16) 1024
      let expDel12 := expSigned64UB (cExp64 + 4 * kh16) (4 * lo16)
      let delProd12 := divCeil (delCore12 * expDel12) S12
      let feeDel12 := divCeil (delProd12 * S12) V_lb

      let poleFac12 := divCeil (6 * 600001 * onePlusG12) denomA
      let expPole12 := expSigned64UB cExp64 (2 * lo16)
      let feePole12 := divCeil (divCeil (c12 * poleFac12) S12 * expPole12) S12
      some (main12, feeSq12 + feeDel12 + feePole12)
  | _, _, _ => none
def evalOrdBandListNat (step16 lo16 hi16 V_lb kz16 : ℕ) (isSq : Bool) (sn : SnapCert) :
    ℕ → ℕ → List OrdBandCert → Option (ℕ × ℕ)
  | curK, endK, [] => if curK = endK then some (0, 0) else none
  | curK, endK, b :: rest =>
    if !(b.kA16 = curK ∧ kz16 ≤ b.kA16 ∧ b.kA16 < b.kB16) then none
    else
      match evalOrdBandNat step16 lo16 hi16 V_lb isSq sn b,
            evalOrdBandListNat step16 lo16 hi16 V_lb kz16 isSq sn b.kB16 endK rest with
      | some (m1, f1), some (ms, fs) => some (m1 + ms, f1 + fs)
      | _, _ => none
def sqTrivBandsAux : List ℕ → ℕ → Option ℕ
  | [], _ => some (divCeil S12 24154952)
  | nxt :: rest, curK =>
    if nxt ≤ curK then sqTrivBandsAux rest curK
    else
      match bitmapDensitySumUB12 curK nxt, sqTrivBandsAux rest nxt with
      | some bUB, some tl => some (divCeil bUB (SmallArithmetic.gridCut curK) + tl)
      | _, _ => none
def sqTrivMainNat12 (kAtriv16 : ℕ) : Option ℕ :=
  if 272 ≤ kAtriv16 then some (2 * expUB64 (4 * kAtriv16))
  else if 72 ≤ kAtriv16 then sqTrivBandsAux [155, 184, 221, 272] kAtriv16
  else none
structure OrdCellCert where
  lo16 : ℕ
  hi16 : ℕ
  jzOrd : ℕ
  ky16 : ℕ
  kAtriv16 : ℕ
  kR16 : ℕ
  K_L : ℕ
  ordLB8 : ℕ
  qBands : List OrdBandCert
  sqBands : List OrdBandCert
  deriving DecidableEq, Repr
def ordMiscFeesNat12 (step16 lo16 hi16 kAtriv16 kR16 K_L gL d0_L V_lb : ℕ) : ℕ :=
  let khL16 := K_L * step16

  let hL0_12 := divCeil (50 * step16 * d0_L * S12) (193 * 16 * S)
  let expLsq := expSigned64UB (4 * khL16) (2 * lo16)
  let feeL_np := divCeil (divCeil (6 * hL0_12 * expLsq) S12 * S12) V_lb
  let onePlusGL12 := S12 + divCeil (gL * S12) S
  let feeL_pole := divCeil (6 * 600000 * onePlusGL12 * expUB64 (2 * lo16)) S12
  let expLdel := expSigned64UB (4 * khL16) (4 * lo16)
  let feeL_del := divCeil (divCeil (divCeil (6 * khL16 * hi16 * expLdel) 1024) 1 * S12) V_lb

  let aTrivLb := if kAtriv16 ≤ 272 then SmallArithmetic.gridCut kAtriv16 else 24154952
  let expR_sq := expSigned64UB (4 * kR16) (2 * lo16)
  let ft1 := divCeil (300 * kR16 * expR_sq) (193 * 8)
  let ft2 := divCeil (6 * 600001 * expUB64 (2 * lo16)) aTrivLb
  let expR_del := expSigned64UB (4 * kR16) (4 * lo16)
  let ft3 := divCeil (6 * hi16 * expR_del) 64
  let feeTriv := divCeil ((ft1 + ft2 + ft3) * S12) V_lb

  let pd1 := divCeil (2081 * expUB64 (2 * lo16)) 1000
  let pd2 := divCeil (3 * hi16 * expUB64 ((8 * lo16) / 3)) 16
  let pd3 := divCeil (3 * hi16 * expUB64 (4 * lo16)) 32
  let feePdeb := divCeil ((pd1 + pd2 + pd3) * S12) V_lb

  let tr1 := divCeil (301 * hi16 * expUB64 (4 * kR16)) 6400
  let tr2 := divCeil (601 * hi16 * expUB64 (2 * lo16)) 6400
  let tr3 := divCeil (6 * hi16 * expUB64 (4 * lo16)) 64
  let feeTail := divCeil ((tr1 + tr2 + tr3) * S12) V_lb
  feeL_np + feeL_pole + feeL_del + feeTriv + feePdeb + feeTail
def checkOrdCellNat (cfg : RegimeStreamCert) (c : OrdCellCert) : Bool :=
  let kz16 := c.jzOrd * cfg.step16
  let khL16 := c.K_L * cfg.step16
  if !(72 ≤ kz16 ∧ kz16 ≤ c.ky16 ∧ kz16 ≤ c.kAtriv16 ∧ c.kAtriv16 ≤ c.kR16 ∧ 72 ≤ c.kR16) then false
  else if !(c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600 ∧ 2 * c.kR16 ≤ 73600 ∧ khL16 ≤ 73600) then false
  else if !(2 * c.jzOrd ≤ c.K_L) then false
  else if !(4 * khL16 < 2 * c.lo16 + 65536 ∧ 4 * c.kR16 < 2 * c.lo16 + 65536) then false
  else
    match lookupSnap? cfg c.jzOrd with
    | none => false
    | some sn =>
      if !(0 < sn.volLB12) then false
      else
        match lookupGap? sn false c.K_L, lookupM0? sn false c.K_L,
              evalOrdBandListNat cfg.step16 c.lo16 c.hi16 sn.volLB12 kz16 false sn kz16 c.ky16 c.qBands,
              evalOrdBandListNat cfg.step16 c.lo16 c.hi16 sn.volLB12 kz16 true sn kz16 c.kAtriv16 c.sqBands,
              sqTrivMainNat12 c.kAtriv16 with
        | some gL, some (_, d0_L), some (qM12, qF12), some (sqM12, sqF12), some sqTriv12 =>
          let gL12 := divCeil (gL * S12) S
          let sqTrivDivV := divCeil (sqTriv12 * S12) sn.volLB12
          let miscF12 := ordMiscFeesNat12 cfg.step16 c.lo16 c.hi16 c.kAtriv16 c.kR16 c.K_L gL d0_L sn.volLB12
          let totalLoss12 := gL12 + divCeil qM12 2 + sqM12 + sqTrivDivV + divCeil qF12 2 + sqF12 + miscF12
          c.ordLB8 * 10000 + totalLoss12 ≤ S12
        | _, _, _, _, _ => false
end MidZoneOrdCheck
namespace MidZoneSwCheck
open ChenMidRange SwitchedFold19Proto SwitchedHead19TableProto SwitchedCertCoreProto Low25NatLibProto MidZoneSwarDp MidZoneBinBounds MidZoneNatLib MidZoneStreamCheck MidZoneOrdCheck
structure LinWinCert where
  lo256 : ℕ
  a256 : ℕ
  b256 : ℕ
  hi256 : ℕ
  A6 : ℕ
  B6 : ℕ
  deriving DecidableEq, Repr
def abelStepsNat : List (ℕ × ℕ × ℕ) := [
  (0, 7709, 4780), (1, 625, 387), (2, 1041, 646), (3, 1459, 904),
  (4, 1875, 1163), (5, 2291, 1420), (6, 3728, 14140), (8, 2206, 4160),
  (10, 2243, 4400), (12, 3921, 11100), (16, 3874, 9000), (20, 3891, 9400),
  (24, 7812, 20100), (32, 7832, 21500), (40, 7844, 22700), (48, 15046, 51500),
  (64, 14435, 48500), (80, 18054, 63800), (100, 25284, 94400), (128, 28904, 113800),
  (160, 34544, 150800), (200, 48405, 212200), (256, 55324, 254400), (320, 69159, 332200),
  (400, 93888, 484600), (512, 107560, 567000), (640, 134453, 737000), (800, 188236, 1074000),
  (1024, 215128, 1276000), (1280, 268912, 1654000), (1600, 376478, 2402000), (2048, 430262, 2843000),
  (2560, 537828, 3675000), (3200, 752959, 5320000), (4096, 860526, 6280000), (5120, 1075657, 8090000),
  (6400, 1505921, 11670000), (8192, 1721052, 13740000), (10240, 2151316, 17660000), (12800, 3011842, 25430000)
]
def sn (n : ℕ) (k : ℕ → ℕ) : ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def snP (n : ℕ) (k : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def snB (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
def snO (n : ℕ) (k : ℕ → Option ℕ) : Option ℕ :=
  match n with | 0 => k 0 | m + 1 => k (Nat.add m 1)
inductive WinTree where
  | leaf (w : LinWinCert)
  | node (leftSz : ℕ) (l r : WinTree)
def WinTree.get? : WinTree → ℕ → Option LinWinCert
  | .leaf w, 0 => some w
  | .leaf _, _ + 1 => none
  | .node m l r, i => match Nat.ble (Nat.add i 1) m with
    | true => l.get? i
    | false => r.get? (Nat.sub i m)
def lookupWin? (tbl : WinTree) (id : ℕ) : Option LinWinCert := tbl.get? id
def dropFacUB12 (kzsw16 qA64 : ℕ) : ℕ :=
  if 4 * kzsw16 ≤ qA64 then S12
  else
    let qLb := if qA64 ≤ 1088 then SmallArithmetic.gridCut (qA64 / 4) else 24154952
    divCeil ((qLb - 1) * S12) (qLb - 2)
def makeGrid64Aux (a64 b64 n : ℕ) (alignBelow1088 : Bool) : ℕ → ℕ → List ℕ
  | 0, _ => [b64]
  | rem + 1, prev =>
    let idx := n - (rem + 1)
    let raw :=
      if alignBelow1088 then a64 + (idx * (b64 - a64)) / n
      else
        let j := rem + 1
        a64 + ((idx * n * n + (n * n * n - j * j * j)) * (b64 - a64)) / (2 * n * n * n)
    let pt := if alignBelow1088 && raw < 1088 then (raw / 4) * 4 else raw
    if prev < pt ∧ pt < b64 then pt :: makeGrid64Aux a64 b64 n alignBelow1088 rem pt
    else makeGrid64Aux a64 b64 n alignBelow1088 rem prev
def makeGrid64 (a64 b64 n : ℕ) (alignBelow1088 : Bool) : List ℕ :=
  if b64 ≤ a64 then [a64]
  else if n ≤ 1 then [a64, b64]
  else a64 :: makeGrid64Aux a64 b64 n alignBelow1088 (n - 1) a64
def expUB64C (d : ℕ) : ℕ :=
  match Nat.ble 1792 d with
  | true => 1
  | false =>
    match d >>> 4 with
    | 0 => Nat.land (0xb82f27a94fbb15ad7586be07e4ac2ac105fc70efc41024a591c7268decd5ca4969ad8fcd78ea15c0d0b5421db2d3fea58b2ad75548f4a5dab961c4a1de2b263cf4e1aacd7a2ee5388f770ee8d4a51000 >>> (Nat.mul (Nat.land d 15) 40)) 0xffffffffff
    | q1m + 1 =>
      let q1 := Nat.add q1m 1
      let v0 := Nat.land (0xb82f27a94fbb15ad7586be07e4ac2ac105fc70efc41024a591c7268decd5ca4969ad8fcd78ea15c0d0b5421db2d3fea58b2ad75548f4a5dab961c4a1de2b263cf4e1aacd7a2ee5388f770ee8d4a51000 >>> (Nat.mul (Nat.land d 15) 40)) 0xffffffffff
      let v1 := Nat.land (0x579c452c70707e7810709071f75620b978a5fdb0ee265bfe4131ca5adf0188a4889041f829c8a392875bbf2b133f3980c2d42b50442d655a752cb2e6dfb3d96be8d380b6596b55424deede8d4a51000 >>> (Nat.mul (Nat.land q1 15) 40)) 0xffffffffff
      match q1 >>> 4 with
      | 0 => Nat.div (Nat.add 999999999999 (Nat.mul v0 v1)) 1000000000000
      | r2m + 1 =>
        let p01 := Nat.div (Nat.add 999999999999 (Nat.mul v0 v1)) 1000000000000
        let v2 := Nat.land (0x1000000000100000000010000000001000000000100000000010000000001000000000100000000010000000026000000080e000001b79800005dc0d50013fec0e50443b2786fe8d4a51000 >>> (Nat.mul (Nat.add r2m 1) 40)) 0xffffffffff
        Nat.div (Nat.add 999999999999 (Nat.mul p01 v2)) 1000000000000
def expLB64C (d : ℕ) : ℕ :=
  match Nat.ble 1792 d with
  | true => 0
  | false =>
    match d >>> 4 with
    | 0 => Nat.land (0xb82f27a936bb15ad756ebe07e4ac14c105fc70dbc41024a57fc7268decc3ca4969ad7fcd78ea15b2d0b5421da5d3fea58b1fd75548f49cdab961c49ade2b263cefe1aacd7a2be5388f770de8d4a51000 >>> (Nat.mul (Nat.land d 15) 40)) 0xffffffffff
    | q1m + 1 =>
      let q1 := Nat.add q1m 1
      let v0 := Nat.land (0xb82f27a936bb15ad756ebe07e4ac14c105fc70dbc41024a57fc7268decc3ca4969ad7fcd78ea15b2d0b5421da5d3fea58b1fd75548f49cdab961c49ade2b263cefe1aacd7a2be5388f770de8d4a51000 >>> (Nat.mul (Nat.land d 15) 40)) 0xffffffffff
      let v1 := Nat.land (0x579c452ba0707e780f709071f754f0b978a5fc50ee265bfca131ca5add1188a4888e11f829c8a122875bbf28633f3980bfe42b50442a455a752cafb6dfb3d968e8d380b656db55424ded3e8d4a51000 >>> (Nat.mul (Nat.land q1 15) 40)) 0xffffffffff
      match q1 >>> 4 with
      | 0 => Nat.div (Nat.mul v0 v1) 1000000000000
      | 1 => Nat.div (Nat.mul (Nat.div (Nat.mul v0 v1) 1000000000000) 18315638883) 1000000000000
      | r2m + 2 =>
        let p01 := Nat.div (Nat.mul v0 v1) 1000000000000
        let v2 := Nat.land (0x25000000080d000001b79700005dc0d40013fec0e30443b27863e8d4a51000 >>> (Nat.mul (Nat.add r2m 2) 40)) 0xffffffffff
        Nat.div (Nat.mul p01 v2) 1000000000000
def trapEnvFast (I0_12 p1Cap p2Cap p3Cap d1lo a2 d2b2 hi524 t4 : ℕ) : ℕ :=
  match t4 with
  | 0 => I0_12
  | tm + 1 =>
    let t := Nat.add tm 1
    let p1 := let q := Nat.div (Nat.sub (Nat.add 524288000000000000 (Nat.mul d1lo t)) 1) (Nat.mul d1lo t); match Nat.ble p1Cap q with | true => p1Cap | false => q
    let p2 := let q := Nat.div (Nat.sub (Nat.add 524288000000000000 (Nat.mul a2 t)) 1) (Nat.mul a2 t); match Nat.ble p2Cap q with | true => p2Cap | false => q
    let p3 := let q := Nat.div (Nat.sub (Nat.add hi524 (Nat.mul d2b2 t)) 1) (Nat.mul d2b2 t); match Nat.ble p3Cap q with | true => p3Cap | false => q
    let s := Nat.div (Nat.sub (Nat.add (Nat.mul 4 (Nat.add (Nat.add p1 p2) p3)) t) 1) t
    match Nat.ble I0_12 s with | true => I0_12 | false => s
def abelWinFast (I0_12 p1Cap p2Cap p3Cap d1lo a2 d2b2 hi524 : ℕ) :
    List (ℕ × ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], sA, sB => (sA, sB)
  | (t4, dc, db) :: rest, sA, sB =>
    match trapEnvFast I0_12 p1Cap p2Cap p3Cap d1lo a2 d2b2 hi524 t4 with
    | 0 => abelWinFast I0_12 p1Cap p2Cap p3Cap d1lo a2 d2b2 hi524 rest sA sB
    | em + 1 =>
      let e := Nat.add em 1
      snP (Nat.add sA (Nat.div (Nat.add 9999 (Nat.mul e dc)) 10000)) fun sA' =>
      snP (Nat.add sB (Nat.div (Nat.add 9999 (Nat.mul e db)) 10000)) fun sB' =>
      abelWinFast I0_12 p1Cap p2Cap p3Cap d1lo a2 d2b2 hi524 rest sA' sB'
def checkLinWinFast (w : LinWinCert) : Bool :=
  if !(Nat.ble 3584 w.lo256 && Nat.ble (Nat.add w.lo256 1) w.a256 && Nat.ble w.a256 w.b256 &&
       Nat.ble (Nat.add w.b256 1) w.hi256 && Nat.ble w.hi256 (Nat.mul 33554432 w.lo256)) then false
  else
    let d1 := Nat.sub w.a256 w.lo256; let d2 := Nat.sub w.hi256 w.b256
    let I0_12 := Nat.sub (Nat.add (logRatUB12 w.a256 w.b256) (Nat.div (Nat.sub (Nat.add (Nat.mul w.hi256 (logRatUB12 w.b256 w.hi256)) d2) 1) d2))
      (Nat.div (Nat.mul w.lo256 (logRatLB12 w.lo256 w.a256)) d1)
    let d1lo := Nat.mul d1 w.lo256; let a2 := Nat.mul w.a256 w.a256
    let d2b2 := Nat.mul d2 (Nat.mul w.b256 w.b256); let hi524 := Nat.mul 524288000000000000 w.hi256
    let V2_12 := Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add 131072000000000000 d1lo) 1) d1lo)
                                  (Nat.div (Nat.sub (Nat.add 131072000000000000 a2) 1) a2))
                         (Nat.div (Nat.sub (Nat.add (Nat.mul 131072000000000000 w.hi256) d2b2) 1) d2b2)
    let p1Cap := Nat.div (Nat.sub (Nat.add 256000000000000 w.a256) 1) w.a256
    let p2Cap := Nat.div (Nat.sub (Nat.add (Nat.mul 256000000000000 (Nat.sub w.b256 w.a256)) (Nat.mul w.a256 w.b256)) 1) (Nat.mul w.a256 w.b256)
    let p3Cap := Nat.div (Nat.sub (Nat.add 256000000000000 w.b256) 1) w.b256
    snB I0_12 fun I0v => snB p1Cap fun P1v => snB p2Cap fun P2v => snB p3Cap fun P3v =>
    snB d1lo fun DLv => snB a2 fun A2v => snB d2b2 fun DBv => snB hi524 fun H5v =>
    match abelWinFast I0v P1v P2v P3v DLv A2v DBv H5v abelStepsNat 0 0 with
    | (sumA, sumB) =>
      let ct12 := Nat.div (Nat.add 2456 V2_12) 2457
      let ctB12 := Nat.div (Nat.add 99999 (Nat.mul 955245 ct12)) 100000
      let eL12 := Nat.div (Nat.add 628317 (Nat.mul 100000 (expUB64C (Nat.div (Nat.mul 3 w.lo256) 16)))) 628318
      let A12 := Nat.add (Nat.add sumA ct12) (Nat.div (Nat.add 999999999999 (Nat.mul eL12 (Nat.mul 10 (Nat.add I0v V2_12)))) 1000000000000)
      let eHalf12 := expUB64C (Nat.div w.lo256 8)
      let eL_B_fac12 := Nat.add (Nat.div (Nat.add 9999 (Nat.mul 1909862 I0v)) 10000) (Nat.mul 210 V2_12)
      let B12 :=
        Nat.add (Nat.add (Nat.add 23000000000 (Nat.add (Nat.add (Nat.add (Nat.add sumB ctB12)
          (Nat.div (Nat.add 999999999999 (Nat.mul I0v eHalf12)) 1000000000000))
          (Nat.div (Nat.add 999999999999 (Nat.mul eL12 eL_B_fac12)) 1000000000000))
          (Nat.div (Nat.add 1 (logRatUB12 w.lo256 w.hi256)) 2)))
          (Nat.div (Nat.add 9 (Nat.mul 7 (expUB64C (Nat.div w.lo256 24)))) 10))
          (Nat.div (Nat.add 9 (Nat.mul 21 (expUB64C (Nat.div w.lo256 16)))) 10)
      Nat.ble A12 (Nat.mul 1000000 w.A6) && Nat.ble B12 (Nat.mul 1000000 w.B6)
def WinTree.checkAll : WinTree → Bool
  | .leaf w => checkLinWinFast w
  | .node _ l r => l.checkAll && r.checkAll
def cubicSqFast (A B e esq : ℕ) : ℕ :=
  sn (Nat.div (Nat.add 999999999999 (Nat.mul B e)) 1000000000000) fun be =>
    match Nat.ble A be with | true => 0 | false => Nat.div (Nat.mul esq (Nat.sub A be)) 1000000000000
def minCubicFast (A B e1 e1sq e2 e2sq : ℕ) : ℕ :=
  match cubicSqFast A B e1 e1sq with
  | 0 => 0
  | xm + 1 =>
    let x := Nat.add xm 1
    sn (cubicSqFast A B e2 e2sq) fun y => match Nat.ble x y with | true => x | false => y
def twinPrefixBoxC (rLo64 rHi64 pkA pkB qkA qkB u uHi64 lo64 hi64 : ℕ) : ℕ :=
  match Nat.ble (Nat.add 192 rLo64) uHi64 || Nat.ble (Nat.add uHi64 1) u || Nat.ble (Nat.add hi64 1) uHi64 with
  | true => 0
  | false =>
    sn (Nat.sub uHi64 rLo64) fun d1 =>
    match expLB64C d1 with
    | 0 => 0
    | e1m + 1 =>
      let e1 := Nat.add e1m 1
      sn (Nat.sub u rHi64) fun d2 =>
      sn (expUB64C d2) fun e2 =>
      sn (Nat.div (Nat.mul e1 e1) 1000000000000) fun e1sq =>
      sn (Nat.div (Nat.mul e2 e2) 1000000000000) fun e2sq =>
      let plain := minCubicFast pkA pkB e1 e1sq e2 e2sq
      let logged := minCubicFast qkA qkB e1 e1sq e2 e2sq
      Nat.div (Nat.mul (Nat.mul 6 lo64) (Nat.add (Nat.div (Nat.mul plain (Nat.sub hi64 uHi64)) hi64) (Nat.div (Nat.mul 64 logged) hi64))) 64
def sixLogxBoxC (rLo64 rHi64 pkA pkB qkA qkB cHi64 lo64 hi64 uHi64 : ℕ) : ℕ :=
  match Nat.ble (Nat.add uHi64 1) rLo64 with
  | true => 0
  | false =>
    sn (match Nat.ble rLo64 (Nat.sub lo64 cHi64) with | true => Nat.sub lo64 cHi64 | false => rLo64) fun u =>
    sn (Nat.mul u u) fun u2 =>
    let main12 := Nat.add 1000000000000 (Nat.div (Nat.sub (Nat.add (Nat.mul 1000000000000 cHi64) u) 1) u)
    sn (Nat.mul 9 u2) fun d2 => sn (Nat.mul 27 (Nat.mul u2 u)) fun d3 =>
    let p0 := Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add 5120000000000000 d2) 1) d2)
                               (Nat.div (Nat.sub (Nat.add 1245184000000000000 d3) 1) d3))
      (match Nat.ble 52000 u with
       | true => 1
       | false => sn (Nat.mul 27 (Nat.mul u2 u2)) fun d4 => Nat.div (Nat.sub (Nat.add 192937984000000000000 d4) 1) d4)
    sn (match Nat.ble 3584 u with | true => 1 | false => expUB64C (u >>> 1)) fun e1 =>
    sn (match Nat.ble 1408 u with | true => 1 | false => expUB64C (Nat.mul 2 (Nat.sub u 512))) fun e2 =>
    sn (Nat.add (Nat.add p0 (Nat.div (Nat.add 23999 (Nat.mul (Nat.mul 52 u) e1)) 24000)) (Nat.mul 4 e2)) fun pR =>
    let qR := Nat.add (Nat.div (Nat.add 3071999 (Nat.mul (Nat.mul 107 u2) e1)) 3072000) (Nat.mul 4 e2)
    let remP := match Nat.ble (Nat.add u 1) hi64 with | true => Nat.div (Nat.add 63 (Nat.mul (Nat.mul 6 pR) (Nat.sub hi64 u))) 64 | false => 0
    let sub12 := match qkB with | 0 => 0 | _ => twinPrefixBoxC rLo64 rHi64 pkA pkB qkA qkB u uHi64 lo64 hi64
    Nat.div (Nat.add 9999 (Nat.sub (Nat.add (Nat.add main12 remP) (Nat.mul 6 qR)) sub12)) 10000
structure PSegPre where
  pA : ℕ
  pB : ℕ
  log12 : ℕ
  pkA : ℕ
  pkB : ℕ
  qkA : ℕ
  qkB : ℕ
def buildPPreFastGo (hiSubLim pA' : ℕ) : List ℕ → (List PSegPre → Option ℕ) → Option ℕ
  | [], k => k []
  | pB :: rest, k =>
    snO pB fun pB' => snO (logRatUB12 pA' pB') fun l12 =>
    match Nat.ble (Nat.add 192 (Nat.mul 2 pA')) hiSubLim with
    | true => buildPPreFastGo hiSubLim pB' rest fun tl => k (⟨pA', pB', l12, 0, 0, 0, 0⟩ :: tl)
    | false =>
      snO (normPkLoBoxNat12 pA' pB') fun pka => snO (normPkHi2BoxNat12 pA') fun pkb =>
      snO (normQkLo1BoxNat12 pA') fun qka => snO (normQkHi2BoxNat12 pA') fun qkb =>
      buildPPreFastGo hiSubLim pB' rest fun tl => k (⟨pA', pB', l12, pka, pkb, qka, qkb⟩ :: tl)
def buildPPreFast (hiSubLim : ℕ) : List ℕ → (List PSegPre → Option ℕ) → Option ℕ
  | [], k => k []
  | pA :: rest, k => snO pA fun pA' => buildPPreFastGo hiSubLim pA' rest k
def abelTail (lo64 hi64 qA64 qB64 err12 : ℕ) : List PSegPre → ℕ → ℕ → ℕ → ℕ
  | [], sumA, tvA, prevW => Nat.add sumA (Nat.div (Nat.add 99999999 (Nat.mul err12 (Nat.add tvA prevW))) 100000000)
  | ⟨pA, pB, log12, pkA, pkB, qkA, qkB⟩ :: rest, sumA, tvA, prevW =>
    match Nat.ble hi64 (Nat.add qA64 (Nat.mul 2 pA)) with
    | true => sn (Nat.add tvA prevW) fun tv' => abelTail lo64 hi64 qA64 qB64 err12 rest sumA tv' 0
    | false =>
      match sixLogxBoxC pA pB pkA pkB qkA qkB (Nat.add qB64 pB) lo64 hi64 (Nat.sub hi64 (Nat.add qA64 pA)) with
      | 0 => sn (Nat.add tvA prevW) fun tv' => abelTail lo64 hi64 qA64 qB64 err12 rest sumA tv' 0
      | wm + 1 =>
        let w := Nat.add wm 1
        let diff := match Nat.ble w prevW with | true => Nat.sub prevW w | false => Nat.sub w prevW
        sn (Nat.add sumA (Nat.div (Nat.add 99999999 (Nat.mul log12 w)) 100000000)) fun s' =>
        sn (Nat.add tvA diff) fun t' => abelTail lo64 hi64 qA64 qB64 err12 rest s' t' w
def abelFastStart (lo64 hi64 qA64 qB64 err12 : ℕ) : List PSegPre → ℕ
  | [] => 0
  | ⟨pA, pB, log12, pkA, pkB, qkA, qkB⟩ :: rest =>
    match Nat.ble hi64 (Nat.add qA64 (Nat.mul 2 pA)) with
    | true => abelTail lo64 hi64 qA64 qB64 err12 rest 0 0 0
    | false =>
      match sixLogxBoxC pA pB pkA pkB qkA qkB (Nat.add qB64 pB) lo64 hi64 (Nat.sub hi64 (Nat.add qA64 pA)) with
      | 0 => abelTail lo64 hi64 qA64 qB64 err12 rest 0 0 0
      | wm + 1 =>
        let w := Nat.add wm 1
        sn (Nat.div (Nat.add 99999999 (Nat.mul log12 w)) 100000000) fun s' =>
        abelTail lo64 hi64 qA64 qB64 err12 rest s' 0 w
def qLoopFastGo (kzsw16 lo64 hi64 err12 : ℕ) (pPre : List PSegPre) (qA' : ℕ) : List ℕ → Option ℕ
  | [] => some 0
  | qB :: rest =>
    snO qB fun qB' =>
    match qLoopFastGo kzsw16 lo64 hi64 err12 pPre qB' rest, recipPrimeUB12 (Nat.mul 4 qA') (Nat.mul 4 qB') with
    | some tl, some rQ12 =>
      let inner12 := abelFastStart lo64 hi64 qA' qB' err12 pPre
      let df12 := dropFacUB12 kzsw16 qA'
      let qFac12 := divCeil (Nat.mul df12 rQ12) S12
      some (Nat.add (divCeil (Nat.mul qFac12 inner12) S12) tl)
    | _, _ => none
def qLoopFast (kzsw16 lo64 hi64 err12 : ℕ) (pPre : List PSegPre) : List ℕ → Option ℕ
  | [] => some 0
  | qA :: rest => snO qA fun qA' => qLoopFastGo kzsw16 lo64 hi64 err12 pPre qA' rest
def evalSwMedPrinNat12 (kzsw16 ky16 lo16 hi16 d256 nQ nP ql16 qr16 : ℕ) : Option ℕ :=
  let qA64 := 4 * ql16
  let qB64 := 4 * qr16
  let pA64 := 4 * ky16
  let pB64 := 2 * (hi16 - ql16)
  let cStrip64 := 4 * qr16 + 4 * ky16
  if !(72 ≤ ql16 ∧ ql16 < qr16 ∧ 272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧
       pA64 < pB64 ∧ cStrip64 + 1024 ≤ 4 * lo16 ∧ 4 * hi16 ≤ 294400) then none
  else
    let qGrid := makeGrid64 qA64 qB64 nQ true
    let pGrid := makeGrid64 pA64 pB64 nP false
    let err12 := match pGrid with | p0 :: p1 :: rest => rhDensityErr12 (4 * p0) (4 * (p1 :: rest).getLast!) | _ => 0
    let hiSubLim := 4 * hi16 - qB64
    match buildPPreFast hiSubLim pGrid (fun pPre => qLoopFast kzsw16 (4 * lo16) (4 * hi16) err12 pPre qGrid),
          recipPrimeUB12 (16 * ql16) (16 * qr16),
          recipPrimeUB12 (16 * ky16 - d256) (16 * ky16) with
    | some s1_12, some hQ12, some hStrip12 =>
      let ord12 := divCeil s1_12 2
      let dfStrip12 := dropFacUB12 kzsw16 qA64
      let wStrip8 := sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16)
      let strip12 := divCeil (divCeil (divCeil (dfStrip12 * hQ12) S12 * hStrip12) S12 * wStrip8) S8


      let repFac12 := divCeil (9 * hi16 * expUB64 (4 * ky16)) 64
      let rep12 := divCeil (divCeil (dfStrip12 * hQ12) S12 * repFac12) S12
      some (ord12 + strip12 + rep12)
    | _, _, _ => none
def evalS0OffLoop (lo64 hi64 p1A p1B : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => some 0
  | (p2A, p2B) :: rest =>
    match evalS0OffLoop lo64 hi64 p1A p1B rest with
    | none => none
    | some tl =>
      if hi64 ≤ p1A + 2 * p2A then some tl
      else
        match recipPrimeUB12 (4 * p2A) (4 * p2B) with
        | none => none
        | some r2_12 =>
          let w8 := sixLogxBoxNat8 p2A p2B (p1B + p2B) lo64 hi64 (hi64 - (p1A + p2A))
          some (divCeil (r2_12 * w8) S8 + tl)
def evalS0OuterLoop (lo64 hi64 : ℕ) : List (ℕ × ℕ) → Option ℕ
  | [] => some 0
  | (p1A, p1B) :: rest =>
    match evalS0OuterLoop lo64 hi64 rest,
          recipPrimeUB12 (4 * p1A) (4 * p1B),
          evalS0OffLoop lo64 hi64 p1A p1B rest with
    | some tl, some r1_12, some off12 =>
      let diag12 :=
        if hi64 ≤ 3 * p1A then 0
        else
          let w8 := sixLogxBoxNat8 p1A p1B (2 * p1B) lo64 hi64 (hi64 - 2 * p1A)
          divCeil (divCeil (r1_12 * r1_12) S12 * w8) (2 * S8)
      let offScaled12 := divCeil (r1_12 * off12) S12
      some (diag12 + offScaled12 + tl)
    | _, _, _ => none
def evalSwZeroPrinNat12 (ky16 lo16 hi16 d256 u256 n0 : ℕ) : Option ℕ :=
  if !(3 * ky16 < hi16) then some 0
  else
    let pA64 := 4 * ky16
    let pB64 := 2 * (hi16 - ky16)
    let u64 := divCeil u256 4
    let cStrip64 := 4 * (hi16 - ky16) + u64
    if !(272 ≤ ky16 ∧ 16 * ky16 - d256 ≥ 4352 ∧ cStrip64 + 1024 ≤ 4 * lo16 ∧
         16 * hi16 - 32 * ky16 + u256 ≤ 2000000 ∧ 4 * hi16 ≤ 294400) then none
    else
      let g := makeGrid64 pA64 pB64 n0 false
      let segs := List.zipWith Prod.mk g g.tail
      match evalS0OuterLoop (4 * lo16) (4 * hi16) segs,
            recipPrimeUB12 (16 * ky16 - d256) (16 * ky16),
            recipPrimeUB12 (16 * ky16 - d256) (16 * hi16 - 32 * ky16 + u256) with
      | some s0_12, some hStrip12, some hPeff12 =>
        let wStrip8 := sixLogxFullNat8 cStrip64 (4 * lo16 - cStrip64) (4 * hi16)
        let strip12 := divCeil (3 * divCeil (hStrip12 * hPeff12) S12 * wStrip8) (2 * S8)


        let rep12 := divCeil (3 * hi16 * expUB64 (4 * ky16)) 8
        some (s0_12 + strip12 + rep12)
      | _, _, _ => none
def evalFamNonprinNat12 (step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb facNum facDen Hq12 qExp64 : ℕ)
    (w2 w3 : LinWinCert) : Option ℕ :=
  let kh16 := K_sw * step16
  if !(0 < facDen ∧ 0 < Vz_lb ∧ 4 * kh16 < 2 * lo16 + 65536 ∧ 2 * kh16 + qExp64 < 2 * lo16 + 65536) then none
  else
    let bb := w2.B6 * w3.B6
    let ab := w2.A6 * w3.B6 + w2.B6 * w3.A6
    let aa := w2.A6 * w3.A6
    let P0_12 := divCeil (163 * bb + 343 * ab + 815 * aa) 100
    let P1_12 := divCeil (163 * 16 * ab + 686 * 16 * aa + 163 * kh16 * aa) 1600
    let M0_12 := divCeil (m0 * S12) S
    let hL0_12 := divCeil (step16 * d0 * S12) (16 * S)
    let b0_12 := divCeil (P0_12 * M0_12 + P1_12 * hL0_12) S12
    let q0_12 := sqrtCeil (Hq12 * S12)
    let e0_12 := expSigned64UB (4 * kh16) (2 * lo16)
    let t0_12 := divCeil (divCeil (q0_12 * b0_12) S12 * e0_12) S12
    let M1_12 := divCeil (m1 * S12) S
    let hL1_12 := divCeil (step16 * d1 * S12) (16 * S)
    let b1_12 := divCeil (P0_12 * M1_12 + P1_12 * hL1_12) S12
    let q1hat_12 := sqrtCeil (divCeil (Hq12 * S12) 2)
    let e1_12 := expSigned64UB (2 * kh16 + qExp64) (2 * lo16)
    let t1_12 := divCeil (divCeil (q1hat_12 * b1_12) S12 * e1_12) S12
    some (divCeil (facNum * 955 * hi16 * (t0_12 + t1_12) * S12) (facDen * 16000 * Vz_lb))
structure SwBreakCert where
  ql16 : ℕ
  qr16 : ℕ
  jzSw : ℕ
  K_sw : ℕ
  wPhi : ℕ
  wPsi : ℕ
  deriving DecidableEq, Repr
structure SwCellCert where
  lo16 : ℕ
  hi16 : ℕ
  jzOrd : ℕ
  jzSw : ℕ
  ky16 : ℕ
  K_sw : ℕ
  d256 : ℕ
  w256 : ℕ
  u256 : ℕ
  nQ : ℕ
  nP : ℕ
  n0 : ℕ
  swUB8 : ℕ
  breaks : List SwBreakCert
  zPhi : ℕ
  zPsi : ℕ
  deriving DecidableEq, Repr
def winMatches (w : LinWinCert) (lo256 a256 b256 hi256 : ℕ) : Bool :=
  (w.lo256 == lo256) && (w.a256 == a256) && (w.b256 == b256) && (w.hi256 == hi256)
def evalSwBreakLoop (cfg : RegimeStreamCert) (kz16 ky16 lo16 hi16 d256 w256 u256 nQ nP Vz_lb : ℕ)
    (winTbl : WinTree) : ℕ → List SwBreakCert → Option (ℕ × ℕ)
  | curQ, [] => some (curQ, 0)
  | curQ, br :: rest =>
    let kzsw16 := br.jzSw * cfg.step16
    let M256 := 8 * (hi16 - br.ql16)
    let W256 := min w256 (4 * (hi16 - br.ql16 - 2 * ky16))
    let lo2 := 16 * ky16 - d256
    let a2 := 16 * ky16
    let b3 := 16 * (hi16 - br.ql16 - ky16)
    if !(br.ql16 = curQ ∧ 72 ≤ br.ql16 ∧ br.ql16 < br.qr16 ∧ 2 * ky16 < hi16 - br.ql16 ∧
         72 ≤ kzsw16 ∧ 16 * kzsw16 + d256 < 16 * ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * ky16) then none
    else
      match lookupSnap? cfg br.jzSw with
      | none => none
      | some snSw =>
        match lookupGap? snSw true br.K_sw, lookupM0? snSw true br.K_sw, lookupM1? snSw true br.K_sw,
              evalSwMedPrinNat12 kzsw16 ky16 lo16 hi16 d256 nQ nP br.ql16 br.qr16,
              recipPrimeUB12 (16 * br.ql16) (16 * br.qr16),
              lookupWin? winTbl br.wPhi, lookupWin? winTbl br.wPsi with
        | some gU_sw, some (m0, d0), some (m1, d1), some prin1, some hQ12, some wPhi, some wPsi =>
          if !(winMatches wPhi lo2 a2 M256 (M256 + W256) &&
               winMatches wPsi M256 (M256 + W256) b3 (b3 + u256)) then none
          else
            match evalFamNonprinNat12 cfg.step16 lo16 hi16 br.K_sw m0 d0 m1 d1 Vz_lb 1 4 hQ12 (2 * br.qr16) wPhi wPhi,
                  evalFamNonprinNat12 cfg.step16 lo16 hi16 br.K_sw m0 d0 m1 d1 Vz_lb 1 2 hQ12 (2 * br.qr16) wPhi wPsi,
                  evalSwBreakLoop cfg kz16 ky16 lo16 hi16 d256 w256 u256 nQ nP Vz_lb winTbl br.qr16 rest with
            | some np1, some np2, some (endQ, totR) =>
              let vRatio12 := divCeil (snSw.volUB12 * S12) Vz_lb
              let onePlusG12 := S12 + divCeil (gU_sw * S12) S
              let prinScaled12 := divCeil (divCeil (vRatio12 * onePlusG12) S12 * prin1) S12
              some (endQ, prinScaled12 + np1 + np2 + totR)
            | _, _, _ => none
        | _, _, _, _, _, _, _ => none
def evalSwZeroNonprinNat12 (step16 ky16 lo16 hi16 d256 w256 u256 K_sw m0 d0 m1 d1 Vz_lb zPhiId zPsiId : ℕ)
    (winTbl : WinTree) : Option ℕ :=
  if !(3 * ky16 < hi16) then some 0
  else
    let M0_256 := 8 * (hi16 - ky16)
    let W0_256 := min w256 (4 * (hi16 - 3 * ky16))
    let lo2 := 16 * ky16 - d256
    let a2 := 16 * ky16
    let b3 := 16 * (hi16 - 2 * ky16)
    let qExp64 := divCeil (M0_256 + W0_256) 8
    if !(4352 ≤ lo2 ∧ M0_256 + W0_256 ≤ 2000000) then none
    else
      match recipPrimeUB12 lo2 (M0_256 + W0_256),
            lookupWin? winTbl zPhiId, lookupWin? winTbl zPsiId with
      | some hQ0_12, some wPhi, some wPsi =>
        if !(winMatches wPhi lo2 a2 M0_256 (M0_256 + W0_256) &&
             winMatches wPsi M0_256 (M0_256 + W0_256) b3 (b3 + u256)) then none
        else
          match evalFamNonprinNat12 step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb 1 6 hQ0_12 qExp64 wPhi wPhi,
                evalFamNonprinNat12 step16 lo16 hi16 K_sw m0 d0 m1 d1 Vz_lb 1 2 hQ0_12 qExp64 wPhi wPsi with
          | some np1, some np2 => some (np1 + np2)
          | _, _ => none
      | _, _, _ => none
def evalSwZeroTotNat12 (cfg : RegimeStreamCert) (winTbl : WinTree) (kz16 Vz_lb : ℕ) (c : SwCellCert) : Option ℕ :=
  if !(3 * c.ky16 < c.hi16) then some 0
  else
    let kzsw16 := c.jzSw * cfg.step16
    if !(72 ≤ kzsw16 ∧ 16 * kzsw16 + c.d256 < 16 * c.ky16 ∧ kzsw16 + 1 ≤ kz16 + 2 * c.ky16) then none
    else
      match lookupSnap? cfg c.jzSw with
      | none => none
      | some snSw =>
        match lookupGap? snSw true c.K_sw, lookupM0? snSw true c.K_sw, lookupM1? snSw true c.K_sw,
              evalSwZeroPrinNat12 c.ky16 c.lo16 c.hi16 c.d256 c.u256 c.n0 with
        | some gU_sw, some (m0, d0), some (m1, d1), some zeroPrin12 =>
          match evalSwZeroNonprinNat12 cfg.step16 c.ky16 c.lo16 c.hi16 c.d256 c.w256 c.u256
                  c.K_sw m0 d0 m1 d1 Vz_lb c.zPhi c.zPsi winTbl with
          | some zeroNp12 =>
            let vRatio12 := divCeil (snSw.volUB12 * S12) Vz_lb
            let onePlusG12 := S12 + divCeil (gU_sw * S12) S
            let prinScaled12 := divCeil (divCeil (vRatio12 * onePlusG12) S12 * zeroPrin12) S12
            some (prinScaled12 + zeroNp12)
          | none => none
        | _, _, _, _ => none
def checkSwCellNat (cfg : RegimeStreamCert) (winTbl : WinTree) (c : SwCellCert) : Bool :=
  let kz16 := c.jzOrd * cfg.step16
  if !(72 ≤ kz16 ∧ 272 ≤ c.ky16 ∧ c.lo16 ≤ c.hi16 ∧ c.hi16 ≤ 73600) then false
  else if !(0 < c.d256 ∧ 0 < c.w256 ∧ 0 < c.u256 ∧ 4352 ≤ 16 * c.ky16 - c.d256) then false
  else
    match lookupSnap? cfg c.jzOrd with
    | none => false
    | some snOrd =>
      if !(0 < snOrd.volLB12) then false
      else
        match evalSwBreakLoop cfg kz16 c.ky16 c.lo16 c.hi16 c.d256 c.w256 c.u256 c.nQ c.nP
                snOrd.volLB12 winTbl kz16 c.breaks,
              evalSwZeroTotNat12 cfg winTbl kz16 snOrd.volLB12 c with
        | some (endQ, medTot12), some zeroTot12 =>
          let needCov := min c.ky16 (c.hi16 - 2 * c.ky16)
          if !(needCov ≤ endQ) then false
          else
            let fee3_12 := divCeil (18 * expUB64 (4 * c.lo16) * S12) snOrd.volLB12
            medTot12 + zeroTot12 + fee3_12 ≤ c.swUB8 * 10000
        | _, _ => false
structure MidCellCert where
  ord : OrdCellCert
  sw : SwCellCert
  deriving DecidableEq, Repr
def checkMidCellNat (cfg : RegimeStreamCert) (winTbl : WinTree) (mc : MidCellCert) : Bool :=
  let kz16 := mc.ord.jzOrd * cfg.step16
  if !(mc.ord.lo16 = mc.sw.lo16 ∧ mc.ord.hi16 = mc.sw.hi16 ∧
       mc.ord.jzOrd = mc.sw.jzOrd ∧ mc.ord.ky16 = mc.sw.ky16 ∧
       mc.ord.hi16 + 1 ≤ kz16 + 3 * mc.ord.ky16 ∧ mc.sw.swUB8 < mc.ord.ordLB8) then false
  else
    match lookupSnap? cfg mc.ord.jzOrd with
    | none => false
    | some snOrd =>
      if !(0 < snOrd.volLB12 ∧
           3 * 16 * S12 * S8 ≤ 500 * mc.ord.lo16 * snOrd.volLB12 * (mc.ord.ordLB8 - mc.sw.swUB8)) then false
      else
        checkOrdCellNat cfg mc.ord && checkSwCellNat cfg winTbl mc.sw
def checkMidCellBatch (cfg : RegimeStreamCert) (winTbl : WinTree) :
    ℕ → ℕ → List MidCellCert → Bool
  | _, _, [] => false
  | curLo, endHi, [mc] =>
    decide (mc.ord.lo16 = curLo ∧ endHi ≤ mc.ord.hi16) &&
    checkMidCellNat cfg winTbl mc
  | curLo, endHi, mc :: nxt :: rest =>
    decide (mc.ord.lo16 = curLo) &&
    checkMidCellNat cfg winTbl mc &&
    checkMidCellBatch cfg winTbl mc.ord.hi16 endHi (nxt :: rest)
end MidZoneSwCheck
