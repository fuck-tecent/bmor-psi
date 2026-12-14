
section
namespace PrimeRelations.SignedBridge.Moment

def parityPrefix (lg : Nat) (bits : Nat) : Nat :=
  (List.range lg).foldl (fun x i => x ^^^ (x <<< (1 <<< i))) bits

def depositSteps (lg low : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, value => value
  | count+1, i, mask, vacant, value =>
    let s := 1 <<< i
    let parity := parityPrefix lg vacant &&& low
    let move := mask &&& parity
    let nextMask := (mask ^^^ move) ||| (move >>> s)
    let packed := depositSteps lg low count (i+1) nextMask (vacant &&& (low ^^^ parity)) value
    let movable := packed &&& (move >>> s)
    (packed ^^^ movable) ||| (movable <<< s)

def deposit (lg mask value : Nat) : Nat :=
  let low := (1 <<< (1 <<< lg))-1
  depositSteps lg low lg 0 mask (((low ^^^ mask) <<< 1) &&& low) value &&& mask

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

def ones (n : Nat) := (1 <<< n)-1

def inverse30 (p : Nat) : Nat :=
  match p % 30 with
  | 1 => 1 | 7 => 13 | 11 => 11 | 13 => 7
  | 17 => 23 | 19 => 19 | 23 => 17 | 29 => 29 | _ => 0

def strike (start width p : Nat) : Nat :=
  let r := (p * inverse30 p - 1)/30
  let j := (r+p-start % p) % p
  if width ≤ j then 0
  else if width ≤ j+p then 1 <<< j
  else if width ≤ j+p+p then ((1 <<< p)+1) <<< j
  else (ones (p*((width-1-j)/p+1)) / ones p) <<< j

def strikeGroup (start width : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | count+1, prev, gaps =>
    let p := prev+(gaps &&& 255)
    strike start width p ||| strikeGroup start width count p (gaps >>> 8)

def surviving (width strikes : Nat) : Nat :=
  ones width ^^^ (strikes &&& ones width)

def clearPrefix (bits n : Nat) := (bits >>> n) <<< n

def periodPattern (width p : Nat) : Nat :=
  if width ≤ p then 1 else ones (p*((width-1)/p+1)) / ones p

def scheduledStrike (start width p r pattern : Nat) : Nat :=
  let first := (r+p-start % p) % p
  if first < width then pattern <<< first else 0

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment

def selectedProd : Nat → Nat → Nat → Nat
  | 0, base, bits => if bits.testBit 0 then base else 1
  | k+1, base, bits =>
    if bits = 0 then 1 else
    let half := 2^k
    selectedProd k base (bits &&& ((1 <<< half)-1)) *
      selectedProd k (base+2*half) (bits >>> half)

def rangeProd : Nat → Nat → Nat
  | 0, base => base
  | k+1, base => rangeProd k base * rangeProd k (base+2^k)

def coverMod : Nat → Nat
  | 0 => 1
  | k+1 => coverMod k * (rangeProd k (2^k+1) / rangeProd k 1)

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

def wordProd : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel+1, base, bits =>
    if bits = 0 then 1 else
    let j := bits.log2
    (base+2*j) * wordProd fuel base (bits-(1 <<< j))

def sparseProd : Nat → Nat → Nat → Nat
  | 0, base, bits => wordProd 256 base bits
  | k+1, base, bits =>
    let half := 256 * 2^k
    sparseProd k base (bits &&& ((1 <<< half)-1)) *
      sparseProd k (base+2*half) (bits >>> half)

def ones (w : Nat) := (1 <<< w)-1

def periodicBits (width m d : Nat) : Nat := ones m * (ones width / ones d)

def reverseSteps (width : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let m := 2^k
    let mask := periodicBits width m (2*m)
    reverseSteps width k (((v &&& mask) <<< m) ||| ((v >>> m) &&& mask))

def spreadSteps (width : Nat) : Nat → Nat → Nat
  | 0, v => v
  | k+1, v =>
    let m := 2^k
    let mask := periodicBits (32*width) m (32*m)
    spreadSteps width k ((v ||| (v <<< (31*m))) &&& mask)

def packedTile (k bits : Nat) : Nat := spreadSteps (2^k) k bits
def mirroredTile (k bits : Nat) : Nat := packedTile k (reverseSteps (2^k) k bits)

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment

abbrev Checked (value : Nat) := {n : Nat // n = value}

def mergeRange (k base : Nat) (a : Checked (rangeProd k base))
    (b : Checked (rangeProd k (base+2^k))) (v : Checked (a.val*b.val)) :
    Checked (rangeProd (k+1) base) :=
  ⟨v.val, by rw [v.property, a.property, b.property]; rfl⟩

def nextCover (k : Nat) (a : Checked (coverMod k)) (hi : Checked (rangeProd k (2^k+1)))
    (lo : Checked (rangeProd k 1)) (v : Checked (a.val*(hi.val/lo.val))) :
    Checked (coverMod (k+1)) :=
  ⟨v.val, by rw [v.property, a.property, hi.property, lo.property]; rfl⟩

end PrimeRelations.SignedBridge.Moment
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal
private def p113567 : Checked (periodPattern 131072 113567) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113591 : Checked (periodPattern 131072 113591) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113621 : Checked (periodPattern 131072 113621) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113623 : Checked (periodPattern 131072 113623) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113647 : Checked (periodPattern 131072 113647) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113657 : Checked (periodPattern 131072 113657) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113683 : Checked (periodPattern 131072 113683) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113717 : Checked (periodPattern 131072 113717) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113719 : Checked (periodPattern 131072 113719) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113723 : Checked (periodPattern 131072 113723) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113731 : Checked (periodPattern 131072 113731) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113749 : Checked (periodPattern 131072 113749) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113759 : Checked (periodPattern 131072 113759) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113761 : Checked (periodPattern 131072 113761) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113777 : Checked (periodPattern 131072 113777) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113779 : Checked (periodPattern 131072 113779) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113783 : Checked (periodPattern 131072 113783) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113797 : Checked (periodPattern 131072 113797) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113809 : Checked (periodPattern 131072 113809) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113819 : Checked (periodPattern 131072 113819) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113837 : Checked (periodPattern 131072 113837) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113843 : Checked (periodPattern 131072 113843) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113891 : Checked (periodPattern 131072 113891) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113899 : Checked (periodPattern 131072 113899) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113903 : Checked (periodPattern 131072 113903) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113909 : Checked (periodPattern 131072 113909) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113921 : Checked (periodPattern 131072 113921) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113933 : Checked (periodPattern 131072 113933) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113947 : Checked (periodPattern 131072 113947) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113957 : Checked (periodPattern 131072 113957) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113963 : Checked (periodPattern 131072 113963) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113969 : Checked (periodPattern 131072 113969) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113983 : Checked (periodPattern 131072 113983) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p113989 : Checked (periodPattern 131072 113989) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114001 : Checked (periodPattern 131072 114001) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114013 : Checked (periodPattern 131072 114013) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114031 : Checked (periodPattern 131072 114031) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114041 : Checked (periodPattern 131072 114041) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114043 : Checked (periodPattern 131072 114043) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114067 : Checked (periodPattern 131072 114067) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114073 : Checked (periodPattern 131072 114073) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114077 : Checked (periodPattern 131072 114077) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114083 : Checked (periodPattern 131072 114083) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114089 : Checked (periodPattern 131072 114089) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114113 : Checked (periodPattern 131072 114113) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114143 : Checked (periodPattern 131072 114143) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114157 : Checked (periodPattern 131072 114157) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114161 : Checked (periodPattern 131072 114161) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114167 : Checked (periodPattern 131072 114167) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114193 : Checked (periodPattern 131072 114193) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114197 : Checked (periodPattern 131072 114197) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114199 : Checked (periodPattern 131072 114199) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114203 : Checked (periodPattern 131072 114203) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114217 : Checked (periodPattern 131072 114217) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114221 : Checked (periodPattern 131072 114221) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114229 : Checked (periodPattern 131072 114229) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114259 : Checked (periodPattern 131072 114259) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114269 : Checked (periodPattern 131072 114269) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114277 : Checked (periodPattern 131072 114277) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114281 : Checked (periodPattern 131072 114281) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114299 : Checked (periodPattern 131072 114299) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114311 : Checked (periodPattern 131072 114311) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114319 : Checked (periodPattern 131072 114319) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114329 : Checked (periodPattern 131072 114329) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114343 : Checked (periodPattern 131072 114343) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114371 : Checked (periodPattern 131072 114371) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114377 : Checked (periodPattern 131072 114377) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114407 : Checked (periodPattern 131072 114407) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114419 : Checked (periodPattern 131072 114419) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114451 : Checked (periodPattern 131072 114451) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114467 : Checked (periodPattern 131072 114467) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114473 : Checked (periodPattern 131072 114473) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114479 : Checked (periodPattern 131072 114479) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114487 : Checked (periodPattern 131072 114487) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114493 : Checked (periodPattern 131072 114493) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114547 : Checked (periodPattern 131072 114547) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114553 : Checked (periodPattern 131072 114553) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114571 : Checked (periodPattern 131072 114571) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114577 : Checked (periodPattern 131072 114577) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114593 : Checked (periodPattern 131072 114593) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114599 : Checked (periodPattern 131072 114599) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114601 : Checked (periodPattern 131072 114601) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114613 : Checked (periodPattern 131072 114613) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114617 : Checked (periodPattern 131072 114617) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114641 : Checked (periodPattern 131072 114641) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114643 : Checked (periodPattern 131072 114643) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114649 : Checked (periodPattern 131072 114649) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114659 : Checked (periodPattern 131072 114659) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114661 : Checked (periodPattern 131072 114661) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114671 : Checked (periodPattern 131072 114671) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114679 : Checked (periodPattern 131072 114679) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114689 : Checked (periodPattern 131072 114689) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114691 : Checked (periodPattern 131072 114691) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114713 : Checked (periodPattern 131072 114713) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114743 : Checked (periodPattern 131072 114743) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114749 : Checked (periodPattern 131072 114749) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114757 : Checked (periodPattern 131072 114757) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114761 : Checked (periodPattern 131072 114761) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114769 : Checked (periodPattern 131072 114769) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114773 : Checked (periodPattern 131072 114773) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114781 : Checked (periodPattern 131072 114781) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114797 : Checked (periodPattern 131072 114797) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114799 : Checked (periodPattern 131072 114799) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114809 : Checked (periodPattern 131072 114809) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114827 : Checked (periodPattern 131072 114827) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114833 : Checked (periodPattern 131072 114833) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114847 : Checked (periodPattern 131072 114847) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114859 : Checked (periodPattern 131072 114859) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114883 : Checked (periodPattern 131072 114883) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114889 : Checked (periodPattern 131072 114889) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114901 : Checked (periodPattern 131072 114901) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114913 : Checked (periodPattern 131072 114913) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114941 : Checked (periodPattern 131072 114941) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114967 : Checked (periodPattern 131072 114967) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114973 : Checked (periodPattern 131072 114973) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p114997 : Checked (periodPattern 131072 114997) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115001 : Checked (periodPattern 131072 115001) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115013 : Checked (periodPattern 131072 115013) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115019 : Checked (periodPattern 131072 115019) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115021 : Checked (periodPattern 131072 115021) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115057 : Checked (periodPattern 131072 115057) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115061 : Checked (periodPattern 131072 115061) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115067 : Checked (periodPattern 131072 115067) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115079 : Checked (periodPattern 131072 115079) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115099 : Checked (periodPattern 131072 115099) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115117 : Checked (periodPattern 131072 115117) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115123 : Checked (periodPattern 131072 115123) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115127 : Checked (periodPattern 131072 115127) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115133 : Checked (periodPattern 131072 115133) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115151 : Checked (periodPattern 131072 115151) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115153 : Checked (periodPattern 131072 115153) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115163 : Checked (periodPattern 131072 115163) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115183 : Checked (periodPattern 131072 115183) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115201 : Checked (periodPattern 131072 115201) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115211 : Checked (periodPattern 131072 115211) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115223 : Checked (periodPattern 131072 115223) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115237 : Checked (periodPattern 131072 115237) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115249 : Checked (periodPattern 131072 115249) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115259 : Checked (periodPattern 131072 115259) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115279 : Checked (periodPattern 131072 115279) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115301 : Checked (periodPattern 131072 115301) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115303 : Checked (periodPattern 131072 115303) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115309 : Checked (periodPattern 131072 115309) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115319 : Checked (periodPattern 131072 115319) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115321 : Checked (periodPattern 131072 115321) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115327 : Checked (periodPattern 131072 115327) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115331 : Checked (periodPattern 131072 115331) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115337 : Checked (periodPattern 131072 115337) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115343 : Checked (periodPattern 131072 115343) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115361 : Checked (periodPattern 131072 115361) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115363 : Checked (periodPattern 131072 115363) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115399 : Checked (periodPattern 131072 115399) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115421 : Checked (periodPattern 131072 115421) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115429 : Checked (periodPattern 131072 115429) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115459 : Checked (periodPattern 131072 115459) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115469 : Checked (periodPattern 131072 115469) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115471 : Checked (periodPattern 131072 115471) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115499 : Checked (periodPattern 131072 115499) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115513 : Checked (periodPattern 131072 115513) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115523 : Checked (periodPattern 131072 115523) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115547 : Checked (periodPattern 131072 115547) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115553 : Checked (periodPattern 131072 115553) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115561 : Checked (periodPattern 131072 115561) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115571 : Checked (periodPattern 131072 115571) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115589 : Checked (periodPattern 131072 115589) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115597 : Checked (periodPattern 131072 115597) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115601 : Checked (periodPattern 131072 115601) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115603 : Checked (periodPattern 131072 115603) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115613 : Checked (periodPattern 131072 115613) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115631 : Checked (periodPattern 131072 115631) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115637 : Checked (periodPattern 131072 115637) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115657 : Checked (periodPattern 131072 115657) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115663 : Checked (periodPattern 131072 115663) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115679 : Checked (periodPattern 131072 115679) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115693 : Checked (periodPattern 131072 115693) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115727 : Checked (periodPattern 131072 115727) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115733 : Checked (periodPattern 131072 115733) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115741 : Checked (periodPattern 131072 115741) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115751 : Checked (periodPattern 131072 115751) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115757 : Checked (periodPattern 131072 115757) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115763 : Checked (periodPattern 131072 115763) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115769 : Checked (periodPattern 131072 115769) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115771 : Checked (periodPattern 131072 115771) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115777 : Checked (periodPattern 131072 115777) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115781 : Checked (periodPattern 131072 115781) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115783 : Checked (periodPattern 131072 115783) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115793 : Checked (periodPattern 131072 115793) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115807 : Checked (periodPattern 131072 115807) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115811 : Checked (periodPattern 131072 115811) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115823 : Checked (periodPattern 131072 115823) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115831 : Checked (periodPattern 131072 115831) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115837 : Checked (periodPattern 131072 115837) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115849 : Checked (periodPattern 131072 115849) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115853 : Checked (periodPattern 131072 115853) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115859 : Checked (periodPattern 131072 115859) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115861 : Checked (periodPattern 131072 115861) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115873 : Checked (periodPattern 131072 115873) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115877 : Checked (periodPattern 131072 115877) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115879 : Checked (periodPattern 131072 115879) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115883 : Checked (periodPattern 131072 115883) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115891 : Checked (periodPattern 131072 115891) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115901 : Checked (periodPattern 131072 115901) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115903 : Checked (periodPattern 131072 115903) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115931 : Checked (periodPattern 131072 115931) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115933 : Checked (periodPattern 131072 115933) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115963 : Checked (periodPattern 131072 115963) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115979 : Checked (periodPattern 131072 115979) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115981 : Checked (periodPattern 131072 115981) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p115987 : Checked (periodPattern 131072 115987) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116009 : Checked (periodPattern 131072 116009) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116027 : Checked (periodPattern 131072 116027) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116041 : Checked (periodPattern 131072 116041) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116047 : Checked (periodPattern 131072 116047) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116089 : Checked (periodPattern 131072 116089) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116099 : Checked (periodPattern 131072 116099) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116101 : Checked (periodPattern 131072 116101) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116107 : Checked (periodPattern 131072 116107) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116113 : Checked (periodPattern 131072 116113) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116131 : Checked (periodPattern 131072 116131) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116141 : Checked (periodPattern 131072 116141) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116159 : Checked (periodPattern 131072 116159) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116167 : Checked (periodPattern 131072 116167) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116177 : Checked (periodPattern 131072 116177) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116189 : Checked (periodPattern 131072 116189) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116191 : Checked (periodPattern 131072 116191) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116201 : Checked (periodPattern 131072 116201) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116239 : Checked (periodPattern 131072 116239) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116243 : Checked (periodPattern 131072 116243) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116257 : Checked (periodPattern 131072 116257) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116269 : Checked (periodPattern 131072 116269) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116273 : Checked (periodPattern 131072 116273) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116279 : Checked (periodPattern 131072 116279) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116293 : Checked (periodPattern 131072 116293) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116329 : Checked (periodPattern 131072 116329) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116341 : Checked (periodPattern 131072 116341) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116351 : Checked (periodPattern 131072 116351) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116359 : Checked (periodPattern 131072 116359) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116371 : Checked (periodPattern 131072 116371) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116381 : Checked (periodPattern 131072 116381) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116387 : Checked (periodPattern 131072 116387) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116411 : Checked (periodPattern 131072 116411) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116423 : Checked (periodPattern 131072 116423) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116437 : Checked (periodPattern 131072 116437) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116443 : Checked (periodPattern 131072 116443) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116447 : Checked (periodPattern 131072 116447) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116461 : Checked (periodPattern 131072 116461) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116471 : Checked (periodPattern 131072 116471) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116483 : Checked (periodPattern 131072 116483) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116491 : Checked (periodPattern 131072 116491) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116507 : Checked (periodPattern 131072 116507) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116531 : Checked (periodPattern 131072 116531) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116533 : Checked (periodPattern 131072 116533) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116537 : Checked (periodPattern 131072 116537) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116539 : Checked (periodPattern 131072 116539) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116549 : Checked (periodPattern 131072 116549) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116579 : Checked (periodPattern 131072 116579) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116593 : Checked (periodPattern 131072 116593) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116639 : Checked (periodPattern 131072 116639) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116657 : Checked (periodPattern 131072 116657) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116663 : Checked (periodPattern 131072 116663) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116681 : Checked (periodPattern 131072 116681) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116687 : Checked (periodPattern 131072 116687) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116689 : Checked (periodPattern 131072 116689) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116707 : Checked (periodPattern 131072 116707) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116719 : Checked (periodPattern 131072 116719) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116731 : Checked (periodPattern 131072 116731) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116741 : Checked (periodPattern 131072 116741) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116747 : Checked (periodPattern 131072 116747) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116789 : Checked (periodPattern 131072 116789) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116791 : Checked (periodPattern 131072 116791) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116797 : Checked (periodPattern 131072 116797) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116803 : Checked (periodPattern 131072 116803) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116819 : Checked (periodPattern 131072 116819) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116827 : Checked (periodPattern 131072 116827) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116833 : Checked (periodPattern 131072 116833) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116849 : Checked (periodPattern 131072 116849) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116867 : Checked (periodPattern 131072 116867) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116881 : Checked (periodPattern 131072 116881) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116903 : Checked (periodPattern 131072 116903) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116911 : Checked (periodPattern 131072 116911) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116923 : Checked (periodPattern 131072 116923) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116927 : Checked (periodPattern 131072 116927) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116929 : Checked (periodPattern 131072 116929) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116933 : Checked (periodPattern 131072 116933) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116953 : Checked (periodPattern 131072 116953) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116959 : Checked (periodPattern 131072 116959) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116969 : Checked (periodPattern 131072 116969) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116981 : Checked (periodPattern 131072 116981) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116989 : Checked (periodPattern 131072 116989) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p116993 : Checked (periodPattern 131072 116993) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117017 : Checked (periodPattern 131072 117017) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117023 : Checked (periodPattern 131072 117023) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117037 : Checked (periodPattern 131072 117037) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117041 : Checked (periodPattern 131072 117041) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117043 : Checked (periodPattern 131072 117043) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117053 : Checked (periodPattern 131072 117053) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117071 : Checked (periodPattern 131072 117071) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117101 : Checked (periodPattern 131072 117101) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117109 : Checked (periodPattern 131072 117109) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117119 : Checked (periodPattern 131072 117119) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117127 : Checked (periodPattern 131072 117127) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117133 : Checked (periodPattern 131072 117133) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117163 : Checked (periodPattern 131072 117163) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117167 : Checked (periodPattern 131072 117167) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117191 : Checked (periodPattern 131072 117191) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117193 : Checked (periodPattern 131072 117193) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117203 : Checked (periodPattern 131072 117203) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117209 : Checked (periodPattern 131072 117209) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117223 : Checked (periodPattern 131072 117223) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117239 : Checked (periodPattern 131072 117239) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117241 : Checked (periodPattern 131072 117241) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117251 : Checked (periodPattern 131072 117251) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117259 : Checked (periodPattern 131072 117259) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117269 : Checked (periodPattern 131072 117269) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117281 : Checked (periodPattern 131072 117281) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117307 : Checked (periodPattern 131072 117307) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117319 : Checked (periodPattern 131072 117319) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117329 : Checked (periodPattern 131072 117329) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117331 : Checked (periodPattern 131072 117331) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117353 : Checked (periodPattern 131072 117353) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117361 : Checked (periodPattern 131072 117361) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117371 : Checked (periodPattern 131072 117371) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117373 : Checked (periodPattern 131072 117373) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117389 : Checked (periodPattern 131072 117389) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117413 : Checked (periodPattern 131072 117413) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117427 : Checked (periodPattern 131072 117427) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117431 : Checked (periodPattern 131072 117431) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117437 : Checked (periodPattern 131072 117437) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117443 : Checked (periodPattern 131072 117443) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117497 : Checked (periodPattern 131072 117497) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117499 : Checked (periodPattern 131072 117499) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117503 : Checked (periodPattern 131072 117503) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117511 : Checked (periodPattern 131072 117511) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117517 : Checked (periodPattern 131072 117517) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117529 : Checked (periodPattern 131072 117529) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117539 : Checked (periodPattern 131072 117539) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117541 : Checked (periodPattern 131072 117541) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117563 : Checked (periodPattern 131072 117563) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117571 : Checked (periodPattern 131072 117571) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117577 : Checked (periodPattern 131072 117577) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117617 : Checked (periodPattern 131072 117617) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117619 : Checked (periodPattern 131072 117619) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117643 : Checked (periodPattern 131072 117643) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117659 : Checked (periodPattern 131072 117659) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117671 : Checked (periodPattern 131072 117671) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117673 : Checked (periodPattern 131072 117673) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117679 : Checked (periodPattern 131072 117679) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117701 : Checked (periodPattern 131072 117701) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117703 : Checked (periodPattern 131072 117703) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117709 : Checked (periodPattern 131072 117709) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117721 : Checked (periodPattern 131072 117721) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117727 : Checked (periodPattern 131072 117727) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117731 : Checked (periodPattern 131072 117731) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117751 : Checked (periodPattern 131072 117751) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117757 : Checked (periodPattern 131072 117757) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117763 : Checked (periodPattern 131072 117763) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117773 : Checked (periodPattern 131072 117773) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117779 : Checked (periodPattern 131072 117779) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117787 : Checked (periodPattern 131072 117787) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117797 : Checked (periodPattern 131072 117797) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117809 : Checked (periodPattern 131072 117809) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117811 : Checked (periodPattern 131072 117811) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117833 : Checked (periodPattern 131072 117833) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117839 : Checked (periodPattern 131072 117839) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117841 : Checked (periodPattern 131072 117841) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117851 : Checked (periodPattern 131072 117851) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117877 : Checked (periodPattern 131072 117877) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117881 : Checked (periodPattern 131072 117881) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117883 : Checked (periodPattern 131072 117883) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117889 : Checked (periodPattern 131072 117889) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117899 : Checked (periodPattern 131072 117899) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117911 : Checked (periodPattern 131072 117911) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117917 : Checked (periodPattern 131072 117917) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117937 : Checked (periodPattern 131072 117937) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117959 : Checked (periodPattern 131072 117959) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117973 : Checked (periodPattern 131072 117973) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117977 : Checked (periodPattern 131072 117977) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117979 : Checked (periodPattern 131072 117979) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117989 : Checked (periodPattern 131072 117989) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p117991 : Checked (periodPattern 131072 117991) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p118033 : Checked (periodPattern 131072 118033) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p118037 : Checked (periodPattern 131072 118037) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p118043 : Checked (periodPattern 131072 118043) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p118051 : Checked (periodPattern 131072 118051) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
def group28 (start : Nat) : Nat :=
  (((((((((scheduledStrike start 131072 113567 87068 p113567.val) ||| ((scheduledStrike start 131072 113591 41650 p113591.val) ||| (scheduledStrike start 131072 113621 41661 p113621.val))) ||| ((scheduledStrike start 131072 113623 26512 p113623.val) ||| ((scheduledStrike start 131072 113647 49247 p113647.val) ||| (scheduledStrike start 131072 113657 87137 p113657.val)))) ||| (((scheduledStrike start 131072 113683 26526 p113683.val) ||| ((scheduledStrike start 131072 113717 87183 p113717.val) ||| (scheduledStrike start 131072 113719 72022 p113719.val))) ||| ((scheduledStrike start 131072 113723 64443 p113723.val) ||| ((scheduledStrike start 131072 113731 3791 p113731.val) ||| (scheduledStrike start 131072 113749 72041 p113749.val))))) ||| ((((scheduledStrike start 131072 113759 109967 p113759.val) ||| ((scheduledStrike start 131072 113761 3792 p113761.val) ||| (scheduledStrike start 131072 113777 87229 p113777.val))) ||| ((scheduledStrike start 131072 113779 72060 p113779.val) ||| ((scheduledStrike start 131072 113783 64477 p113783.val) ||| (scheduledStrike start 131072 113797 49312 p113797.val)))) ||| (((scheduledStrike start 131072 113809 72079 p113809.val) ||| ((scheduledStrike start 131072 113819 110025 p113819.val) ||| (scheduledStrike start 131072 113837 87275 p113837.val))) ||| ((scheduledStrike start 131072 113843 64511 p113843.val) ||| ((scheduledStrike start 131072 113891 41760 p113891.val) ||| (scheduledStrike start 131072 113899 72136 p113899.val)))))) ||| (((((scheduledStrike start 131072 113903 64545 p113903.val) ||| ((scheduledStrike start 131072 113909 110112 p113909.val) ||| (scheduledStrike start 131072 113921 41771 p113921.val))) ||| ((scheduledStrike start 131072 113933 64562 p113933.val) ||| ((scheduledStrike start 131072 113947 49377 p113947.val) ||| (scheduledStrike start 131072 113957 87367 p113957.val)))) ||| (((scheduledStrike start 131072 113963 64579 p113963.val) ||| ((scheduledStrike start 131072 113969 110170 p113969.val) ||| (scheduledStrike start 131072 113983 26596 p113983.val))) ||| ((scheduledStrike start 131072 113989 72193 p113989.val) ||| ((scheduledStrike start 131072 114001 3800 p114001.val) ||| (scheduledStrike start 131072 114013 26603 p114013.val))))) ||| ((((scheduledStrike start 131072 114031 3801 p114031.val) ||| ((scheduledStrike start 131072 114041 41815 p114041.val) ||| (scheduledStrike start 131072 114043 26610 p114043.val))) ||| ((scheduledStrike start 131072 114067 49429 p114067.val) ||| ((scheduledStrike start 131072 114073 26617 p114073.val) ||| (scheduledStrike start 131072 114077 87459 p114077.val)))) ||| (((scheduledStrike start 131072 114083 64647 p114083.val) ||| ((scheduledStrike start 131072 114089 110286 p114089.val) ||| (scheduledStrike start 131072 114113 64664 p114113.val))) ||| ((scheduledStrike start 131072 114143 64681 p114143.val) ||| ((scheduledStrike start 131072 114157 49468 p114157.val) ||| (scheduledStrike start 131072 114161 41859 p114161.val))))))) ||| ((((((scheduledStrike start 131072 114167 87528 p114167.val) ||| ((scheduledStrike start 131072 114193 26645 p114193.val) ||| (scheduledStrike start 131072 114197 87551 p114197.val))) ||| ((scheduledStrike start 131072 114199 72326 p114199.val) ||| ((scheduledStrike start 131072 114203 64715 p114203.val) ||| (scheduledStrike start 131072 114217 49494 p114217.val)))) ||| (((scheduledStrike start 131072 114221 41881 p114221.val) ||| ((scheduledStrike start 131072 114229 72345 p114229.val) ||| (scheduledStrike start 131072 114259 72364 p114259.val))) ||| ((scheduledStrike start 131072 114269 110460 p114269.val) ||| ((scheduledStrike start 131072 114277 49520 p114277.val) ||| (scheduledStrike start 131072 114281 41903 p114281.val))))) ||| ((((scheduledStrike start 131072 114299 110489 p114299.val) ||| ((scheduledStrike start 131072 114311 41914 p114311.val) ||| (scheduledStrike start 131072 114319 72402 p114319.val))) ||| ((scheduledStrike start 131072 114329 110518 p114329.val) ||| ((scheduledStrike start 131072 114343 26680 p114343.val) ||| (scheduledStrike start 131072 114371 41936 p114371.val)))) ||| (((scheduledStrike start 131072 114377 87689 p114377.val) ||| ((scheduledStrike start 131072 114407 87712 p114407.val) ||| (scheduledStrike start 131072 114419 110605 p114419.val))) ||| ((scheduledStrike start 131072 114451 3815 p114451.val) ||| ((scheduledStrike start 131072 114467 87758 p114467.val) ||| (scheduledStrike start 131072 114473 64868 p114473.val)))))) ||| (((((scheduledStrike start 131072 114479 110663 p114479.val) ||| ((scheduledStrike start 131072 114487 49611 p114487.val) ||| (scheduledStrike start 131072 114493 26715 p114493.val))) ||| ((scheduledStrike start 131072 114547 49637 p114547.val) ||| ((scheduledStrike start 131072 114553 26729 p114553.val) ||| (scheduledStrike start 131072 114571 3819 p114571.val)))) ||| (((scheduledStrike start 131072 114577 49650 p114577.val) ||| ((scheduledStrike start 131072 114593 64936 p114593.val) ||| (scheduledStrike start 131072 114599 110779 p114599.val))) ||| ((scheduledStrike start 131072 114601 3820 p114601.val) ||| ((scheduledStrike start 131072 114613 26743 p114613.val) ||| (scheduledStrike start 131072 114617 87873 p114617.val))))) ||| ((((scheduledStrike start 131072 114641 42035 p114641.val) ||| ((scheduledStrike start 131072 114643 26750 p114643.val) ||| (scheduledStrike start 131072 114649 72611 p114649.val))) ||| ((scheduledStrike start 131072 114659 110837 p114659.val) ||| ((scheduledStrike start 131072 114661 3822 p114661.val) ||| (scheduledStrike start 131072 114671 42046 p114671.val)))) ||| (((scheduledStrike start 131072 114679 72630 p114679.val) ||| ((scheduledStrike start 131072 114689 110866 p114689.val) ||| (scheduledStrike start 131072 114691 3823 p114691.val))) ||| ((scheduledStrike start 131072 114713 65004 p114713.val) ||| ((scheduledStrike start 131072 114743 65021 p114743.val) ||| (scheduledStrike start 131072 114749 110924 p114749.val)))))))) ||| (((((((scheduledStrike start 131072 114757 49728 p114757.val) ||| ((scheduledStrike start 131072 114761 42079 p114761.val) ||| (scheduledStrike start 131072 114769 72687 p114769.val))) ||| ((scheduledStrike start 131072 114773 65038 p114773.val) ||| ((scheduledStrike start 131072 114781 3826 p114781.val) ||| (scheduledStrike start 131072 114797 88011 p114797.val)))) ||| (((scheduledStrike start 131072 114799 72706 p114799.val) ||| ((scheduledStrike start 131072 114809 110982 p114809.val) ||| (scheduledStrike start 131072 114827 88034 p114827.val))) ||| ((scheduledStrike start 131072 114833 65072 p114833.val) ||| ((scheduledStrike start 131072 114847 49767 p114847.val) ||| (scheduledStrike start 131072 114859 72744 p114859.val))))) ||| ((((scheduledStrike start 131072 114883 26806 p114883.val) ||| ((scheduledStrike start 131072 114889 72763 p114889.val) ||| (scheduledStrike start 131072 114901 3830 p114901.val))) ||| ((scheduledStrike start 131072 114913 26813 p114913.val) ||| ((scheduledStrike start 131072 114941 42145 p114941.val) ||| (scheduledStrike start 131072 114967 49819 p114967.val)))) ||| (((scheduledStrike start 131072 114973 26827 p114973.val) ||| ((scheduledStrike start 131072 114997 49832 p114997.val) ||| (scheduledStrike start 131072 115001 42167 p115001.val))) ||| ((scheduledStrike start 131072 115013 65174 p115013.val) ||| ((scheduledStrike start 131072 115019 111185 p115019.val) ||| (scheduledStrike start 131072 115021 3834 p115021.val)))))) ||| (((((scheduledStrike start 131072 115057 49858 p115057.val) ||| ((scheduledStrike start 131072 115061 42189 p115061.val) ||| (scheduledStrike start 131072 115067 88218 p115067.val))) ||| ((scheduledStrike start 131072 115079 111243 p115079.val) ||| ((scheduledStrike start 131072 115099 72896 p115099.val) ||| (scheduledStrike start 131072 115117 49884 p115117.val)))) ||| (((scheduledStrike start 131072 115123 26862 p115123.val) ||| ((scheduledStrike start 131072 115127 88264 p115127.val) ||| (scheduledStrike start 131072 115133 65242 p115133.val))) ||| ((scheduledStrike start 131072 115151 42222 p115151.val) ||| ((scheduledStrike start 131072 115153 26869 p115153.val) ||| (scheduledStrike start 131072 115163 65259 p115163.val))))) ||| ((((scheduledStrike start 131072 115183 26876 p115183.val) ||| ((scheduledStrike start 131072 115201 3840 p115201.val) ||| (scheduledStrike start 131072 115211 42244 p115211.val))) ||| ((scheduledStrike start 131072 115223 65293 p115223.val) ||| ((scheduledStrike start 131072 115237 49936 p115237.val) ||| (scheduledStrike start 131072 115249 72991 p115249.val)))) ||| (((scheduledStrike start 131072 115259 111417 p115259.val) ||| ((scheduledStrike start 131072 115279 73010 p115279.val) ||| (scheduledStrike start 131072 115301 42277 p115301.val))) ||| ((scheduledStrike start 131072 115303 26904 p115303.val) ||| ((scheduledStrike start 131072 115309 73029 p115309.val) ||| (scheduledStrike start 131072 115319 111475 p115319.val))))))) ||| ((((((scheduledStrike start 131072 115321 3844 p115321.val) ||| ((scheduledStrike start 131072 115327 49975 p115327.val) ||| (scheduledStrike start 131072 115331 42288 p115331.val))) ||| ((scheduledStrike start 131072 115337 88425 p115337.val) ||| ((scheduledStrike start 131072 115343 65361 p115343.val) ||| (scheduledStrike start 131072 115361 42299 p115361.val)))) ||| (((scheduledStrike start 131072 115363 26918 p115363.val) ||| ((scheduledStrike start 131072 115399 73086 p115399.val) ||| (scheduledStrike start 131072 115421 42321 p115421.val))) ||| ((scheduledStrike start 131072 115429 73105 p115429.val) ||| ((scheduledStrike start 131072 115459 73124 p115459.val) ||| (scheduledStrike start 131072 115469 111620 p115469.val))))) ||| ((((scheduledStrike start 131072 115471 3849 p115471.val) ||| ((scheduledStrike start 131072 115499 111649 p115499.val) ||| (scheduledStrike start 131072 115513 26953 p115513.val))) ||| ((scheduledStrike start 131072 115523 65463 p115523.val) ||| ((scheduledStrike start 131072 115547 88586 p115547.val) ||| (scheduledStrike start 131072 115553 65480 p115553.val)))) ||| (((scheduledStrike start 131072 115561 3852 p115561.val) ||| ((scheduledStrike start 131072 115571 42376 p115571.val) ||| (scheduledStrike start 131072 115589 111736 p115589.val))) ||| ((scheduledStrike start 131072 115597 50092 p115597.val) ||| ((scheduledStrike start 131072 115601 42387 p115601.val) ||| (scheduledStrike start 131072 115603 26974 p115603.val)))))) ||| (((((scheduledStrike start 131072 115613 65514 p115613.val) ||| ((scheduledStrike start 131072 115631 42398 p115631.val) ||| (scheduledStrike start 131072 115637 88655 p115637.val))) ||| ((scheduledStrike start 131072 115657 50118 p115657.val) ||| ((scheduledStrike start 131072 115663 26988 p115663.val) ||| (scheduledStrike start 131072 115679 111823 p115679.val)))) ||| (((scheduledStrike start 131072 115693 26995 p115693.val) ||| ((scheduledStrike start 131072 115727 88724 p115727.val) ||| (scheduledStrike start 131072 115733 65582 p115733.val))) ||| ((scheduledStrike start 131072 115741 3858 p115741.val) ||| ((scheduledStrike start 131072 115751 42442 p115751.val) ||| (scheduledStrike start 131072 115757 88747 p115757.val))))) ||| ((((scheduledStrike start 131072 115763 65599 p115763.val) ||| ((scheduledStrike start 131072 115769 111910 p115769.val) ||| (scheduledStrike start 131072 115771 3859 p115771.val))) ||| ((scheduledStrike start 131072 115777 50170 p115777.val) ||| ((scheduledStrike start 131072 115781 42453 p115781.val) ||| (scheduledStrike start 131072 115783 27016 p115783.val)))) ||| (((scheduledStrike start 131072 115793 65616 p115793.val) ||| ((scheduledStrike start 131072 115807 50183 p115807.val) ||| (scheduledStrike start 131072 115811 42464 p115811.val))) ||| ((scheduledStrike start 131072 115823 65633 p115823.val) ||| ((scheduledStrike start 131072 115831 3861 p115831.val) ||| (scheduledStrike start 131072 115837 50196 p115837.val))))))))) ||| ((((((((scheduledStrike start 131072 115849 73371 p115849.val) ||| ((scheduledStrike start 131072 115853 65650 p115853.val) ||| (scheduledStrike start 131072 115859 111997 p115859.val))) ||| ((scheduledStrike start 131072 115861 3862 p115861.val) ||| ((scheduledStrike start 131072 115873 27037 p115873.val) ||| (scheduledStrike start 131072 115877 88839 p115877.val)))) ||| (((scheduledStrike start 131072 115879 73390 p115879.val) ||| ((scheduledStrike start 131072 115883 65667 p115883.val) ||| (scheduledStrike start 131072 115891 3863 p115891.val))) ||| ((scheduledStrike start 131072 115901 42497 p115901.val) ||| ((scheduledStrike start 131072 115903 27044 p115903.val) ||| (scheduledStrike start 131072 115931 42508 p115931.val))))) ||| ((((scheduledStrike start 131072 115933 27051 p115933.val) ||| ((scheduledStrike start 131072 115963 27058 p115963.val) ||| (scheduledStrike start 131072 115979 112113 p115979.val))) ||| ((scheduledStrike start 131072 115981 3866 p115981.val) ||| ((scheduledStrike start 131072 115987 50261 p115987.val) ||| (scheduledStrike start 131072 116009 112142 p116009.val)))) ||| (((scheduledStrike start 131072 116027 88954 p116027.val) ||| ((scheduledStrike start 131072 116041 3868 p116041.val) ||| (scheduledStrike start 131072 116047 50287 p116047.val))) ||| ((scheduledStrike start 131072 116089 73523 p116089.val) ||| ((scheduledStrike start 131072 116099 112229 p116099.val) ||| (scheduledStrike start 131072 116101 3870 p116101.val)))))) ||| (((((scheduledStrike start 131072 116107 50313 p116107.val) ||| ((scheduledStrike start 131072 116113 27093 p116113.val) ||| (scheduledStrike start 131072 116131 3871 p116131.val))) ||| ((scheduledStrike start 131072 116141 42585 p116141.val) ||| ((scheduledStrike start 131072 116159 112287 p116159.val) ||| (scheduledStrike start 131072 116167 50339 p116167.val)))) ||| (((scheduledStrike start 131072 116177 89069 p116177.val) ||| ((scheduledStrike start 131072 116189 112316 p116189.val) ||| (scheduledStrike start 131072 116191 3873 p116191.val))) ||| ((scheduledStrike start 131072 116201 42607 p116201.val) ||| ((scheduledStrike start 131072 116239 73618 p116239.val) ||| (scheduledStrike start 131072 116243 65871 p116243.val))))) ||| ((((scheduledStrike start 131072 116257 50378 p116257.val) ||| ((scheduledStrike start 131072 116269 73637 p116269.val) ||| (scheduledStrike start 131072 116273 65888 p116273.val))) ||| ((scheduledStrike start 131072 116279 112403 p116279.val) ||| ((scheduledStrike start 131072 116293 27135 p116293.val) ||| (scheduledStrike start 131072 116329 73675 p116329.val)))) ||| (((scheduledStrike start 131072 116341 3878 p116341.val) ||| ((scheduledStrike start 131072 116351 42662 p116351.val) ||| (scheduledStrike start 131072 116359 73694 p116359.val))) ||| ((scheduledStrike start 131072 116371 3879 p116371.val) ||| ((scheduledStrike start 131072 116381 42673 p116381.val) ||| (scheduledStrike start 131072 116387 89230 p116387.val))))))) ||| ((((((scheduledStrike start 131072 116411 42684 p116411.val) ||| ((scheduledStrike start 131072 116423 65973 p116423.val) ||| (scheduledStrike start 131072 116437 50456 p116437.val))) ||| ((scheduledStrike start 131072 116443 27170 p116443.val) ||| ((scheduledStrike start 131072 116447 89276 p116447.val) ||| (scheduledStrike start 131072 116461 3882 p116461.val)))) ||| (((scheduledStrike start 131072 116471 42706 p116471.val) ||| ((scheduledStrike start 131072 116483 66007 p116483.val) ||| (scheduledStrike start 131072 116491 3883 p116491.val))) ||| ((scheduledStrike start 131072 116507 89322 p116507.val) ||| ((scheduledStrike start 131072 116531 42728 p116531.val) ||| (scheduledStrike start 131072 116533 27191 p116533.val))))) ||| ((((scheduledStrike start 131072 116537 89345 p116537.val) ||| ((scheduledStrike start 131072 116539 73808 p116539.val) ||| (scheduledStrike start 131072 116549 112664 p116549.val))) ||| ((scheduledStrike start 131072 116579 112693 p116579.val) ||| ((scheduledStrike start 131072 116593 27205 p116593.val) ||| (scheduledStrike start 131072 116639 112751 p116639.val)))) ||| (((scheduledStrike start 131072 116657 89437 p116657.val) ||| ((scheduledStrike start 131072 116663 66109 p116663.val) ||| (scheduledStrike start 131072 116681 42783 p116681.val))) ||| ((scheduledStrike start 131072 116687 89460 p116687.val) ||| ((scheduledStrike start 131072 116689 73903 p116689.val) ||| (scheduledStrike start 131072 116707 50573 p116707.val)))))) ||| (((((scheduledStrike start 131072 116719 73922 p116719.val) ||| ((scheduledStrike start 131072 116731 3891 p116731.val) ||| (scheduledStrike start 131072 116741 42805 p116741.val))) ||| ((scheduledStrike start 131072 116747 89506 p116747.val) ||| ((scheduledStrike start 131072 116789 112896 p116789.val) ||| (scheduledStrike start 131072 116791 3893 p116791.val)))) ||| (((scheduledStrike start 131072 116797 50612 p116797.val) ||| ((scheduledStrike start 131072 116803 27254 p116803.val) ||| (scheduledStrike start 131072 116819 112925 p116819.val))) ||| ((scheduledStrike start 131072 116827 50625 p116827.val) ||| ((scheduledStrike start 131072 116833 27261 p116833.val) ||| (scheduledStrike start 131072 116849 112954 p116849.val))))) ||| ((((scheduledStrike start 131072 116867 89598 p116867.val) ||| ((scheduledStrike start 131072 116881 3896 p116881.val) ||| (scheduledStrike start 131072 116903 66245 p116903.val))) ||| ((scheduledStrike start 131072 116911 3897 p116911.val) ||| ((scheduledStrike start 131072 116923 27282 p116923.val) ||| (scheduledStrike start 131072 116927 89644 p116927.val)))) ||| (((scheduledStrike start 131072 116929 74055 p116929.val) ||| ((scheduledStrike start 131072 116933 66262 p116933.val) ||| (scheduledStrike start 131072 116953 27289 p116953.val))) ||| ((scheduledStrike start 131072 116959 74074 p116959.val) ||| ((scheduledStrike start 131072 116969 113070 p116969.val) ||| (scheduledStrike start 131072 116981 42893 p116981.val)))))))) ||| (((((((scheduledStrike start 131072 116989 74093 p116989.val) ||| ((scheduledStrike start 131072 116993 66296 p116993.val) ||| (scheduledStrike start 131072 117017 89713 p117017.val))) ||| ((scheduledStrike start 131072 117023 66313 p117023.val) ||| ((scheduledStrike start 131072 117037 50716 p117037.val) ||| (scheduledStrike start 131072 117041 42915 p117041.val)))) ||| (((scheduledStrike start 131072 117043 27310 p117043.val) ||| ((scheduledStrike start 131072 117053 66330 p117053.val) ||| (scheduledStrike start 131072 117071 42926 p117071.val))) ||| ((scheduledStrike start 131072 117101 42937 p117101.val) ||| ((scheduledStrike start 131072 117109 74169 p117109.val) ||| (scheduledStrike start 131072 117119 113215 p117119.val))))) ||| ((((scheduledStrike start 131072 117127 50755 p117127.val) ||| ((scheduledStrike start 131072 117133 27331 p117133.val) ||| (scheduledStrike start 131072 117163 27338 p117163.val))) ||| ((scheduledStrike start 131072 117167 89828 p117167.val) ||| ((scheduledStrike start 131072 117191 42970 p117191.val) ||| (scheduledStrike start 131072 117193 27345 p117193.val)))) ||| (((scheduledStrike start 131072 117203 66415 p117203.val) ||| ((scheduledStrike start 131072 117209 113302 p117209.val) ||| (scheduledStrike start 131072 117223 27352 p117223.val))) ||| ((scheduledStrike start 131072 117239 113331 p117239.val) ||| ((scheduledStrike start 131072 117241 3908 p117241.val) ||| (scheduledStrike start 131072 117251 42992 p117251.val)))))) ||| (((((scheduledStrike start 131072 117259 74264 p117259.val) ||| ((scheduledStrike start 131072 117269 113360 p117269.val) ||| (scheduledStrike start 131072 117281 43003 p117281.val))) ||| ((scheduledStrike start 131072 117307 50833 p117307.val) ||| ((scheduledStrike start 131072 117319 74302 p117319.val) ||| (scheduledStrike start 131072 117329 113418 p117329.val)))) ||| (((scheduledStrike start 131072 117331 3911 p117331.val) ||| ((scheduledStrike start 131072 117353 66500 p117353.val) ||| (scheduledStrike start 131072 117361 3912 p117361.val))) ||| ((scheduledStrike start 131072 117371 43036 p117371.val) ||| ((scheduledStrike start 131072 117373 27387 p117373.val) ||| (scheduledStrike start 131072 117389 113476 p117389.val))))) ||| ((((scheduledStrike start 131072 117413 66534 p117413.val) ||| ((scheduledStrike start 131072 117427 50885 p117427.val) ||| (scheduledStrike start 131072 117431 43058 p117431.val))) ||| ((scheduledStrike start 131072 117437 90035 p117437.val) ||| ((scheduledStrike start 131072 117443 66551 p117443.val) ||| (scheduledStrike start 131072 117497 90081 p117497.val)))) ||| (((scheduledStrike start 131072 117499 74416 p117499.val) ||| ((scheduledStrike start 131072 117503 66585 p117503.val) ||| (scheduledStrike start 131072 117511 3917 p117511.val))) ||| ((scheduledStrike start 131072 117517 50924 p117517.val) ||| ((scheduledStrike start 131072 117529 74435 p117529.val) ||| (scheduledStrike start 131072 117539 113621 p117539.val))))))) ||| ((((((scheduledStrike start 131072 117541 3918 p117541.val) ||| ((scheduledStrike start 131072 117563 66619 p117563.val) ||| (scheduledStrike start 131072 117571 3919 p117571.val))) ||| ((scheduledStrike start 131072 117577 50950 p117577.val) ||| ((scheduledStrike start 131072 117617 90173 p117617.val) ||| (scheduledStrike start 131072 117619 74492 p117619.val)))) ||| (((scheduledStrike start 131072 117643 27450 p117643.val) ||| ((scheduledStrike start 131072 117659 113737 p117659.val) ||| (scheduledStrike start 131072 117671 43146 p117671.val))) ||| ((scheduledStrike start 131072 117673 27457 p117673.val) ||| ((scheduledStrike start 131072 117679 74530 p117679.val) ||| (scheduledStrike start 131072 117701 43157 p117701.val))))) ||| ((((scheduledStrike start 131072 117703 27464 p117703.val) ||| ((scheduledStrike start 131072 117709 74549 p117709.val) ||| (scheduledStrike start 131072 117721 3924 p117721.val))) ||| ((scheduledStrike start 131072 117727 51015 p117727.val) ||| ((scheduledStrike start 131072 117731 43168 p117731.val) ||| (scheduledStrike start 131072 117751 3925 p117751.val)))) ||| (((scheduledStrike start 131072 117757 51028 p117757.val) ||| ((scheduledStrike start 131072 117763 27478 p117763.val) ||| (scheduledStrike start 131072 117773 66738 p117773.val))) ||| ((scheduledStrike start 131072 117779 113853 p117779.val) ||| ((scheduledStrike start 131072 117787 51041 p117787.val) ||| (scheduledStrike start 131072 117797 90311 p117797.val)))))) ||| (((((scheduledStrike start 131072 117809 113882 p117809.val) ||| ((scheduledStrike start 131072 117811 3927 p117811.val) ||| (scheduledStrike start 131072 117833 66772 p117833.val))) ||| ((scheduledStrike start 131072 117839 113911 p117839.val) ||| ((scheduledStrike start 131072 117841 3928 p117841.val) ||| (scheduledStrike start 131072 117851 43212 p117851.val)))) ||| (((scheduledStrike start 131072 117877 51080 p117877.val) ||| ((scheduledStrike start 131072 117881 43223 p117881.val) ||| (scheduledStrike start 131072 117883 27506 p117883.val))) ||| ((scheduledStrike start 131072 117889 74663 p117889.val) ||| ((scheduledStrike start 131072 117899 113969 p117899.val) ||| (scheduledStrike start 131072 117911 43234 p117911.val))))) ||| ((((scheduledStrike start 131072 117917 90403 p117917.val) ||| ((scheduledStrike start 131072 117937 51106 p117937.val) ||| (scheduledStrike start 131072 117959 114027 p117959.val))) ||| ((scheduledStrike start 131072 117973 27527 p117973.val) ||| ((scheduledStrike start 131072 117977 90449 p117977.val) ||| (scheduledStrike start 131072 117979 74720 p117979.val)))) ||| (((scheduledStrike start 131072 117989 114056 p117989.val) ||| ((scheduledStrike start 131072 117991 3933 p117991.val) ||| (scheduledStrike start 131072 118033 27541 p118033.val))) ||| ((scheduledStrike start 131072 118037 90495 p118037.val) ||| ((scheduledStrike start 131072 118043 66891 p118043.val) ||| (scheduledStrike start 131072 118051 3935 p118051.val))))))))))
end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal
private def p122503 : Checked (periodPattern 131072 122503) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122509 : Checked (periodPattern 131072 122509) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122527 : Checked (periodPattern 131072 122527) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122533 : Checked (periodPattern 131072 122533) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122557 : Checked (periodPattern 131072 122557) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122561 : Checked (periodPattern 131072 122561) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122579 : Checked (periodPattern 131072 122579) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122597 : Checked (periodPattern 131072 122597) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122599 : Checked (periodPattern 131072 122599) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122609 : Checked (periodPattern 131072 122609) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122611 : Checked (periodPattern 131072 122611) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122651 : Checked (periodPattern 131072 122651) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122653 : Checked (periodPattern 131072 122653) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122663 : Checked (periodPattern 131072 122663) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122693 : Checked (periodPattern 131072 122693) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122701 : Checked (periodPattern 131072 122701) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122719 : Checked (periodPattern 131072 122719) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122741 : Checked (periodPattern 131072 122741) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122743 : Checked (periodPattern 131072 122743) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122753 : Checked (periodPattern 131072 122753) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122761 : Checked (periodPattern 131072 122761) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122777 : Checked (periodPattern 131072 122777) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122789 : Checked (periodPattern 131072 122789) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122819 : Checked (periodPattern 131072 122819) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122827 : Checked (periodPattern 131072 122827) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122833 : Checked (periodPattern 131072 122833) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122839 : Checked (periodPattern 131072 122839) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122849 : Checked (periodPattern 131072 122849) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122861 : Checked (periodPattern 131072 122861) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122867 : Checked (periodPattern 131072 122867) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122869 : Checked (periodPattern 131072 122869) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122887 : Checked (periodPattern 131072 122887) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122891 : Checked (periodPattern 131072 122891) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122921 : Checked (periodPattern 131072 122921) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122929 : Checked (periodPattern 131072 122929) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122939 : Checked (periodPattern 131072 122939) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122953 : Checked (periodPattern 131072 122953) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122957 : Checked (periodPattern 131072 122957) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122963 : Checked (periodPattern 131072 122963) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p122971 : Checked (periodPattern 131072 122971) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123001 : Checked (periodPattern 131072 123001) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123007 : Checked (periodPattern 131072 123007) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123017 : Checked (periodPattern 131072 123017) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123031 : Checked (periodPattern 131072 123031) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123049 : Checked (periodPattern 131072 123049) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123059 : Checked (periodPattern 131072 123059) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123077 : Checked (periodPattern 131072 123077) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123083 : Checked (periodPattern 131072 123083) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123091 : Checked (periodPattern 131072 123091) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123113 : Checked (periodPattern 131072 123113) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123121 : Checked (periodPattern 131072 123121) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123127 : Checked (periodPattern 131072 123127) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123143 : Checked (periodPattern 131072 123143) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123169 : Checked (periodPattern 131072 123169) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123191 : Checked (periodPattern 131072 123191) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123203 : Checked (periodPattern 131072 123203) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123209 : Checked (periodPattern 131072 123209) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123217 : Checked (periodPattern 131072 123217) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123229 : Checked (periodPattern 131072 123229) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123239 : Checked (periodPattern 131072 123239) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123259 : Checked (periodPattern 131072 123259) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123269 : Checked (periodPattern 131072 123269) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123289 : Checked (periodPattern 131072 123289) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123307 : Checked (periodPattern 131072 123307) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123311 : Checked (periodPattern 131072 123311) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123323 : Checked (periodPattern 131072 123323) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123341 : Checked (periodPattern 131072 123341) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123373 : Checked (periodPattern 131072 123373) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123377 : Checked (periodPattern 131072 123377) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123379 : Checked (periodPattern 131072 123379) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123397 : Checked (periodPattern 131072 123397) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123401 : Checked (periodPattern 131072 123401) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123407 : Checked (periodPattern 131072 123407) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123419 : Checked (periodPattern 131072 123419) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123427 : Checked (periodPattern 131072 123427) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123433 : Checked (periodPattern 131072 123433) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123439 : Checked (periodPattern 131072 123439) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123449 : Checked (periodPattern 131072 123449) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123457 : Checked (periodPattern 131072 123457) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123479 : Checked (periodPattern 131072 123479) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123491 : Checked (periodPattern 131072 123491) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123493 : Checked (periodPattern 131072 123493) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123499 : Checked (periodPattern 131072 123499) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123503 : Checked (periodPattern 131072 123503) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123517 : Checked (periodPattern 131072 123517) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123527 : Checked (periodPattern 131072 123527) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123547 : Checked (periodPattern 131072 123547) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123551 : Checked (periodPattern 131072 123551) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123553 : Checked (periodPattern 131072 123553) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123581 : Checked (periodPattern 131072 123581) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123583 : Checked (periodPattern 131072 123583) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123593 : Checked (periodPattern 131072 123593) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123601 : Checked (periodPattern 131072 123601) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123619 : Checked (periodPattern 131072 123619) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123631 : Checked (periodPattern 131072 123631) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123637 : Checked (periodPattern 131072 123637) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123653 : Checked (periodPattern 131072 123653) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123661 : Checked (periodPattern 131072 123661) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123667 : Checked (periodPattern 131072 123667) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123677 : Checked (periodPattern 131072 123677) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123701 : Checked (periodPattern 131072 123701) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123707 : Checked (periodPattern 131072 123707) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123719 : Checked (periodPattern 131072 123719) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123727 : Checked (periodPattern 131072 123727) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123731 : Checked (periodPattern 131072 123731) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123733 : Checked (periodPattern 131072 123733) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123737 : Checked (periodPattern 131072 123737) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123757 : Checked (periodPattern 131072 123757) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123787 : Checked (periodPattern 131072 123787) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123791 : Checked (periodPattern 131072 123791) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123803 : Checked (periodPattern 131072 123803) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123817 : Checked (periodPattern 131072 123817) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123821 : Checked (periodPattern 131072 123821) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123829 : Checked (periodPattern 131072 123829) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123833 : Checked (periodPattern 131072 123833) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123853 : Checked (periodPattern 131072 123853) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123863 : Checked (periodPattern 131072 123863) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123887 : Checked (periodPattern 131072 123887) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123911 : Checked (periodPattern 131072 123911) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123923 : Checked (periodPattern 131072 123923) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123931 : Checked (periodPattern 131072 123931) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123941 : Checked (periodPattern 131072 123941) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123953 : Checked (periodPattern 131072 123953) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123973 : Checked (periodPattern 131072 123973) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123979 : Checked (periodPattern 131072 123979) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123983 : Checked (periodPattern 131072 123983) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123989 : Checked (periodPattern 131072 123989) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p123997 : Checked (periodPattern 131072 123997) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124001 : Checked (periodPattern 131072 124001) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124021 : Checked (periodPattern 131072 124021) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124067 : Checked (periodPattern 131072 124067) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124087 : Checked (periodPattern 131072 124087) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124097 : Checked (periodPattern 131072 124097) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124121 : Checked (periodPattern 131072 124121) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124123 : Checked (periodPattern 131072 124123) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124133 : Checked (periodPattern 131072 124133) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124139 : Checked (periodPattern 131072 124139) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124147 : Checked (periodPattern 131072 124147) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124153 : Checked (periodPattern 131072 124153) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124171 : Checked (periodPattern 131072 124171) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124181 : Checked (periodPattern 131072 124181) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124183 : Checked (periodPattern 131072 124183) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124193 : Checked (periodPattern 131072 124193) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124199 : Checked (periodPattern 131072 124199) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124213 : Checked (periodPattern 131072 124213) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124231 : Checked (periodPattern 131072 124231) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124247 : Checked (periodPattern 131072 124247) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124249 : Checked (periodPattern 131072 124249) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124277 : Checked (periodPattern 131072 124277) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124291 : Checked (periodPattern 131072 124291) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124297 : Checked (periodPattern 131072 124297) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124301 : Checked (periodPattern 131072 124301) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124303 : Checked (periodPattern 131072 124303) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124309 : Checked (periodPattern 131072 124309) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124337 : Checked (periodPattern 131072 124337) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124339 : Checked (periodPattern 131072 124339) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124343 : Checked (periodPattern 131072 124343) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124349 : Checked (periodPattern 131072 124349) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124351 : Checked (periodPattern 131072 124351) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124363 : Checked (periodPattern 131072 124363) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124367 : Checked (periodPattern 131072 124367) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124427 : Checked (periodPattern 131072 124427) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124429 : Checked (periodPattern 131072 124429) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124433 : Checked (periodPattern 131072 124433) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124447 : Checked (periodPattern 131072 124447) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124459 : Checked (periodPattern 131072 124459) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124471 : Checked (periodPattern 131072 124471) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124477 : Checked (periodPattern 131072 124477) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124489 : Checked (periodPattern 131072 124489) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124493 : Checked (periodPattern 131072 124493) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124513 : Checked (periodPattern 131072 124513) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124529 : Checked (periodPattern 131072 124529) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124541 : Checked (periodPattern 131072 124541) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124543 : Checked (periodPattern 131072 124543) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124561 : Checked (periodPattern 131072 124561) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124567 : Checked (periodPattern 131072 124567) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124577 : Checked (periodPattern 131072 124577) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124601 : Checked (periodPattern 131072 124601) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124633 : Checked (periodPattern 131072 124633) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124643 : Checked (periodPattern 131072 124643) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124669 : Checked (periodPattern 131072 124669) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124673 : Checked (periodPattern 131072 124673) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124679 : Checked (periodPattern 131072 124679) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124693 : Checked (periodPattern 131072 124693) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124699 : Checked (periodPattern 131072 124699) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124703 : Checked (periodPattern 131072 124703) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124717 : Checked (periodPattern 131072 124717) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124721 : Checked (periodPattern 131072 124721) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124739 : Checked (periodPattern 131072 124739) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124753 : Checked (periodPattern 131072 124753) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124759 : Checked (periodPattern 131072 124759) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124769 : Checked (periodPattern 131072 124769) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124771 : Checked (periodPattern 131072 124771) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124777 : Checked (periodPattern 131072 124777) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124781 : Checked (periodPattern 131072 124781) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124783 : Checked (periodPattern 131072 124783) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124793 : Checked (periodPattern 131072 124793) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124799 : Checked (periodPattern 131072 124799) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124819 : Checked (periodPattern 131072 124819) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124823 : Checked (periodPattern 131072 124823) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124847 : Checked (periodPattern 131072 124847) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124853 : Checked (periodPattern 131072 124853) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124897 : Checked (periodPattern 131072 124897) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124907 : Checked (periodPattern 131072 124907) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124909 : Checked (periodPattern 131072 124909) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124919 : Checked (periodPattern 131072 124919) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124951 : Checked (periodPattern 131072 124951) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124979 : Checked (periodPattern 131072 124979) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124981 : Checked (periodPattern 131072 124981) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124987 : Checked (periodPattern 131072 124987) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p124991 : Checked (periodPattern 131072 124991) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125003 : Checked (periodPattern 131072 125003) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125017 : Checked (periodPattern 131072 125017) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125029 : Checked (periodPattern 131072 125029) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125053 : Checked (periodPattern 131072 125053) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125063 : Checked (periodPattern 131072 125063) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125093 : Checked (periodPattern 131072 125093) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125101 : Checked (periodPattern 131072 125101) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125107 : Checked (periodPattern 131072 125107) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125113 : Checked (periodPattern 131072 125113) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125117 : Checked (periodPattern 131072 125117) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125119 : Checked (periodPattern 131072 125119) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125131 : Checked (periodPattern 131072 125131) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125141 : Checked (periodPattern 131072 125141) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125149 : Checked (periodPattern 131072 125149) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125183 : Checked (periodPattern 131072 125183) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125197 : Checked (periodPattern 131072 125197) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125201 : Checked (periodPattern 131072 125201) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125207 : Checked (periodPattern 131072 125207) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125219 : Checked (periodPattern 131072 125219) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125221 : Checked (periodPattern 131072 125221) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125231 : Checked (periodPattern 131072 125231) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125243 : Checked (periodPattern 131072 125243) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125261 : Checked (periodPattern 131072 125261) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125269 : Checked (periodPattern 131072 125269) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125287 : Checked (periodPattern 131072 125287) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125299 : Checked (periodPattern 131072 125299) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125303 : Checked (periodPattern 131072 125303) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125311 : Checked (periodPattern 131072 125311) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125329 : Checked (periodPattern 131072 125329) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125339 : Checked (periodPattern 131072 125339) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125353 : Checked (periodPattern 131072 125353) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125371 : Checked (periodPattern 131072 125371) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125383 : Checked (periodPattern 131072 125383) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125387 : Checked (periodPattern 131072 125387) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125399 : Checked (periodPattern 131072 125399) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125407 : Checked (periodPattern 131072 125407) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125423 : Checked (periodPattern 131072 125423) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125429 : Checked (periodPattern 131072 125429) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125441 : Checked (periodPattern 131072 125441) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125453 : Checked (periodPattern 131072 125453) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
private def p125471 : Checked (periodPattern 131072 125471) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf
def group30 (start : Nat) : Nat :=
  ((((((((scheduledStrike start 131072 122503 28584 p122503.val) ||| ((scheduledStrike start 131072 122509 77589 p122509.val) ||| (scheduledStrike start 131072 122527 53095 p122527.val))) ||| (((scheduledStrike start 131072 122533 28591 p122533.val) ||| (scheduledStrike start 131072 122557 53108 p122557.val)) ||| ((scheduledStrike start 131072 122561 44939 p122561.val) ||| (scheduledStrike start 131072 122579 118493 p122579.val)))) ||| ((((scheduledStrike start 131072 122597 93991 p122597.val) ||| (scheduledStrike start 131072 122599 77646 p122599.val)) ||| ((scheduledStrike start 131072 122609 118522 p122609.val) ||| (scheduledStrike start 131072 122611 4087 p122611.val))) ||| (((scheduledStrike start 131072 122651 44972 p122651.val) ||| (scheduledStrike start 131072 122653 28619 p122653.val)) ||| ((scheduledStrike start 131072 122663 69509 p122663.val) ||| (scheduledStrike start 131072 122693 69526 p122693.val))))) ||| (((((scheduledStrike start 131072 122701 4090 p122701.val) ||| (scheduledStrike start 131072 122719 77722 p122719.val)) ||| ((scheduledStrike start 131072 122741 45005 p122741.val) ||| (scheduledStrike start 131072 122743 28640 p122743.val))) ||| (((scheduledStrike start 131072 122753 69560 p122753.val) ||| (scheduledStrike start 131072 122761 4092 p122761.val)) ||| ((scheduledStrike start 131072 122777 94129 p122777.val) ||| (scheduledStrike start 131072 122789 118696 p122789.val)))) ||| ((((scheduledStrike start 131072 122819 118725 p122819.val) ||| (scheduledStrike start 131072 122827 53225 p122827.val)) ||| ((scheduledStrike start 131072 122833 28661 p122833.val) ||| (scheduledStrike start 131072 122839 77798 p122839.val))) ||| (((scheduledStrike start 131072 122849 118754 p122849.val) ||| (scheduledStrike start 131072 122861 45049 p122861.val)) ||| ((scheduledStrike start 131072 122867 94198 p122867.val) ||| (scheduledStrike start 131072 122869 77817 p122869.val)))))) ||| ((((((scheduledStrike start 131072 122887 53251 p122887.val) ||| (scheduledStrike start 131072 122891 45060 p122891.val)) ||| ((scheduledStrike start 131072 122921 45071 p122921.val) ||| (scheduledStrike start 131072 122929 77855 p122929.val))) ||| (((scheduledStrike start 131072 122939 118841 p122939.val) ||| (scheduledStrike start 131072 122953 28689 p122953.val)) ||| ((scheduledStrike start 131072 122957 94267 p122957.val) ||| (scheduledStrike start 131072 122963 69679 p122963.val)))) ||| ((((scheduledStrike start 131072 122971 4099 p122971.val) ||| (scheduledStrike start 131072 123001 4100 p123001.val)) ||| ((scheduledStrike start 131072 123007 53303 p123007.val) ||| (scheduledStrike start 131072 123017 94313 p123017.val))) ||| (((scheduledStrike start 131072 123031 4101 p123031.val) ||| (scheduledStrike start 131072 123049 77931 p123049.val)) ||| ((scheduledStrike start 131072 123059 118957 p123059.val) ||| (scheduledStrike start 131072 123077 94359 p123077.val))))) ||| (((((scheduledStrike start 131072 123083 69747 p123083.val) ||| (scheduledStrike start 131072 123091 4103 p123091.val)) ||| ((scheduledStrike start 131072 123113 69764 p123113.val) ||| (scheduledStrike start 131072 123121 4104 p123121.val))) ||| (((scheduledStrike start 131072 123127 53355 p123127.val) ||| (scheduledStrike start 131072 123143 69781 p123143.val)) ||| ((scheduledStrike start 131072 123169 78007 p123169.val) ||| (scheduledStrike start 131072 123191 45170 p123191.val)))) ||| ((((scheduledStrike start 131072 123203 69815 p123203.val) ||| (scheduledStrike start 131072 123209 119102 p123209.val)) ||| ((scheduledStrike start 131072 123217 53394 p123217.val) ||| (scheduledStrike start 131072 123229 78045 p123229.val))) ||| (((scheduledStrike start 131072 123239 119131 p123239.val) ||| (scheduledStrike start 131072 123259 78064 p123259.val)) ||| ((scheduledStrike start 131072 123269 119160 p123269.val) ||| (scheduledStrike start 131072 123289 78083 p123289.val))))))) ||| ((((((scheduledStrike start 131072 123307 53433 p123307.val) ||| ((scheduledStrike start 131072 123311 45214 p123311.val) ||| (scheduledStrike start 131072 123323 69883 p123323.val))) ||| (((scheduledStrike start 131072 123341 45225 p123341.val) ||| (scheduledStrike start 131072 123373 28787 p123373.val)) ||| ((scheduledStrike start 131072 123377 94589 p123377.val) ||| (scheduledStrike start 131072 123379 78140 p123379.val)))) ||| ((((scheduledStrike start 131072 123397 53472 p123397.val) ||| (scheduledStrike start 131072 123401 45247 p123401.val)) ||| ((scheduledStrike start 131072 123407 94612 p123407.val) ||| (scheduledStrike start 131072 123419 119305 p123419.val))) ||| (((scheduledStrike start 131072 123427 53485 p123427.val) ||| (scheduledStrike start 131072 123433 28801 p123433.val)) ||| ((scheduledStrike start 131072 123439 78178 p123439.val) ||| (scheduledStrike start 131072 123449 119334 p123449.val))))) ||| (((((scheduledStrike start 131072 123457 53498 p123457.val) ||| (scheduledStrike start 131072 123479 119363 p123479.val)) ||| ((scheduledStrike start 131072 123491 45280 p123491.val) ||| (scheduledStrike start 131072 123493 28815 p123493.val))) ||| (((scheduledStrike start 131072 123499 78216 p123499.val) ||| (scheduledStrike start 131072 123503 69985 p123503.val)) ||| ((scheduledStrike start 131072 123517 53524 p123517.val) ||| (scheduledStrike start 131072 123527 94704 p123527.val)))) ||| ((((scheduledStrike start 131072 123547 53537 p123547.val) ||| (scheduledStrike start 131072 123551 45302 p123551.val)) ||| ((scheduledStrike start 131072 123553 28829 p123553.val) ||| (scheduledStrike start 131072 123581 45313 p123581.val))) ||| (((scheduledStrike start 131072 123583 28836 p123583.val) ||| (scheduledStrike start 131072 123593 70036 p123593.val)) ||| ((scheduledStrike start 131072 123601 4120 p123601.val) ||| (scheduledStrike start 131072 123619 78292 p123619.val)))))) ||| ((((((scheduledStrike start 131072 123631 4121 p123631.val) ||| (scheduledStrike start 131072 123637 53576 p123637.val)) ||| ((scheduledStrike start 131072 123653 70070 p123653.val) ||| (scheduledStrike start 131072 123661 4122 p123661.val))) ||| (((scheduledStrike start 131072 123667 53589 p123667.val) ||| (scheduledStrike start 131072 123677 94819 p123677.val)) ||| ((scheduledStrike start 131072 123701 45357 p123701.val) ||| (scheduledStrike start 131072 123707 94842 p123707.val)))) ||| ((((scheduledStrike start 131072 123719 119595 p123719.val) ||| (scheduledStrike start 131072 123727 53615 p123727.val)) ||| ((scheduledStrike start 131072 123731 45368 p123731.val) ||| (scheduledStrike start 131072 123733 28871 p123733.val))) ||| (((scheduledStrike start 131072 123737 94865 p123737.val) ||| (scheduledStrike start 131072 123757 53628 p123757.val)) ||| ((scheduledStrike start 131072 123787 53641 p123787.val) ||| (scheduledStrike start 131072 123791 45390 p123791.val))))) ||| (((((scheduledStrike start 131072 123803 70155 p123803.val) ||| (scheduledStrike start 131072 123817 53654 p123817.val)) ||| ((scheduledStrike start 131072 123821 45401 p123821.val) ||| (scheduledStrike start 131072 123829 78425 p123829.val))) ||| (((scheduledStrike start 131072 123833 70172 p123833.val) ||| (scheduledStrike start 131072 123853 28899 p123853.val)) ||| ((scheduledStrike start 131072 123863 70189 p123863.val) ||| (scheduledStrike start 131072 123887 94980 p123887.val)))) ||| ((((scheduledStrike start 131072 123911 45434 p123911.val) ||| (scheduledStrike start 131072 123923 70223 p123923.val)) ||| ((scheduledStrike start 131072 123931 4131 p123931.val) ||| (scheduledStrike start 131072 123941 45445 p123941.val))) ||| (((scheduledStrike start 131072 123953 70240 p123953.val) ||| (scheduledStrike start 131072 123973 28927 p123973.val)) ||| ((scheduledStrike start 131072 123979 78520 p123979.val) ||| (scheduledStrike start 131072 123983 70257 p123983.val)))))))) ||| (((((((scheduledStrike start 131072 123989 119856 p123989.val) ||| ((scheduledStrike start 131072 123997 53732 p123997.val) ||| (scheduledStrike start 131072 124001 45467 p124001.val))) ||| (((scheduledStrike start 131072 124021 4134 p124021.val) ||| (scheduledStrike start 131072 124067 95118 p124067.val)) ||| ((scheduledStrike start 131072 124087 53771 p124087.val) ||| (scheduledStrike start 131072 124097 95141 p124097.val)))) ||| ((((scheduledStrike start 131072 124121 45511 p124121.val) ||| (scheduledStrike start 131072 124123 28962 p124123.val)) ||| ((scheduledStrike start 131072 124133 70342 p124133.val) ||| (scheduledStrike start 131072 124139 120001 p124139.val))) ||| (((scheduledStrike start 131072 124147 53797 p124147.val) ||| (scheduledStrike start 131072 124153 28969 p124153.val)) ||| ((scheduledStrike start 131072 124171 4139 p124171.val) ||| (scheduledStrike start 131072 124181 45533 p124181.val))))) ||| (((((scheduledStrike start 131072 124183 28976 p124183.val) ||| (scheduledStrike start 131072 124193 70376 p124193.val)) ||| ((scheduledStrike start 131072 124199 120059 p124199.val) ||| (scheduledStrike start 131072 124213 28983 p124213.val))) ||| (((scheduledStrike start 131072 124231 4141 p124231.val) ||| (scheduledStrike start 131072 124247 95256 p124247.val)) ||| ((scheduledStrike start 131072 124249 78691 p124249.val) ||| (scheduledStrike start 131072 124277 95279 p124277.val)))) ||| ((((scheduledStrike start 131072 124291 4143 p124291.val) ||| (scheduledStrike start 131072 124297 53862 p124297.val)) ||| ((scheduledStrike start 131072 124301 45577 p124301.val) ||| (scheduledStrike start 131072 124303 29004 p124303.val))) ||| (((scheduledStrike start 131072 124309 78729 p124309.val) ||| (scheduledStrike start 131072 124337 95325 p124337.val)) ||| ((scheduledStrike start 131072 124339 78748 p124339.val) ||| (scheduledStrike start 131072 124343 70461 p124343.val)))))) ||| ((((((scheduledStrike start 131072 124349 120204 p124349.val) ||| (scheduledStrike start 131072 124351 4145 p124351.val)) ||| ((scheduledStrike start 131072 124363 29018 p124363.val) ||| (scheduledStrike start 131072 124367 95348 p124367.val))) ||| (((scheduledStrike start 131072 124427 95394 p124427.val) ||| (scheduledStrike start 131072 124429 78805 p124429.val)) ||| ((scheduledStrike start 131072 124433 70512 p124433.val) ||| (scheduledStrike start 131072 124447 53927 p124447.val)))) ||| ((((scheduledStrike start 131072 124459 78824 p124459.val) ||| (scheduledStrike start 131072 124471 4149 p124471.val)) ||| ((scheduledStrike start 131072 124477 53940 p124477.val) ||| (scheduledStrike start 131072 124489 78843 p124489.val))) ||| (((scheduledStrike start 131072 124493 70546 p124493.val) ||| (scheduledStrike start 131072 124513 29053 p124513.val)) ||| ((scheduledStrike start 131072 124529 120378 p124529.val) ||| (scheduledStrike start 131072 124541 45665 p124541.val))))) ||| (((((scheduledStrike start 131072 124543 29060 p124543.val) ||| (scheduledStrike start 131072 124561 4152 p124561.val)) ||| ((scheduledStrike start 131072 124567 53979 p124567.val) ||| (scheduledStrike start 131072 124577 95509 p124577.val))) ||| (((scheduledStrike start 131072 124601 45687 p124601.val) ||| (scheduledStrike start 131072 124633 29081 p124633.val)) ||| ((scheduledStrike start 131072 124643 70631 p124643.val) ||| (scheduledStrike start 131072 124669 78957 p124669.val)))) ||| ((((scheduledStrike start 131072 124673 70648 p124673.val) ||| (scheduledStrike start 131072 124679 120523 p124679.val)) ||| ((scheduledStrike start 131072 124693 29095 p124693.val) ||| (scheduledStrike start 131072 124699 78976 p124699.val))) ||| (((scheduledStrike start 131072 124703 70665 p124703.val) ||| (scheduledStrike start 131072 124717 54044 p124717.val)) ||| ((scheduledStrike start 131072 124721 45731 p124721.val) ||| (scheduledStrike start 131072 124739 120581 p124739.val))))))) ||| ((((((scheduledStrike start 131072 124753 29109 p124753.val) ||| ((scheduledStrike start 131072 124759 79014 p124759.val) ||| (scheduledStrike start 131072 124769 120610 p124769.val))) ||| (((scheduledStrike start 131072 124771 4159 p124771.val) ||| (scheduledStrike start 131072 124777 54070 p124777.val)) ||| ((scheduledStrike start 131072 124781 45753 p124781.val) ||| (scheduledStrike start 131072 124783 29116 p124783.val)))) ||| ((((scheduledStrike start 131072 124793 70716 p124793.val) ||| (scheduledStrike start 131072 124799 120639 p124799.val)) ||| ((scheduledStrike start 131072 124819 79052 p124819.val) ||| (scheduledStrike start 131072 124823 70733 p124823.val))) ||| (((scheduledStrike start 131072 124847 95716 p124847.val) ||| (scheduledStrike start 131072 124853 70750 p124853.val)) ||| ((scheduledStrike start 131072 124897 54122 p124897.val) ||| (scheduledStrike start 131072 124907 95762 p124907.val))))) ||| (((((scheduledStrike start 131072 124909 79109 p124909.val) ||| (scheduledStrike start 131072 124919 120755 p124919.val)) ||| ((scheduledStrike start 131072 124951 4165 p124951.val) ||| (scheduledStrike start 131072 124979 120813 p124979.val))) ||| (((scheduledStrike start 131072 124981 4166 p124981.val) ||| (scheduledStrike start 131072 124987 54161 p124987.val)) ||| ((scheduledStrike start 131072 124991 45830 p124991.val) ||| (scheduledStrike start 131072 125003 70835 p125003.val)))) ||| ((((scheduledStrike start 131072 125017 54174 p125017.val) ||| (scheduledStrike start 131072 125029 79185 p125029.val)) ||| ((scheduledStrike start 131072 125053 29179 p125053.val) ||| (scheduledStrike start 131072 125063 70869 p125063.val))) ||| (((scheduledStrike start 131072 125093 70886 p125093.val) ||| (scheduledStrike start 131072 125101 4170 p125101.val)) ||| ((scheduledStrike start 131072 125107 54213 p125107.val) ||| (scheduledStrike start 131072 125113 29193 p125113.val)))))) ||| ((((((scheduledStrike start 131072 125117 95923 p125117.val) ||| (scheduledStrike start 131072 125119 79242 p125119.val)) ||| ((scheduledStrike start 131072 125131 4171 p125131.val) ||| (scheduledStrike start 131072 125141 45885 p125141.val))) ||| (((scheduledStrike start 131072 125149 79261 p125149.val) ||| (scheduledStrike start 131072 125183 70937 p125183.val)) ||| ((scheduledStrike start 131072 125197 54252 p125197.val) ||| (scheduledStrike start 131072 125201 45907 p125201.val)))) ||| ((((scheduledStrike start 131072 125207 95992 p125207.val) ||| (scheduledStrike start 131072 125219 121045 p125219.val)) ||| ((scheduledStrike start 131072 125221 4174 p125221.val) ||| (scheduledStrike start 131072 125231 45918 p125231.val))) ||| (((scheduledStrike start 131072 125243 70971 p125243.val) ||| (scheduledStrike start 131072 125261 45929 p125261.val)) ||| ((scheduledStrike start 131072 125269 79337 p125269.val) ||| (scheduledStrike start 131072 125287 54291 p125287.val))))) ||| (((((scheduledStrike start 131072 125299 79356 p125299.val) ||| (scheduledStrike start 131072 125303 71005 p125303.val)) ||| ((scheduledStrike start 131072 125311 4177 p125311.val) ||| (scheduledStrike start 131072 125329 79375 p125329.val))) ||| (((scheduledStrike start 131072 125339 121161 p125339.val) ||| (scheduledStrike start 131072 125353 29249 p125353.val)) ||| ((scheduledStrike start 131072 125371 4179 p125371.val) ||| (scheduledStrike start 131072 125383 29256 p125383.val)))) ||| ((((scheduledStrike start 131072 125387 96130 p125387.val) ||| (scheduledStrike start 131072 125399 121219 p125399.val)) ||| ((scheduledStrike start 131072 125407 54343 p125407.val) ||| (scheduledStrike start 131072 125423 71073 p125423.val))) ||| (((scheduledStrike start 131072 125429 121248 p125429.val) ||| (scheduledStrike start 131072 125441 45995 p125441.val)) ||| ((scheduledStrike start 131072 125453 71090 p125453.val) ||| (scheduledStrike start 131072 125471 46006 p125471.val)))))))))
end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

def progressionProd : Nat → Nat → Nat → Nat
  | 0, _, base => base
  | k+1, step, base => progressionProd k step base * progressionProd k step (base+step*2^k)

def wheelLeaf (r : Nat) : Nat :=
  if r < 2310 && r.gcd 2310 == 1 then progressionProd 14 2310 r else 1

def wheelTree : Nat → Nat → Nat
  | 0, r => wheelLeaf r
  | k+1, r => (wheelTree k r).lcm (wheelTree k (r+2^k))

def wheelMod : Nat := 2310 * wheelTree 12 0

def markedProduct (lane step : Nat) (reverse : Bool) : Nat → Nat → Nat → Nat
  | 0, base, data => if data.testBit 0 then base else 1
  | k+1, base, data =>
    if data = 0 then 1 else
    let half := 2^k
    let width := lane*half
    let next := base+step*half
    markedProduct lane step reverse k (if reverse then next else base) (data &&& ((1 <<< width)-1)) *
      markedProduct lane step reverse k (if reverse then base else next) (data >>> width)

def combineWheel (k r : Nat) (a : Checked (wheelTree k r)) (b : Checked (wheelTree k (r+2^k)))
    (val : Checked (a.val.lcm b.val)) : Checked (wheelTree (k+1) r) :=
  ⟨val.val, by rw [val.property,a.property,b.property]; rfl⟩

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_44 : Checked (wheelTree 6 2816) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_45 : Checked (wheelTree 6 2880) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_46 : Checked (wheelTree 6 2944) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_47 : Checked (wheelTree 6 3008) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_48 : Checked (wheelTree 6 3072) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_49 : Checked (wheelTree 6 3136) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_50 : Checked (wheelTree 6 3200) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_51 : Checked (wheelTree 6 3264) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

end PrimeRelations.SignedBridge.Moment.Terminal
end

section
namespace PrimeRelations.SignedBridge.Moment.Terminal

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_52 : Checked (wheelTree 6 3328) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_53 : Checked (wheelTree 6 3392) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_54 : Checked (wheelTree 6 3456) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
def wl6_55 : Checked (wheelTree 6 3520) := by
  refine ⟨?value, ?valid⟩
  case valid => conv => rhs; whnf

end PrimeRelations.SignedBridge.Moment.Terminal
end
