import Conjectures.Erdos.P556.NineGlue
import Conjectures.Erdos.P556.OddEarlyLarge
import Conjectures.Erdos.P556.OddFiveLong
import Conjectures.Erdos.P556.OddParitySeed
import Conjectures.Erdos.P556.OddPaths
import Conjectures.Erdos.P556.OddProfile
import Conjectures.Erdos.P556.OddSmallCaps
import Conjectures.Erdos.P556.OddSmallJoin
import Conjectures.Erdos.P556.OddTenBound
import Conjectures.Erdos.P556.SevenComplete
-- Adapted from vinnor, proof-ledger, 76eb2acc (MIT). Reorganized for 4.36. See P556.

-- OddEarlyTable
section
namespace Erdos556.OddEarly

open Levels

def thinCost (ℓ : Nat) := if ℓ = 5 then 10 else pairs ℓ - (ℓ-4)

def test (k ℓ n : Nat) (prev p : Nat → Nat) (j P : Nat) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ p n) else
  let m := n-ℓ
  decide (prev n ≤ p n) && decide (ℓ/2 ≤ j) && decide (P + thinCost ℓ ≤ p n) &&
  allTo (site ℓ m j (p n - P - thinCost ℓ)) j &&
  allTo (fun u => decide (p u+j*(m-u) ≤ P) &&
    (decide (ℓ = 5) || decide (pairs ℓ + p u + 2*m ≤ p n + u))) m &&
  (decide (ℓ = 5) || decide (pairs ℓ + p (m-1) + ℓ + m ≤ p n + 1))

def stage (k ℓ : Nat) (prev p slope price : Nat → Nat) :=
  allTo (fun n => test k ℓ n prev p (slope n) (price n)) (8*k+1)

def p8_5 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0

def j8_5 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0

def c8_5 (n : Nat) := ([96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587] : List Nat)[n-17]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok8_5 : stage 8 5 (base 8) p8_5 j8_5 c8_5 = true := by
  decide +kernel

def p8_7 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0

def j8_7 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0

def c8_7 (n : Nat) := ([80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,450,460,473,487,500,515,527,541,556] : List Nat)[n-17]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok8_7 : stage 8 7 p8_5 p8_7 j8_7 c8_7 = true := by
  decide +kernel

def p8_9 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0

def j8_9 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0

def c8_9 (n : Nat) := ([64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,300,310,320,331,341,351,362,373,386,397,409,421,433,450,460,473,487,500,515,527] : List Nat)[n-17]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok8_9 : stage 8 9 p8_7 p8_9 j8_9 c8_9 = true := by
  decide +kernel

def p8_11 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,301,311,321,331,341,351,362,373,386,397,409,421,433,447,460,473,487,500,515,527,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0

def j8_11 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9] : List Nat)[n-17]?.getD 0

def c8_11 (n : Nat) := ([48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,256,264,273,282,291,301,311,321,331,341,351,362,373,386,397,409,421,433,450,460,473,487,500] : List Nat)[n-17]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok8_11 : stage 8 11 p8_9 p8_11 j8_11 c8_11 = true := by
  decide +kernel

def p8_13 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,258,268,278,289,299,309,319,329,340,349,359,370,380,392,404,416,429,442,454,466,478,491,503,515,528,541,556,571,587,600,615,631,648,665] : List Nat)[n]?.getD 0

def j8_13 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0

def c8_13 (n : Nat) := ([32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,200,208,216,224,232,240,248,258,268,278,289,299,309,319,329,340,349,359,370,380,392,404,423,432,442,454,466,478] : List Nat)[n-17]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok8_13 : stage 8 13 p8_11 p8_13 j8_13 c8_13 = true := by
  decide +kernel

def p8_15 (n : Nat) := ([0,8,16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,201,210,219,228,238,248,258,269,278,289,299,310,320,330,341,352,364,375,386,399,411,424,436,448,461,474,488,499,512,525,539,551,562,573,587,602,617,631,645,660,676] : List Nat)[n]?.getD 0

def j8_15 (n : Nat) := ([8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,9,9,9,9,9,9] : List Nat)[n-17]?.getD 0

def c8_15 (n : Nat) := ([16,24,32,40,48,56,64,72,80,88,96,104,112,120,128,136,144,152,160,168,176,184,192,201,210,219,228,238,248,258,269,278,289,299,310,320,330,341,352,369,378,387,399,411,424,436,448,461,474] : List Nat)[n-17]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok8_15 : stage 8 15 p8_13 p8_15 j8_15 c8_15 = true := by
  decide +kernel

def p9_5 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0

def j9_5 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_5 (n : Nat) := ([126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_5 : stage 9 5 (base 9) p9_5 j9_5 c9_5 = true := by
  decide +kernel

def p9_7 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0

def j9_7 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_7 (n : Nat) := ([108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,570,580,596,610,625,641,653,671,686,702] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_7 : stage 9 7 p9_5 p9_7 j9_7 c9_7 = true := by
  decide +kernel

def p9_9 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0

def j9_9 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_9 (n : Nat) := ([90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,570,580,596,610,625,641,653,671] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_9 : stage 9 9 p9_7 p9_9 j9_9 c9_9 = true := by
  decide +kernel

def p9_11 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0

def j9_11 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_11 (n : Nat) := ([72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,371,382,392,403,414,425,437,448,461,473,485,499,511,525,538,552,570,580,596,610,625,641] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_11 : stage 9 11 p9_9 p9_11 j9_11 c9_11 = true := by
  decide +kernel

def p9_13 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,372,383,395,406,416,427,439,450,461,473,485,499,511,525,538,552,567,580,596,610,625,641,653,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0

def j9_13 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_13 (n : Nat) := ([54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,324,333,342,351,361,372,383,395,406,416,427,439,450,461,473,485,499,511,525,538,552,570,580,596,610] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_13 : stage 9 13 p9_11 p9_13 j9_13 c9_13 = true := by
  decide +kernel

def p9_15 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,326,337,349,360,371,382,393,405,416,427,438,449,461,472,484,496,509,524,537,551,564,577,591,604,618,631,644,658,671,686,702,719,732,751,768,785,804,818] : List Nat)[n]?.getD 0

def j9_15 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_15 (n : Nat) := ([36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,252,261,270,279,288,297,306,315,326,337,349,360,371,382,393,405,416,427,438,449,461,472,484,496,509,530,540,551,564,577,591] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_15 : stage 9 15 p9_13 p9_15 j9_15 c9_15 = true := by
  decide +kernel

def p9_17 (n : Nat) := ([0,9,18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,253,263,273,283,293,304,316,327,338,349,361,372,384,395,406,418,429,442,454,466,479,492,505,520,532,546,560,574,588,602,615,629,643,657,672,685,697,709,724,739,756,770,787,803,820,836] : List Nat)[n]?.getD 0

def j9_17 (n : Nat) := ([9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,9,10,10,10,10,10,10,10,10,10,10,10,10] : List Nat)[n-19]?.getD 0

def c9_17 (n : Nat) := ([18,27,36,45,54,63,72,81,90,99,108,117,126,135,144,153,162,171,180,189,198,207,216,225,234,243,253,263,273,283,293,304,316,327,338,349,361,372,384,395,406,418,429,450,460,470,480,492,505,520,532,546,560,574,588] : List Nat)[n-19]?.getD 0

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok9_17 : stage 9 17 p9_15 p9_17 j9_17 c9_17 = true := by
  decide +kernel

end Erdos556.OddEarly
end

-- OddEarlyCut
section
namespace Erdos556.OddEarly

open Finset Six Levels OddBlock Nine.Gap.Thin

def cutBase (k n : Nat) :=
  max (base k n) (if 8*k-7 < n then k*n*(n-1)/(8*k-8) else 0)

private def testCut (k n : Nat) : Bool :=
  decide (n ≤ 8*k-7) ||
    (decide (cutBase k (n-1)+k ≤ cutBase k n) &&
      allTo (fun i => decide (i < 2) || decide (n ≤ i) ||
        decide (cutBase k i + cutBase k (n+1-i) ≤ cutBase k n)) n &&
      allTo (fun i => decide (i < 2*k+3) ||
        decide (cutBase k (n-i)+(i+2+3*(n-i)) ≤ cutBase k n)) n)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem cert : ∀ i : Fin 3, allTo (testCut (i.val+5)) (8*(i.val+5)+1) = true := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S C : Finset V} {k : Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cutBound (lo : 5 ≤ k) (hi : k ≤ 7)
    (small : #S ≤ 8*k+1) (none : Without G k S) (bip : SmallCap G k S) :
    edges G S ≤ cutBase k #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases big : 8*k-7 < #S
    case neg =>
      have cap : BipCap G k 0 S := fun T sub h =>
        bip T sub ((card_le_card sub).trans (le_of_not_gt big)) h
      exact (noShort lo (by omega) small none cap).2.trans (le_max_left ..)
    by_cases odd : OddIn G S
    case neg =>
      rw [cutBase,if_pos big]
      exact (average lo hi small big bip odd).trans (le_max_right ..)
    have c := cert ⟨k-5,by omega⟩
    change allTo (testCut (k-5+5)) (8*(k-5+5)+1) = true at c
    rw [Nat.sub_add_cancel lo] at c
    have line := extract c small
    simp only [testCut,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true] at line
    obtain ⟨⟨low,cuts⟩,price⟩ := line.resolve_left big.not_ge
    have sub (T) (h : T ⊂ S) : edges G T ≤ cutBase k #T :=
      ih T h ((card_lt_card h).le.trans small) (none.mono h.1) (bip.mono h.1)
    by_cases high : ∀ x ∈ S, k+1 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,h⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      rw [sdiff_singleton_eq_erase,one,sum_singleton,OddPaths.own_drop] at e
      have a := sub _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at a
      omega
    by_cases nc : NoCut G S
    case neg =>
      obtain ⟨A,B,a,b,h,e⟩ := cutSplit nc
      have x := card_lt_card a
      have y := card_lt_card b
      have w := extract cuts x.le
      simp only [show #S+1-#A = #B by omega,Bool.or_eq_true,decide_eq_true_eq] at w
      have u := sub _ a
      have v := sub _ b
      omega
    obtain ⟨C,cs,t,cost⟩ := Erdos556.OddEarly.removeOdd lo odd nc (by omega) high none
    have w := extract price (card_le_card cs)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at w
    have a := sub (S \ C) (strictCard sdiff_subset (by rw [card_sdiff_of_subset cs];omega))
    rw [card_sdiff_of_subset cs] at a
    omega

end Erdos556.OddEarly
end

-- OddEarlyGain
section
namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap

def p5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,90,100,105,110,115,120,130,136,142,148,155,165,173,180,187,199,209,218,226,234,247,257,267] : List Nat)[n]?.getD 0
def p7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,90,100,105,110,115,122,130,136,145,152,159,166,174,183,190,200,209,218,226,235,247,257,267] : List Nat)[n]?.getD 0
def p9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,50,55,60,65,70,75,80,85,91,100,106,112,119,126,133,140,147,155,163,171,179,187,196,204,213,222,231,241,250,259,269] : List Nat)[n]?.getD 0

def profile (l : Nat) := if l=5 then p5 else if l=7 then p7 else p9
def prior (l : Nat) := if l=5 then OddEarly.base 5 else if l=7 then p5 else p7
variable {p H L : Nat → Nat} {l m E A b c t low : Nat}

variable {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  {U S C : Finset V} {a : V → Nat}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem oddRealize {l : Nat} (hl : 5 ≤ l)
    (scarce : edges G U ≤ #U + p (#U - #(level U a (l/2))))
    (cap : ∀ x ∈ U, a x ≤ l)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x + a y ≤ l+1)
    (budget : Budget G U a l) (ih : ∀ T ⊆ U, edges G T ≤ p #T) :
    ∃ b c t low, oddProfile p (fun i => #(level U a i)) (charge G U a)
      l #U (edges G U) (∑ x ∈ U, a x) b c t low := by
  obtain ⟨b,hs,hb,hbig,hrest⟩ : ∃ b : Nat, (b = 1 ∨ (l+1)/2 < b) ∧ b ≤ l ∧
      (b ≠ 1 → ∃ x ∈ U, a x = b ∧ ∀ y ∈ U, y ≠ x → a y ≤ min ((l+1)/2) (l+1-b)) ∧
      (b = 1 → ∀ x ∈ U, a x ≤ (l+1)/2) := by
    by_cases ex : ∃ x ∈ U, (l+1)/2 < a x
    · obtain ⟨x,hx,h⟩ := ex
      refine ⟨a x,Or.inr h,cap _ hx,fun _ => ⟨x,hx,rfl,?_⟩,by omega⟩
      intro y hy ne
      have := pair y hy x hx ne
      apply le_min <;> omega
    · exact ⟨1,Or.inl rfl,by omega,by simp,fun _ x hx =>
        le_of_not_gt fun h => ex ⟨x,hx,h⟩⟩
  let c := min ((l+1)/2) (l+1-b)
  let t := b-c
  have hc : 1 ≤ c := by unfold c; omega
  have hn : 1 ≤ c+t := by omega
  have all : ∀ x ∈ U, a x ≤ c+t := by
    intro x hx
    by_cases he : b = 1
    · have := hrest he x hx; unfold c; omega
    · obtain ⟨y,_,hy,hh⟩ := hbig he
      by_cases heq : x = y
      · subst x; unfold t; omega
      · exact le_trans (hh x hx heq) (Nat.le_add_right ..)
  have tail : ∀ i, c ≤ i → i < c+t → #(level U a i) = 1 := by
    intro i hi hi'
    have he : b ≠ 1 := by unfold t at hi'; omega
    obtain ⟨x,hx,hxa,hother⟩ := hbig he
    have eq : level U a i = {x} := by
      ext y
      simp only [level,mem_filter,mem_singleton]
      constructor
      · intro h
        by_contra ne
        exact not_lt_of_ge (le_trans (hother y h.1 ne) hi) h.2
      · rintro rfl
        exact ⟨hx,by unfold t at hi';omega⟩
    rw [eq,card_singleton]
  have hlow := low_charge G ih a
  refine ⟨b,c,t,if b = 1 then 0 else 1,hs,hb,rfl,rfl,rfl,card_le_card (filter_subset ..),
    fun i => card_le_card (levelSub (Nat.le_succ i)),?_,tail,?_,ih U (Subset.refl _),
    scarce,hlow.1,hlow.2,fun i hi _ => high_charge G ih i hi,?_⟩
  · intro i hi
    split
    · omega
    next he =>
      obtain ⟨x,hx,hxa,_⟩ := hbig he
      have ib : i < b := lt_trans (lt_of_lt_of_le hi (min_le_left _ _)) (hs.resolve_left he)
      exact card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,hxa.symm ▸ ib⟩⟩
  · rw [level_area hn all,tail_area hc tail,add_assoc]
  · unfold Budget at budget
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at budget
    rw [level_measure (d (retained G a) U) hn all] at budget
    unfold charge
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem thinBound (r : Rim G S C l) (hl : 5 ≤ l) (room : l+2 ≤ #S)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T)
    (ok : thin l p #S = true) :
    edges G S ≤ edges G C + (p #S - inner l #S) := by
  have size : #S = l + #(S \ C) := by
    rw [card_sdiff_of_subset r.sub,r.card]
    omega
  obtain ⟨b,c,t,o,u⟩ := oddRealize G hl (r.scarce ih) (fun x _ => r.cap x)
    (pair_cap G r.size r.card r.sub r.cycle r.no) r.budget ih
  rw [size] at ok
  have h := profileBound u hl (by omega) ok
  rw [←size] at h
  rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self r.sub]
  omega

end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap

def heavy (l n : Nat) :=
  let m := n-l
  let p := profile l
  if l=5 then decide (33 < n) || denseTest p 5 10 n
  else decide (pairs l+p (m-1)+l+m ≤ p n+1) &&
    allTo (fun u => decide (pairs l+p u+2*m ≤ p n+u)) m

def line (l n : Nat) :=
  let p := profile l
  decide (prior l n ≤ p n) &&
  if n < 11 then decide (pairs n ≤ p n)
  else decide (inner l n ≤ p n ∧ p (n-1)+5 ≤ p n) && heavy l n && thin l p n

section Tables

def casesAt (n : Nat) := line 5 n && line 7 n && line 9 n

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows0 : allTo casesAt 0 = true := by decide +kernel
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows1 : allTo casesAt 1 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows0⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows2 : allTo casesAt 2 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows1⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows3 : allTo casesAt 3 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows2⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows4 : allTo casesAt 4 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows3⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows5 : allTo casesAt 5 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows4⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows6 : allTo casesAt 6 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows5⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows7 : allTo casesAt 7 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows6⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows8 : allTo casesAt 8 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows7⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows9 : allTo casesAt 9 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows8⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows10 : allTo casesAt 10 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows9⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows11 : allTo casesAt 11 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows10⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows12 : allTo casesAt 12 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows11⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows13 : allTo casesAt 13 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows12⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows14 : allTo casesAt 14 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows13⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows15 : allTo casesAt 15 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows14⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows16 : allTo casesAt 16 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows15⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows17 : allTo casesAt 17 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows16⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows18 : allTo casesAt 18 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows17⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows19 : allTo casesAt 19 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows18⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows20 : allTo casesAt 20 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows19⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows21 : allTo casesAt 21 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows20⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows22 : allTo casesAt 22 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows21⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows23 : allTo casesAt 23 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows22⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows24 : allTo casesAt 24 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows23⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows25 : allTo casesAt 25 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows24⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows26 : allTo casesAt 26 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows25⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows27 : allTo casesAt 27 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows26⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows28 : allTo casesAt 28 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows27⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows29 : allTo casesAt 29 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows28⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows30 : allTo casesAt 30 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows29⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows31 : allTo casesAt 31 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows30⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows32 : allTo casesAt 32 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows31⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows33 : allTo casesAt 33 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows32⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows34 : allTo casesAt 34 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows33⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows35 : allTo casesAt 35 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows34⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows36 : allTo casesAt 36 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows35⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows37 : allTo casesAt 37 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows36⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows38 : allTo casesAt 38 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows37⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows39 : allTo casesAt 39 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows38⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows40 : allTo casesAt 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows39⟩
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rows41 : allTo casesAt 41 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨by decide +kernel, rows40⟩

end Tables
end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels Nine.Gap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rise (r : Rim G S C l) (ord : l=5 ∨ l=7 ∨ l=9)
    (low : 11 ≤ #S) (small : #S ≤ 41) (hd : ∀ x ∈ S, 6 ≤ d G S x)
    (ih : ∀ T ⊆ S \ C, edges G T ≤ profile l #T)
    (pay : inner l #S ≤ profile l #S)
    (hvy : heavy l #S = true) (ok : thin l (profile l) #S = true) :
    edges G S ≤ profile l #S := by
  by_cases sparse : edges G C ≤ inner l #S
  · have := thinBound G r (by omega) (by omega) ih ok
    omega
  by_cases five : l=5
  · subst l
    have small5 : #S ≤ 33 := by
      have u := bound_edges G C
      rw [r.card] at u
      change edges G C ≤ 10 at u
      unfold inner at sparse
      split_ifs at sparse <;> omega
    have dense : 8 ≤ edges G C := by unfold inner at sparse;split_ifs at sparse <;> omega
    obtain ⟨_,cat⟩ := catalogue G r (Or.inl rfl) dense
    apply Catalogue.reduce r (Or.inl rfl) (by omega) small5
      (fun x hx => (show 5 ≤ 6 by decide).trans (hd x hx)) cat ih
    · simpa [heavy,not_lt_of_ge small5] using hvy
    decide
  have dense : pairs l - (l-4) < edges G C := by
    rcases show l=7 ∨ l=9 by omega with rfl|rfl
    · exact Nat.lt_of_not_ge sparse
    · exact Nat.lt_of_not_ge sparse
  simp only [heavy,if_neg five,Bool.and_eq_true,decide_eq_true_eq] at hvy
  have step := near r (by omega) dense ih
  rw [card_sdiff_of_subset r.sub,r.card] at step
  rcases step with p|⟨u,a,b⟩
  · omega
  have := of_decide_eq_true (extract hvy.2 a)
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem data {n : Nat} (ord : l=5 ∨ l=7 ∨ l=9) (small : n ≤ 41) :
    prior l n ≤ profile l n ∧ (n < 11 → pairs n ≤ profile l n) ∧
    (11 ≤ n → inner l n ≤ profile l n ∧ profile l (n-1)+5 ≤ profile l n ∧
      heavy l n = true ∧ thin l (profile l) n = true) := by
  have checked : casesAt n = true := Levels.extract rows41 small
  obtain ⟨ab,c⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ab
  have row : line l n = true := by
    rcases ord with rfl|rfl|rfl
    · exact a
    · exact b
    exact c
  obtain ⟨prior,rem⟩ := Bool.and_eq_true_iff.mp row
  refine ⟨of_decide_eq_true prior,?_,?_⟩
  · intro h
    rw [if_pos h] at rem
    exact of_decide_eq_true rem
  intro h
  rw [if_neg (not_lt_of_ge h)] at rem
  obtain ⟨pair,v⟩ := Bool.and_eq_true_iff.mp rem
  obtain ⟨pos,hvy⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨x,y⟩ := of_decide_eq_true pos
  exact ⟨x,y,hvy,v⟩

def allowance (n : Nat) :=
  max (OddEarly.base 5 n) (if 8*5-7 < n then 5*n*(n-1)/(8*5-8) else 0)
def entry (l : Nat) := if l=5 then allowance else prior l
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem paid : allTo (fun n => decide (allowance n ≤ profile 5 n)) 41 = true := by
  decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lift (ord : l=5 ∨ l=7 ∨ l=9) (small : #S ≤ 41)
    (miss : ¬ Occurs G S (l+2))
    (previous : ∀ T ⊆ S, ¬ Occurs G T l → edges G T ≤ entry l #T) :
    edges G S ≤ profile l #S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    obtain ⟨ok,tiny,many⟩ := data ord small
    by_cases present : Occurs G S l
    case neg =>
      have h := previous _ Subset.rfl present
      unfold entry at h
      split at h
      · subst l
        exact h.trans (of_decide_eq_true (extract paid small))
      exact h.trans ok
    by_cases low : 11 ≤ #S
    case neg => exact (bound_edges G S).trans (tiny (by omega))
    obtain ⟨x1,x2,x3,x4⟩ := many low
    have bound (T : Finset V) (lt : T ⊂ S) : edges G T ≤ profile l #T := by
      apply ih T lt ((card_lt_card lt).le.trans small) _ (fun U ut => previous U (ut.trans lt.1))
      rintro ⟨v,inj,m,a⟩
      exact miss ⟨v,inj,fun i => lt.1 (m i),a⟩
    by_cases high : ∀ x ∈ S, 6 ≤ d G S x
    case neg =>
      push Not at high
      obtain ⟨x,hx,q⟩ := high
      have e := split_edges G (singleton_subset_iff.mpr hx)
      have one : edges G {x}=0 := by simpa [pairs] using bound_edges G {x}
      have de : d G (S.erase x) x ≤ d G S x := card_le_card (filter_subset_filter _ (erase_subset ..))
      rw [sdiff_singleton_eq_erase,one,sum_singleton] at e
      have s := bound _ (erase_ssubset hx)
      rw [card_erase_of_mem hx] at s
      omega
    obtain ⟨v,inj,m,a⟩ := present
    let C := univ.image v
    have s : C ⊆ S := by
      intro z mz
      obtain ⟨i,_,rfl⟩ := mem_image.mp mz;exact m _
    have card : #C=l := by unfold C;rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin]
    have r : Rim G S C l :=
      ⟨by omega,card,s,⟨v,inj,fun i => mem_image_of_mem _ (mem_univ i),a⟩,miss⟩
    apply rise r ord low small high _ x1 x3 x4
    intro T sub
    have lt := card_le_card sub
    rw [card_sdiff_of_subset s,card] at lt
    exact bound T (Nine.Gap.Thin.strictCard (sub.trans sdiff_subset) (by omega))

end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem subNo (h : ¬Occurs G S l) (cs : C ⊆ S) : ¬Occurs G C l := by
  rintro ⟨v,inj,m,a⟩
  exact h ⟨v,inj,fun i => cs (m i),a⟩

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem gap (a : ¬ Occurs G S 5) (b : ¬ Occurs G S 7)
    (c : ¬ Occurs G S 9) (d : ¬ Occurs G S 11) : Without G 5 S := by
  intro q lo hi odd
  rcases show q=5 ∨ q=7 ∨ q=9 ∨ q=11 by omega with rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem base5 (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (nine : ¬ Occurs G S 9) (seven : ¬ Occurs G S 7) (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) :
    edges G S ≤ profile 5 #S := by
  refine lift (S:=S) (G:=G) (l:=5) (Or.inl rfl) small seven ?_
  intro T ts five
  have h := gap five (subNo seven ts) (subNo nine ts) (subNo no ts)
  rw [show entry 5 = allowance by rfl]
  exact init T ts h

end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly.Fifth
open Finset SimpleGraph Six Levels
variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {l : Nat} {S C : Finset V}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eq57 : profile 5 = entry 7 := by
  simp [profile,entry,prior]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem base7 (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (nine : ¬ Occurs G S 9) (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) :
    edges G S ≤ profile 7 #S := by
  have prev (T) (ts : T ⊆ S) (seven : ¬Occurs G T 7) : edges G T ≤ entry 7 #T := by
    have n11 : ¬Occurs G T 11 := by
      rintro ⟨v,inj,m,a⟩
      exact no ⟨v,inj,fun i => ts (m i),a⟩
    have n9 : ¬Occurs G T 9 := by
      rintro ⟨v,inj,m,a⟩
      exact nine ⟨v,inj,fun i => ts (m i),a⟩
    have t := base5 (S:=T) (G:=G) ((card_le_card ts).trans small) n11 n9 seven (fun _ h => init _ (h.trans ts))
    exact le_trans t (le_of_eq (congrFun eq57 #T))
  exact lift (S:=S) (G:=G) (l:=7) (Or.inr (Or.inl rfl)) small nine prev
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eq79 : profile 7 = entry 9 := by simp [profile,entry,prior]
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem eq9 : profile 9 = p9 := by simp [profile]

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem full (small : #S ≤ 41) (no : ¬ Occurs G S 11)
    (init : ∀ T ⊆ S, Without G 5 T → edges G T ≤ allowance #T) : edges G S ≤ p9 #S := by
  have prev (T) (ts : T ⊆ S) (nine : ¬Occurs G T 9) : edges G T ≤ entry 9 #T := by
    have n11 : ¬Occurs G T 11 := by
      rintro ⟨v,inj,m,a⟩
      exact no ⟨v,inj,fun i => ts (m i),a⟩
    have t := base7 (S:=T) (G:=G) ((card_le_card ts).trans small) n11 nine (fun _ h => init _ (h.trans ts))
    exact le_trans t (le_of_eq (congrFun eq79 #T))
  have v := lift (S:=S) (G:=G) (l:=9) (Or.inr (Or.inr rfl)) small no prev
  exact le_trans v (le_of_eq (congrFun eq9 #S))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem cap : allTo (fun n => decide (p9 n ≤ 5*n+64)) 41 = true := by decide +kernel
end Erdos556.OddEarly.Fifth

namespace Erdos556.OddEarly
open Finset SimpleGraph Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fullOfBase {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 41) (no : ¬Occurs G S 11)
    (init : ∀ T ⊆ S, Without G 5 T →
      edges G T ≤ max (base 5 #T) (if 8*5-7 < #T then 5*#T*(#T-1)/(8*5-8) else 0)) :
    edges G S ≤ 5*#S+64 :=
  (Fifth.full small no init).trans (of_decide_eq_true (extract Fifth.cap small))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem five {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (small : #S ≤ 41) (no : ¬Occurs G S 11)
    (bip : BipCap G 5 0 S) : edges G S ≤ 5*#S+64 := by
  apply fullOfBase G S small no
  intro T ts h
  have ok := (OddEarly.noShort (k:=5) (β:=0) le_rfl (by decide)
    ((card_le_card ts).trans small) h (bip.mono ts)).2
  rw [Nat.add_zero] at ok
  exact ok.trans (le_max_left ..)

end Erdos556.OddEarly
end

-- NineFinal
section
namespace Erdos556

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_nine : RamseyCycle 9 33 :=
  Nine.ramsey_nine_of_catalogue (fun G => Nine.Gap.catalogue G)

end Erdos556
end

-- OddEarlyBound
section
namespace Erdos556.OddEarly

open Finset Six Levels OddBlock Nine.Gap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S C : Finset V} {k ℓ β : Nat} {p q j P : Nat → Nat}

def Tail (G : SimpleGraph V) (k ℓ : Nat) (S : Finset V) :=
  ∀ n : Nat, ℓ+2 ≤ n → n ≤ 2*k+1 → n % 2=1 → ¬Occurs G S n

def Bound (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : Nat) (p : Nat → Nat) :=
  ∀ (S : Finset V) (β : Nat), #S ≤ 8*k+1 → Tail G k ℓ S → BipCap G k β S →
    edges G S ≤ p #S + β

omit [DecidableEq V] [DecidableRel G.Adj] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem Tail.mono (h : Tail G k ℓ S) (sub : C ⊆ S) : Tail G k ℓ C := by
  rintro n l u parity ⟨f,fi,fm,fe⟩
  exact h n l u parity ⟨f,fi,fun i => sub (fm i),fe⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem start (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 5 ≤ k) (hi : k ≤ 9) :
    Bound G k 3 (base k) := fun _ _ small no bip => (noShort lo hi small no bip).2

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem rimStep (r : Rim G S C ℓ) (len : 5 ≤ ℓ)
    (big : 2*k+1 ≤ #S) (pass : test k ℓ #S q p (j #S) (P #S))
    (ih : ∀ T ⊆ S \ C, edges G T ≤ p #T + β) : edges G S ≤ p #S + β := by
  have eq : #S-ℓ = #(S \ C) := by rw [card_sdiff_of_subset r.sub,r.card]
  rw [test,if_neg (by omega)] at pass
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq] at pass
  obtain ⟨⟨⟨⟨⟨_,wide⟩,pay⟩,sites⟩,rows⟩,one⟩ := pass
  by_cases thin : edges G C ≤ thinCost ℓ
  · have price : Envelope (fun i => p i+β) #(S \ C) (j #S) (P #S+β) := by
      intro u uh
      have row := extract rows uh
      rw [Bool.and_eq_true,decide_eq_true_eq] at row
      dsimp only
      omega
    have a := affine r ih price wide sites
    omega
  have bigL : 6 ≤ ℓ := by
    by_contra b
    have f : ℓ = 5 := by omega
    have d := bound_edges G C
    rw [r.card,f] at d
    rw [f] at thin
    exact thin d
  have ne : ℓ ≠ 5 := by omega
  rw [thinCost,if_neg ne] at thin
  have n := near (p:=fun i => p i + β) r bigL (by omega) ih
  rcases n with e|⟨u,hu,d⟩
  · simp only [Bool.or_eq_true,decide_eq_true_eq] at one
    omega
  · have row := extract rows hu
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at row
    omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem advance (earlier : Bound G k (ℓ-2) q)
    (len : 5 ≤ ℓ) (up : ℓ ≤ 2*k-1) (odd : ℓ % 2=1)
    (ok : stage k ℓ q p j P = true) : Bound G k ℓ p := by
  intro S β small no bip
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have row := extract ok small
    by_cases early : #S < 2*k+1
    · rw [test,if_pos early,decide_eq_true_eq] at row
      exact (bound_edges G S).trans (row.trans (Nat.le_add_right ..))
    by_cases has : Occurs G S ℓ
    case neg =>
      have prior : Tail G k (ℓ-2) S := by
        intro n lo hi parity
        by_cases nℓ : n = ℓ
        · exact nℓ.symm ▸ has
        exact no n (by omega) hi parity
      have bound := earlier S β small prior bip
      rw [test,if_neg early] at row
      simp only [Bool.and_eq_true,decide_eq_true_eq] at row
      omega
    obtain ⟨f,fi,fm,fe⟩ := has
    let C := univ.image f
    have card : #C = ℓ := by simp [C,card_image_of_injective _ fi]
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact fm _
    have r : Rim G S C ℓ := ⟨by omega,card,sub,⟨f,fi,fun i =>
      mem_image_of_mem _ (mem_univ i),fe⟩,no _ le_rfl (by omega) (by omega)⟩
    apply rimStep r len (by omega) row
    intro T ht
    have ts := ht.trans (show S \ C ⊆ S from sdiff_subset)
    have order := card_le_card ht
    rw [card_sdiff_of_subset sub,card] at order
    exact ih T (Thin.strictCard ts (by omega)) ((card_le_card ts).trans small)
      (no.mono ts) (bip.mono ts)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper8 (G : SimpleGraph V) [DecidableRel G.Adj] : Bound G 8 15 p8_15 := by
  have h3 := start (k:=8) G (by decide) (by decide)
  have h5 := advance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok8_5
  have h7 := advance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok8_7
  have h9 := advance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok8_9
  have h11 := advance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok8_11
  have h13 := advance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok8_13
  have h15 := advance (ℓ:=15) h13 (by decide) (by decide) (by decide) ok8_15
  exact h15

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem final8 (size : #S ≤ 65) (no : ¬ Occurs G S 17) (bip : BipCap G 8 β S) :
    edges G S ≤ 8*#S + 156 + β := by
  have tail : Tail G 8 15 S := by
    intro n low high _
    rw [show n=17 by omega]
    exact no
  have num : ∀ i : Fin 66, p8_15 i.val ≤ 8*i.val+156 := by decide +kernel
  exact (upper8 G S _ size tail bip).trans
    (Nat.add_le_add_right (num ⟨#S,by omega⟩) β)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper9 (G : SimpleGraph V) [DecidableRel G.Adj] : Bound G 9 17 p9_17 := by
  have h3 := start (k:=9) G (by decide) (by decide)
  have h5 := advance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok9_5
  have h7 := advance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok9_7
  have h9 := advance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok9_9
  have h11 := advance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok9_11
  have h13 := advance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok9_13
  have h15 := advance (ℓ:=15) h13 (by decide) (by decide) (by decide) ok9_15
  have h17 := advance (ℓ:=17) h15 (by decide) (by decide) (by decide) ok9_17
  exact h17

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem final9 (size : #S ≤ 73) (no : ¬ Occurs G S 19) (bip : BipCap G 9 β S) :
    edges G S ≤ 9*#S + 179 + β := by
  have tail : Tail G 9 17 S := by
    intro n low high _
    rw [show n=19 by omega]
    exact no
  have num : ∀ i : Fin 74, p9_17 i.val ≤ 9*i.val+179 := by decide +kernel
  exact (upper9 G S _ size tail bip).trans
    (Nat.add_le_add_right (num ⟨#S,by omega⟩) β)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem final89 (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 8 ≤ k) (hi : k ≤ 9)
    (S : Finset V) (size : #S ≤ 8*k+1) (no : ¬ Occurs G S (2*k+1))
    (bip : BipCap G k β S) :
    edges G S ≤ k*#S + (if k=8 then 156 else 179) + β := by
  rcases show k=8 ∨ k=9 by omega with rfl|rfl
  · exact final8 size no bip
  exact final9 size no bip

end Erdos556.OddEarly
end

-- OddFiveRound
section
namespace Erdos556.OddEarly.Five
open Finset SimpleGraph Six Levels OddGeneral OddSmall OddSmall.Low OddBlock
  Repair.TwoColour

private def score (x : ℕ) := x*x + 20*x + 4*budget (if x=0 then 0 else 20+x)

private def check : Bool :=
  (List.range 11).all fun x => (List.range (x+1)).all fun y =>
    (List.range (y+1)).all fun z =>
      decide (score x + score y + score z <
        820 + 2*Erdos556.OddMidLowRound.penalty 5 x y z)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem checked : check = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem arithmetic (x y z : ℕ) (a : x ≤ 10) (b : y ≤ x) (d : z ≤ y) :
    score x + score y + score z < 820+2*Erdos556.OddMidLowRound.penalty 5 x y z := by
  have h := checked
  unfold check at h
  have p := List.all_eq_true.mp h x (List.mem_range.mpr (by omega))
  have q := List.all_eq_true.mp p y (List.mem_range.mpr (by omega))
  exact of_decide_eq_true (List.all_eq_true.mp q z (List.mem_range.mpr (by omega)))

variable {c : Coloring 41} {g : Color} {B : Finset (Vertex 41)} {s : Vertex 41 → Bool}

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem finish (avoid : ¬HasMonoCycle c 11)
    (cores : ∀ g : Color, ∃ B : Finset (Vertex 41), ∃ s : Vertex 41 → Bool,
      Supply c g B s 5 5 ∧ #B ≤ 30 ∧ (B = ∅ ∨ 20 < #B) ∧
      edges (c.colourGraph g) univ ≤ edges (c.colourGraph g) B +
        5 * #(univ \ B) + budget #B) : False := by
  choose B s supply upper order pay using cores
  obtain ⟨i,j,g,ij,ig,jg,h₁,h₂⟩ := Erdos556.OddSmallRound.arrange fun a => #(B a)
  have edgesAll := Erdos556.OddSmallRound.edgeTotal c ij ig jg (k:=5) rfl
  have left (a : Color) :
      4*edges (c.colourGraph a) univ + #(B a)*#(B a) ≤
        4*edges (c.colourGraph a) (B a) + score (#(B a)-20) + 820 := by
    have q := Erdos556.OddSmallRound.balance (k:=5) (order a)
    have h := pay a
    have e : (if #(B a)-20=0 then 0 else 20+(#(B a)-20)) = #(B a) := by
      rcases order a with z|big
      · simp [z]
      split <;> omega
    unfold score
    rw [e]
    unfold Erdos556.OddSmallRound.value at q
    simp only [show 4*5=20 by rfl] at q
    omega
  have paths (a : Color) (x) (hx : x ∈ B a) (y) (hy : y ∈ B a) (ne : x ≠ y) :
      route c a (B a) x y (if s a x = s a y then 9 else 10) := by
    apply (supply a).paths x hx y hy ne <;> split <;> simp_all
  have shr (a : Color) := Erdos556.OddLowRound.shore (k:=5) (by decide) rfl avoid
    (supply a).bip (paths a)
  obtain ⟨_,payPair⟩ := Erdos556.OddMidLowRound.together ij ig jg (k:=5) (by decide)
    rfl avoid (supply i).bip (supply j).bip (supply g).bip
    (shr i) (shr j) (shr g) (upper i) (upper j) (upper g)
  have a := upper i
  have ar := arithmetic _ _ _ (by omega : #(B i)-20 ≤ 10)
    (Nat.sub_le_sub_right h₁ _) (Nat.sub_le_sub_right h₂ _)
  have aa := left i
  have bb := left j
  have zz := left g
  simp only [show 4*5=20 by rfl] at payPair
  omega

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem emptyCap (avoid : ¬HasMonoCycle c 11) (g : Color)
    (bip : SmallCap (c.colourGraph g) 5 univ) :
    edges (c.colourGraph g) univ ≤ 5*41+64 := by
  let G := c.colourGraph g
  have small : #(univ : Finset (Vertex 41)) = 41 := by simp
  have no : ¬Occurs G univ 11 := by
    rintro ⟨f,fi,_,e⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (e i).2⟩
  have a := fullOfBase G univ small.le no (by
    intro T ts free
    exact cutBound le_rfl (by decide) ((card_le_card ts).trans small.le) free (bip.mono ts))
  rwa [small] at a

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem supplyFive (avoid : ¬HasMonoCycle c 11)
    (st : strict (c.colourGraph g) 5 B) (b : Bip (c.colourGraph g) B s)
    (sz : #B ≤ 33)
    (seed : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → #B ≤ 30 →
      (∀ w, #(B.filter fun z => s z=w) ≤ 16) →
      (∃ Q : List (Vertex 41), PathOn (c.colourGraph g) B x y Q ∧ 4 ≤ Q.length) →
      ∃ P : List (Vertex 41), PathOn (c.colourGraph g) B x y P ∧
        4 ≤ P.length ∧ P.length ≤ 6) :
    Supply c g B s 5 5 := by
  obtain ⟨size,h⟩ := Erdos556.OddEarly.bipartitePaths (k:=5) (c:=c) (g:=g) (S:=B) (by decide) (by decide) rfl avoid st b (Or.inr sz)
  have shr := Erdos556.OddLowRound.shore (k:=5) (by decide) rfl avoid b h
  refine ⟨b,?_⟩
  intro x hx y hy ne n lo hi isOdd
  obtain ⟨T,t,z⟩ := h _ hx _ hy ne
  obtain ⟨P,p,l,u⟩ := seed x hx y hy ne size shr ⟨T,t,by split at z <;> omega⟩
  exact Erdos556.OddEarly.fromSeed (by decide) (by decide) b st
    (fun w => (shr w).trans (by decide)) hi isOdd p l (by omega) (Or.inr (Or.inl size))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem conclusion
    (paths : ∀ (c : Coloring 41) (g : Color) (B : Finset (Vertex 41)) (s : Vertex 41 → Bool),
      ¬HasMonoCycle c 11 → strict (c.colourGraph g) 5 B → Bip (c.colourGraph g) B s →
      21 ≤ #B → #B ≤ 33 → Supply c g B s 5 5) : RamseyCycle 11 41 := by
  intro c
  by_contra avoid
  apply finish avoid
  intro g
  let G := c.colourGraph g
  obtain ⟨B,free,st,order,sz,best⟩ := bestShort G 5
  obtain ⟨s,col⟩ := OddBip.bipOfNoOdd G free
  by_cases empty : B = ∅
  · subst B
    have zero : edges G ∅ = 0 := by simp [edges]
    have a := emptyCap avoid g (by
      intro T _ size h
      have r := best T size h
      rw [zero,card_empty,Nat.mul_zero] at r
      simpa using r)
    refine ⟨∅,s,⟨col,by simp⟩,by simp,Or.inl rfl,?_⟩
    unfold G at zero
    simpa [zero,budget] using a
  have pos : 21 ≤ #B := order.resolve_left empty
  have p := paths c g B s avoid st col pos sz
  exact ⟨B,s,p,p.cap (by decide) (by decide) rfl avoid,order,growth avoid pos p best⟩

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_eleven : RamseyCycle 11 41 := by
  apply conclusion
  intro c g B s avoid st b pos sz
  apply supplyFive avoid st b sz
  intro x hx y hy ne size lim start
  exact Erdos556.OddEarly.shortSeed5 b st pos size lim hx hy ne start

end Erdos556.OddEarly.Five
end

-- OddEarlyEnd
section
namespace Erdos556.OddEarly

open Finset Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem conclude89 {k : Nat} (lo : 8 ≤ k) (hi : k ≤ 9) :
    RamseyCycle (2*k+1) (8*k+1) := by
  intro c
  by_contra avoid
  apply OddEarlyRound.ofEmpty lo hi rfl avoid
  · intro g B s st b
    exact ⟨s,supply89 lo hi rfl avoid st b⟩
  intro g emp
  let G := c.colourGraph g
  have no : ¬Occurs G univ (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
  have bip : BipCap G k 0 univ := fun B _ h => emp B h
  have card : #(univ : Finset (Vertex (8*k+1))) = 8*k+1 := by simp [Vertex]
  have price := final89 G lo hi univ card.le no bip
  rw [card] at price
  change edges G univ ≤ _
  split <;> split at price <;> omega

end Erdos556.OddEarly

namespace Erdos556

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_seventeen : RamseyCycle 17 65 :=
  OddEarly.conclude89 (k:=8) (by decide) (by decide)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_nineteen : RamseyCycle 19 73 :=
  OddEarly.conclude89 (k:=9) (by decide) (by decide)

end Erdos556
end

-- OddEarlyGrid
section
namespace Erdos556.OddEarly

open Finset Six Levels Nine.Gap

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {U S C : Finset V} {a : V → Nat} {ℓ m j k R T : Nat} {p : Nat → Nat}

def shortfall (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (j : Nat) :=
  ∑ x ∈ U, (j-d G U x)

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem fullDegree (a : V → Nat) {x : V} (big : 1 < a x) :
    d G U x = d (retained G a) U x := by
  unfold d
  congr 1
  ext y
  change (y ∈ U.filter (G.Adj x)) ↔
    y ∈ U.filter (fun y => G.Adj x y ∧ 2 ≤ a x + a y)
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1,h.2,by omega⟩,fun h => ⟨h.1,h.2.1⟩⟩

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem highCost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (j i : Nat) (hi : 1 ≤ i) :
    j * #(level U a i) ≤ charge G U a i + shortfall G U j := by
  let H := level U a i
  have step : (∑ _ ∈ H, j) ≤ ∑ x ∈ H, (d (retained G a) U x + (j-d G U x)) := by
    refine sum_le_sum fun x hx => ?_
    have h := (mem_filter.mp hx).2
    rw [←fullDegree a (by omega)]
    omega
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib] at step
  exact step.trans (Nat.add_le_add_left (sum_le_sum_of_subset (filter_subset ..)) _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem lowCost (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (a : V → Nat) (j : Nat) :
    let y := #(level U a 0)
    j*y ≤ charge G U a 0 + shortfall G U j + min j (#U-y)*(y-#(level U a 1)) := by
  let P := level U a 0
  let H := level U a 1
  let z := min j (#U-#P)
  have sub : H ⊆ P := levelSub (by decide)
  have ps : P ⊆ U := filter_subset ..
  have loss : (∑ x ∈ P, (j-d G U x)) ≤ shortfall G U j := sum_le_sum_of_subset ps
  have step : (∑ _ ∈ P, j) ≤ ∑ x ∈ P, (d (retained G a) U x +
      (j-d G U x) + if x ∈ P \ H then z else 0) := by
    apply sum_le_sum
    intro x hx
    by_cases heavy : x ∈ H
    · rw [←fullDegree a (mem_filter.mp heavy).2]
      omega
    rw [if_pos (mem_sdiff.mpr ⟨hx,heavy⟩)]
    have cap : d G (U \ P) x ≤ #U-#P := by
      rw [←card_sdiff_of_subset ps];exact card_filter_le ..
    have retainedBound : d G P x ≤ d (retained G a) U x := by
      apply card_le_card
      intro y hy
      obtain ⟨yp,e⟩ := mem_filter.mp hy
      have tx := (mem_filter.mp hx).2
      have ty := (mem_filter.mp yp).2
      exact mem_filter.mpr ⟨ps yp,e,by omega⟩
    have := split_d G ps x
    unfold z
    omega
  have eq : P.filter (· ∈ P \ H) = P \ H := by ext; simp
  rw [sum_const,smul_eq_mul,Nat.mul_comm,sum_add_distrib,sum_add_distrib,
      ←sum_filter,eq,sum_const,smul_eq_mul,card_sdiff_of_subset sub,Nat.mul_comm _ z] at step
  exact step.trans (Nat.add_le_add_right (Nat.add_le_add_left loss _) _)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem variableCost (r : Rim G S C ℓ) (j : Nat) :
    Costs (fun i => #(level (S \ C) (d G C) i)) (charge G (S \ C) (d G C))
      ℓ #(S \ C) 0 (∑ x ∈ S \ C, d G C x) j (shortfall G (S \ C) j) := by
  have size := r.size
  have le := (show 1 ≤ ℓ by omega)
  have bd : ∀ x ∈ S \ C, d G C x ≤ ℓ := fun x _ => r.cap x
  refine ⟨card_filter_le ..,fun _ => card_le_card (levelSub (Nat.le_succ _)),
    ?_,level_area le bd,?_,Nat.zero_le _,?_,?_⟩
  · intro i h
    apply card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨mx,dx⟩ := mem_filter.mp hx
    obtain ⟨my,dy⟩ := mem_filter.mp hy
    have := pair_cap G r.size r.card r.sub r.cycle r.no x mx y my ne
    omega
  · have b := r.budget
    unfold Budget at b
    simp only [Nat.mul_add,Nat.mul_one,sum_add_distrib] at b
    rw [level_measure (d (retained G (d G C)) (S \ C)) le bd,add_comm,←add_assoc] at b
    exact b
  · rw [zero_add]; exact lowCost _ _ _ _
  · intro i hi
    rw [zero_add];exact highCost _ _ _ _ _ hi

omit [DecidableEq V] in
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
private theorem heavyRaw (big : 2 ≤ #U)
    (pair : ∀ x ∈ U, ∀ y ∈ U, x ≠ y → a x+a y ≤ 2*k) :
    (∑ x ∈ U, a x) ≤ k*#U := by
  classical
  by_cases huge : ∃ x ∈ U, k < a x
  · obtain ⟨x,hx,high⟩ := huge
    obtain ⟨y,hy,ne⟩ := exists_mem_ne big x
    have m : y ∈ U.erase x := mem_erase.mpr ⟨ne,hy⟩
    let R := (U.erase x).erase y
    have small : (∑ z ∈ R, a z) ≤ ∑ _ ∈ R, k := by
      apply sum_le_sum
      intro z hz
      obtain ⟨nz,zu⟩ := mem_erase.mp (mem_erase.mp hz).2
      have := pair z zu x hx nz
      omega
    have c := pair y hy x hx ne
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at small
    have e : #U = #R + 2 := by unfold R;rw [card_erase_of_mem m,card_erase_of_mem hx];omega
    rw [←add_sum_erase _ _ hx,←add_sum_erase _ _ m,e,Nat.mul_add,Nat.mul_comm k 2]
    change a x + (a y + ∑ z ∈ R, a z) ≤ _
    omega
  · have h : ∀ x ∈ U, a x ≤ k := fun x hx => le_of_not_gt fun t => huge ⟨x,hx,t⟩
    simpa [Nat.mul_comm] using sum_le_card_nsmul U a k h

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem rawTight (r : Rim G S C ℓ) (odd : ℓ % 2=1) :
    let a := d G C
    let U := S \ C
    (∑ x ∈ U, a x) ≤ #(level U a 0) + (ℓ/2)*max 2 #(level U a 1) := by
  let a := d G C
  let U := S \ C
  let Y := level U a 0
  let H := level U a 1
  have sub : H ⊆ Y := levelSub (by decide)
  have yu : Y ⊆ U := filter_subset ..
  change (∑ x ∈ U, a x) ≤ #Y + (ℓ/2)*max 2 #H
  by_cases big : 2 ≤ #H
  · have heavy : (∑ x ∈ H, a x) ≤ (ℓ/2+1)*#H := by
      apply heavyRaw big
      intro x hx y hy ne
      have b := pair_cap G r.size r.card r.sub r.cycle r.no _ (yu (sub hx)) _ (yu (sub hy)) ne
      exact b.trans (by omega)
    have eq : (∑ x ∈ Y, a x) = ∑ x ∈ U, a x := by
      apply sum_subset yu
      intro x hx out
      exact Nat.eq_zero_of_not_pos (fun pos => out (mem_filter.mpr ⟨hx,pos⟩))
    have sm : (∑ x ∈ Y \ H, a x) ≤ ∑ _ ∈ Y \ H, 1 := by
      refine sum_le_sum fun x hx => le_of_not_gt ?_
      obtain ⟨xy,xh⟩ := mem_sdiff.mp hx
      exact fun e => xh (mem_filter.mpr ⟨yu xy,e⟩)
    rw [sum_const,smul_eq_mul,mul_one,card_sdiff_of_subset sub] at sm
    rw [←eq,←sum_sdiff sub,max_eq_right big]
    rw [Nat.succ_mul] at heavy
    have := card_le_card sub
    omega
  · have b : (∑ x ∈ U, a x) ≤ #Y + ℓ/2*#H + ℓ/2 := (variableCost r 0).raw
    have c := Nat.mul_le_mul_left (ℓ/2) (by omega : #H ≤ 1)
    rw [Nat.mul_one] at c
    rw [max_eq_left (by omega : #H ≤ 2)]
    omega

def testSite (ℓ m j R z : Nat) :=
  let y := m-z
  let h := (R-y)/(ℓ/2)
  let low := if 2 ≤ h then h+1 else 0
  decide (y + ℓ/2 * max 2 y ≤ R) ||
    decide (ℓ*m + z*(y-low) + j*(ℓ-1-j) < (j+1)*(R+1))

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem fee (r : Rim G S C ℓ) (odd : ℓ % 2 = 1) (wide : ℓ/2 ≤ j)
    (ok : allTo (testSite ℓ #(S \ C) j R) j = true) :
    (∑ x ∈ S \ C, d G C x) ≤ shortfall G (S \ C) j + R := by
  let U := S \ C
  let Y := #(level U (d G C) 0)
  let H := #(level U (d G C) 1)
  let A := ∑ x ∈ U, d G C x
  let D := shortfall G U j
  let z := min j (#U-Y)
  let y := #U-z
  have le : Y ≤ y := by
    have top : Y ≤ #U := card_filter_le ..
    unfold y z
    omega
  have cap : H ≤ y := le_trans (card_le_card (levelSub (by decide : 0 ≤ 1))) le
  have t := extract ok (show z ≤ j from min_le_left ..)
  have raw : A ≤ Y + ℓ/2*max 2 H := rawTight r odd
  change A ≤ D + R
  by_contra bad
  have cost : (j+1)*(A+0) ≤ (j+1)*D + ℓ*#U + z*(Y-H) + j*(ℓ-1-j) :=
    (variableCost r j).cash wide
  let h := (R-y)/(ℓ/2)
  let low := if 2 ≤ h then h+1 else 0
  have size := r.size
  have pressure : h < max 2 H := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < ℓ/2)).mpr
    rw [Nat.mul_comm]
    have pos : 0 < ℓ/2 * max 2 H := Nat.mul_pos (by omega) (by omega)
    omega
  have ct : low ≤ H := by unfold low;split <;> omega
  have w := Nat.mul_le_mul_left z (show Y-H ≤ y-low by omega)
  have strict := Nat.mul_le_mul_left (j+1) (show D+(R+1) ≤ A+0 by omega)
  rw [Nat.mul_add] at strict
  change (decide (y + ℓ/2 * max 2 y ≤ R) ||
    decide (ℓ*#U + z*(y-low) + j*(ℓ-1-j) < (j+1)*(R+1))) = true at t
  simp only [Bool.or_eq_true,decide_eq_true_eq] at t
  have := Nat.mul_le_mul_left (ℓ/2) (max_le_max_left 2 cap)
  omega

def below (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (j : Nat) :=
  U.filter fun x => d G U x < j

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem trim (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (ih : ∀ T ⊆ U, edges G T ≤ p #T)
    {t : Nat} (lo : #(below G U j) ≤ t) (hi : t ≤ #(below G U (j+1))) :
    edges G U + shortfall G U j ≤ p (#U-t) + j*t := by
  have sub : below G U j ⊆ below G U (j+1) :=
    filter_subset_filter _ (Subset.refl _) |>.trans (by
      intro x hx; exact mem_filter.mpr ⟨(mem_filter.mp hx).1,
        Nat.lt_succ_of_lt (mem_filter.mp hx).2⟩)
  obtain ⟨X,a,b,c⟩ := exists_subsuperset_card_eq sub lo hi
  have xu : X ⊆ U := b.trans (filter_subset ..)
  have r := ih (U \ X) sdiff_subset
  rw [card_sdiff_of_subset xu,c] at r
  have loss : (∑ x ∈ X, (j-d G U x)) = shortfall G U j := by
    apply sum_subset xu
    intro x hx out
    exact Nat.sub_eq_zero_of_le (le_of_not_gt fun h => out (a (mem_filter.mpr ⟨hx,h⟩)))
  have cost : (∑ x ∈ X, (d G U x + (j-d G U x))) = ∑ _ ∈ X, j := by
    apply sum_congr rfl
    intro x hx
    exact Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_filter.mp (b hx)).2)
  rw [sum_add_distrib,loss,sum_const,smul_eq_mul,c,Nat.mul_comm t j] at cost
  have eq : (∑ x ∈ X, d G U x) = 2*edges G X + ∑ x ∈ X, d G (U \ X) x := by
    simp only [split_d G xu,sum_add_distrib,hand]
  have := split_edges G xu
  omega

def barrier (p : Nat → Nat) (ℓ m T : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], _, b => decide (b = 0)
  | (r,u)::rest, j, b =>
    allTo (testSite ℓ m j r) j &&
    allTo (fun t => decide (t < u) || decide (m < t) || decide (p (m-t) + j*t + r ≤ T)) (max u (b-1)) &&
    barrier p ℓ m T rest (j+1) u

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ladder (r : Rim G S C ℓ) (odd : ℓ % 2=1) (wide : ℓ/2 ≤ j)
    (ih : ∀ U ⊆ S \ C, edges G U ≤ p #U) {b : Nat}
    (start : #(below G (S \ C) j) < b)
    {rows : List (Nat × Nat)} (ok : barrier p ℓ #(S \ C) T rows j b) :
    edges G (S \ C) + (∑ x ∈ S \ C, d G C x) ≤ T := by
  induction rows generalizing j b with
  | nil =>
    rw [barrier,decide_eq_true_eq] at ok
    omega
  | cons row rest ind =>
    obtain ⟨v,u⟩ := row
    rw [barrier,Bool.and_eq_true,Bool.and_eq_true] at ok
    by_cases step : #(below G (S \ C) (j+1)) < u
    · exact ind (by omega) step ok.2
    let t := max u #(below G (S \ C) j)
    have t0 : #(below G (S \ C) j) ≤ t := le_max_right ..
    have t1 : t ≤ #(below G (S \ C) (j+1)) := by
      apply max_le (le_of_not_gt step)
      apply card_le_card
      intro x hx
      obtain ⟨a,q⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨a,Nat.lt_succ_of_lt q⟩
    have cut := trim G _ ih t0 t1
    have pay := fee r odd wide ok.1.1
    have bound := extract ok.1.2 (show t ≤ max u (b-1) by unfold t;omega)
    have tm : t ≤ #(S \ C) := t1.trans (card_filter_le ..)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at bound
    have := (show u ≤ t from le_max_left ..)
    omega

abbrev Scheme := List (Nat × Nat)

def gridTest (k ℓ n : Nat) (prev p : Nat → Nat) (rows : Scheme) : Bool :=
  if n < 2*k+1 then decide (pairs n ≤ p n) else
  let m := n-ℓ
  decide (prev n ≤ p n) && decide (thinCost ℓ ≤ p n) &&
  barrier p ℓ m (p n - thinCost ℓ) rows k (m+1) &&
  (decide (ℓ = 5) ||
    (decide (pairs ℓ + p (m-1) + ℓ + m ≤ p n + 1) &&
     allTo (fun u => decide (pairs ℓ + p u + 2*m ≤ p n + u)) m))

def gridStage (k ℓ : Nat) (prev p : Nat → Nat) (rows : Nat → Scheme) :=
  allTo (fun n => gridTest k ℓ n prev p (rows n)) (8*k+1)

def Truncated (G : SimpleGraph V) [DecidableRel G.Adj] (k ℓ : Nat) (q : Nat → Nat) :=
  ∀ S : Finset V, #S ≤ 8*k+1 → Tail G k ℓ S → SmallCap G k S → edges G S ≤ q #S

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem gridStart (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 5 ≤ k) (hi : k ≤ 7) :
    Truncated G k 3 (cutBase k) := fun _ size no bip => cutBound lo hi size no bip

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem gridAdvance {q : Nat → Nat} {rows : Nat → Scheme}
    (earlier : Truncated G k (ℓ-2) q)
    (len : 5 ≤ ℓ) (up : ℓ ≤ 2*k-1) (odd : ℓ % 2=1)
    (ok : gridStage k ℓ q p rows = true) : Truncated G k ℓ p := by
  intro S small no bip
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have row := extract ok small
    by_cases early : #S < 2*k+1
    · rw [gridTest,if_pos early,decide_eq_true_eq] at row
      exact (bound_edges G S).trans row
    rw [gridTest,if_neg early] at row
    simp only [Bool.and_eq_true,decide_eq_true_eq] at row
    obtain ⟨⟨⟨prev,cover⟩,bar⟩,nearTest⟩ := row
    by_cases has : Occurs G S ℓ
    case neg =>
      have prior : Tail G k (ℓ-2) S := by
        intro n lo hi parity
        by_cases nℓ : n = ℓ
        · exact nℓ.symm ▸ has
        exact no n (by omega) hi parity
      exact (earlier S small prior bip).trans prev
    obtain ⟨f,fi,fm,fe⟩ := has
    let C := univ.image f
    have card : #C = ℓ := by simp [C,card_image_of_injective _ fi]
    have sub : C ⊆ S := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact fm _
    have r : Rim G S C ℓ := ⟨by omega,card,sub,⟨f,fi,fun i =>
      mem_image_of_mem _ (mem_univ i),fe⟩,no _ le_rfl (by omega) (by omega)⟩
    have bound (X) (ht : X ⊆ S \ C) : edges G X ≤ p #X := by
      have ts := ht.trans (show S \ C ⊆ S from sdiff_subset)
      have order := card_le_card ht
      rw [card_sdiff_of_subset sub,card] at order
      exact ih X (Nine.Gap.Thin.strictCard ts (by omega)) ((card_le_card ts).trans small)
        (no.mono ts) (bip.mono ts)
    have eq : #S-ℓ = #(S \ C) := by rw [card_sdiff_of_subset sub,card]
    rw [eq] at bar nearTest
    by_cases thin : edges G C ≤ thinCost ℓ
    · have h := ladder r odd (by omega : ℓ/2 ≤ k) bound
        (Nat.lt_succ_of_le (card_filter_le ..)) bar
      rw [split_edges G (show S \ C ⊆ S from sdiff_subset),Finset.sdiff_sdiff_eq_self sub]
      omega
    have long : 6 ≤ ℓ := by
      by_contra h
      have f : ℓ = 5 := by omega
      have d := bound_edges G C
      rw [card,f] at d
      rw [f] at thin
      exact thin d
    have ne : ℓ ≠ 5 := by omega
    rw [thinCost,if_neg ne] at thin
    simp only [Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,ne,false_or] at nearTest
    rcases near (p:=p) r long (by omega) bound with e|⟨u,hu,d⟩
    · omega
    · have line := of_decide_eq_true (extract nearTest.2 hu)
      omega

end Erdos556.OddEarly
end

-- OddEarlyGridTable
section
namespace Erdos556.OddEarly
open Finset Six Levels OddBlock

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {S : Finset V} {k : Nat}

def p6_5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,96,102,108,115,123,130,137,145,152,159,167,174,182,189,197,206,214,223,231,241,249,258,268,278,288,298,308,319,330,341,353,364,376] : List Nat)[n]?.getD 0
def steps6_5 (n : Nat) := ([[(8,0)],
  [(9,0)],
  [(10,0)],
  [(11,0)],
  [(12,0)],
  [(13,0)],
  [(14,0)],
  [(15,0)],
  [(17,0)],
  [(18,0)],
  [(19,0)],
  [(21,0)],
  [(22,0)],
  [(23,0)],
  [(25,0)],
  [(26,0)],
  [(28,1),(25,0)],
  [(29,2),(27,0)],
  [(30,2),(28,0)],
  [(32,2),(30,1),(27,0)],
  [(33,2),(31,2),(28,0)],
  [(35,3),(32,1),(30,0)],
  [(36,3),(33,2),(31,0)],
  [(37,2),(35,1),(33,0)],
  [(39,3),(36,2),(34,1),(32,0)],
  [(40,3),(38,3),(35,2),(33,0)],
  [(42,3),(39,3),(36,1),(35,0)],
  [(43,3),(40,2),(38,2),(36,0)],
  [(44,3),(41,2),(39,1),(37,0)],
  [(46,3),(43,2),(41,2),(38,0)],
  [(47,3),(44,3),(42,3),(39,0)],
  [(49,3),(46,2),(43,1),(41,0)],
  [(50,2),(47,2),(44,1),(42,0)],
  [(51,2),(48,2),(45,1),(43,0)],
  [(53,2),(49,2),(47,1),(45,0)],
  [(54,2),(51,2),(48,1),(46,0)],
  [(56,2),(52,2),(50,1),(47,0)]] : List Scheme)[n-13]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok6_5 : gridStage 6 5 (cutBase 6) p6_5 steps6_5 = true := by decide +kernel

def p6_7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,96,102,108,115,123,130,137,145,152,159,167,174,182,189,197,206,214,223,231,241,249,258,268,278,288,298,308,319,330,341,353,364,376] : List Nat)[n]?.getD 0
def steps6_7 (n : Nat) := ([[(7,0)],
  [(8,0)],
  [(10,0)],
  [(11,0)],
  [(13,0)],
  [(14,0)],
  [(15,0)],
  [(16,0)],
  [(18,0)],
  [(19,0)],
  [(21,0)],
  [(23,0)],
  [(24,0)],
  [(26,0)],
  [(27,0)],
  [(29,0)],
  [(31,0)],
  [(32,0)],
  [(34,0)],
  [(36,0)],
  [(38,1),(34,0)],
  [(39,1),(35,0)],
  [(40,1),(37,0)],
  [(42,1),(39,0)],
  [(44,2),(41,0)],
  [(46,2),(42,0)],
  [(47,1),(43,0)],
  [(49,2),(45,0)],
  [(51,2),(47,0)],
  [(53,2),(49,0)],
  [(54,2),(50,1),(46,0)],
  [(55,2),(51,0)],
  [(57,1),(53,0)],
  [(59,1),(55,0)],
  [(61,1),(56,0)],
  [(62,1),(58,0)],
  [(64,1),(59,0)]] : List Scheme)[n-13]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok6_7 : gridStage 6 7 p6_5 p6_7 steps6_7 = true := by decide +kernel

def p6_9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,96,102,108,115,123,130,138,146,154,161,169,178,185,193,201,209,217,225,233,241,249,259,268,278,289,298,308,319,330,341,353,364,376] : List Nat)[n]?.getD 0
def steps6_9 (n : Nat) := ([[(7,0)],
  [(9,0)],
  [(10,0)],
  [(12,0)],
  [(13,0)],
  [(15,0)],
  [(16,0)],
  [(18,0)],
  [(20,0)],
  [(21,0)],
  [(23,0)],
  [(25,0)],
  [(27,0)],
  [(28,0)],
  [(30,0)],
  [(33,0)],
  [(34,0)],
  [(36,0)],
  [(38,0)],
  [(40,0)],
  [(42,1),(37,0)],
  [(44,2),(39,0)],
  [(46,3),(41,0)],
  [(48,4),(43,3),(39,0)],
  [(50,5),(45,5),(40,0)],
  [(51,5),(46,3),(42,0)],
  [(54,6),(48,4),(44,3),(41,0)],
  [(56,5),(50,4),(46,4),(42,0)],
  [(58,5),(52,3),(48,0)],
  [(59,5),(54,4),(49,0)],
  [(61,5),(55,3),(50,0)],
  [(63,4),(57,2),(52,0)],
  [(66,4),(59,1),(54,0)],
  [(67,3),(61,0)],
  [(69,2),(63,0)],
  [(71,2),(64,0)],
  [(73,2),(66,0)]] : List Scheme)[n-13]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok6_9 : gridStage 6 9 p6_7 p6_9 steps6_9 = true := by decide +kernel

def p6_11 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,72,78,84,90,98,105,113,120,128,136,144,152,161,169,176,185,193,201,209,218,226,234,242,251,260,270,280,290,301,310,320,331,341,351,360,371,381] : List Nat)[n]?.getD 0
def steps6_11 (n : Nat) := ([[(6,0)],
  [(8,0)],
  [(10,0)],
  [(12,0)],
  [(14,0)],
  [(15,0)],
  [(17,0)],
  [(18,0)],
  [(20,0)],
  [(22,0)],
  [(24,0)],
  [(26,0)],
  [(29,0)],
  [(31,0)],
  [(32,0)],
  [(35,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(44,1),(39,0)],
  [(46,2),(41,0)],
  [(48,3),(43,1),(38,0)],
  [(50,4),(45,3),(40,0)],
  [(53,5),(47,4),(42,0)],
  [(55,6),(49,5),(44,2),(40,0)],
  [(57,6),(51,5),(46,3),(42,0)],
  [(59,6),(53,5),(48,4),(44,0)],
  [(61,6),(55,5),(50,5),(45,0)],
  [(64,6),(57,5),(52,0)],
  [(65,6),(59,6),(53,0)],
  [(68,7),(61,5),(56,5),(51,0)],
  [(70,6),(63,5),(58,2),(53,0)],
  [(73,7),(66,6),(60,3),(55,0)],
  [(74,6),(68,6),(62,4),(56,0)],
  [(77,7),(69,6),(63,5),(58,0)],
  [(79,7),(71,6),(65,2),(60,0)],
  [(82,7),(74,7),(67,3),(62,0)]] : List Scheme)[n-13]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok6_11 : gridStage 6 11 p6_9 p6_11 steps6_11 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper6 (G : SimpleGraph V) [DecidableRel G.Adj] : Truncated G 6 11 p6_11 := by
  have h3 := gridStart (k:=6) G (by decide) (by decide)
  have h5 := gridAdvance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok6_5
  have h7 := gridAdvance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok6_7
  have h9 := gridAdvance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok6_9
  have h11 := gridAdvance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok6_11
  exact h11

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem final6 (size : #S ≤ 49) (no : ¬ Occurs G S 13) (bip : SmallCap G 6 S) :
    edges G S ≤ 6*#S + 87 := by
  have tail : Tail G 6 11 S := by
    intro n low high _
    rw [show n=13 by omega]
    exact no
  have num : ∀ i : Fin 50, p6_11 i.val ≤ 6*i.val+87 := by decide +kernel
  exact (upper6 G S size tail bip).trans (num ⟨#S,by omega⟩)

def p7_5 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,170,178,187,196,203,212,220,229,237,245,253,262,272,281,291,301,310,320,330,341,351,362,373,384,396,407,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_5 (n : Nat) := ([[(9,0)],
  [(10,0)],
  [(11,0)],
  [(12,0)],
  [(13,0)],
  [(14,0)],
  [(16,0)],
  [(17,0)],
  [(18,0)],
  [(19,0)],
  [(20,0)],
  [(21,0)],
  [(23,0)],
  [(24,0)],
  [(25,0)],
  [(27,0)],
  [(28,0)],
  [(30,0)],
  [(31,0)],
  [(32,0)],
  [(33,1),(31,0)],
  [(35,2),(33,2),(30,0)],
  [(36,2),(34,1),(32,0)],
  [(38,3),(35,2),(33,0)],
  [(39,3),(36,0)],
  [(40,2),(38,0)],
  [(41,2),(39,1),(37,0)],
  [(43,2),(41,2),(38,0)],
  [(44,2),(42,2),(39,0)],
  [(46,3),(43,2),(41,1),(39,0)],
  [(47,3),(44,2),(42,2),(40,0)],
  [(48,3),(45,2),(43,2),(41,0)],
  [(49,3),(47,3),(45,3),(42,0)],
  [(51,3),(48,2),(46,2),(44,0)],
  [(52,2),(50,2),(47,1),(45,0)],
  [(54,3),(51,2),(48,2),(46,0)],
  [(55,2),(52,2),(50,1),(48,0)],
  [(56,2),(53,2),(51,1),(49,0)],
  [(58,2),(55,2),(52,1),(50,0)],
  [(59,2),(56,2),(54,1),(51,0)],
  [(61,2),(58,2),(55,2),(52,0)],
  [(62,2),(59,1),(56,1),(54,0)],
  [(63,2),(60,2),(57,1),(55,0)]] : List Scheme)[n-15]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok7_5 : gridStage 7 5 (cutBase 7) p7_5 steps7_5 = true := by decide +kernel

def p7_7 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,170,178,187,196,203,212,220,229,237,245,253,262,272,281,291,301,310,320,330,341,351,362,373,384,396,407,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_7 (n : Nat) := ([[(9,0)],
  [(10,0)],
  [(11,0)],
  [(13,0)],
  [(14,0)],
  [(15,0)],
  [(16,0)],
  [(17,0)],
  [(19,0)],
  [(20,0)],
  [(22,0)],
  [(23,0)],
  [(25,0)],
  [(26,0)],
  [(28,0)],
  [(29,0)],
  [(31,0)],
  [(33,0)],
  [(34,0)],
  [(35,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(42,0)],
  [(43,0)],
  [(45,0)],
  [(47,0)],
  [(49,0)],
  [(50,0)],
  [(51,0)],
  [(53,1),(50,0)],
  [(55,1),(51,0)],
  [(56,1),(53,0)],
  [(58,1),(54,0)],
  [(59,1),(55,0)],
  [(61,1),(57,0)],
  [(63,1),(59,0)],
  [(64,1),(60,0)],
  [(66,1),(62,0)],
  [(67,1),(63,0)],
  [(69,1),(64,0)],
  [(70,0)],
  [(72,0)]] : List Scheme)[n-15]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok7_7 : gridStage 7 7 p7_5 p7_7 steps7_7 = true := by decide +kernel

def p7_9 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,170,178,187,196,203,212,220,229,237,245,254,263,272,281,291,301,310,320,330,341,351,362,373,384,396,407,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_9 (n : Nat) := ([[(8,0)],
  [(10,0)],
  [(11,0)],
  [(13,0)],
  [(14,0)],
  [(16,0)],
  [(17,0)],
  [(18,0)],
  [(20,0)],
  [(22,0)],
  [(23,0)],
  [(25,0)],
  [(27,0)],
  [(29,0)],
  [(30,0)],
  [(32,0)],
  [(34,0)],
  [(36,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(43,0)],
  [(45,0)],
  [(46,0)],
  [(48,0)],
  [(50,0)],
  [(52,1),(48,0)],
  [(54,2),(49,0)],
  [(55,1),(50,0)],
  [(57,1),(52,0)],
  [(59,1),(54,0)],
  [(61,1),(56,0)],
  [(63,1),(58,0)],
  [(64,1),(59,0)],
  [(66,1),(61,0)],
  [(68,1),(63,0)],
  [(70,1),(65,0)],
  [(72,1),(67,0)],
  [(74,1),(68,0)],
  [(76,1),(69,0)],
  [(78,1),(71,0)],
  [(80,0)],
  [(81,0)]] : List Scheme)[n-15]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok7_9 : gridStage 7 9 p7_7 p7_9 steps7_9 = true := by decide +kernel

def p7_11 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,133,140,147,154,162,171,180,189,198,207,215,225,234,243,252,261,270,279,288,297,306,315,324,333,344,355,365,376,387,398,409,420,432,444,457,469,484,497] : List Nat)[n]?.getD 0
def steps7_11 (n : Nat) := ([[(8,0)],
  [(10,0)],
  [(12,0)],
  [(13,0)],
  [(15,0)],
  [(16,0)],
  [(18,0)],
  [(19,0)],
  [(21,0)],
  [(23,0)],
  [(25,0)],
  [(27,0)],
  [(29,0)],
  [(31,0)],
  [(33,0)],
  [(34,0)],
  [(37,0)],
  [(39,0)],
  [(41,0)],
  [(43,0)],
  [(45,0)],
  [(47,0)],
  [(49,0)],
  [(51,0)],
  [(53,1),(48,0)],
  [(55,2),(50,0)],
  [(57,3),(52,0)],
  [(59,4),(53,1),(49,0)],
  [(61,5),(56,5),(51,0)],
  [(63,5),(58,5),(53,0)],
  [(66,6),(60,4),(55,0)],
  [(68,6),(62,5),(56,0)],
  [(69,6),(63,5),(58,0)],
  [(71,6),(65,5),(60,0)],
  [(74,6),(67,5),(62,0)],
  [(76,6),(69,5),(64,0)],
  [(78,6),(72,6),(66,0)],
  [(80,6),(73,4),(67,0)],
  [(82,5),(75,3),(69,0)],
  [(84,4),(77,1),(71,0)],
  [(86,4),(79,1),(73,0)],
  [(88,2),(81,0)],
  [(90,2),(83,0)]] : List Scheme)[n-15]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok7_11 : gridStage 7 11 p7_9 p7_11 steps7_11 = true := by decide +kernel

def p7_13 (n : Nat) := ([0,0,1,3,6,10,15,21,28,36,45,55,66,78,91,98,105,112,119,126,135,143,152,161,170,179,188,197,206,215,224,233,243,252,261,271,280,290,298,308,317,327,337,348,359,370,380,392,403,414,425,437,448,460,471,483,494,505] : List Nat)[n]?.getD 0
def steps7_13 (n : Nat) := ([[(7,0)],
  [(9,0)],
  [(11,0)],
  [(13,0)],
  [(15,0)],
  [(17,0)],
  [(18,0)],
  [(20,0)],
  [(22,0)],
  [(24,0)],
  [(26,0)],
  [(28,0)],
  [(30,0)],
  [(32,0)],
  [(34,0)],
  [(36,0)],
  [(38,0)],
  [(41,0)],
  [(43,0)],
  [(45,0)],
  [(48,0)],
  [(50,0)],
  [(53,1),(47,0)],
  [(54,2),(49,0)],
  [(57,3),(51,0)],
  [(59,4),(54,3),(49,0)],
  [(62,5),(56,4),(50,0)],
  [(64,6),(57,4),(53,0)],
  [(66,6),(60,5),(55,0)],
  [(68,6),(62,5),(57,0)],
  [(71,6),(64,5),(59,1),(54,0)],
  [(73,7),(67,7),(60,2),(56,0)],
  [(75,6),(68,5),(63,3),(58,0)],
  [(77,6),(71,6),(65,4),(60,0)],
  [(80,7),(73,6),(67,5),(62,0)],
  [(82,7),(75,6),(69,6),(63,0)],
  [(85,7),(78,7),(71,4),(65,0)],
  [(87,7),(79,6),(73,5),(67,0)],
  [(89,7),(81,6),(75,4),(70,0)],
  [(92,7),(84,7),(77,5),(72,0)],
  [(94,7),(86,6),(79,2),(74,0)],
  [(96,7),(88,7),(82,7),(75,0)],
  [(98,8),(90,6),(83,4),(77,0)]] : List Scheme)[n-15]?.getD []
set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ok7_13 : gridStage 7 13 p7_11 p7_13 steps7_13 = true := by decide +kernel

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem upper7 (G : SimpleGraph V) [DecidableRel G.Adj] : Truncated G 7 13 p7_13 := by
  have h3 := gridStart (k:=7) G (by decide) (by decide)
  have h5 := gridAdvance (ℓ:=5) h3 (by decide) (by decide) (by decide) ok7_5
  have h7 := gridAdvance (ℓ:=7) h5 (by decide) (by decide) (by decide) ok7_7
  have h9 := gridAdvance (ℓ:=9) h7 (by decide) (by decide) (by decide) ok7_9
  have h11 := gridAdvance (ℓ:=11) h9 (by decide) (by decide) (by decide) ok7_11
  have h13 := gridAdvance (ℓ:=13) h11 (by decide) (by decide) (by decide) ok7_13
  exact h13

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem final7 (size : #S ≤ 57) (no : ¬ Occurs G S 15) (bip : SmallCap G 7 S) :
    edges G S ≤ 7*#S + 106 := by
  have tail : Tail G 7 13 S := by
    intro n low high _
    rw [show n=15 by omega]
    exact no
  have num : ∀ i : Fin 58, p7_13 i.val ≤ 7*i.val+106 := by decide +kernel
  exact (upper7 G S size tail bip).trans (num ⟨#S,by omega⟩)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem final67 (G : SimpleGraph V) [DecidableRel G.Adj] (lo : 6 ≤ k) (hi : k ≤ 7)
    (S : Finset V) (size : #S ≤ 8*k+1) (no : ¬ Occurs G S (2*k+1))
    (bip : SmallCap G k S) :
    edges G S ≤ k*#S + (if k=6 then 87 else 106) := by
  rcases show k=6 ∨ k=7 by omega with rfl|rfl
  · exact final6 size no bip
  exact final7 size no bip

end Erdos556.OddEarly
end

-- OddEarlyFinish
section
namespace Erdos556.OddEarly

open Finset Levels

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem conclude67 {k : Nat} (lo : 6 ≤ k) (hi : k ≤ 7) :
    RamseyCycle (2*k+1) (8*k+1) := by
  intro c
  by_contra avoid
  apply OddMidTruncate.ofEmpty lo hi rfl avoid
  intro g emp
  let G := c.colourGraph g
  have no : ¬Occurs G univ (2*k+1) := by
    rintro ⟨f,fi,_,fe⟩
    exact avoid ⟨f,g,fun _ _ h => fi h,fun i => (fe i).2⟩
  have bip : SmallCap G k univ := fun B _ h => emp B h
  have card : #(univ : Finset (Vertex (8*k+1))) = 8*k+1 := by simp [Vertex]
  have price := final67 G lo hi univ card.le no bip
  rw [card] at price
  change edges G univ ≤ _
  split <;> split at price <;> omega

end Erdos556.OddEarly

namespace Erdos556

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_thirteen : RamseyCycle 13 49 :=
  OddEarly.conclude67 (k:=6) (by decide) (by decide)

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem ramsey_fifteen : RamseyCycle 15 57 :=
  OddEarly.conclude67 (k:=7) (by decide) (by decide)

end Erdos556
end

-- StitchFull
section
namespace Erdos556

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem even_all (n : Nat) (lo : 4 ≤ n) (parity : n % 2 = 0) : OrderBound n := by
  by_cases h : 14 ≤ n
  · by_cases hi : n ≤ 48
    · exact Mid.ramsey_mid n h hi parity
    · exact EvenCore.ramsey_even_large n (by omega) parity
  have cases : n = 4 ∨ n = 6 ∨ n = 8 ∨ n = 10 ∨ n = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl
  · exact order_four
  · exact Six.ramsey_six
  · exact Eight.ramsey_eight
  · exact Levels.ramsey_ten
  · exact Levels.ramsey_twelve

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem odd_all21 (n : ℕ) (lo : 21 ≤ n) (odd : n % 2=1) : OrderBound n := by
  by_cases hi : n ≤ 23
  · exact OddSmall.Join.ramsey_odd10 n lo hi odd
  exact OddTwelve.ramsey_odd12 n (by omega) odd

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem odd_all17 (n : ℕ) (lo : 17 ≤ n) (odd : n % 2=1) : OrderBound n := by
  by_cases hi : 21 ≤ n
  · exact odd_all21 n hi odd
  rcases show n = 17 ∨ n = 19 by omega with rfl | rfl
  · exact ramsey_seventeen
  · exact ramsey_nineteen

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem odd_all7 (n : Nat) (lo : 7 ≤ n) (odd : n % 2=1) : OrderBound n := by
  by_cases hi : 17 ≤ n
  · exact odd_all17 n hi odd
  rcases show n=7 ∨ n=9 ∨ n=11 ∨ n=13 ∨ n=15 by omega with rfl | rfl | rfl | rfl | rfl
  · exact SevenAlt.ramsey_seven
  · exact ramsey_nine
  · exact OddEarly.Five.ramsey_eleven
  · exact ramsey_thirteen
  · exact ramsey_fifteen

set_option maxHeartbeats 40000000 in
set_option maxRecDepth 16000 in
theorem assemble_with_five (five : RamseyCycle 5 17) : Statement := by
  intro n hn
  by_cases even : n % 2=0
  · exact even_all n hn even
  by_cases upper : 7 ≤ n
  · exact odd_all7 n upper (by omega)
  have eq : n = 5 := by omega
  subst n
  exact five

end Erdos556
end
