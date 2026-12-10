import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S00
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S01
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S02
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S03
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S04
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S05
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S06
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S07
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S08
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S09
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S10
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S11
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S12
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S13
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S14
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S15
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S16
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S17
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.S18
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.M00
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.M01
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.M02

namespace ExactBinary

def unpack15 (x : Nat) : Nat :=
  let low := x &&& (FourPrime.periodic 983040 0 * ((1 <<< 262144) - 1))
  let x := low ||| ((x ^^^ low) <<< 229376)
  let low := x &&& (FourPrime.periodic 491520 1 * ((1 <<< 131072) - 1))
  let x := low ||| ((x ^^^ low) <<< 114688)
  let low := x &&& (FourPrime.periodic 245760 2 * ((1 <<< 65536) - 1))
  let x := low ||| ((x ^^^ low) <<< 57344)
  let low := x &&& (FourPrime.periodic 122880 3 * ((1 <<< 32768) - 1))
  let x := low ||| ((x ^^^ low) <<< 28672)
  let low := x &&& (FourPrime.periodic 61440 4 * ((1 <<< 16384) - 1))
  let x := low ||| ((x ^^^ low) <<< 14336)
  let low := x &&& (FourPrime.periodic 30720 5 * ((1 <<< 8192) - 1))
  let x := low ||| ((x ^^^ low) <<< 7168)
  let low := x &&& (FourPrime.periodic 15360 6 * ((1 <<< 4096) - 1))
  let x := low ||| ((x ^^^ low) <<< 3584)
  let low := x &&& (FourPrime.periodic 7680 7 * ((1 <<< 2048) - 1))
  let x := low ||| ((x ^^^ low) <<< 1792)
  let low := x &&& (FourPrime.periodic 3840 8 * ((1 <<< 1024) - 1))
  let x := low ||| ((x ^^^ low) <<< 896)
  let low := x &&& (FourPrime.periodic 1920 9 * ((1 <<< 512) - 1))
  let x := low ||| ((x ^^^ low) <<< 448)
  let low := x &&& (FourPrime.periodic 960 10 * ((1 <<< 256) - 1))
  let x := low ||| ((x ^^^ low) <<< 224)
  let low := x &&& (FourPrime.periodic 480 11 * ((1 <<< 128) - 1))
  let x := low ||| ((x ^^^ low) <<< 112)
  let low := x &&& (FourPrime.periodic 240 12 * ((1 <<< 64) - 1))
  let x := low ||| ((x ^^^ low) <<< 56)
  let low := x &&& (FourPrime.periodic 120 13 * ((1 <<< 32) - 1))
  let x := low ||| ((x ^^^ low) <<< 28)
  let low := x &&& (FourPrime.periodic 60 14 * ((1 <<< 16) - 1))
  let x := low ||| ((x ^^^ low) <<< 14)
  let low := x &&& (FourPrime.periodic 30 15 * ((1 <<< 8) - 1))
  let x := low ||| ((x ^^^ low) <<< 7)
  let z := FourPrime.periodic 15 16
  ((x &&& (z <<< 0)) <<< 2) |||
    ((x &&& (z <<< 1)) <<< 3) |||
    ((x &&& (z <<< 2)) <<< 3) |||
    ((x &&& (z <<< 3)) <<< 4) |||
    ((x &&& (z <<< 4)) <<< 4) |||
    ((x &&& (z <<< 5)) <<< 5) |||
    ((x &&& (z <<< 6)) <<< 7) |||
    ((x &&& (z <<< 7)) <<< 7)

def sieveBits : Nat := (3 ||| (((((unpack15 s00) ||| ((unpack15 s01) <<< 900000)) ||| (((unpack15 s02) ||| ((unpack15 s03) <<< 900000)) <<< 1800000)) ||| ((((unpack15 s04) ||| ((unpack15 s05) <<< 900000)) ||| (((unpack15 s06) ||| (((unpack15 s07) ||| ((unpack15 s08) <<< 900000)) <<< 900000)) <<< 1800000)) <<< 3600000)) ||| (((((unpack15 s09) ||| ((unpack15 s10) <<< 900000)) ||| (((unpack15 s11) ||| (((unpack15 s12) ||| ((unpack15 s13) <<< 900000)) <<< 900000)) <<< 1800000)) ||| ((((unpack15 s14) ||| ((unpack15 s15) <<< 900000)) ||| (((unpack15 s16) ||| (((unpack15 s17) ||| ((unpack15 s18) <<< 900000)) <<< 900000)) <<< 1800000)) <<< 4500000)) <<< 8100000)))

def primeProduct : Nat := (m00 ||| ((m01 ||| (m02 <<< 475136)) <<< 475136))

end ExactBinary
