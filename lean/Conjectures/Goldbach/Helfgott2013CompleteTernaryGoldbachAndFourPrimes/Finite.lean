import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Certified
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover00
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover01
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover02
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover03
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover04
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover05
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover06
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover07
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover08
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover09
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover10
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover11
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover12
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover13
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover14
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover15
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover16
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover17
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover18
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover19
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover20
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover21
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover22
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover23
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover24
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover25
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover26
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover27
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover28
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover29
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover30
import Conjectures.Goldbach.Helfgott2013CompleteTernaryGoldbachAndFourPrimes.Cover31

namespace FourPrime

def offsets4194304 : List ℕ := [0, 1, 2, 4, 5, 7, 8, 10, 13, 14, 17, 19, 20, 22, 25, 28, 29, 32, 34, 35, 38, 40, 43, 47, 49, 50, 52, 53, 55, 62, 64, 67, 68, 73, 74, 77, 80, 82, 85, 88, 89, 94, 95, 97, 98, 104, 110, 112, 113, 115, 118, 119, 124, 127, 130, 133, 134, 137, 139, 140, 145, 152, 154, 155, 157, 164, 167, 172, 173, 175, 178, 182, 185, 188, 190, 193, 197, 199, 203, 208, 209, 214, 215, 218, 220, 223, 227, 229, 230, 232, 238, 242, 244, 248, 250, 260, 269, 272, 277, 280, 284, 287, 299, 302, 308, 319, 362, 365, 374]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem binary4194304 : BinaryThrough 8388612 := by
  exact binary_of_bits (w := 4194304) (bits := slimSource 4194304 2896) offsets4194304
    (fun _ => slimSource_sound (by decide) (by decide)) (by decide +kernel) (by decide +kernel)

end FourPrime

namespace ExactBinary

theorem allRows : Covered 8388614 625001627654 :=
  scan_sound (Data.G.join (Data.G.join (Data.G.join (Data.G.join (Data.G.join Data.range00 Data.range01) (Data.G.join Data.range02 Data.range03)) (Data.G.join (Data.G.join Data.range04 Data.range05) (Data.G.join Data.range06 Data.range07))) (Data.G.join (Data.G.join (Data.G.join Data.range08 Data.range09) (Data.G.join Data.range10 Data.range11)) (Data.G.join (Data.G.join Data.range12 Data.range13) (Data.G.join Data.range14 Data.range15)))) (Data.G.join (Data.G.join (Data.G.join (Data.G.join Data.range16 Data.range17) (Data.G.join Data.range18 Data.range19)) (Data.G.join (Data.G.join Data.range20 Data.range21) (Data.G.join Data.range22 Data.range23))) (Data.G.join (Data.G.join (Data.G.join Data.range24 Data.range25) (Data.G.join Data.range26 Data.range27)) (Data.G.join (Data.G.join Data.range28 Data.range29) (Data.G.join Data.range30 Data.range31)))))

theorem binary_all : FourPrime.BinaryThrough 625000000000 := by
  intro n he hl hu
  by_cases h : n ≤ 8388612
  · exact FourPrime.binary4194304 n he hl h
  · have hp := Nat.even_iff.mp he
    exact allRows n he (by omega) (by omega)

end ExactBinary
