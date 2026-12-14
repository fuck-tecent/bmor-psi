import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range
import Mathlib.Tactic.Primality

/- Bitmap lemmas adapted from FinitePostBoundaryThrough524288 (Apache-2.0). -/
namespace FiniteBitCertificate

/-- Bits at indices less than `width`. -/
def lowMask (width : ℕ) : ℕ := (1 <<< width) - 1

theorem lowMask_bit (width i : ℕ) : (lowMask width).testBit i = decide (i < width) := by
  simp [lowMask, Nat.shiftLeft_eq, Nat.testBit_two_pow_sub_one]

/-- A mask passes if it contains zero and shifting a live bit by `step`
preserves it whenever the resulting position is below `width`. -/
def advances (width step bits : ℕ) : Bool :=
  let moved := (bits <<< step) &&& lowMask width
  bits.testBit 0 && ((moved &&& bits) == moved)

theorem multiples_in_mask {width step bits : ℕ} (h : advances width step bits = true)
    (k : ℕ) (hk : step * k < width) : bits.testBit (step * k) = true := by
  simp only [advances, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hz, hs'⟩ := h
  induction k with
  | zero => simpa using hz
  | succ k ih =>
    have hle : step * k ≤ step * (k + 1) := Nat.mul_le_mul_left step (Nat.le_succ k)
    have hprev := ih (lt_of_le_of_lt hle hk)
    have hge : step ≤ step * (k + 1) := by rw [Nat.mul_succ]; omega
    have hsub : step * (k + 1) - step = step * k := by rw [Nat.mul_succ]; omega
    have hm : ((bits <<< step) &&& lowMask width).testBit (step * (k+1)) = true := by
      simp [Nat.testBit_and, Nat.testBit_shiftLeft, lowMask_bit, hk, hge, hsub, hprev]
    have hi := congrArg (fun m : ℕ => m.testBit (step * (k + 1))) hs'
    change ((((bits <<< step) &&& lowMask width) &&& bits).testBit _) =
      (((bits <<< step) &&& lowMask width).testBit _) at hi
    rwa [Nat.testBit_and, hm, Bool.true_and] at hi

def unionBy {α : Type} (f : α → ℕ) : List α → ℕ
  | [] => 0
  | a :: rest => f a ||| unionBy f rest

theorem unionBy_bit {α : Type} (f : α → ℕ) (xs : List α) (i : ℕ) :
    (unionBy f xs).testBit i = true ↔ ∃ x ∈ xs, (f x).testBit i = true := by
  induction xs with
  | nil => simp [unionBy]
  | cons x xs ih => simp [unionBy, Nat.testBit_or, ih]

/-- The denominator is odd and positive when `d ≥ 2`. The proofs below
only need the checked closure property of this proposed periodic pattern. -/
def period (width d : ℕ) : ℕ :=
  lowMask ((width / d + 1) * d) / lowMask d


end FiniteBitCertificate

namespace FastPrimeCheck
def check (n : ℕ) : Bool := decide (2 ≤ n) &&
  (List.range (Nat.sqrt n + 1)).all (fun d => decide (d < 2 ∨ ¬ d ∣ n))
theorem sound {n : ℕ} (h : check n = true) : n.Prime := by
  rw [check, Bool.and_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h.1, ?_⟩
  intro d hd hdB
  have hx := of_decide_eq_true ((List.all_eq_true.mp h.2) d (List.mem_range.mpr (by omega)))
  exact hx.resolve_left (by omega)
theorem complete {n : ℕ} (hp : n.Prime) : check n = true := by
  rw [check, Bool.and_eq_true]
  refine ⟨decide_eq_true hp.two_le, List.all_eq_true.mpr ?_⟩
  intro d hd
  apply decide_eq_true
  by_cases h : d < 2
  · exact Or.inl h
  · exact Or.inr ((Nat.prime_def_le_sqrt.mp hp).2 d (by omega)
      (by have := List.mem_range.mp hd; omega))
end FastPrimeCheck

namespace Block2p56Anchors

private theorem cert7331 : Nat.Prime 7331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 733] }])


private theorem cert53927 : Nat.Prime 53927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 457] }])


private theorem cert5608409 : Nat.Prime 5608409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 53927] }]) [cert53927]


private theorem cert26807140639109 : Nat.Prime 26807140639109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 163, 7331, 5608409] }]) [cert7331, cert5608409]


private theorem cert4503599627370313 : Nat.Prime 4503599627370313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 26807140639109] }]) [cert26807140639109]


private theorem cert72057594037925009 : Nat.Prime 72057594037925009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4503599627370313] }]) [cert4503599627370313]


private theorem cert72057594037924993 : Nat.Prime 72057594037924993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 26807140639109] }]) [cert26807140639109]


private theorem cert34613 : Nat.Prime 34613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 509] }])


private theorem cert277297 : Nat.Prime 277297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53, 109] }])


private theorem cert152513351 : Nat.Prime 152513351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 277297] }]) [cert277297]


private theorem cert72057594037924951 : Nat.Prime 72057594037924951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 13, 34613, 152513351] }]) [cert34613, cert152513351]


private theorem cert2557 : Nat.Prime 2557 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71] }])


private theorem cert46027 : Nat.Prime 46027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2557] }]) [cert2557]


private theorem cert37049 : Nat.Prime 37049 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 421] }])


private theorem cert74099 : Nat.Prime 74099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37049] }]) [cert37049]


private theorem cert148199 : Nat.Prime 148199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 74099] }]) [cert74099]


private theorem cert1164844141 : Nat.Prime 1164844141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 131, 148199] }]) [cert148199]


private theorem cert130462543793 : Nat.Prime 130462543793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 1164844141] }]) [cert1164844141]


private theorem cert72057594037924933 : Nat.Prime 72057594037924933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 46027, 130462543793] }]) [cert46027, cert130462543793]


private theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])


private theorem cert2459 : Nat.Prime 2459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1229] }]) [cert1229]


private theorem cert4919 : Nat.Prime 4919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 2459] }]) [cert2459]


private theorem cert3518863 : Nat.Prime 3518863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23, 43, 593] }])


private theorem cert84452713 : Nat.Prime 84452713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3518863] }]) [cert3518863]


private theorem cert337810853 : Nat.Prime 337810853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 84452713] }]) [cert84452713]


private theorem cert675621707 : Nat.Prime 675621707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 337810853] }]) [cert337810853]


private theorem cert72057594037924907 : Nat.Prime 72057594037924907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 293, 4919, 675621707] }]) [cert4919, cert675621707]


private theorem cert1877 : Nat.Prime 1877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67] }])


private theorem cert3407 : Nat.Prime 3407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 131] }])


private theorem cert3637 : Nat.Prime 3637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])


private theorem cert14549 : Nat.Prime 14549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3637] }]) [cert3637]


private theorem cert13025595451541 : Nat.Prime 13025595451541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 1877, 3407, 14549] }]) [cert1877, cert3407, cert14549]


private theorem cert72057594037924813 : Nat.Prime 72057594037924813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 461, 13025595451541] }]) [cert13025595451541]


private theorem cert12893 : Nat.Prime 12893 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 293] }])


private theorem cert21023 : Nat.Prime 21023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 457] }])


private theorem cert11076941 : Nat.Prime 11076941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 89, 127] }])


private theorem cert72057594037924777 : Nat.Prime 72057594037924777 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 12893, 21023, 11076941] }]) [cert12893, cert21023, cert11076941]


private theorem cert37357 : Nat.Prime 37357 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 11, 283] }])


private theorem cert305719 : Nat.Prime 305719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 29, 251] }])


private theorem cert16508827 : Nat.Prime 16508827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 305719] }]) [cert305719]


private theorem cert36028797018962381 : Nat.Prime 36028797018962381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 127, 37357, 16508827] }]) [cert37357, cert16508827]


private theorem cert72057594037924763 : Nat.Prime 72057594037924763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 36028797018962381] }]) [cert36028797018962381]


private theorem cert1879 : Nat.Prime 1879 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 313] }])


private theorem cert7517 : Nat.Prime 7517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1879] }]) [cert1879]


private theorem cert360817 : Nat.Prime 360817 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7517] }]) [cert7517]


private theorem cert4806082441 : Nat.Prime 4806082441 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 37, 360817] }]) [cert360817]


private theorem cert6132561194717 : Nat.Prime 6132561194717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29, 4806082441] }]) [cert4806082441]


private theorem cert72057594037924751 : Nat.Prime 72057594037924751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 47, 6132561194717] }]) [cert6132561194717]


private theorem cert9133 : Nat.Prime 9133 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 761] }])


private theorem cert11581098366751 : Nat.Prime 11581098366751 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 89, 157, 9133] }]) [cert9133]


private theorem cert72057594037924723 : Nat.Prime 72057594037924723 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 61, 11581098366751] }]) [cert11581098366751]


private theorem cert1321 : Nat.Prime 1321 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 11] }])


private theorem cert6761 : Nat.Prime 6761 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])


private theorem cert169822799 : Nat.Prime 169822799 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 19, 661, 6761] }]) [cert6761]


private theorem cert72057594037924717 : Nat.Prime 72057594037924717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 29, 71, 1321, 169822799] }]) [cert1321, cert169822799]


private theorem cert1433 : Nat.Prime 1433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 179] }])


private theorem cert28661 : Nat.Prime 28661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1433] }]) [cert1433]


private theorem cert14327 : Nat.Prime 14327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 19, 29] }])


private theorem cert114617 : Nat.Prime 114617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 14327] }]) [cert14327]


private theorem cert1715657000902969 : Nat.Prime 1715657000902969 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 47, 463, 28661, 114617] }]) [cert28661, cert114617]


private theorem cert72057594037924699 : Nat.Prime 72057594037924699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1715657000902969] }]) [cert1715657000902969]


private theorem cert2251 : Nat.Prime 2251 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])


private theorem cert143617 : Nat.Prime 143617 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 17] }])


private theorem cert12925531 : Nat.Prime 12925531 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 143617] }]) [cert143617]


private theorem cert72057594037924601 : Nat.Prime 72057594037924601 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 29, 61, 2251, 12925531] }]) [cert2251, cert12925531]


private theorem cert6917 : Nat.Prime 6917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 19] }])


private theorem cert456523 : Nat.Prime 456523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 6917] }]) [cert6917]


private theorem cert5527 : Nat.Prime 5527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 307] }])


private theorem cert5162219 : Nat.Prime 5162219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 467, 5527] }]) [cert5527]


private theorem cert61273464317963 : Nat.Prime 61273464317963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 456523, 5162219] }]) [cert456523, cert5162219]


private theorem cert72057594037924489 : Nat.Prime 72057594037924489 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 61273464317963] }]) [cert61273464317963]


private theorem cert138899 : Nat.Prime 138899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 1877] }]) [cert1877]


private theorem cert1913501 : Nat.Prime 1913501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 43, 89] }])


private theorem cert72057594037924487 : Nat.Prime 72057594037924487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 283, 479, 138899, 1913501] }]) [cert138899, cert1913501]


private theorem cert124067 : Nat.Prime 124067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 41, 89] }])


private theorem cert8369 : Nat.Prime 8369 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 523] }])


private theorem cert7446100157 : Nat.Prime 7446100157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 73, 277, 8369] }]) [cert8369]


private theorem cert72057594037924483 : Nat.Prime 72057594037924483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 124067, 7446100157] }]) [cert124067, cert7446100157]


private theorem cert4201 : Nat.Prime 4201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7] }])


private theorem cert75619 : Nat.Prime 75619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4201] }]) [cert4201]


private theorem cert756191 : Nat.Prime 756191 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 75619] }]) [cert75619]


private theorem cert1512383 : Nat.Prime 1512383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 756191] }]) [cert756191]


private theorem cert28183 : Nat.Prime 28183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 11, 61] }])


private theorem cert2705569 : Nat.Prime 2705569 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 28183] }]) [cert28183]


private theorem cert72057594037924471 : Nat.Prime 72057594037924471 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 587, 1512383, 2705569] }]) [cert1512383, cert2705569]


private theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])


private theorem cert1297477 : Nat.Prime 1297477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 1567] }]) [cert1567]


private theorem cert7784863 : Nat.Prime 7784863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1297477] }]) [cert1297477]


private theorem cert72057594037924441 : Nat.Prime 72057594037924441 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 11, 59, 173, 229, 7784863] }]) [cert7784863]


private theorem cert2089 : Nat.Prime 2089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29] }])


private theorem cert140221 : Nat.Prime 140221 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 19, 41] }])


private theorem cert837879000440981 : Nat.Prime 837879000440981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 47, 179, 2089, 140221] }]) [cert2089, cert140221]


private theorem cert72057594037924367 : Nat.Prime 72057594037924367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 837879000440981] }]) [cert837879000440981]


private theorem cert17004191 : Nat.Prime 17004191 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 421, 577] }])


private theorem cert72057594037924301 : Nat.Prime 72057594037924301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 23, 239, 593, 17004191] }]) [cert17004191]


private theorem cert1847 : Nat.Prime 1847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 71] }])


private theorem cert6337 : Nat.Prime 6337 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])


private theorem cert4876664458441 : Nat.Prime 4876664458441 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 37, 353, 491, 6337] }]) [cert6337]


private theorem cert72057594037924217 : Nat.Prime 72057594037924217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1847, 4876664458441] }]) [cert1847, cert4876664458441]


private theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])


private theorem cert634331 : Nat.Prime 634331 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 229, 277] }])


private theorem cert22696363181 : Nat.Prime 22696363181 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1789, 634331] }]) [cert1789, cert634331]


private theorem cert72057594037924213 : Nat.Prime 72057594037924213 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 17, 79, 197, 22696363181] }]) [cert22696363181]


private theorem cert99357119 : Nat.Prime 99357119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 19, 199, 1877] }]) [cert1877]


private theorem cert1834927273693 : Nat.Prime 1834927273693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 99357119] }]) [cert99357119]


private theorem cert72057594037924111 : Nat.Prime 72057594037924111 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 11, 17, 1834927273693] }]) [cert1834927273693]


private theorem cert1259 : Nat.Prime 1259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 37] }])


private theorem cert145681 : Nat.Prime 145681 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 607] }])


private theorem cert11548424233 : Nat.Prime 11548424233 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 367, 145681] }]) [cert145681]


private theorem cert203552525530859 : Nat.Prime 203552525530859 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1259, 11548424233] }]) [cert1259, cert11548424233]


private theorem cert72057594037924087 : Nat.Prime 72057594037924087 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 203552525530859] }]) [cert203552525530859]


private theorem cert3671 : Nat.Prime 3671 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 367] }])


private theorem cert1093 : Nat.Prime 1093 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])


private theorem cert4373 : Nat.Prime 4373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1093] }]) [cert1093]


private theorem cert5003 : Nat.Prime 5003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 61] }])


private theorem cert72057594037924009 : Nat.Prime 72057594037924009 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 17, 733, 3671, 4373, 5003] }]) [cert3671, cert4373, cert5003]


private theorem cert96779 : Nat.Prime 96779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 53, 83] }])


private theorem cert21149 : Nat.Prime 21149 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 311] }])


private theorem cert24818605289 : Nat.Prime 24818605289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 383, 21149] }]) [cert21149]


private theorem cert72057594037923931 : Nat.Prime 72057594037923931 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 96779, 24818605289] }]) [cert96779, cert24818605289]


private theorem cert1499 : Nat.Prime 1499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 107] }])


private theorem cert1303 : Nat.Prime 1303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])


private theorem cert8011740497879 : Nat.Prime 8011740497879 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 13, 23, 79, 157, 829, 1303] }]) [cert1303]


private theorem cert72057594037923727 : Nat.Prime 72057594037923727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1499, 8011740497879] }]) [cert1499, cert8011740497879]


private theorem cert2689 : Nat.Prime 2689 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7] }])


private theorem cert4813 : Nat.Prime 4813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401] }])


private theorem cert34167294481 : Nat.Prime 34167294481 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 2689, 4813] }]) [cert2689, cert4813]


private theorem cert751680478583 : Nat.Prime 751680478583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 34167294481] }]) [cert34167294481]


private theorem cert72057594037923547 : Nat.Prime 72057594037923547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 1229, 751680478583] }]) [cert1229, cert751680478583]


private theorem cert3169 : Nat.Prime 3169 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11] }])


private theorem cert830279 : Nat.Prime 830279 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 131, 3169] }]) [cert3169]


private theorem cert35982631303 : Nat.Prime 35982631303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 233, 830279] }]) [cert830279]


private theorem cert72057594037923499 : Nat.Prime 72057594037923499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 29, 677, 35982631303] }]) [cert35982631303]


private theorem cert86599 : Nat.Prime 86599 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 283] }])


private theorem cert4241 : Nat.Prime 4241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 53] }])


private theorem cert3995023 : Nat.Prime 3995023 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 157, 4241] }]) [cert4241]


private theorem cert15980093 : Nat.Prime 15980093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3995023] }]) [cert3995023]


private theorem cert72057594037923491 : Nat.Prime 72057594037923491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 127, 86599, 15980093] }]) [cert86599, cert15980093]


private theorem cert1277 : Nat.Prime 1277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 29] }])


private theorem cert9001 : Nat.Prime 9001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])


private theorem cert2344832509 : Nat.Prime 2344832509 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 1277, 9001] }]) [cert1277, cert9001]


private theorem cert72057594037923421 : Nat.Prime 72057594037923421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 43, 277, 2344832509] }]) [cert2344832509]


private theorem cert1237 : Nat.Prime 1237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])


private theorem cert210500291 : Nat.Prime 210500291 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 11, 13, 17, 1237] }]) [cert1237]


private theorem cert72057594037923409 : Nat.Prime 72057594037923409 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 31, 41, 181, 210500291] }]) [cert210500291]


private theorem cert2657 : Nat.Prime 2657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 83] }])


private theorem cert3617917213 : Nat.Prime 3617917213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 13, 83, 179, 223] }])


private theorem cert19225612069883 : Nat.Prime 19225612069883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2657, 3617917213] }]) [cert2657, cert3617917213]


private theorem cert38451224139767 : Nat.Prime 38451224139767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19225612069883] }]) [cert19225612069883]


private theorem cert72057594037923359 : Nat.Prime 72057594037923359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 937, 38451224139767] }]) [cert38451224139767]


private theorem cert2399 : Nat.Prime 2399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 109] }])


private theorem cert28789 : Nat.Prime 28789 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2399] }]) [cert2399]


private theorem cert1209139 : Nat.Prime 1209139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 28789] }]) [cert28789]


private theorem cert6569 : Nat.Prime 6569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 821] }])


private theorem cert354727 : Nat.Prime 354727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 6569] }]) [cert6569]


private theorem cert2483089001 : Nat.Prime 2483089001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 354727] }]) [cert354727]


private theorem cert6004799503160279 : Nat.Prime 6004799503160279 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 1209139, 2483089001] }]) [cert1209139, cert2483089001]


private theorem cert72057594037923349 : Nat.Prime 72057594037923349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6004799503160279] }]) [cert6004799503160279]


private theorem cert3389 : Nat.Prime 3389 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11] }])


private theorem cert203857 : Nat.Prime 203857 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 31, 137] }])


private theorem cert72057594037923341 : Nat.Prime 72057594037923341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11, 47, 131, 3389, 203857] }]) [cert3389, cert203857]


private theorem cert83663 : Nat.Prime 83663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 709] }])


private theorem cert2677217 : Nat.Prime 2677217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 83663] }]) [cert83663]


private theorem cert202613 : Nat.Prime 202613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37] }])


private theorem cert49842799 : Nat.Prime 49842799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 202613] }]) [cert202613]


private theorem cert897170383 : Nat.Prime 897170383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 49842799] }]) [cert49842799]


private theorem cert72057594037923331 : Nat.Prime 72057594037923331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 2677217, 897170383] }]) [cert2677217, cert897170383]


private theorem cert72057594037923313 : Nat.Prime 72057594037923313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 456523, 5162219] }]) [cert456523, cert5162219]


private theorem cert30593 : Nat.Prime 30593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 239] }])


private theorem cert943471 : Nat.Prime 943471 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 953] }])


private theorem cert72057594037923259 : Nat.Prime 72057594037923259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 61, 359, 30593, 943471] }]) [cert30593, cert943471]


private theorem cert2393 : Nat.Prime 2393 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 23] }])


private theorem cert4787 : Nat.Prime 4787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2393] }]) [cert2393]


private theorem cert28723 : Nat.Prime 28723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4787] }]) [cert4787]


private theorem cert58767259 : Nat.Prime 58767259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 28723] }]) [cert28723]


private theorem cert24278165107117 : Nat.Prime 24278165107117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 173, 199, 58767259] }]) [cert58767259]


private theorem cert72057594037923257 : Nat.Prime 72057594037923257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 53, 24278165107117] }]) [cert24278165107117]


private theorem cert1831 : Nat.Prime 1831 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])


private theorem cert18311 : Nat.Prime 18311 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 1831] }]) [cert1831]


private theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])


private theorem cert2039 : Nat.Prime 2039 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 1019] }]) [cert1019]


private theorem cert835500641 : Nat.Prime 835500641 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 197, 2039] }]) [cert2039]


private theorem cert72057594037923211 : Nat.Prime 72057594037923211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 157, 18311, 835500641] }]) [cert18311, cert835500641]


private theorem cert369539 : Nat.Prime 369539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 61, 233] }])


private theorem cert6510538103 : Nat.Prime 6510538103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 383, 369539] }]) [cert369539]


private theorem cert4765713891397 : Nat.Prime 4765713891397 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 61, 6510538103] }]) [cert6510538103]


private theorem cert133439988959117 : Nat.Prime 133439988959117 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 4765713891397] }]) [cert4765713891397]


private theorem cert72057594037923181 : Nat.Prime 72057594037923181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 133439988959117] }]) [cert133439988959117]


private theorem cert2887 : Nat.Prime 2887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37] }])


private theorem cert11549 : Nat.Prime 11549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2887] }]) [cert2887]


private theorem cert23099 : Nat.Prime 23099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11549] }]) [cert11549]


private theorem cert5743 : Nat.Prime 5743 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 29] }])


private theorem cert519918568177 : Nat.Prime 519918568177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 61, 631, 5743] }]) [cert5743]


private theorem cert72057594037923139 : Nat.Prime 72057594037923139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23099, 519918568177] }]) [cert23099, cert519918568177]


private theorem cert2339 : Nat.Prime 2339 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 167] }])


private theorem cert322783 : Nat.Prime 322783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 2339] }]) [cert2339]


private theorem cert12037 : Nat.Prime 12037 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 59] }])


private theorem cert17020319 : Nat.Prime 17020319 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 101, 12037] }]) [cert12037]


private theorem cert72057594037923133 : Nat.Prime 72057594037923133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1093, 322783, 17020319] }]) [cert1093, cert322783, cert17020319]


private theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])


private theorem cert134341 : Nat.Prime 134341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 2239] }]) [cert2239]


private theorem cert9721 : Nat.Prime 9721 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])


private theorem cert874891 : Nat.Prime 874891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 9721] }]) [cert9721]


private theorem cert5249347 : Nat.Prime 5249347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 874891] }]) [cert874891]


private theorem cert7052025253271 : Nat.Prime 7052025253271 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 134341, 5249347] }]) [cert134341, cert5249347]


private theorem cert72057594037923079 : Nat.Prime 72057594037923079 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 131, 7052025253271] }]) [cert7052025253271]


private theorem cert17851 : Nat.Prime 17851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])


private theorem cert337039018681 : Nat.Prime 337039018681 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 13, 19, 17851] }]) [cert17851]


private theorem cert72057594037923077 : Nat.Prime 72057594037923077 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 43, 113, 337039018681] }]) [cert337039018681]


private theorem cert4271 : Nat.Prime 4271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 61] }])


private theorem cert281887 : Nat.Prime 281887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 4271] }]) [cert4271]


private theorem cert34981 : Nat.Prime 34981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 53] }])


private theorem cert4547531 : Nat.Prime 4547531 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 13, 34981] }]) [cert34981]


private theorem cert118235807 : Nat.Prime 118235807 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 13, 4547531] }]) [cert4547531]


private theorem cert72057594037923059 : Nat.Prime 72057594037923059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 47, 281887, 118235807] }]) [cert281887, cert118235807]


private theorem cert68917 : Nat.Prime 68917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5743] }]) [cert5743]


private theorem cert4871 : Nat.Prime 4871 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 487] }])


private theorem cert6211 : Nat.Prime 6211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23] }])


private theorem cert907613431 : Nat.Prime 907613431 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 4871, 6211] }]) [cert4871, cert6211]


private theorem cert174261778753 : Nat.Prime 174261778753 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 907613431] }]) [cert907613431]


private theorem cert72057594037923007 : Nat.Prime 72057594037923007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 68917, 174261778753] }]) [cert68917, cert174261778753]


private theorem cert2593 : Nat.Prime 2593 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3] }])


private theorem cert23563 : Nat.Prime 23563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 17] }])


private theorem cert1649411 : Nat.Prime 1649411 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 23563] }]) [cert23563]


private theorem cert102646145353 : Nat.Prime 102646145353 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2593, 1649411] }]) [cert2593, cert1649411]


private theorem cert615876872119 : Nat.Prime 615876872119 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 102646145353] }]) [cert102646145353]


private theorem cert72057594037923001 : Nat.Prime 72057594037923001 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 13, 615876872119] }]) [cert615876872119]


private theorem cert3943 : Nat.Prime 3943 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 73] }])


private theorem cert2129221 : Nat.Prime 2129221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 3943] }]) [cert3943]


private theorem cert43961 : Nat.Prime 43961 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 157] }])


private theorem cert64095139 : Nat.Prime 64095139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43961] }]) [cert43961]


private theorem cert5640372233 : Nat.Prime 5640372233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 64095139] }]) [cert64095139]


private theorem cert72057594037922959 : Nat.Prime 72057594037922959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2129221, 5640372233] }]) [cert2129221, cert5640372233]


private theorem cert2551 : Nat.Prime 2551 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])


private theorem cert11908069 : Nat.Prime 11908069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 389, 2551] }]) [cert2551]


private theorem cert15269 : Nat.Prime 15269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 347] }])


private theorem cert30539 : Nat.Prime 30539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 15269] }]) [cert15269]


private theorem cert244313 : Nat.Prime 244313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 30539] }]) [cert30539]


private theorem cert488627 : Nat.Prime 488627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 244313] }]) [cert244313]


private theorem cert42021923 : Nat.Prime 42021923 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 488627] }]) [cert488627]


private theorem cert72057594037922929 : Nat.Prime 72057594037922929 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 11908069, 42021923] }]) [cert11908069, cert42021923]


private theorem cert1002403 : Nat.Prime 1002403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 977] }])


private theorem cert12841 : Nat.Prime 12841 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 107] }])


private theorem cert77047 : Nat.Prime 77047 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 12841] }]) [cert12841]


private theorem cert19261751 : Nat.Prime 19261751 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 77047] }]) [cert77047]


private theorem cert38616073975307 : Nat.Prime 38616073975307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1002403, 19261751] }]) [cert1002403, cert19261751]


private theorem cert72057594037922863 : Nat.Prime 72057594037922863 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 311, 38616073975307] }]) [cert38616073975307]


private theorem cert2347 : Nat.Prime 2347 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 23] }])


private theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])


private theorem cert84642869 : Nat.Prime 84642869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 263, 1319] }]) [cert1319]


private theorem cert30640718579 : Nat.Prime 30640718579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 181, 84642869] }]) [cert84642869]


private theorem cert72057594037922827 : Nat.Prime 72057594037922827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 167, 2347, 30640718579] }]) [cert2347, cert30640718579]


private theorem cert7193 : Nat.Prime 7193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 31] }])


private theorem cert3539 : Nat.Prime 3539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 61] }])


private theorem cert7079 : Nat.Prime 7079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3539] }]) [cert3539]


private theorem cert14159 : Nat.Prime 14159 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 7079] }]) [cert7079]


private theorem cert39359 : Nat.Prime 39359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 1789] }]) [cert1789]


private theorem cert72057594037922809 : Nat.Prime 72057594037922809 := by
  primality (cert := .witnesses [.lucas { root := 33, primeFactors := [2, 3, 7, 107, 7193, 14159, 39359] }]) [cert7193, cert14159, cert39359]


private theorem cert3851 : Nat.Prime 3851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11] }])


private theorem cert7703 : Nat.Prime 7703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3851] }]) [cert3851]


private theorem cert277309 : Nat.Prime 277309 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7703] }]) [cert7703]


private theorem cert638808457783 : Nat.Prime 638808457783 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 19, 167, 277309] }]) [cert277309]


private theorem cert191642537334901 : Nat.Prime 191642537334901 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 638808457783] }]) [cert638808457783]


private theorem cert72057594037922777 : Nat.Prime 72057594037922777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 191642537334901] }]) [cert191642537334901]


private theorem cert14821 : Nat.Prime 14821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 19] }])


private theorem cert1523 : Nat.Prime 1523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 761] }])


private theorem cert45691 : Nat.Prime 45691 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 1523] }]) [cert1523]


private theorem cert409259 : Nat.Prime 409259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 12037] }]) [cert12037]


private theorem cert72057594037922741 : Nat.Prime 72057594037922741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 14821, 45691, 409259] }]) [cert14821, cert45691, cert409259]


private theorem cert3727 : Nat.Prime 3727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 23] }])


private theorem cert12041 : Nat.Prime 12041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 43] }])


private theorem cert2243840351 : Nat.Prime 2243840351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 3727, 12041] }]) [cert3727, cert12041]


private theorem cert12009599006320453 : Nat.Prime 12009599006320453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 577, 773, 2243840351] }]) [cert2243840351]


private theorem cert72057594037922719 : Nat.Prime 72057594037922719 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 12009599006320453] }]) [cert12009599006320453]


private theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])


private theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])


private theorem cert24941953 : Nat.Prime 24941953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1031] }]) [cert1031]


private theorem cert992939148931 : Nat.Prime 992939148931 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1327, 24941953] }]) [cert1327, cert24941953]


private theorem cert72057594037922671 : Nat.Prime 72057594037922671 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41, 59, 992939148931] }]) [cert992939148931]


private theorem cert7237 : Nat.Prime 7237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67] }])


private theorem cert144481 : Nat.Prime 144481 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7, 43] }])


private theorem cert783119 : Nat.Prime 783119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 61, 131] }])


private theorem cert34457237 : Nat.Prime 34457237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 783119] }]) [cert783119]


private theorem cert72057594037922579 : Nat.Prime 72057594037922579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7237, 144481, 34457237] }]) [cert7237, cert144481, cert34457237]


private theorem cert3347 : Nat.Prime 3347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 239] }])


private theorem cert1427 : Nat.Prime 1427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 31] }])


private theorem cert28541 : Nat.Prime 28541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1427] }]) [cert1427]


private theorem cert42126517 : Nat.Prime 42126517 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 41, 28541] }]) [cert28541]


private theorem cert15334052189 : Nat.Prime 15334052189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 42126517] }]) [cert42126517]


private theorem cert72057594037922533 : Nat.Prime 72057594037922533 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 3347, 15334052189] }]) [cert3347, cert15334052189]


private theorem cert3083 : Nat.Prime 3083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 67] }])


private theorem cert9629 : Nat.Prime 9629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 83] }])


private theorem cert134807 : Nat.Prime 134807 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 9629] }]) [cert9629]


private theorem cert79797116353 : Nat.Prime 79797116353 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3083, 134807] }]) [cert3083, cert134807]


private theorem cert72057594037922531 : Nat.Prime 72057594037922531 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 73, 1237, 79797116353] }]) [cert1237, cert79797116353]


private theorem cert246889 : Nat.Prime 246889 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 127] }])


private theorem cert888800401 : Nat.Prime 888800401 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 246889] }]) [cert246889]


private theorem cert15998407219 : Nat.Prime 15998407219 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 888800401] }]) [cert888800401]


private theorem cert72057594037922513 : Nat.Prime 72057594037922513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 29, 571, 15998407219] }]) [cert15998407219]


private theorem cert1061 : Nat.Prime 1061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 53] }])


private theorem cert6221 : Nat.Prime 6221 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 311] }])


private theorem cert74888399 : Nat.Prime 74888399 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 13, 463, 6221] }]) [cert6221]


private theorem cert149776799 : Nat.Prime 149776799 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 74888399] }]) [cert74888399]


private theorem cert32651342183 : Nat.Prime 32651342183 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 109, 149776799] }]) [cert149776799]


private theorem cert65302684367 : Nat.Prime 65302684367 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 32651342183] }]) [cert32651342183]


private theorem cert9007199254740311 : Nat.Prime 9007199254740311 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 5, 13, 1061, 65302684367] }]) [cert1061, cert65302684367]


private theorem cert72057594037922489 : Nat.Prime 72057594037922489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 9007199254740311] }]) [cert9007199254740311]


private theorem cert13901 : Nat.Prime 13901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 139] }])


private theorem cert27803 : Nat.Prime 27803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13901] }]) [cert13901]


private theorem cert19740131 : Nat.Prime 19740131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 71, 27803] }]) [cert27803]


private theorem cert134430292111 : Nat.Prime 134430292111 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 227, 19740131] }]) [cert19740131]


private theorem cert72057594037922443 : Nat.Prime 72057594037922443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 97, 307, 134430292111] }]) [cert134430292111]


private theorem cert255841 : Nat.Prime 255841 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13, 41] }])


private theorem cert14029 : Nat.Prime 14029 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 167] }])


private theorem cert5416344379 : Nat.Prime 5416344379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 89, 241, 14029] }]) [cert14029]


private theorem cert72057594037922429 : Nat.Prime 72057594037922429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 255841, 5416344379] }]) [cert255841, cert5416344379]


private theorem cert2069 : Nat.Prime 2069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 47] }])


private theorem cert16553 : Nat.Prime 16553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2069] }]) [cert2069]


private theorem cert66874121 : Nat.Prime 66874121 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 101, 16553] }]) [cert16553]


private theorem cert72057594037922417 : Nat.Prime 72057594037922417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 31, 89, 317, 66874121] }]) [cert66874121]


private theorem cert12329 : Nat.Prime 12329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 67] }])


private theorem cert147949 : Nat.Prime 147949 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 12329] }]) [cert12329]


private theorem cert3011058049 : Nat.Prime 3011058049 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 53, 147949] }]) [cert147949]


private theorem cert72057594037922413 : Nat.Prime 72057594037922413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 811, 2459, 3011058049] }]) [cert2459, cert3011058049]


private theorem cert72057594037922401 : Nat.Prime 72057594037922401 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 47, 638808457783] }]) [cert638808457783]


private theorem cert5431 : Nat.Prime 5431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 181] }])


private theorem cert28297 : Nat.Prime 28297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 131] }])


private theorem cert4610430211 : Nat.Prime 4610430211 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 5431, 28297] }]) [cert5431, cert28297]


private theorem cert1041957227687 : Nat.Prime 1041957227687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 4610430211] }]) [cert4610430211]


private theorem cert318838911672223 : Nat.Prime 318838911672223 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 1041957227687] }]) [cert1041957227687]


private theorem cert72057594037922399 : Nat.Prime 72057594037922399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 113, 318838911672223] }]) [cert318838911672223]


private theorem cert4801 : Nat.Prime 4801 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])


private theorem cert17837 : Nat.Prime 17837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13] }])


private theorem cert47251 : Nat.Prime 47251 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7] }])


private theorem cert5008607 : Nat.Prime 5008607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 53, 47251] }]) [cert47251]


private theorem cert420722989 : Nat.Prime 420722989 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 5008607] }]) [cert5008607]


private theorem cert72057594037922387 : Nat.Prime 72057594037922387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4801, 17837, 420722989] }]) [cert4801, cert17837, cert420722989]


private theorem cert8849 : Nat.Prime 8849 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 79] }])


private theorem cert106189 : Nat.Prime 106189 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 8849] }]) [cert8849]


private theorem cert190290689 : Nat.Prime 190290689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 106189] }]) [cert106189]


private theorem cert72057594037922351 : Nat.Prime 72057594037922351 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 5, 11, 13, 211, 251, 190290689] }]) [cert190290689]


private theorem cert100741 : Nat.Prime 100741 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 23, 73] }])


private theorem cert10275583 : Nat.Prime 10275583 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 100741] }]) [cert100741]


private theorem cert2137 : Nat.Prime 2137 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 89] }])


private theorem cert7214513 : Nat.Prime 7214513 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 211, 2137] }]) [cert2137]


private theorem cert1168751107 : Nat.Prime 1168751107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7214513] }]) [cert7214513]


private theorem cert72057594037922287 : Nat.Prime 72057594037922287 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 10275583, 1168751107] }]) [cert10275583, cert1168751107]


private theorem cert1217 : Nat.Prime 1217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19] }])


private theorem cert2803 : Nat.Prime 2803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 467] }])


private theorem cert1811 : Nat.Prime 1811 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 181] }])


private theorem cert3622001 : Nat.Prime 3622001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1811] }]) [cert1811]


private theorem cert29604599029549 : Nat.Prime 29604599029549 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 2803, 3622001] }]) [cert2803, cert3622001]


private theorem cert72057594037922267 : Nat.Prime 72057594037922267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1217, 29604599029549] }]) [cert1217, cert29604599029549]


private theorem cert5689 : Nat.Prime 5689 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 79] }])


private theorem cert32309 : Nat.Prime 32309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 197] }])


private theorem cert21970121 : Nat.Prime 21970121 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 17, 32309] }]) [cert32309]


private theorem cert43940243 : Nat.Prime 43940243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21970121] }]) [cert21970121]


private theorem cert72057594037922167 : Nat.Prime 72057594037922167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 107, 449, 5689, 43940243] }]) [cert5689, cert43940243]


private theorem cert1787 : Nat.Prime 1787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 47] }])


private theorem cert10723 : Nat.Prime 10723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1787] }]) [cert1787]


private theorem cert1844357 : Nat.Prime 1844357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 10723] }]) [cert10723]


private theorem cert995952781 : Nat.Prime 995952781 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 1844357] }]) [cert1844357]


private theorem cert2730902525503 : Nat.Prime 2730902525503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 457, 995952781] }]) [cert995952781]


private theorem cert72057594037922159 : Nat.Prime 72057594037922159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 79, 167, 2730902525503] }]) [cert2730902525503]


private theorem cert11719 : Nat.Prime 11719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])


private theorem cert984397 : Nat.Prime 984397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11719] }]) [cert11719]


private theorem cert65179 : Nat.Prime 65179 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 71] }])


private theorem cert1173223 : Nat.Prime 1173223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 65179] }]) [cert65179]


private theorem cert72057594037922153 : Nat.Prime 72057594037922153 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 709, 984397, 1173223] }]) [cert984397, cert1173223]


private theorem cert54727 : Nat.Prime 54727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 1303] }]) [cert1303]


private theorem cert101510157043 : Nat.Prime 101510157043 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 701, 54727] }]) [cert54727]


private theorem cert11369137588817 : Nat.Prime 11369137588817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 101510157043] }]) [cert101510157043]


private theorem cert72057594037922147 : Nat.Prime 72057594037922147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3169, 11369137588817] }]) [cert3169, cert11369137588817]


private theorem cert10259 : Nat.Prime 10259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 223] }])


private theorem cert58147 : Nat.Prime 58147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 881] }])


private theorem cert4535467 : Nat.Prime 4535467 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 13, 58147] }]) [cert58147]


private theorem cert3511920949309 : Nat.Prime 3511920949309 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 137, 157, 4535467] }]) [cert4535467]


private theorem cert72057594037922063 : Nat.Prime 72057594037922063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 10259, 3511920949309] }]) [cert10259, cert3511920949309]


private theorem cert2971 : Nat.Prime 2971 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 11] }])


private theorem cert1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])


private theorem cert3863 : Nat.Prime 3863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1931] }]) [cert1931]


private theorem cert7727 : Nat.Prime 7727 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3863] }]) [cert3863]


private theorem cert61057 : Nat.Prime 61057 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 53] }])


private theorem cert18683443 : Nat.Prime 18683443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 61057] }]) [cert61057]


private theorem cert866201784367 : Nat.Prime 866201784367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7727, 18683443] }]) [cert7727, cert18683443]


private theorem cert72057594037921997 : Nat.Prime 72057594037921997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2971, 866201784367] }]) [cert2971, cert866201784367]


private theorem cert13691 : Nat.Prime 13691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 37] }])


private theorem cert273821 : Nat.Prime 273821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13691] }]) [cert13691]


private theorem cert26317 : Nat.Prime 26317 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 17, 43] }])


private theorem cert105269 : Nat.Prime 105269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 26317] }]) [cert26317]


private theorem cert1473767 : Nat.Prime 1473767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 105269] }]) [cert105269]


private theorem cert3002399751580081 : Nat.Prime 3002399751580081 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 31, 273821, 1473767] }]) [cert273821, cert1473767]


private theorem cert18014398509480487 : Nat.Prime 18014398509480487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 3002399751580081] }]) [cert3002399751580081]


private theorem cert72057594037921949 : Nat.Prime 72057594037921949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18014398509480487] }]) [cert18014398509480487]


private theorem cert652541 : Nat.Prime 652541 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 59, 79] }])


private theorem cert2371 : Nat.Prime 2371 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 79] }])


private theorem cert52163 : Nat.Prime 52163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 2371] }]) [cert2371]


private theorem cert19091659 : Nat.Prime 19091659 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 52163] }]) [cert52163]


private theorem cert72057594037921897 : Nat.Prime 72057594037921897 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 241, 652541, 19091659] }]) [cert652541, cert19091659]


private theorem cert1815001 : Nat.Prime 1815001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11] }])


private theorem cert4289 : Nat.Prime 4289 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 67] }])


private theorem cert11794751 : Nat.Prime 11794751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 4289] }]) [cert4289]


private theorem cert72057594037921867 : Nat.Prime 72057594037921867 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 17, 1815001, 11794751] }]) [cert1815001, cert11794751]


private theorem cert178869497 : Nat.Prime 178869497 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 13, 19, 131, 691] }])


private theorem cert537743239088969 : Nat.Prime 537743239088969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 127, 269, 178869497] }]) [cert178869497]


private theorem cert72057594037921847 : Nat.Prime 72057594037921847 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 67, 537743239088969] }]) [cert537743239088969]


private theorem cert42979 : Nat.Prime 42979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 19, 29] }])


private theorem cert497117 : Nat.Prime 497117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 31, 211] }])


private theorem cert72057594037921801 : Nat.Prime 72057594037921801 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 11, 73, 42979, 497117] }]) [cert42979, cert497117]


private theorem cert163117 : Nat.Prime 163117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 197] }])


private theorem cert23719 : Nat.Prime 23719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 67] }])


private theorem cert640223249 : Nat.Prime 640223249 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 241, 23719] }]) [cert23719]


private theorem cert72057594037921771 : Nat.Prime 72057594037921771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 23, 163117, 640223249] }]) [cert163117, cert640223249]


private theorem cert23633 : Nat.Prime 23633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 211] }])


private theorem cert22172386069 : Nat.Prime 22172386069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 17, 73, 23633] }]) [cert23633]


private theorem cert72057594037921721 : Nat.Prime 72057594037921721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 113, 719, 22172386069] }]) [cert22172386069]


private theorem cert1549 : Nat.Prime 1549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43] }])


private theorem cert6197 : Nat.Prime 6197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1549] }]) [cert1549]


private theorem cert260959 : Nat.Prime 260959 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 23, 31, 61] }])


private theorem cert405073 : Nat.Prime 405073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 97] }])


private theorem cert72057594037921691 : Nat.Prime 72057594037921691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 6197, 260959, 405073] }]) [cert6197, cert260959, cert405073]


private theorem cert16987 : Nat.Prime 16987 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 19, 149] }])


private theorem cert577559 : Nat.Prime 577559 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 17, 16987] }]) [cert16987]


private theorem cert1559 : Nat.Prime 1559 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 19, 41] }])


private theorem cert37715329 : Nat.Prime 37715329 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 1559] }]) [cert1559]


private theorem cert72057594037921589 : Nat.Prime 72057594037921589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 827, 577559, 37715329] }]) [cert577559, cert37715329]


private theorem cert12907 : Nat.Prime 12907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 239] }])


private theorem cert1619 : Nat.Prime 1619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 809] }])


private theorem cert11630897 : Nat.Prime 11630897 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 449, 1619] }]) [cert1619]


private theorem cert48038396025281 : Nat.Prime 48038396025281 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 12907, 11630897] }]) [cert12907, cert11630897]


private theorem cert72057594037921501 : Nat.Prime 72057594037921501 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 48038396025281] }]) [cert48038396025281]


private theorem cert2423 : Nat.Prime 2423 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 173] }])


private theorem cert182957 : Nat.Prime 182957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 863] }])


private theorem cert1058611888669 : Nat.Prime 1058611888669 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 199, 2423, 182957] }]) [cert2423, cert182957]


private theorem cert72057594037921493 : Nat.Prime 72057594037921493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 13, 17, 1058611888669] }]) [cert1058611888669]


private theorem cert3483841 : Nat.Prime 3483841 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 19, 191] }])


private theorem cert5380691 : Nat.Prime 5380691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 79, 139] }])


private theorem cert37490943828263 : Nat.Prime 37490943828263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3483841, 5380691] }]) [cert3483841, cert5380691]


private theorem cert72057594037921487 : Nat.Prime 72057594037921487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 37490943828263] }]) [cert37490943828263]


private theorem cert6977 : Nat.Prime 6977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 109] }])


private theorem cert100811 : Nat.Prime 100811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 593] }])


private theorem cert38113 : Nat.Prime 38113 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 397] }])


private theorem cert609809 : Nat.Prime 609809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 38113] }]) [cert38113]


private theorem cert6004799503160123 : Nat.Prime 6004799503160123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 6977, 100811, 609809] }]) [cert6977, cert100811, cert609809]


private theorem cert72057594037921477 : Nat.Prime 72057594037921477 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 6004799503160123] }]) [cert6004799503160123]


private theorem cert1613 : Nat.Prime 1613 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31] }])


private theorem cert27241 : Nat.Prime 27241 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 227] }])


private theorem cert32801 : Nat.Prime 32801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 41] }])


private theorem cert72057594037921469 : Nat.Prime 72057594037921469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 29, 431, 1613, 27241, 32801] }]) [cert1613, cert27241, cert32801]


private theorem cert1511 : Nat.Prime 1511 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 151] }])


private theorem cert18133 : Nat.Prime 18133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1511] }]) [cert1511]


private theorem cert72533 : Nat.Prime 72533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18133] }]) [cert18133]


private theorem cert46751 : Nat.Prime 46751 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 17] }])


private theorem cert49672282987 : Nat.Prime 49672282987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 881, 46751] }]) [cert46751]


private theorem cert72057594037921421 : Nat.Prime 72057594037921421 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 72533, 49672282987] }]) [cert72533, cert49672282987]


private theorem cert3259 : Nat.Prime 3259 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])


private theorem cert13037 : Nat.Prime 13037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3259] }]) [cert3259]


private theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])


private theorem cert3424409 : Nat.Prime 3424409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 19, 1733] }]) [cert1733]


private theorem cert27395273 : Nat.Prime 27395273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3424409] }]) [cert3424409]


private theorem cert72057594037921357 : Nat.Prime 72057594037921357 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 23, 43, 13037, 27395273] }]) [cert13037, cert27395273]


private theorem cert91867 : Nat.Prime 91867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 61, 251] }])


private theorem cert19173967 : Nat.Prime 19173967 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 456523] }]) [cert456523]


private theorem cert72057594037921213 : Nat.Prime 72057594037921213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 487, 91867, 19173967] }]) [cert91867, cert19173967]


private theorem cert56713 : Nat.Prime 56713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 139] }])


private theorem cert59833 : Nat.Prime 59833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 277] }])


private theorem cert268051841 : Nat.Prime 268051841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 59833] }]) [cert59833]


private theorem cert91212144351799 : Nat.Prime 91212144351799 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 56713, 268051841] }]) [cert56713, cert268051841]


private theorem cert72057594037921211 : Nat.Prime 72057594037921211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 79, 91212144351799] }]) [cert91212144351799]


private theorem cert52021 : Nat.Prime 52021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17] }])


private theorem cert4057639 : Nat.Prime 4057639 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 52021] }]) [cert52021]


private theorem cert152533 : Nat.Prime 152533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 223] }])


private theorem cert19219159 : Nat.Prime 19219159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 152533] }]) [cert152533]


private theorem cert2959750487 : Nat.Prime 2959750487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 19219159] }]) [cert19219159]


private theorem cert72057594037921159 : Nat.Prime 72057594037921159 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4057639, 2959750487] }]) [cert4057639, cert2959750487]


private theorem cert2633 : Nat.Prime 2633 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])


private theorem cert59077 : Nat.Prime 59077 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 547] }])


private theorem cert3216977 : Nat.Prime 3216977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 28723] }]) [cert28723]


private theorem cert25735817 : Nat.Prime 25735817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3216977] }]) [cert3216977]


private theorem cert72057594037921147 : Nat.Prime 72057594037921147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2633, 59077, 25735817] }]) [cert2633, cert59077, cert25735817]


private theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])


private theorem cert10759117 : Nat.Prime 10759117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 43, 719] }])


private theorem cert72057594037921043 : Nat.Prime 72057594037921043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 113, 401, 1103, 10759117] }]) [cert1103, cert10759117]


private theorem cert12497 : Nat.Prime 12497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 71] }])


private theorem cert3599137 : Nat.Prime 3599137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 12497] }]) [cert12497]


private theorem cert249499 : Nat.Prime 249499 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 83, 167] }])


private theorem cert1112266543 : Nat.Prime 1112266543 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 743, 249499] }]) [cert249499]


private theorem cert72057594037921039 : Nat.Prime 72057594037921039 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 3599137, 1112266543] }]) [cert3599137, cert1112266543]


private theorem cert41647 : Nat.Prime 41647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 631] }])


private theorem cert1999 : Nat.Prime 1999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37] }])


private theorem cert2671 : Nat.Prime 2671 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 89] }])


private theorem cert64071949 : Nat.Prime 64071949 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 1999, 2671] }]) [cert1999, cert2671]


private theorem cert72057594037921013 : Nat.Prime 72057594037921013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 157, 41647, 64071949] }]) [cert41647, cert64071949]


private theorem cert1453 : Nat.Prime 1453 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11] }])


private theorem cert8719 : Nat.Prime 8719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1453] }]) [cert1453]


private theorem cert34877 : Nat.Prime 34877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8719] }]) [cert8719]


private theorem cert1173121 : Nat.Prime 1173121 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 13, 47] }])


private theorem cert1033024543939 : Nat.Prime 1033024543939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 709, 1173121] }]) [cert1173121]


private theorem cert72057594037921007 : Nat.Prime 72057594037921007 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 34877, 1033024543939] }]) [cert34877, cert1033024543939]


private theorem cert3313 : Nat.Prime 3313 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 23] }])


private theorem cert1565141 : Nat.Prime 1565141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 139, 563] }])


private theorem cert9390847 : Nat.Prime 9390847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1565141] }]) [cert1565141]


private theorem cert4883240441 : Nat.Prime 4883240441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 9390847] }]) [cert9390847]


private theorem cert72057594037920983 : Nat.Prime 72057594037920983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 131, 3313, 4883240441] }]) [cert3313, cert4883240441]


private theorem cert565379 : Nat.Prime 565379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 31, 829] }])


private theorem cert72057594037920949 : Nat.Prime 72057594037920949 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 17, 41, 509, 587, 565379] }]) [cert565379]


private theorem cert27617 : Nat.Prime 27617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 863] }])


private theorem cert22857430987 : Nat.Prime 22857430987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 131, 27617] }]) [cert27617]


private theorem cert3108610614233 : Nat.Prime 3108610614233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 22857430987] }]) [cert22857430987]


private theorem cert72057594037920941 : Nat.Prime 72057594037920941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 61, 3108610614233] }]) [cert3108610614233]


private theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])


private theorem cert299701 : Nat.Prime 299701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])


private theorem cert14731 : Nat.Prime 14731 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 491] }])


private theorem cert147311 : Nat.Prime 147311 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 14731] }]) [cert14731]


private theorem cert10017149 : Nat.Prime 10017149 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 147311] }]) [cert147311]


private theorem cert72057594037920899 : Nat.Prime 72057594037920899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 1091, 299701, 10017149] }]) [cert1091, cert299701, cert10017149]


private theorem cert2341 : Nat.Prime 2341 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 13] }])


private theorem cert254071 : Nat.Prime 254071 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 941] }])


private theorem cert3123040733 : Nat.Prime 3123040733 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 439, 254071] }]) [cert254071]


private theorem cert43722570263 : Nat.Prime 43722570263 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 7, 3123040733] }]) [cert3123040733]


private theorem cert72057594037920833 : Nat.Prime 72057594037920833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 2341, 43722570263] }]) [cert2341, cert43722570263]


private theorem cert18149 : Nat.Prime 18149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 349] }])


private theorem cert36299 : Nat.Prime 36299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18149] }]) [cert18149]


private theorem cert1009547789 : Nat.Prime 1009547789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 409, 36299] }]) [cert36299]


private theorem cert72057594037920791 : Nat.Prime 72057594037920791 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 5, 13, 677, 811, 1009547789] }]) [cert1009547789]


private theorem cert15619 : Nat.Prime 15619 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 137] }])


private theorem cert2543 : Nat.Prime 2543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 41] }])


private theorem cert3280471 : Nat.Prime 3280471 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 43, 2543] }]) [cert2543]


private theorem cert923815308178471 : Nat.Prime 923815308178471 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 601, 15619, 3280471] }]) [cert15619, cert3280471]


private theorem cert72057594037920739 : Nat.Prime 72057594037920739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 923815308178471] }]) [cert923815308178471]


private theorem cert7583 : Nat.Prime 7583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 223] }])


private theorem cert14627 : Nat.Prime 14627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 103] }])


private theorem cert1521209 : Nat.Prime 1521209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 14627] }]) [cert14627]


private theorem cert72057594037920737 : Nat.Prime 72057594037920737 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 79, 353, 7583, 1521209] }]) [cert7583, cert1521209]


private theorem cert1801 : Nat.Prime 1801 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])


private theorem cert21613 : Nat.Prime 21613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1801] }]) [cert1801]


private theorem cert34603 : Nat.Prime 34603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 73, 79] }])


private theorem cert1384121 : Nat.Prime 1384121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 34603] }]) [cert34603]


private theorem cert72057594037920713 : Nat.Prime 72057594037920713 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 19, 23, 53, 21613, 1384121] }]) [cert21613, cert1384121]


private theorem cert20011 : Nat.Prime 20011 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 23, 29] }])


private theorem cert49789 : Nat.Prime 49789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 461] }])


private theorem cert2582971 : Nat.Prime 2582971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 37, 179] }])


private theorem cert72057594037920653 : Nat.Prime 72057594037920653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 20011, 49789, 2582971] }]) [cert20011, cert49789, cert2582971]


private theorem cert90749 : Nat.Prime 90749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 463] }])


private theorem cert103643 : Nat.Prime 103643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 11, 673] }])


private theorem cert1029394200541723 : Nat.Prime 1029394200541723 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 29, 37, 90749, 103643] }]) [cert90749, cert103643]


private theorem cert72057594037920611 : Nat.Prime 72057594037920611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 1029394200541723] }]) [cert1029394200541723]


private theorem cert23173 : Nat.Prime 23173 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1931] }]) [cert1931]


private theorem cert6359 : Nat.Prime 6359 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 17] }])


private theorem cert132445253 : Nat.Prime 132445253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 127, 6359] }]) [cert6359]


private theorem cert72057594037920583 : Nat.Prime 72057594037920583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13, 43, 23173, 132445253] }]) [cert23173, cert132445253]


private theorem cert547661 : Nat.Prime 547661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 139, 197] }])


private theorem cert3798903101957 : Nat.Prime 3798903101957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 107, 853, 547661] }]) [cert547661]


private theorem cert72057594037920377 : Nat.Prime 72057594037920377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2371, 3798903101957] }]) [cert2371, cert3798903101957]


private theorem cert9323 : Nat.Prime 9323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 79] }])


private theorem cert10512461 : Nat.Prime 10512461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 17, 631] }])


private theorem cert276036200939 : Nat.Prime 276036200939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 691, 10512461] }]) [cert10512461]


private theorem cert72057594037920317 : Nat.Prime 72057594037920317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 9323, 276036200939] }]) [cert9323, cert276036200939]


private theorem cert11351 : Nat.Prime 11351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 227] }])


private theorem cert15233 : Nat.Prime 15233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 17] }])


private theorem cert150991 : Nat.Prime 150991 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 7, 719] }])


private theorem cert9059461 : Nat.Prime 9059461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 150991] }]) [cert150991]


private theorem cert72057594037920299 : Nat.Prime 72057594037920299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 11351, 15233, 9059461] }]) [cert11351, cert15233, cert9059461]


private theorem cert30781 : Nat.Prime 30781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])


private theorem cert5227 : Nat.Prime 5227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 67] }])


private theorem cert1223119 : Nat.Prime 1223119 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 13, 5227] }]) [cert5227]


private theorem cert599328311 : Nat.Prime 599328311 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 1223119] }]) [cert1223119]


private theorem cert72057594037920247 : Nat.Prime 72057594037920247 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 31, 30781, 599328311] }]) [cert30781, cert599328311]


private theorem cert15733 : Nat.Prime 15733 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 19, 23] }])


private theorem cert28225003 : Nat.Prime 28225003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 23, 15733] }]) [cert15733]


private theorem cert349481987147 : Nat.Prime 349481987147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 151, 28225003] }]) [cert28225003]


private theorem cert23065811151703 : Nat.Prime 23065811151703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 349481987147] }]) [cert349481987147]


private theorem cert72057594037920173 : Nat.Prime 72057594037920173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 71, 23065811151703] }]) [cert23065811151703]


private theorem cert2301941 : Nat.Prime 2301941 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 179, 643] }])


private theorem cert1753 : Nat.Prime 1753 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 73] }])


private theorem cert35410601 : Nat.Prime 35410601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 101, 1753] }]) [cert1753]


private theorem cert70821203 : Nat.Prime 70821203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 35410601] }]) [cert35410601]


private theorem cert72057594037920167 : Nat.Prime 72057594037920167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 17, 2301941, 70821203] }]) [cert2301941, cert70821203]


private theorem cert36583 : Nat.Prime 36583 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 13, 67] }])


private theorem cert140761 : Nat.Prime 140761 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 23] }])


private theorem cert368243 : Nat.Prime 368243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29, 907] }])


private theorem cert72057594037920143 : Nat.Prime 72057594037920143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 36583, 140761, 368243] }]) [cert36583, cert140761, cert368243]


private theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])


private theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]


private theorem cert7607 : Nat.Prime 7607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3803] }]) [cert3803]


private theorem cert8663 : Nat.Prime 8663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 61, 71] }])


private theorem cert34673 : Nat.Prime 34673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 197] }])


private theorem cert18014398509480013 : Nat.Prime 18014398509480013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 73, 7607, 8663, 34673] }]) [cert7607, cert8663, cert34673]


private theorem cert72057594037920053 : Nat.Prime 72057594037920053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18014398509480013] }]) [cert18014398509480013]


private theorem cert221281 : Nat.Prime 221281 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 461] }])


private theorem cert5881 : Nat.Prime 5881 := by
  primality (cert := .witnesses [.lucas { root := 31, primeFactors := [2, 3, 5, 7] }])


private theorem cert29357953 : Nat.Prime 29357953 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 13, 5881] }]) [cert5881]


private theorem cert72057594037919957 : Nat.Prime 72057594037919957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47, 59, 221281, 29357953] }]) [cert221281, cert29357953]


private theorem cert4793 : Nat.Prime 4793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 599] }])


private theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])


private theorem cert146989 : Nat.Prime 146989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1361] }]) [cert1361]


private theorem cert718776211 : Nat.Prime 718776211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 163, 146989] }]) [cert146989]


private theorem cert72057594037919869 : Nat.Prime 72057594037919869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 83, 4793, 718776211] }]) [cert4793, cert718776211]


private theorem cert4051 : Nat.Prime 4051 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5] }])


private theorem cert11933 : Nat.Prime 11933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 157] }])


private theorem cert54323 : Nat.Prime 54323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 157, 173] }])


private theorem cert21294617 : Nat.Prime 21294617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 54323] }]) [cert54323]


private theorem cert72057594037919771 : Nat.Prime 72057594037919771 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 4051, 11933, 21294617] }]) [cert4051, cert11933, cert21294617]


private theorem cert27329 : Nat.Prime 27329 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 61] }])


private theorem cert282847 : Nat.Prime 282847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 47, 59] }])


private theorem cert2401919801263991 : Nat.Prime 2401919801263991 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 23, 193, 27329, 282847] }]) [cert27329, cert282847]


private theorem cert72057594037919731 : Nat.Prime 72057594037919731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 2401919801263991] }]) [cert2401919801263991]


private theorem cert2797 : Nat.Prime 2797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 233] }])


private theorem cert1979 : Nat.Prime 1979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43] }])


private theorem cert47497 : Nat.Prime 47497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1979] }]) [cert1979]


private theorem cert189989 : Nat.Prime 189989 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 47497] }]) [cert47497]


private theorem cert379979 : Nat.Prime 379979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 189989] }]) [cert189989]


private theorem cert140289766717 : Nat.Prime 140289766717 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 2797, 379979] }]) [cert2797, cert379979]


private theorem cert72057594037919579 : Nat.Prime 72057594037919579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 37, 631, 140289766717] }]) [cert140289766717]


private theorem cert2293 : Nat.Prime 2293 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 191] }])


private theorem cert2081 : Nat.Prime 2081 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13] }])


private theorem cert416201 : Nat.Prime 416201 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 2081] }]) [cert2081]


private theorem cert1908697787 : Nat.Prime 1908697787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2293, 416201] }]) [cert2293, cert416201]


private theorem cert72057594037919437 : Nat.Prime 72057594037919437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 677, 1549, 1908697787] }]) [cert1549, cert1908697787]


def offsets : List ℕ := [2927, 2943, 2985, 3003, 3029, 3123, 3159, 3173, 3185, 3213, 3219, 3237, 3335, 3447, 3449, 3453, 3465, 3495, 3569, 3635, 3719, 3723, 3825, 3849, 3927, 4005, 4209, 4389, 4437, 4445, 4515, 4527, 4577, 4587, 4595, 4605, 4623, 4677, 4679, 4725, 4755, 4797, 4803, 4857, 4859, 4877, 4929, 4935, 4977, 5007, 5073, 5109, 5127, 5159, 5195, 5217, 5265, 5357, 5403, 5405, 5423, 5447, 5493, 5507, 5519, 5523, 5535, 5537, 5549, 5585, 5649, 5669, 5769, 5777, 5783, 5789, 5873, 5939, 5987, 6039, 6069, 6089, 6135, 6165, 6215, 6245, 6347, 6435, 6443, 6449, 6459, 6467, 6515, 6579, 6723, 6725, 6777, 6789, 6893, 6897, 6923, 6929, 6953, 6987, 6995, 7037, 7103, 7145, 7197, 7199, 7223, 7283, 7325, 7353, 7559, 7619, 7637, 7689, 7763, 7769, 7793, 7883, 7979, 8067, 8165, 8205, 8357, 8499]

private def certifiedOffsets : List {s : ℕ // (72057594037927936-s).Prime} :=
  [⟨2927, cert72057594037925009⟩,
   ⟨2943, cert72057594037924993⟩,
   ⟨2985, cert72057594037924951⟩,
   ⟨3003, cert72057594037924933⟩,
   ⟨3029, cert72057594037924907⟩,
   ⟨3123, cert72057594037924813⟩,
   ⟨3159, cert72057594037924777⟩,
   ⟨3173, cert72057594037924763⟩,
   ⟨3185, cert72057594037924751⟩,
   ⟨3213, cert72057594037924723⟩,
   ⟨3219, cert72057594037924717⟩,
   ⟨3237, cert72057594037924699⟩,
   ⟨3335, cert72057594037924601⟩,
   ⟨3447, cert72057594037924489⟩,
   ⟨3449, cert72057594037924487⟩,
   ⟨3453, cert72057594037924483⟩,
   ⟨3465, cert72057594037924471⟩,
   ⟨3495, cert72057594037924441⟩,
   ⟨3569, cert72057594037924367⟩,
   ⟨3635, cert72057594037924301⟩,
   ⟨3719, cert72057594037924217⟩,
   ⟨3723, cert72057594037924213⟩,
   ⟨3825, cert72057594037924111⟩,
   ⟨3849, cert72057594037924087⟩,
   ⟨3927, cert72057594037924009⟩,
   ⟨4005, cert72057594037923931⟩,
   ⟨4209, cert72057594037923727⟩,
   ⟨4389, cert72057594037923547⟩,
   ⟨4437, cert72057594037923499⟩,
   ⟨4445, cert72057594037923491⟩,
   ⟨4515, cert72057594037923421⟩,
   ⟨4527, cert72057594037923409⟩,
   ⟨4577, cert72057594037923359⟩,
   ⟨4587, cert72057594037923349⟩,
   ⟨4595, cert72057594037923341⟩,
   ⟨4605, cert72057594037923331⟩,
   ⟨4623, cert72057594037923313⟩,
   ⟨4677, cert72057594037923259⟩,
   ⟨4679, cert72057594037923257⟩,
   ⟨4725, cert72057594037923211⟩,
   ⟨4755, cert72057594037923181⟩,
   ⟨4797, cert72057594037923139⟩,
   ⟨4803, cert72057594037923133⟩,
   ⟨4857, cert72057594037923079⟩,
   ⟨4859, cert72057594037923077⟩,
   ⟨4877, cert72057594037923059⟩,
   ⟨4929, cert72057594037923007⟩,
   ⟨4935, cert72057594037923001⟩,
   ⟨4977, cert72057594037922959⟩,
   ⟨5007, cert72057594037922929⟩,
   ⟨5073, cert72057594037922863⟩,
   ⟨5109, cert72057594037922827⟩,
   ⟨5127, cert72057594037922809⟩,
   ⟨5159, cert72057594037922777⟩,
   ⟨5195, cert72057594037922741⟩,
   ⟨5217, cert72057594037922719⟩,
   ⟨5265, cert72057594037922671⟩,
   ⟨5357, cert72057594037922579⟩,
   ⟨5403, cert72057594037922533⟩,
   ⟨5405, cert72057594037922531⟩,
   ⟨5423, cert72057594037922513⟩,
   ⟨5447, cert72057594037922489⟩,
   ⟨5493, cert72057594037922443⟩,
   ⟨5507, cert72057594037922429⟩,
   ⟨5519, cert72057594037922417⟩,
   ⟨5523, cert72057594037922413⟩,
   ⟨5535, cert72057594037922401⟩,
   ⟨5537, cert72057594037922399⟩,
   ⟨5549, cert72057594037922387⟩,
   ⟨5585, cert72057594037922351⟩,
   ⟨5649, cert72057594037922287⟩,
   ⟨5669, cert72057594037922267⟩,
   ⟨5769, cert72057594037922167⟩,
   ⟨5777, cert72057594037922159⟩,
   ⟨5783, cert72057594037922153⟩,
   ⟨5789, cert72057594037922147⟩,
   ⟨5873, cert72057594037922063⟩,
   ⟨5939, cert72057594037921997⟩,
   ⟨5987, cert72057594037921949⟩,
   ⟨6039, cert72057594037921897⟩,
   ⟨6069, cert72057594037921867⟩,
   ⟨6089, cert72057594037921847⟩,
   ⟨6135, cert72057594037921801⟩,
   ⟨6165, cert72057594037921771⟩,
   ⟨6215, cert72057594037921721⟩,
   ⟨6245, cert72057594037921691⟩,
   ⟨6347, cert72057594037921589⟩,
   ⟨6435, cert72057594037921501⟩,
   ⟨6443, cert72057594037921493⟩,
   ⟨6449, cert72057594037921487⟩,
   ⟨6459, cert72057594037921477⟩,
   ⟨6467, cert72057594037921469⟩,
   ⟨6515, cert72057594037921421⟩,
   ⟨6579, cert72057594037921357⟩,
   ⟨6723, cert72057594037921213⟩,
   ⟨6725, cert72057594037921211⟩,
   ⟨6777, cert72057594037921159⟩,
   ⟨6789, cert72057594037921147⟩,
   ⟨6893, cert72057594037921043⟩,
   ⟨6897, cert72057594037921039⟩,
   ⟨6923, cert72057594037921013⟩,
   ⟨6929, cert72057594037921007⟩,
   ⟨6953, cert72057594037920983⟩,
   ⟨6987, cert72057594037920949⟩,
   ⟨6995, cert72057594037920941⟩,
   ⟨7037, cert72057594037920899⟩,
   ⟨7103, cert72057594037920833⟩,
   ⟨7145, cert72057594037920791⟩,
   ⟨7197, cert72057594037920739⟩,
   ⟨7199, cert72057594037920737⟩,
   ⟨7223, cert72057594037920713⟩,
   ⟨7283, cert72057594037920653⟩,
   ⟨7325, cert72057594037920611⟩,
   ⟨7353, cert72057594037920583⟩,
   ⟨7559, cert72057594037920377⟩,
   ⟨7619, cert72057594037920317⟩,
   ⟨7637, cert72057594037920299⟩,
   ⟨7689, cert72057594037920247⟩,
   ⟨7763, cert72057594037920173⟩,
   ⟨7769, cert72057594037920167⟩,
   ⟨7793, cert72057594037920143⟩,
   ⟨7883, cert72057594037920053⟩,
   ⟨7979, cert72057594037919957⟩,
   ⟨8067, cert72057594037919869⟩,
   ⟨8165, cert72057594037919771⟩,
   ⟨8205, cert72057594037919731⟩,
   ⟨8357, cert72057594037919579⟩,
   ⟨8499, cert72057594037919437⟩]

theorem anchors_prime (s : ℕ) (hs : s ∈ offsets) : Nat.Prime (72057594037927936-s) := by
  have hm : s ∈ certifiedOffsets.map Subtype.val := hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  exact x.property
end Block2p56Anchors

open FiniteBitCertificate
namespace Block2p56Sieve
def divisors : List ℕ := (List.range 2898).filter FastPrimeCheck.check
def width : ℕ := 8397106

def survivors : ℕ := lowMask width ^^^ unionBy (period width) divisors

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem periods_checked : divisors.all (fun d => advances width d (period width d)) = true := by
  decide +kernel

theorem survivors_prime {q : ℕ} (hq : 2 ≤ q) (hlt : q < width)
    (hb : survivors.testBit q = true) : Nat.Prime q := by
  by_contra hcomp
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < q) hcomp
  have hlo := (Nat.minFac_prime (by omega : q ≠ 1)).two_le
  have hupper : q.minFac < 2898 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 8397106 at hlt
    omega
  have hd : q.minFac ∈ divisors := by
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hupper,
      FastPrimeCheck.complete (Nat.minFac_prime (by omega))⟩
  have hcheck := (List.all_eq_true.mp periods_checked) q.minFac hd
  obtain ⟨k, hdiv⟩ := Nat.minFac_dvd q
  have hp := multiples_in_mask hcheck k (by simpa only [← hdiv] using hlt)
  rw [← hdiv] at hp
  have hbad := (unionBy_bit (period width) divisors q).2 ⟨q.minFac, hd, hp⟩
  simp [survivors, Nat.testBit_xor, lowMask_bit, hlt, hbad] at hb


end Block2p56Sieve

namespace Block2p56Complete
open FiniteBitCertificate Block2p56Sieve Block2p56Anchors

def targets : ℕ := unionBy (fun s => survivors >>> s) offsets
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 8388608 2 targets = true := by decide +kernel

theorem offset_bounds (s : ℕ) (hs : s ∈ offsets) : 2 ≤ s ∧ s ≤ 8499 := by
  have hc : offsets.all (fun s => decide (2 ≤ s ∧ s ≤ 8499)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hc) s hs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cover (n : ℕ) (hlo : 72057594037927936 ≤ n) (hhi : n ≤ 72057594046316542) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hh⟩ := he
  let k := half - 36028797018963968
  have hn : n = 72057594037927936 + 2*k := by dsimp [k]; omega
  have hk : 2*k < 8388608 := by omega
  have hb := multiples_in_mask targets_checked k hk
  obtain ⟨s, hs, hq⟩ := (unionBy_bit _ offsets (2*k)).mp hb
  rw [Nat.testBit_shiftRight] at hq
  have hbounds := offset_bounds s hs
  refine ⟨72057594037927936-s,s+2*k,anchors_prime s hs,survivors_prime (by omega) ?_ hq,by omega⟩
  change _ < 8397106
  omega
end Block2p56Complete

theorem Conjectures.Goldbach.FiniteStandardMiddle2p56Block :
    ∀ n : ℕ, 72057594037927936 ≤ n → n ≤ 72057594046316542 → Even n →
      ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := Block2p56Complete.cover
