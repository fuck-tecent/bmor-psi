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

namespace Block3988Anchors

private theorem cert29363 : Nat.Prime 29363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 53, 277] }])


private theorem cert1632101 : Nat.Prime 1632101 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 19, 859] }])


private theorem cert3264203 : Nat.Prime 3264203 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1632101] }]) [cert1632101]


private theorem cert44047155283 : Nat.Prime 44047155283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 173, 3264203] }]) [cert3264203]


private theorem cert3988711817852464237 : Nat.Prime 3988711817852464237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 257, 29363, 44047155283] }]) [cert29363, cert44047155283]


private theorem cert6569 : Nat.Prime 6569 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 821] }])


private theorem cert654853 : Nat.Prime 654853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 41] }])


private theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])


private theorem cert3863477 : Nat.Prime 3863477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 919, 1051] }]) [cert1051]


private theorem cert115904311 : Nat.Prime 115904311 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 3863477] }]) [cert3863477]


private theorem cert3988711817852464217 : Nat.Prime 3988711817852464217 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6569, 654853, 115904311] }]) [cert6569, cert654853, cert115904311]


private theorem cert70111 : Nat.Prime 70111 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 19, 41] }])


private theorem cert11353 : Nat.Prime 11353 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 43] }])


private theorem cert14372899 : Nat.Prime 14372899 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 211, 11353] }]) [cert11353]


private theorem cert316203779 : Nat.Prime 316203779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 14372899] }]) [cert14372899]


private theorem cert2305613767544777 : Nat.Prime 2305613767544777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 70111, 316203779] }]) [cert70111, cert316203779]


private theorem cert3988711817852464211 : Nat.Prime 3988711817852464211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173, 2305613767544777] }]) [cert2305613767544777]


private theorem cert2221 : Nat.Prime 2221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 37] }])


private theorem cert13327 : Nat.Prime 13327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2221] }]) [cert2221]


private theorem cert13781 : Nat.Prime 13781 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 53] }])


private theorem cert23629249412647 : Nat.Prime 23629249412647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 523, 13327, 13781] }]) [cert13327, cert13781]


private theorem cert3988711817852464189 : Nat.Prime 3988711817852464189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 521, 23629249412647] }]) [cert23629249412647]


private theorem cert9127 : Nat.Prime 9127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13] }])


private theorem cert41023 : Nat.Prime 41023 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 53] }])


private theorem cert20675593 : Nat.Prime 20675593 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 41023] }]) [cert41023]


private theorem cert8311588387 : Nat.Prime 8311588387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 67, 20675593] }]) [cert20675593]


private theorem cert83115883871 : Nat.Prime 83115883871 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 8311588387] }]) [cert8311588387]


private theorem cert3988711817852464187 : Nat.Prime 3988711817852464187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 239, 9127, 83115883871] }]) [cert9127, cert83115883871]


private theorem cert2741 : Nat.Prime 2741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 137] }])


private theorem cert5483 : Nat.Prime 5483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2741] }]) [cert2741]


private theorem cert6261587 : Nat.Prime 6261587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 571, 5483] }]) [cert5483]


private theorem cert13271102497 : Nat.Prime 13271102497 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 29, 151, 619] }])


private theorem cert79626614983 : Nat.Prime 79626614983 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13271102497] }]) [cert13271102497]


private theorem cert3988711817852464169 : Nat.Prime 3988711817852464169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 6261587, 79626614983] }]) [cert6261587, cert79626614983]


private theorem cert12979 : Nat.Prime 12979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 103] }])


private theorem cert3271 : Nat.Prime 3271 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 109] }])


private theorem cert130841 : Nat.Prime 130841 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 3271] }]) [cert3271]


private theorem cert7850461 : Nat.Prime 7850461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 130841] }]) [cert130841]


private theorem cert99135621509 : Nat.Prime 99135621509 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 41, 7850461] }]) [cert7850461]


private theorem cert1994355908926232051 : Nat.Prime 1994355908926232051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 12979, 99135621509] }]) [cert12979, cert99135621509]


private theorem cert3988711817852464103 : Nat.Prime 3988711817852464103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1994355908926232051] }]) [cert1994355908926232051]


private theorem cert71707 : Nat.Prime 71707 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 19, 37] }])


private theorem cert2083 : Nat.Prime 2083 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 347] }])


private theorem cert613151881 : Nat.Prime 613151881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 11, 223, 2083] }]) [cert2083]


private theorem cert3678911287 : Nat.Prime 3678911287 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 613151881] }]) [cert613151881]


private theorem cert3988711817852464081 : Nat.Prime 3988711817852464081 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 7, 71707, 3678911287] }]) [cert71707, cert3678911287]


private theorem cert1423 : Nat.Prime 1423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 79] }])


private theorem cert6143 : Nat.Prime 6143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 83] }])


private theorem cert17482979 : Nat.Prime 17482979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1423, 6143] }]) [cert1423, cert6143]


private theorem cert1021 : Nat.Prime 1021 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17] }])


private theorem cert98017 : Nat.Prime 98017 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 1021] }]) [cert1021]


private theorem cert69984139 : Nat.Prime 69984139 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17, 98017] }]) [cert98017]


private theorem cert3988711817852464061 : Nat.Prime 3988711817852464061 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 163, 17482979, 69984139] }]) [cert17482979, cert69984139]


private theorem cert981221 : Nat.Prime 981221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 71, 691] }])


private theorem cert5887327 : Nat.Prime 5887327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 981221] }]) [cert981221]


private theorem cert3343 : Nat.Prime 3343 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 557] }])


private theorem cert815693 : Nat.Prime 815693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 3343] }]) [cert3343]


private theorem cert19576633 : Nat.Prime 19576633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 815693] }]) [cert815693]


private theorem cert8065572797 : Nat.Prime 8065572797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 19576633] }]) [cert19576633]


private theorem cert3988711817852463997 : Nat.Prime 3988711817852463997 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 5887327, 8065572797] }]) [cert5887327, cert8065572797]


private theorem cert34511 : Nat.Prime 34511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 17, 29] }])


private theorem cert10487 : Nat.Prime 10487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 107] }])


private theorem cert190527817 : Nat.Prime 190527817 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 757, 10487] }]) [cert10487]


private theorem cert3988711817852463941 : Nat.Prime 3988711817852463941 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 619, 34511, 190527817] }]) [cert34511, cert190527817]


private theorem cert3851 : Nat.Prime 3851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11] }])


private theorem cert1327 : Nat.Prime 1327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 17] }])


private theorem cert7963 : Nat.Prime 7963 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1327] }]) [cert1327]


private theorem cert79631 : Nat.Prime 79631 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 7963] }]) [cert7963]


private theorem cert2089 : Nat.Prime 2089 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29] }])


private theorem cert1090459 : Nat.Prime 1090459 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 2089] }]) [cert2089]


private theorem cert3988711817852463913 : Nat.Prime 3988711817852463913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 71, 3851, 79631, 1090459] }]) [cert3851, cert79631, cert1090459]


private theorem cert20959 : Nat.Prime 20959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 499] }])


private theorem cert1171 : Nat.Prime 1171 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13] }])


private theorem cert32789 : Nat.Prime 32789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1171] }]) [cert1171]


private theorem cert65579 : Nat.Prime 65579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 32789] }]) [cert32789]


private theorem cert43983048353 : Nat.Prime 43983048353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 20959, 65579] }]) [cert20959, cert65579]


private theorem cert5365931899067 : Nat.Prime 5365931899067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 43983048353] }]) [cert43983048353]


private theorem cert3988711817852463781 : Nat.Prime 3988711817852463781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 13, 953, 5365931899067] }]) [cert5365931899067]


private theorem cert11621 : Nat.Prime 11621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 83] }])


private theorem cert358441 : Nat.Prime 358441 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 29, 103] }])


private theorem cert4603 : Nat.Prime 4603 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 59] }])


private theorem cert1813583 : Nat.Prime 1813583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 197, 4603] }]) [cert4603]


private theorem cert3627167 : Nat.Prime 3627167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1813583] }]) [cert1813583]


private theorem cert3988711817852463769 : Nat.Prime 3988711817852463769 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 11, 11621, 358441, 3627167] }]) [cert11621, cert358441, cert3627167]


private theorem cert1039 : Nat.Prime 1039 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 173] }])


private theorem cert3001 : Nat.Prime 3001 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5] }])


private theorem cert741721 : Nat.Prime 741721 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 5, 7, 883] }])


private theorem cert3613664713 : Nat.Prime 3613664713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 29, 741721] }]) [cert741721]


private theorem cert3988711817852463679 : Nat.Prime 3988711817852463679 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 1039, 3001, 3613664713] }]) [cert1039, cert3001, cert3613664713]


private theorem cert3307 : Nat.Prime 3307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 29] }])


private theorem cert4019 : Nat.Prime 4019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41] }])


private theorem cert8039 : Nat.Prime 8039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 4019] }]) [cert4019]


private theorem cert28703 : Nat.Prime 28703 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 127] }])


private theorem cert15499621 : Nat.Prime 15499621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 28703] }]) [cert28703]


private theorem cert3409916621 : Nat.Prime 3409916621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 15499621] }]) [cert15499621]


private theorem cert6819833243 : Nat.Prime 6819833243 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3409916621] }]) [cert3409916621]


private theorem cert3988711817852463659 : Nat.Prime 3988711817852463659 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 3307, 8039, 6819833243] }]) [cert3307, cert8039, cert6819833243]


private theorem cert4813 : Nat.Prime 4813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401] }])


private theorem cert8693 : Nat.Prime 8693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 53] }])


private theorem cert65563 : Nat.Prime 65563 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 223] }])


private theorem cert1618627211561 : Nat.Prime 1618627211561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 71, 8693, 65563] }]) [cert8693, cert65563]


private theorem cert3988711817852463617 : Nat.Prime 3988711817852463617 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4813, 1618627211561] }]) [cert4813, cert1618627211561]


private theorem cert1451 : Nat.Prime 1451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29] }])


private theorem cert117937 : Nat.Prime 117937 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 13] }])


private theorem cert25238519 : Nat.Prime 25238519 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 107, 117937] }]) [cert117937]


private theorem cert8177280157 : Nat.Prime 8177280157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 25238519] }]) [cert25238519]


private theorem cert332392651487705299 : Nat.Prime 332392651487705299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 23, 29, 1451, 8177280157] }]) [cert1451, cert8177280157]


private theorem cert3988711817852463589 : Nat.Prime 3988711817852463589 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 332392651487705299] }]) [cert332392651487705299]


private theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])


private theorem cert2239 : Nat.Prime 2239 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 373] }])


private theorem cert1249 : Nat.Prime 1249 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13] }])


private theorem cert12491 : Nat.Prime 12491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1249] }]) [cert1249]


private theorem cert3988711817852463451 : Nat.Prime 3988711817852463451 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 17, 337, 1129, 2239, 12491] }]) [cert1129, cert2239, cert12491]


private theorem cert3593 : Nat.Prime 3593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 449] }])


private theorem cert536880433 : Nat.Prime 536880433 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 283, 3593] }]) [cert3593]


private theorem cert1857355741 : Nat.Prime 1857355741 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 17, 71, 83, 103] }])


private theorem cert3988711817852463413 : Nat.Prime 3988711817852463413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 536880433, 1857355741] }]) [cert536880433, cert1857355741]


private theorem cert9103 : Nat.Prime 9103 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 37, 41] }])


private theorem cert4003 : Nat.Prime 4003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 29] }])


private theorem cert7669 : Nat.Prime 7669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 71] }])


private theorem cert122796029 : Nat.Prime 122796029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4003, 7669] }]) [cert4003, cert7669]


private theorem cert2455920581 : Nat.Prime 2455920581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 122796029] }]) [cert122796029]


private theorem cert4911841163 : Nat.Prime 4911841163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2455920581] }]) [cert2455920581]


private theorem cert9823682327 : Nat.Prime 9823682327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4911841163] }]) [cert4911841163]


private theorem cert94969328996487223 : Nat.Prime 94969328996487223 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59, 9103, 9823682327] }]) [cert9103, cert9823682327]


private theorem cert3988711817852463367 : Nat.Prime 3988711817852463367 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 94969328996487223] }]) [cert94969328996487223]


private theorem cert6263 : Nat.Prime 6263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 101] }])


private theorem cert37579 : Nat.Prime 37579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6263] }]) [cert6263]


private theorem cert59333 : Nat.Prime 59333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 163] }])


private theorem cert20646788712821 : Nat.Prime 20646788712821 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 463, 37579, 59333] }]) [cert37579, cert59333]


private theorem cert3988711817852463349 : Nat.Prime 3988711817852463349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 947, 20646788712821] }]) [cert20646788712821]


private theorem cert5740417 : Nat.Prime 5740417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 151] }])


private theorem cert12511651 : Nat.Prime 12511651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 239, 349] }])


private theorem cert3988711817852463313 : Nat.Prime 3988711817852463313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 89, 5740417, 12511651] }]) [cert5740417, cert12511651]


private theorem cert9437 : Nat.Prime 9437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337] }])


private theorem cert20483 : Nat.Prime 20483 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 11, 19] }])


private theorem cert1831917589 : Nat.Prime 1831917589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 257, 20483] }]) [cert20483]


private theorem cert5290068723942259 : Nat.Prime 5290068723942259 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 9437, 1831917589] }]) [cert9437, cert1831917589]


private theorem cert3988711817852463287 : Nat.Prime 3988711817852463287 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 13, 29, 5290068723942259] }]) [cert5290068723942259]


private theorem cert1296593 : Nat.Prime 1296593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 53, 139] }])


private theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])


private theorem cert4201 : Nat.Prime 4201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 7] }])


private theorem cert151237 : Nat.Prime 151237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 4201] }]) [cert4201]


private theorem cert73245288997 : Nat.Prime 73245288997 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 1223, 151237] }]) [cert1223, cert151237]


private theorem cert3988711817852463283 : Nat.Prime 3988711817852463283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 1296593, 73245288997] }]) [cert1296593, cert73245288997]


private theorem cert616793 : Nat.Prime 616793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 43, 163] }])


private theorem cert1202447822189 : Nat.Prime 1202447822189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 149, 3271, 616793] }]) [cert3271, cert616793]


private theorem cert3988711817852463241 : Nat.Prime 3988711817852463241 := by
  primality (cert := .witnesses [.lucas { root := 34, primeFactors := [2, 3, 5, 7, 11, 359, 1202447822189] }]) [cert1202447822189]


private theorem cert135197 : Nat.Prime 135197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 463] }])


private theorem cert21851 : Nat.Prime 21851 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 19, 23] }])


private theorem cert801101363 : Nat.Prime 801101363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 797, 21851] }]) [cert21851]


private theorem cert3988711817852463109 : Nat.Prime 3988711817852463109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 31, 135197, 801101363] }]) [cert135197, cert801101363]


private theorem cert8753 : Nat.Prime 8753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 547] }])


private theorem cert45953 : Nat.Prime 45953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 359] }])


private theorem cert275719 : Nat.Prime 275719 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 45953] }]) [cert45953]


private theorem cert25919576691181 : Nat.Prime 25919576691181 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 179, 8753, 275719] }]) [cert8753, cert275719]


private theorem cert2902992589412273 : Nat.Prime 2902992589412273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 25919576691181] }]) [cert25919576691181]


private theorem cert3988711817852463103 : Nat.Prime 3988711817852463103 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 229, 2902992589412273] }]) [cert2902992589412273]


private theorem cert21491 : Nat.Prime 21491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 307] }])


private theorem cert257893 : Nat.Prime 257893 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 21491] }]) [cert21491]


private theorem cert16201630507297 : Nat.Prime 16201630507297 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 71, 709, 257893] }]) [cert257893]


private theorem cert166196325743852627 : Nat.Prime 166196325743852627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 223, 16201630507297] }]) [cert16201630507297]


private theorem cert3988711817852463049 : Nat.Prime 3988711817852463049 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 166196325743852627] }]) [cert166196325743852627]


private theorem cert1069 : Nat.Prime 1069 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 89] }])


private theorem cert1721 : Nat.Prime 1721 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43] }])


private theorem cert22366117 : Nat.Prime 22366117 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 1721] }]) [cert1721]


private theorem cert626251277 : Nat.Prime 626251277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 22366117] }]) [cert22366117]


private theorem cert3988711817852463041 : Nat.Prime 3988711817852463041 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 43, 433, 1069, 626251277] }]) [cert1069, cert626251277]


private theorem cert607861 : Nat.Prime 607861 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 11, 307] }])


private theorem cert2029 : Nat.Prime 2029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13] }])


private theorem cert7639 : Nat.Prime 7639 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 19, 67] }])


private theorem cert3037908077 : Nat.Prime 3037908077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 2029, 7639] }]) [cert2029, cert7639]


private theorem cert364548969241 : Nat.Prime 364548969241 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 3037908077] }]) [cert3037908077]


private theorem cert3988711817852463019 : Nat.Prime 3988711817852463019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 607861, 364548969241] }]) [cert607861, cert364548969241]


private theorem cert9419 : Nat.Prime 9419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 277] }])


private theorem cert9349 : Nat.Prime 9349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 41] }])


private theorem cert37397 : Nat.Prime 37397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 9349] }]) [cert9349]


private theorem cert9608710387 : Nat.Prime 9608710387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 17, 229, 37397] }]) [cert37397]


private theorem cert3988711817852463017 : Nat.Prime 3988711817852463017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 787, 9419, 9608710387] }]) [cert9419, cert9608710387]


private theorem cert7211 : Nat.Prime 7211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 103] }])


private theorem cert1773907 : Nat.Prime 1773907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41, 7211] }]) [cert7211]


private theorem cert4013 : Nat.Prime 4013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 59] }])


private theorem cert409327 : Nat.Prime 409327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 4013] }]) [cert4013]


private theorem cert374757697543 : Nat.Prime 374757697543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 331, 461, 409327] }]) [cert409327]


private theorem cert3988711817852463007 : Nat.Prime 3988711817852463007 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1773907, 374757697543] }]) [cert1773907, cert374757697543]


private theorem cert1931 : Nat.Prime 1931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 193] }])


private theorem cert3863 : Nat.Prime 3863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1931] }]) [cert1931]


private theorem cert127249 : Nat.Prime 127249 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 11, 241] }])


private theorem cert53048835611 : Nat.Prime 53048835611 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 47, 887, 127249] }]) [cert127249]


private theorem cert664785302975410493 : Nat.Prime 664785302975410493 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 811, 3863, 53048835611] }]) [cert3863, cert53048835611]


private theorem cert3988711817852462959 : Nat.Prime 3988711817852462959 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 664785302975410493] }]) [cert664785302975410493]


private theorem cert561431417 : Nat.Prime 561431417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13, 29, 131] }])


private theorem cert32257 : Nat.Prime 32257 := by
  primality (cert := .witnesses [.lucas { root := 15, primeFactors := [2, 3, 7] }])


private theorem cert592044979 : Nat.Prime 592044979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 19, 23, 32257] }]) [cert32257]


private theorem cert3988711817852462917 : Nat.Prime 3988711817852462917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 561431417, 592044979] }]) [cert561431417, cert592044979]


private theorem cert5147 : Nat.Prime 5147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 83] }])


private theorem cert1621 : Nat.Prime 1621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5] }])


private theorem cert28837591 : Nat.Prime 28837591 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 593, 1621] }]) [cert1621]


private theorem cert6517295567 : Nat.Prime 6517295567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 113, 28837591] }]) [cert28837591]


private theorem cert3988711817852462893 : Nat.Prime 3988711817852462893 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 367, 5147, 6517295567] }]) [cert5147, cert6517295567]


private theorem cert1231 : Nat.Prime 1231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 41] }])


private theorem cert3517 : Nat.Prime 3517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 293] }])


private theorem cert4451 : Nat.Prime 4451 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 89] }])


private theorem cert275963 : Nat.Prime 275963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 4451] }]) [cert4451]


private theorem cert758898251 : Nat.Prime 758898251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 275963] }]) [cert275963]


private theorem cert3988711817852462879 : Nat.Prime 3988711817852462879 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 607, 1231, 3517, 758898251] }]) [cert1231, cert3517, cert758898251]


private theorem cert1187 : Nat.Prime 1187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 593] }])


private theorem cert9901 : Nat.Prime 9901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11] }])


private theorem cert20011 : Nat.Prime 20011 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 23, 29] }])


private theorem cert9365149 : Nat.Prime 9365149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 20011] }]) [cert20011]


private theorem cert14141374991 : Nat.Prime 14141374991 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 151, 9365149] }]) [cert9365149]


private theorem cert3988711817852462809 : Nat.Prime 3988711817852462809 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 1187, 9901, 14141374991] }]) [cert1187, cert9901, cert14141374991]


private theorem cert33572351 : Nat.Prime 33572351 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 7, 71, 193] }])


private theorem cert2576207926337 : Nat.Prime 2576207926337 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 109, 33572351] }]) [cert33572351]


private theorem cert2308282301997953 : Nat.Prime 2308282301997953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 2576207926337] }]) [cert2576207926337]


private theorem cert332392651487705233 : Nat.Prime 332392651487705233 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 2308282301997953] }]) [cert2308282301997953]


private theorem cert3988711817852462797 : Nat.Prime 3988711817852462797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 332392651487705233] }]) [cert332392651487705233]


private theorem cert1213 : Nat.Prime 1213 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 101] }])


private theorem cert355541 : Nat.Prime 355541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 29, 613] }])


private theorem cert22349 : Nat.Prime 22349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 151] }])


private theorem cert107543389 : Nat.Prime 107543389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401, 22349] }]) [cert22349]


private theorem cert3988711817852462783 : Nat.Prime 3988711817852462783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 1213, 355541, 107543389] }]) [cert1213, cert355541, cert107543389]


private theorem cert1031 : Nat.Prime 1031 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 103] }])


private theorem cert2063 : Nat.Prime 2063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 1031] }]) [cert1031]


private theorem cert4127 : Nat.Prime 4127 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2063] }]) [cert2063]


private theorem cert45892241 : Nat.Prime 45892241 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 139, 4127] }]) [cert4127]


private theorem cert1096732775419 : Nat.Prime 1096732775419 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 569, 45892241] }]) [cert45892241]


private theorem cert3988711817852462777 : Nat.Prime 3988711817852462777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 71, 337, 1096732775419] }]) [cert1096732775419]


private theorem cert1783 : Nat.Prime 1783 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11] }])


private theorem cert5821 : Nat.Prime 5821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 97] }])


private theorem cert303151 : Nat.Prime 303151 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 43, 47] }])


private theorem cert1118539489022003 : Nat.Prime 1118539489022003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 103, 181, 5821, 303151] }]) [cert5821, cert303151]


private theorem cert3988711817852462699 : Nat.Prime 3988711817852462699 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1783, 1118539489022003] }]) [cert1783, cert1118539489022003]


private theorem cert1433 : Nat.Prime 1433 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 179] }])


private theorem cert114641 : Nat.Prime 114641 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 1433] }]) [cert1433]


private theorem cert26987 : Nat.Prime 26987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 131] }])


private theorem cert232573967 : Nat.Prime 232573967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 139, 26987] }]) [cert26987]


private theorem cert46514793401 : Nat.Prime 46514793401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 232573967] }]) [cert232573967]


private theorem cert3988711817852462669 : Nat.Prime 3988711817852462669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 17, 114641, 46514793401] }]) [cert114641, cert46514793401]


private theorem cert287731 : Nat.Prime 287731 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 23, 139] }])


private theorem cert36767 : Nat.Prime 36767 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 593] }])


private theorem cert514739 : Nat.Prime 514739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 36767] }]) [cert36767]


private theorem cert199435590892623131 : Nat.Prime 199435590892623131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 89, 287731, 514739] }]) [cert287731, cert514739]


private theorem cert3988711817852462621 : Nat.Prime 3988711817852462621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199435590892623131] }]) [cert199435590892623131]


private theorem cert18539 : Nat.Prime 18539 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 13, 23, 31] }])


private theorem cert3491 : Nat.Prime 3491 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 349] }])


private theorem cert378312689 : Nat.Prime 378312689 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 521, 3491] }]) [cert3491]


private theorem cert756625379 : Nat.Prime 756625379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 378312689] }]) [cert378312689]


private theorem cert3988711817852462599 : Nat.Prime 3988711817852462599 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 83, 571, 18539, 756625379] }]) [cert18539, cert756625379]


private theorem cert1657 : Nat.Prime 1657 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 23] }])


private theorem cert2383 : Nat.Prime 2383 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 397] }])


private theorem cert9533 : Nat.Prime 9533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2383] }]) [cert2383]


private theorem cert4561 : Nat.Prime 4561 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 19] }])


private theorem cert27367 : Nat.Prime 27367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 4561] }]) [cert4561]


private theorem cert12522701329 : Nat.Prime 12522701329 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 9533, 27367] }]) [cert9533, cert27367]


private theorem cert3988711817852462579 : Nat.Prime 3988711817852462579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 223, 431, 1657, 12522701329] }]) [cert1657, cert12522701329]


private theorem cert582551 : Nat.Prime 582551 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 61, 191] }])


private theorem cert4087177817 : Nat.Prime 4087177817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 877, 582551] }]) [cert582551]


private theorem cert81375710336471 : Nat.Prime 81375710336471 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 11, 181, 4087177817] }]) [cert4087177817]


private theorem cert3988711817852462537 : Nat.Prime 3988711817852462537 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 557, 81375710336471] }]) [cert81375710336471]


private theorem cert2309 : Nat.Prime 2309 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 577] }])


private theorem cert19709 : Nat.Prime 19709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 379] }])


private theorem cert39419 : Nat.Prime 39419 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19709] }]) [cert19709]


private theorem cert78839 : Nat.Prime 78839 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 39419] }]) [cert39419]


private theorem cert60889 : Nat.Prime 60889 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 43, 59] }])


private theorem cert14491583 : Nat.Prime 14491583 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 60889] }]) [cert60889]


private theorem cert1825939459 : Nat.Prime 1825939459 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 14491583] }]) [cert14491583]


private theorem cert3988711817852462509 : Nat.Prime 3988711817852462509 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 2309, 78839, 1825939459] }]) [cert2309, cert78839, cert1825939459]


private theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])


private theorem cert1136549251 : Nat.Prime 1136549251 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 463, 1091] }]) [cert1091]


private theorem cert361422661819 : Nat.Prime 361422661819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 53, 1136549251] }]) [cert1136549251]


private theorem cert3988711817852462299 : Nat.Prime 3988711817852462299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 79, 199, 361422661819] }]) [cert361422661819]


private theorem cert3907 : Nat.Prime 3907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 31] }])


private theorem cert15629 : Nat.Prime 15629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3907] }]) [cert3907]


private theorem cert312581 : Nat.Prime 312581 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 15629] }]) [cert15629]


private theorem cert683477 : Nat.Prime 683477 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 241, 709] }])


private theorem cert1394293081 : Nat.Prime 1394293081 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 683477] }]) [cert683477]


private theorem cert3988711817852462273 : Nat.Prime 3988711817852462273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 13, 312581, 1394293081] }]) [cert312581, cert1394293081]


private theorem cert2131 : Nat.Prime 2131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])


private theorem cert12503 : Nat.Prime 12503 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 47] }])


private theorem cert96979 : Nat.Prime 96979 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 2309] }]) [cert2309]


private theorem cert582013649761 : Nat.Prime 582013649761 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 12503, 96979] }]) [cert12503, cert96979]


private theorem cert3988711817852462257 : Nat.Prime 3988711817852462257 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 67, 2131, 582013649761] }]) [cert2131, cert582013649761]


private theorem cert68713 : Nat.Prime 68713 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 409] }])


private theorem cert274853 : Nat.Prime 274853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 68713] }]) [cert68713]


private theorem cert4597 : Nat.Prime 4597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 383] }])


private theorem cert73553 : Nat.Prime 73553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 4597] }]) [cert4597]


private theorem cert1163020037 : Nat.Prime 1163020037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 67, 73553] }]) [cert73553]


private theorem cert3988711817852462159 : Nat.Prime 3988711817852462159 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 17, 367, 274853, 1163020037] }]) [cert274853, cert1163020037]


private theorem cert1787 : Nat.Prime 1787 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 47] }])


private theorem cert1319 : Nat.Prime 1319 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 659] }])


private theorem cert50123 : Nat.Prime 50123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 1319] }]) [cert1319]


private theorem cert33119 : Nat.Prime 33119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 29, 571] }])


private theorem cert596143 : Nat.Prime 596143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 33119] }]) [cert33119]


private theorem cert3988711817852462101 : Nat.Prime 3988711817852462101 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 83, 1787, 50123, 596143] }]) [cert1787, cert50123, cert596143]


private theorem cert479317 : Nat.Prime 479317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 677] }])


private theorem cert14379511 : Nat.Prime 14379511 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 479317] }]) [cert479317]


private theorem cert104050141597 : Nat.Prime 104050141597 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 14379511] }]) [cert14379511]


private theorem cert3988711817852462053 : Nat.Prime 3988711817852462053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 37, 47, 167, 104050141597] }]) [cert104050141597]


private theorem cert1035323 : Nat.Prime 1035323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 71, 317] }])


private theorem cert1777 : Nat.Prime 1777 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 37] }])


private theorem cert7109 : Nat.Prime 7109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1777] }]) [cert1777]


private theorem cert1201 : Nat.Prime 1201 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5] }])


private theorem cert12011 : Nat.Prime 12011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1201] }]) [cert1201]


private theorem cert16935511 : Nat.Prime 16935511 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 47, 12011] }]) [cert12011]


private theorem cert240789095399 : Nat.Prime 240789095399 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 7109, 16935511] }]) [cert7109, cert16935511]


private theorem cert3988711817852462033 : Nat.Prime 3988711817852462033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1035323, 240789095399] }]) [cert1035323, cert240789095399]


private theorem cert577483 : Nat.Prime 577483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 109, 883] }])


private theorem cert69317 : Nat.Prime 69317 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 31, 43] }])


private theorem cert26201827 : Nat.Prime 26201827 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 69317] }]) [cert69317]


private theorem cert3988711817852462011 : Nat.Prime 3988711817852462011 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 29, 101, 577483, 26201827] }]) [cert577483, cert26201827]


private theorem cert257561 : Nat.Prime 257561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 47, 137] }])


private theorem cert59239031 : Nat.Prime 59239031 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 23, 257561] }]) [cert257561]


private theorem cert3672819922001 : Nat.Prime 3672819922001 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 31, 59239031] }]) [cert59239031]


private theorem cert3988711817852462009 : Nat.Prime 3988711817852462009 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 11, 41, 43, 3672819922001] }]) [cert3672819922001]


private theorem cert8731 : Nat.Prime 8731 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 97] }])


private theorem cert105751 : Nat.Prime 105751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 47] }])


private theorem cert1269013 : Nat.Prime 1269013 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 105751] }]) [cert105751]


private theorem cert5076053 : Nat.Prime 5076053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1269013] }]) [cert1269013]


private theorem cert30456319 : Nat.Prime 30456319 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5076053] }]) [cert5076053]


private theorem cert228422392501 : Nat.Prime 228422392501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 30456319] }]) [cert30456319]


private theorem cert1994355908926231001 : Nat.Prime 1994355908926231001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 8731, 228422392501] }]) [cert8731, cert228422392501]


private theorem cert3988711817852462003 : Nat.Prime 3988711817852462003 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1994355908926231001] }]) [cert1994355908926231001]


private theorem cert1789 : Nat.Prime 1789 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 149] }])


private theorem cert42937 : Nat.Prime 42937 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1789] }]) [cert1789]


private theorem cert169097 : Nat.Prime 169097 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23, 919] }])


private theorem cert2534425837 : Nat.Prime 2534425837 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1249, 169097] }]) [cert1249, cert169097]


private theorem cert3988711817852461927 : Nat.Prime 3988711817852461927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 149, 42937, 2534425837] }]) [cert42937, cert2534425837]


private theorem cert3919 : Nat.Prime 3919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 653] }])


private theorem cert19471 : Nat.Prime 19471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 59] }])


private theorem cert19276291 : Nat.Prime 19276291 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 19471] }]) [cert19471]


private theorem cert3180588015001 : Nat.Prime 3180588015001 := by
  primality (cert := .witnesses [.lucas { root := 26, primeFactors := [2, 3, 5, 11, 19276291] }]) [cert19276291]


private theorem cert508894082400161 : Nat.Prime 508894082400161 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 3180588015001] }]) [cert3180588015001]


private theorem cert3988711817852461919 : Nat.Prime 3988711817852461919 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3919, 508894082400161] }]) [cert3919, cert508894082400161]


private theorem cert1741 : Nat.Prime 1741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])


private theorem cert799633 : Nat.Prime 799633 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 617] }])


private theorem cert8352966319 : Nat.Prime 8352966319 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 1741, 799633] }]) [cert1741, cert799633]


private theorem cert233883056933 : Nat.Prime 233883056933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 8352966319] }]) [cert8352966319]


private theorem cert3988711817852461901 : Nat.Prime 3988711817852461901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 199, 857, 233883056933] }]) [cert233883056933]


private theorem cert4363 : Nat.Prime 4363 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 727] }])


private theorem cert13469 : Nat.Prime 13469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 37] }])


private theorem cert21701 : Nat.Prime 21701 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 31] }])


private theorem cert43403 : Nat.Prime 43403 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 21701] }]) [cert21701]


private theorem cert15711887 : Nat.Prime 15711887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 181, 43403] }]) [cert43403]


private theorem cert2262511729 : Nat.Prime 2262511729 := by
  primality (cert := .witnesses [.lucas { root := 38, primeFactors := [2, 3, 15711887] }]) [cert15711887]


private theorem cert3988711817852461891 : Nat.Prime 3988711817852461891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 4363, 13469, 2262511729] }]) [cert4363, cert13469, cert2262511729]


private theorem cert10781 : Nat.Prime 10781 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 5, 7, 11] }])


private theorem cert49411 : Nat.Prime 49411 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 61] }])


private theorem cert2251 : Nat.Prime 2251 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5] }])


private theorem cert124795441 : Nat.Prime 124795441 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 5, 7, 11, 2251] }]) [cert2251]


private theorem cert398871181785246187 : Nat.Prime 398871181785246187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 10781, 49411, 124795441] }]) [cert10781, cert49411, cert124795441]


private theorem cert3988711817852461871 : Nat.Prime 3988711817852461871 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 398871181785246187] }]) [cert398871181785246187]


private theorem cert28657 : Nat.Prime 28657 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 199] }])


private theorem cert88429770601 : Nat.Prime 88429770601 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 37, 139, 28657] }]) [cert28657]


private theorem cert46690918877329 : Nat.Prime 46690918877329 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 11, 88429770601] }]) [cert88429770601]


private theorem cert3988711817852461813 : Nat.Prime 3988711817852461813 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 113, 46690918877329] }]) [cert46690918877329]


private theorem cert62323 : Nat.Prime 62323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 17, 47] }])


private theorem cert13883 : Nat.Prime 13883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 631] }])


private theorem cert6484360577 : Nat.Prime 6484360577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 89, 13883] }]) [cert13883]


private theorem cert3988711817852461771 : Nat.Prime 3988711817852461771 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 47, 62323, 6484360577] }]) [cert62323, cert6484360577]


private theorem cert2017 : Nat.Prime 2017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])


private theorem cert8069 : Nat.Prime 8069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2017] }]) [cert2017]


private theorem cert16139 : Nat.Prime 16139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8069] }]) [cert8069]


private theorem cert322781 : Nat.Prime 322781 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 16139] }]) [cert16139]


private theorem cert3558883 : Nat.Prime 3558883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 23, 37, 41] }])


private theorem cert3988711817852461751 : Nat.Prime 3988711817852461751 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 17, 19, 43, 322781, 3558883] }]) [cert322781, cert3558883]


private theorem cert3988711817852461729 : Nat.Prime 3988711817852461729 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 7, 229, 25919576691181] }]) [cert25919576691181]


private theorem cert52783 : Nat.Prime 52783 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 19, 463] }])


private theorem cert11612261 : Nat.Prime 11612261 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11, 52783] }]) [cert52783]


private theorem cert63647 : Nat.Prime 63647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 263] }])


private theorem cert13211207791 : Nat.Prime 13211207791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 11, 17, 37, 63647] }]) [cert63647]


private theorem cert3988711817852461727 : Nat.Prime 3988711817852461727 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 13, 11612261, 13211207791] }]) [cert11612261, cert13211207791]


private theorem cert35281 : Nat.Prime 35281 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 5, 7] }])


private theorem cert10795987 : Nat.Prime 10795987 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 17, 35281] }]) [cert35281]


private theorem cert97142291027 : Nat.Prime 97142291027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 409, 10795987] }]) [cert10795987]


private theorem cert3988711817852461717 : Nat.Prime 3988711817852461717 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 431, 467, 97142291027] }]) [cert97142291027]


private theorem cert1019 : Nat.Prime 1019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 509] }])


private theorem cert1193 : Nat.Prime 1193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 149] }])


private theorem cert145547 : Nat.Prime 145547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 1193] }]) [cert1193]


private theorem cert3209 : Nat.Prime 3209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 401] }])


private theorem cert18676381 : Nat.Prime 18676381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 97, 3209] }]) [cert3209]


private theorem cert747055241 : Nat.Prime 747055241 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 18676381] }]) [cert18676381]


private theorem cert3988711817852461669 : Nat.Prime 3988711817852461669 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1019, 145547, 747055241] }]) [cert1019, cert145547, cert747055241]


private theorem cert219533 : Nat.Prime 219533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 71, 773] }])


private theorem cert1429 : Nat.Prime 1429 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 17] }])


private theorem cert40013 : Nat.Prime 40013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1429] }]) [cert1429]


private theorem cert1280417 : Nat.Prime 1280417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 40013] }]) [cert40013]


private theorem cert3988711817852461649 : Nat.Prime 3988711817852461649 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 17, 4013, 219533, 1280417] }]) [cert4013, cert219533, cert1280417]


private theorem cert54093581 : Nat.Prime 54093581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 61, 101, 439] }])


private theorem cert1605217 : Nat.Prime 1605217 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 727] }])


private theorem cert279307759 : Nat.Prime 279307759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 1605217] }]) [cert1605217]


private theorem cert36868624189 : Nat.Prime 36868624189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 279307759] }]) [cert279307759]


private theorem cert3988711817852461619 : Nat.Prime 3988711817852461619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 54093581, 36868624189] }]) [cert54093581, cert36868624189]


private theorem cert701761 : Nat.Prime 701761 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 17, 43] }])


private theorem cert4001 : Nat.Prime 4001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5] }])


private theorem cert281867 : Nat.Prime 281867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 37, 293] }])


private theorem cert3946139 : Nat.Prime 3946139 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 281867] }]) [cert281867]


private theorem cert473655064171 : Nat.Prime 473655064171 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 4001, 3946139] }]) [cert4001, cert3946139]


private theorem cert3988711817852461573 : Nat.Prime 3988711817852461573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 701761, 473655064171] }]) [cert701761, cert473655064171]


private theorem cert25999 : Nat.Prime 25999 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 619] }])


private theorem cert221093 : Nat.Prime 221093 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 1783] }]) [cert1783]


private theorem cert3988711817852461457 : Nat.Prime 3988711817852461457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 151, 503, 571, 25999, 221093] }]) [cert25999, cert221093]


private theorem cert397045199 : Nat.Prime 397045199 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 11, 89, 199, 1019] }]) [cert1019]


private theorem cert794090399 : Nat.Prime 794090399 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 397045199] }]) [cert397045199]


private theorem cert3988711817852461361 : Nat.Prime 3988711817852461361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 113, 593, 937, 794090399] }]) [cert794090399]


private theorem cert1013 : Nat.Prime 1013 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 23] }])


private theorem cert6079 : Nat.Prime 6079 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 1013] }]) [cert1013]


private theorem cert4871 : Nat.Prime 4871 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 487] }])


private theorem cert9743 : Nat.Prime 9743 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 4871] }]) [cert4871]


private theorem cert9619 : Nat.Prime 9619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 229] }])


private theorem cert981139 : Nat.Prime 981139 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 9619] }]) [cert9619]


private theorem cert994160676809 : Nat.Prime 994160676809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 9743, 981139] }]) [cert9743, cert981139]


private theorem cert181305082629657331 : Nat.Prime 181305082629657331 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 6079, 994160676809] }]) [cert6079, cert994160676809]


private theorem cert3988711817852461283 : Nat.Prime 3988711817852461283 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 181305082629657331] }]) [cert181305082629657331]


private theorem cert19667449 : Nat.Prime 19667449 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 67, 151] }])


private theorem cert161669577571841 : Nat.Prime 161669577571841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 13, 19, 19667449] }]) [cert19667449]


private theorem cert997177954463115289 : Nat.Prime 997177954463115289 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 257, 161669577571841] }]) [cert161669577571841]


private theorem cert3988711817852461157 : Nat.Prime 3988711817852461157 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 997177954463115289] }]) [cert997177954463115289]


private theorem cert27983 : Nat.Prime 27983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 823] }])


private theorem cert2467 : Nat.Prime 2467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137] }])


private theorem cert26387033 : Nat.Prime 26387033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 191, 2467] }]) [cert2467]


private theorem cert686062859 : Nat.Prime 686062859 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 13, 26387033] }]) [cert26387033]


private theorem cert3988711817852461103 : Nat.Prime 3988711817852461103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 61, 131, 27983, 686062859] }]) [cert27983, cert686062859]


private theorem cert1229 : Nat.Prime 1229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 307] }])


private theorem cert2459 : Nat.Prime 2459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1229] }]) [cert1229]


private theorem cert43331 : Nat.Prime 43331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 619] }])


private theorem cert18189889 : Nat.Prime 18189889 := by
  primality (cert := .witnesses [.lucas { root := 23, primeFactors := [2, 3, 211, 449] }])


private theorem cert3988711817852461099 : Nat.Prime 3988711817852461099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 2459, 43331, 18189889] }]) [cert2459, cert43331, cert18189889]


private theorem cert4339 : Nat.Prime 4339 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 241] }])


private theorem cert2273 : Nat.Prime 2273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 71] }])


private theorem cert257840029 : Nat.Prime 257840029 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 23, 137, 2273] }]) [cert2273]


private theorem cert3988711817852461033 : Nat.Prime 3988711817852461033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 149, 997, 4339, 257840029] }]) [cert4339, cert257840029]


private theorem cert9511 : Nat.Prime 9511 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 317] }])


private theorem cert34913 : Nat.Prime 34913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1091] }]) [cert1091]


private theorem cert31033 : Nat.Prime 31033 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 431] }])


private theorem cert124133 : Nat.Prime 124133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31033] }]) [cert31033]


private theorem cert1489597 : Nat.Prime 1489597 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 124133] }]) [cert124133]


private theorem cert250252297 : Nat.Prime 250252297 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 1489597] }]) [cert1489597]


private theorem cert997177954463115253 : Nat.Prime 997177954463115253 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 9511, 34913, 250252297] }]) [cert9511, cert34913, cert250252297]


private theorem cert3988711817852461013 : Nat.Prime 3988711817852461013 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 997177954463115253] }]) [cert997177954463115253]


private theorem cert4327 : Nat.Prime 4327 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 103] }])


private theorem cert27197 : Nat.Prime 27197 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 523] }])


private theorem cert496562827 : Nat.Prime 496562827 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 179, 27197] }]) [cert27197]


private theorem cert4965628271 : Nat.Prime 4965628271 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 496562827] }]) [cert496562827]


private theorem cert3652666499864891 : Nat.Prime 3652666499864891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 4327, 4965628271] }]) [cert4327, cert4965628271]


private theorem cert3988711817852460973 : Nat.Prime 3988711817852460973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 13, 3652666499864891] }]) [cert3652666499864891]


private theorem cert1607 : Nat.Prime 1607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 73] }])


private theorem cert7229 : Nat.Prime 7229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 139] }])


private theorem cert99349303 : Nat.Prime 99349303 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 13, 29, 167, 263] }])


private theorem cert17236706673289 : Nat.Prime 17236706673289 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 7229, 99349303] }]) [cert7229, cert99349303]


private theorem cert3988711817852460913 : Nat.Prime 3988711817852460913 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 1607, 17236706673289] }]) [cert1607, cert17236706673289]


private theorem cert29570687 : Nat.Prime 29570687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 23, 733, 877] }])


private theorem cert413989619 : Nat.Prime 413989619 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 29570687] }]) [cert29570687]


private theorem cert144896366651 : Nat.Prime 144896366651 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 413989619] }]) [cert413989619]


private theorem cert3988711817852460833 : Nat.Prime 3988711817852460833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 7229, 144896366651] }]) [cert7229, cert144896366651]


private theorem cert4383199799837869 : Nat.Prime 4383199799837869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 4327, 4965628271] }]) [cert4327, cert4965628271]


private theorem cert3988711817852460791 : Nat.Prime 3988711817852460791 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 7, 13, 4383199799837869] }]) [cert4383199799837869]


private theorem cert38459 : Nat.Prime 38459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 67] }])


private theorem cert76919 : Nat.Prime 76919 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 38459] }]) [cert38459]


private theorem cert6871 : Nat.Prime 6871 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 229] }])


private theorem cert41227 : Nat.Prime 41227 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6871] }]) [cert6871]


private theorem cert1879 : Nat.Prime 1879 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 313] }])


private theorem cert7517 : Nat.Prime 7517 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1879] }]) [cert1879]


private theorem cert105239 : Nat.Prime 105239 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 7, 7517] }]) [cert7517]


private theorem cert156192777109 : Nat.Prime 156192777109 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 41227, 105239] }]) [cert41227, cert105239]


private theorem cert3988711817852460773 : Nat.Prime 3988711817852460773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 76919, 156192777109] }]) [cert76919, cert156192777109]


private theorem cert49927 : Nat.Prime 49927 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 53, 157] }])


private theorem cert8219 : Nat.Prime 8219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 587] }])


private theorem cert2539 : Nat.Prime 2539 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47] }])


private theorem cert28929367 : Nat.Prime 28929367 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 211, 2539] }]) [cert2539]


private theorem cert475540934747 : Nat.Prime 475540934747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 8219, 28929367] }]) [cert8219, cert28929367]


private theorem cert2853245608483 : Nat.Prime 2853245608483 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 475540934747] }]) [cert475540934747]


private theorem cert3988711817852460749 : Nat.Prime 3988711817852460749 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 49927, 2853245608483] }]) [cert49927, cert2853245608483]


private theorem cert1901 : Nat.Prime 1901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19] }])


private theorem cert3803 : Nat.Prime 3803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901] }]) [cert1901]


private theorem cert79811 : Nat.Prime 79811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 23, 347] }])


private theorem cert3988711817852460691 : Nat.Prime 3988711817852460691 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31, 139, 277, 367, 3803, 79811] }]) [cert3803, cert79811]


private theorem cert6521 : Nat.Prime 6521 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 163] }])


private theorem cert17449 : Nat.Prime 17449 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 727] }])


private theorem cert1861 : Nat.Prime 1861 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 31] }])


private theorem cert241931 : Nat.Prime 241931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 1861] }]) [cert1861]


private theorem cert135086528609 : Nat.Prime 135086528609 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17449, 241931] }]) [cert17449, cert241931]


private theorem cert3988711817852460593 : Nat.Prime 3988711817852460593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 283, 6521, 135086528609] }]) [cert6521, cert135086528609]


private theorem cert2857 : Nat.Prime 2857 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 17] }])


private theorem cert2143 : Nat.Prime 2143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])


private theorem cert4577449 : Nat.Prime 4577449 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 89, 2143] }]) [cert2143]


private theorem cert706199676823 : Nat.Prime 706199676823 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2857, 4577449] }]) [cert2857, cert4577449]


private theorem cert36722383194797 : Nat.Prime 36722383194797 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 706199676823] }]) [cert706199676823]


private theorem cert3988711817852460547 : Nat.Prime 3988711817852460547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 421, 36722383194797] }]) [cert36722383194797]


private theorem cert7561 : Nat.Prime 7561 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 7] }])


private theorem cert75611 : Nat.Prime 75611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7561] }]) [cert7561]


private theorem cert2377 : Nat.Prime 2377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])


private theorem cert280487 : Nat.Prime 280487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 2377] }]) [cert2377]


private theorem cert11027 : Nat.Prime 11027 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 37, 149] }])


private theorem cert1146809 : Nat.Prime 1146809 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 11027] }]) [cert11027]


private theorem cert3988711817852460533 : Nat.Prime 3988711817852460533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 75611, 280487, 1146809] }]) [cert75611, cert280487, cert1146809]


private theorem cert1130023 : Nat.Prime 1130023 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 67, 937] }])


private theorem cert787619250863 : Nat.Prime 787619250863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 563, 619, 1130023] }]) [cert1130023]


private theorem cert5989056783562253 : Nat.Prime 5989056783562253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1901, 787619250863] }]) [cert1901, cert787619250863]


private theorem cert3988711817852460499 : Nat.Prime 3988711817852460499 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37, 5989056783562253] }]) [cert5989056783562253]


private theorem cert28463 : Nat.Prime 28463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 19, 107] }])


private theorem cert9563569 : Nat.Prime 9563569 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 28463] }]) [cert28463]


private theorem cert288653 : Nat.Prime 288653 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 61] }])


private theorem cert69512260849 : Nat.Prime 69512260849 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 29, 173, 288653] }]) [cert288653]


private theorem cert3988711817852460487 : Nat.Prime 3988711817852460487 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 9563569, 69512260849] }]) [cert9563569, cert69512260849]


private theorem cert8539926529 : Nat.Prime 8539926529 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 7, 101, 983] }])


private theorem cert3988711817852460469 : Nat.Prime 3988711817852460469 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 45953, 8539926529] }]) [cert45953, cert8539926529]


private theorem cert5533793 : Nat.Prime 5533793 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 79, 199] }])


private theorem cert37549 : Nat.Prime 37549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 149] }])


private theorem cert4449331207 : Nat.Prime 4449331207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 227, 37549] }]) [cert37549]


private theorem cert3988711817852460463 : Nat.Prime 3988711817852460463 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 5533793, 4449331207] }]) [cert5533793, cert4449331207]


private theorem cert18233 : Nat.Prime 18233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 53] }])


private theorem cert36467 : Nat.Prime 36467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 18233] }]) [cert18233]


private theorem cert2844427 : Nat.Prime 2844427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 36467] }]) [cert36467]


private theorem cert23743 : Nat.Prime 23743 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1319] }]) [cert1319]


private theorem cert52234601 : Nat.Prime 52234601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 23743] }]) [cert23743]


private theorem cert3988711817852460443 : Nat.Prime 3988711817852460443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 433, 2844427, 52234601] }]) [cert2844427, cert52234601]


private theorem cert1733 : Nat.Prime 1733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 433] }])


private theorem cert3467 : Nat.Prime 3467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1733] }]) [cert1733]


private theorem cert681361 : Nat.Prime 681361 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 17, 167] }])


private theorem cert14989943 : Nat.Prime 14989943 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 681361] }]) [cert681361]


private theorem cert33260884723841 : Nat.Prime 33260884723841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 3467, 14989943] }]) [cert3467, cert14989943]


private theorem cert3988711817852460403 : Nat.Prime 3988711817852460403 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 11, 23, 79, 33260884723841] }]) [cert33260884723841]


private theorem cert7457 : Nat.Prime 7457 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 233] }])


private theorem cert3677 : Nat.Prime 3677 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 919] }])


private theorem cert5978803 : Nat.Prime 5978803 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 271, 3677] }]) [cert3677]


private theorem cert1553 : Nat.Prime 1553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 97] }])


private theorem cert22366307 : Nat.Prime 22366307 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 379, 1553] }]) [cert1553]


private theorem cert3988711817852460389 : Nat.Prime 3988711817852460389 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7457, 5978803, 22366307] }]) [cert7457, cert5978803, cert22366307]


private theorem cert4544417 : Nat.Prime 4544417 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 59, 83] }])


private theorem cert108971 : Nat.Prime 108971 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 641] }])


private theorem cert317323553 : Nat.Prime 317323553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 13, 108971] }]) [cert108971]


private theorem cert3988711817852460367 : Nat.Prime 3988711817852460367 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 461, 4544417, 317323553] }]) [cert4544417, cert317323553]


private theorem cert161543 : Nat.Prime 161543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 37, 59] }])


private theorem cert21977 : Nat.Prime 21977 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 41, 67] }])


private theorem cert807962429 : Nat.Prime 807962429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 101, 21977] }]) [cert21977]


private theorem cert199435590892623017 : Nat.Prime 199435590892623017 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 191, 161543, 807962429] }]) [cert161543, cert807962429]


private theorem cert3988711817852460341 : Nat.Prime 3988711817852460341 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 199435590892623017] }]) [cert199435590892623017]


private theorem cert17467 : Nat.Prime 17467 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 71] }])


private theorem cert1665647 : Nat.Prime 1665647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 137, 6079] }]) [cert6079]


private theorem cert140613919741 : Nat.Prime 140613919741 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 67, 1665647] }]) [cert1665647]


private theorem cert3988711817852460329 : Nat.Prime 3988711817852460329 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 29, 17467, 140613919741] }]) [cert17467, cert140613919741]


private theorem cert1953277 : Nat.Prime 1953277 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19, 659] }])


private theorem cert3637393 : Nat.Prime 3637393 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 83] }])


private theorem cert3988711817852460289 : Nat.Prime 3988711817852460289 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 17, 43, 1953277, 3637393] }]) [cert1953277, cert3637393]


private theorem cert1667 : Nat.Prime 1667 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 17] }])


private theorem cert633461 : Nat.Prime 633461 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 19, 1667] }]) [cert1667]


private theorem cert3061 : Nat.Prime 3061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])


private theorem cert10529 : Nat.Prime 10529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])


private theorem cert1740380527 : Nat.Prime 1740380527 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 3061, 10529] }]) [cert3061, cert10529]


private theorem cert3988711817852460247 : Nat.Prime 3988711817852460247 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 67, 633461, 1740380527] }]) [cert633461, cert1740380527]


private theorem cert16411 : Nat.Prime 16411 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 547] }])


private theorem cert244458257 : Nat.Prime 244458257 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 19, 16411] }]) [cert16411]


private theorem cert110797550495901673 : Nat.Prime 110797550495901673 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 19, 101, 757, 244458257] }]) [cert244458257]


private theorem cert3988711817852460229 : Nat.Prime 3988711817852460229 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 110797550495901673] }]) [cert110797550495901673]


private theorem cert5563 : Nat.Prime 5563 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])


private theorem cert422789 : Nat.Prime 422789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 5563] }]) [cert5563]


private theorem cert58147 : Nat.Prime 58147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 881] }])


private theorem cert348883 : Nat.Prime 348883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 58147] }]) [cert58147]


private theorem cert62895231709 : Nat.Prime 62895231709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 83, 181, 348883] }]) [cert348883]


private theorem cert3988711817852460151 : Nat.Prime 3988711817852460151 := by
  primality (cert := .witnesses [.lucas { root := 12, primeFactors := [2, 3, 5, 422789, 62895231709] }]) [cert422789, cert62895231709]


private theorem cert2917 : Nat.Prime 2917 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3] }])


private theorem cert9059 : Nat.Prime 9059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 647] }])


private theorem cert163063 : Nat.Prime 163063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 9059] }]) [cert9059]


private theorem cert56737 : Nat.Prime 56737 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 197] }])


private theorem cert4192864301 : Nat.Prime 4192864301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 739, 56737] }]) [cert56737]


private theorem cert3988711817852460143 : Nat.Prime 3988711817852460143 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 2917, 163063, 4192864301] }]) [cert2917, cert163063, cert4192864301]


private theorem cert1877 : Nat.Prime 1877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 67] }])


private theorem cert14407 : Nat.Prime 14407 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7] }])


private theorem cert2753 : Nat.Prime 2753 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43] }])


private theorem cert33037 : Nat.Prime 33037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 2753] }]) [cert2753]


private theorem cert111375589807 : Nat.Prime 111375589807 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 14407, 33037] }]) [cert14407, cert33037]


private theorem cert3988711817852460121 : Nat.Prime 3988711817852460121 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 5, 53, 1877, 111375589807] }]) [cert1877, cert111375589807]


private theorem cert10891 : Nat.Prime 10891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11] }])


private theorem cert21661 : Nat.Prime 21661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])


private theorem cert2473 : Nat.Prime 2473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])


private theorem cert113759 : Nat.Prime 113759 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 23, 2473] }]) [cert2473]


private theorem cert3988711817852460053 : Nat.Prime 3988711817852460053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 73, 509, 10891, 21661, 113759] }]) [cert10891, cert21661, cert113759]


private theorem cert3037 : Nat.Prime 3037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23] }])


private theorem cert15661 : Nat.Prime 15661 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 29] }])


private theorem cert5262097 : Nat.Prime 5262097 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 15661] }]) [cert15661]


private theorem cert90652541314828637 : Nat.Prime 90652541314828637 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 13, 47, 211, 3037, 5262097] }]) [cert3037, cert5262097]


private theorem cert3988711817852460029 : Nat.Prime 3988711817852460029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 90652541314828637] }]) [cert90652541314828637]


private theorem cert2137 : Nat.Prime 2137 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 89] }])


private theorem cert16879 : Nat.Prime 16879 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 97] }])


private theorem cert4581589 : Nat.Prime 4581589 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 61, 569] }])


private theorem cert3988711817852459993 : Nat.Prime 3988711817852459993 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 431, 2137, 16879, 4581589] }]) [cert2137, cert16879, cert4581589]


private theorem cert32063 : Nat.Prime 32063 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 23, 41] }])


private theorem cert1346647 : Nat.Prime 1346647 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 32063] }]) [cert32063]


private theorem cert8431 : Nat.Prime 8431 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 281] }])


private theorem cert101173 : Nat.Prime 101173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 8431] }]) [cert8431]


private theorem cert3035191 : Nat.Prime 3035191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 101173] }]) [cert101173]


private theorem cert48563057 : Nat.Prime 48563057 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3035191] }]) [cert3035191]


private theorem cert3988711817852459969 : Nat.Prime 3988711817852459969 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 953, 1346647, 48563057] }]) [cert1346647, cert48563057]


private theorem cert1001953 : Nat.Prime 1001953 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 71] }])


private theorem cert4007813 : Nat.Prime 4007813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1001953] }]) [cert1001953]


private theorem cert28549 : Nat.Prime 28549 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 61] }])


private theorem cert2605324643 : Nat.Prime 2605324643 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 103, 443, 28549] }]) [cert28549]


private theorem cert3988711817852459939 : Nat.Prime 3988711817852459939 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 191, 4007813, 2605324643] }]) [cert4007813, cert2605324643]


private theorem cert21401 : Nat.Prime 21401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 107] }])


private theorem cert144629 : Nat.Prime 144629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 173] }])


private theorem cert1157033 : Nat.Prime 1157033 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 144629] }]) [cert144629]


private theorem cert41653189 : Nat.Prime 41653189 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1157033] }]) [cert1157033]


private theorem cert2329746167149 : Nat.Prime 2329746167149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 59, 79, 41653189] }]) [cert41653189]


private theorem cert3988711817852459921 : Nat.Prime 3988711817852459921 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 21401, 2329746167149] }]) [cert21401, cert2329746167149]


private theorem cert14822947 : Nat.Prime 14822947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 67, 241] }])


private theorem cert181327721 : Nat.Prime 181327721 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 29, 137, 163] }])


private theorem cert3988711817852459909 : Nat.Prime 3988711817852459909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 53, 14822947, 181327721] }]) [cert14822947, cert181327721]


private theorem cert244219 : Nat.Prime 244219 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 31, 101] }])


private theorem cert2442191 : Nat.Prime 2442191 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 244219] }]) [cert244219]


private theorem cert62067773 : Nat.Prime 62067773 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 29, 79, 521] }])


private theorem cert3988711817852459903 : Nat.Prime 3988711817852459903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 59, 223, 2442191, 62067773] }]) [cert2442191, cert62067773]


private theorem cert5233 : Nat.Prime 5233 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 109] }])


private theorem cert14149 : Nat.Prime 14149 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 131] }])


private theorem cert134503 : Nat.Prime 134503 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 29, 773] }])


private theorem cert3087238249111811 : Nat.Prime 3087238249111811 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 31, 5233, 14149, 134503] }]) [cert5233, cert14149, cert134503]


private theorem cert3988711817852459813 : Nat.Prime 3988711817852459813 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 19, 3087238249111811] }]) [cert3087238249111811]


private theorem cert6053 : Nat.Prime 6053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 89] }])


private theorem cert12107 : Nat.Prime 12107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 6053] }]) [cert6053]


private theorem cert8467 : Nat.Prime 8467 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 83] }])


private theorem cert1809059221 : Nat.Prime 1809059221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1187, 8467] }]) [cert1187, cert8467]


private theorem cert3988711817852459759 : Nat.Prime 3988711817852459759 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 23, 37, 107, 12107, 1809059221] }]) [cert12107, cert1809059221]


private theorem cert356731 : Nat.Prime 356731 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 11, 23, 47] }])


private theorem cert12842317 : Nat.Prime 12842317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 356731] }]) [cert356731]


private theorem cert83680537573 : Nat.Prime 83680537573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 181, 12842317] }]) [cert12842317]


private theorem cert502083225439 : Nat.Prime 502083225439 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 83680537573] }]) [cert83680537573]


private theorem cert2758445240561867 : Nat.Prime 2758445240561867 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 41, 67, 502083225439] }]) [cert502083225439]


private theorem cert3988711817852459683 : Nat.Prime 3988711817852459683 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 241, 2758445240561867] }]) [cert2758445240561867]


private theorem cert5333 : Nat.Prime 5333 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 43] }])


private theorem cert4993 : Nat.Prime 4993 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13] }])


private theorem cert19541 : Nat.Prime 19541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 977] }])


private theorem cert16259352423599 : Nat.Prime 16259352423599 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 97, 859, 4993, 19541] }]) [cert4993, cert19541]


private theorem cert3988711817852459483 : Nat.Prime 3988711817852459483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 5333, 16259352423599] }]) [cert5333, cert16259352423599]


private theorem cert9151 : Nat.Prime 9151 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 61] }])


private theorem cert20287 : Nat.Prime 20287 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 23] }])


private theorem cert1785257 : Nat.Prime 1785257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 20287] }]) [cert20287]


private theorem cert424759056983 : Nat.Prime 424759056983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 9151, 1785257] }]) [cert9151, cert1785257]


private theorem cert1629375742586789 : Nat.Prime 1629375742586789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 137, 424759056983] }]) [cert424759056983]


private theorem cert3988711817852459473 : Nat.Prime 3988711817852459473 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 1629375742586789] }]) [cert1629375742586789]


private theorem cert8627 : Nat.Prime 8627 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 227] }])


private theorem cert136099553 : Nat.Prime 136099553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 17, 29, 8627] }]) [cert8627]


private theorem cert33558066783211 : Nat.Prime 33558066783211 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 8219, 136099553] }]) [cert8219, cert136099553]


private theorem cert3988711817852459461 : Nat.Prime 3988711817852459461 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 283, 33558066783211] }]) [cert33558066783211]


private theorem cert21347 : Nat.Prime 21347 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 821] }])


private theorem cert386648881 : Nat.Prime 386648881 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 29, 73, 761] }])


private theorem cert3988711817852459407 : Nat.Prime 3988711817852459407 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 239, 337, 21347, 386648881] }]) [cert21347, cert386648881]


private theorem cert4877 : Nat.Prime 4877 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 53] }])


private theorem cert4547 : Nat.Prime 4547 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2273] }]) [cert2273]


private theorem cert354667 : Nat.Prime 354667 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 4547] }]) [cert4547]


private theorem cert1867264298947 : Nat.Prime 1867264298947 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 23, 157, 354667] }]) [cert354667]


private theorem cert3988711817852459323 : Nat.Prime 3988711817852459323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 73, 4877, 1867264298947] }]) [cert4877, cert1867264298947]


private theorem cert11719 : Nat.Prime 11719 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 31] }])


private theorem cert1406281 : Nat.Prime 1406281 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11719] }]) [cert11719]


private theorem cert62929 : Nat.Prime 62929 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 19, 23] }])


private theorem cert21818113591 : Nat.Prime 21818113591 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 13, 127, 62929] }]) [cert62929]


private theorem cert3988711817852459231 : Nat.Prime 3988711817852459231 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 13, 1406281, 21818113591] }]) [cert1406281, cert21818113591]


private theorem cert18043 : Nat.Prime 18043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31, 97] }])


private theorem cert919381 : Nat.Prime 919381 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 11, 199] }])


private theorem cert60679147 : Nat.Prime 60679147 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 11, 919381] }]) [cert919381]


private theorem cert3988711817852459053 : Nat.Prime 3988711817852459053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 19, 29, 18043, 60679147] }]) [cert18043, cert60679147]


def offsets : List ℕ := [2979, 2999, 3005, 3027, 3029, 3047, 3113, 3135, 3155, 3219, 3275, 3303, 3435, 3447, 3537, 3557, 3599, 3627, 3765, 3803, 3849, 3867, 3903, 3929, 3933, 3975, 4107, 4113, 4167, 4175, 4197, 4199, 4209, 4257, 4299, 4323, 4337, 4407, 4419, 4433, 4439, 4517, 4547, 4595, 4617, 4637, 4679, 4707, 4917, 4943, 4959, 5057, 5115, 5163, 5183, 5205, 5207, 5213, 5289, 5297, 5315, 5325, 5345, 5403, 5445, 5465, 5487, 5489, 5499, 5547, 5567, 5597, 5643, 5759, 5855, 5933, 6059, 6113, 6117, 6183, 6203, 6243, 6303, 6383, 6425, 6443, 6467, 6525, 6623, 6669, 6683, 6717, 6729, 6747, 6753, 6773, 6813, 6827, 6849, 6875, 6887, 6927, 6969, 6987, 7065, 7073, 7095, 7163, 7187, 7223, 7247, 7277, 7295, 7307, 7313, 7403, 7457, 7533, 7733, 7743, 7755, 7809, 7893, 7985, 8163]

private def certifiedOffsets : List {s : ℕ // (3988711817852467216-s).Prime} :=
  [⟨2979, cert3988711817852464237⟩,
   ⟨2999, cert3988711817852464217⟩,
   ⟨3005, cert3988711817852464211⟩,
   ⟨3027, cert3988711817852464189⟩,
   ⟨3029, cert3988711817852464187⟩,
   ⟨3047, cert3988711817852464169⟩,
   ⟨3113, cert3988711817852464103⟩,
   ⟨3135, cert3988711817852464081⟩,
   ⟨3155, cert3988711817852464061⟩,
   ⟨3219, cert3988711817852463997⟩,
   ⟨3275, cert3988711817852463941⟩,
   ⟨3303, cert3988711817852463913⟩,
   ⟨3435, cert3988711817852463781⟩,
   ⟨3447, cert3988711817852463769⟩,
   ⟨3537, cert3988711817852463679⟩,
   ⟨3557, cert3988711817852463659⟩,
   ⟨3599, cert3988711817852463617⟩,
   ⟨3627, cert3988711817852463589⟩,
   ⟨3765, cert3988711817852463451⟩,
   ⟨3803, cert3988711817852463413⟩,
   ⟨3849, cert3988711817852463367⟩,
   ⟨3867, cert3988711817852463349⟩,
   ⟨3903, cert3988711817852463313⟩,
   ⟨3929, cert3988711817852463287⟩,
   ⟨3933, cert3988711817852463283⟩,
   ⟨3975, cert3988711817852463241⟩,
   ⟨4107, cert3988711817852463109⟩,
   ⟨4113, cert3988711817852463103⟩,
   ⟨4167, cert3988711817852463049⟩,
   ⟨4175, cert3988711817852463041⟩,
   ⟨4197, cert3988711817852463019⟩,
   ⟨4199, cert3988711817852463017⟩,
   ⟨4209, cert3988711817852463007⟩,
   ⟨4257, cert3988711817852462959⟩,
   ⟨4299, cert3988711817852462917⟩,
   ⟨4323, cert3988711817852462893⟩,
   ⟨4337, cert3988711817852462879⟩,
   ⟨4407, cert3988711817852462809⟩,
   ⟨4419, cert3988711817852462797⟩,
   ⟨4433, cert3988711817852462783⟩,
   ⟨4439, cert3988711817852462777⟩,
   ⟨4517, cert3988711817852462699⟩,
   ⟨4547, cert3988711817852462669⟩,
   ⟨4595, cert3988711817852462621⟩,
   ⟨4617, cert3988711817852462599⟩,
   ⟨4637, cert3988711817852462579⟩,
   ⟨4679, cert3988711817852462537⟩,
   ⟨4707, cert3988711817852462509⟩,
   ⟨4917, cert3988711817852462299⟩,
   ⟨4943, cert3988711817852462273⟩,
   ⟨4959, cert3988711817852462257⟩,
   ⟨5057, cert3988711817852462159⟩,
   ⟨5115, cert3988711817852462101⟩,
   ⟨5163, cert3988711817852462053⟩,
   ⟨5183, cert3988711817852462033⟩,
   ⟨5205, cert3988711817852462011⟩,
   ⟨5207, cert3988711817852462009⟩,
   ⟨5213, cert3988711817852462003⟩,
   ⟨5289, cert3988711817852461927⟩,
   ⟨5297, cert3988711817852461919⟩,
   ⟨5315, cert3988711817852461901⟩,
   ⟨5325, cert3988711817852461891⟩,
   ⟨5345, cert3988711817852461871⟩,
   ⟨5403, cert3988711817852461813⟩,
   ⟨5445, cert3988711817852461771⟩,
   ⟨5465, cert3988711817852461751⟩,
   ⟨5487, cert3988711817852461729⟩,
   ⟨5489, cert3988711817852461727⟩,
   ⟨5499, cert3988711817852461717⟩,
   ⟨5547, cert3988711817852461669⟩,
   ⟨5567, cert3988711817852461649⟩,
   ⟨5597, cert3988711817852461619⟩,
   ⟨5643, cert3988711817852461573⟩,
   ⟨5759, cert3988711817852461457⟩,
   ⟨5855, cert3988711817852461361⟩,
   ⟨5933, cert3988711817852461283⟩,
   ⟨6059, cert3988711817852461157⟩,
   ⟨6113, cert3988711817852461103⟩,
   ⟨6117, cert3988711817852461099⟩,
   ⟨6183, cert3988711817852461033⟩,
   ⟨6203, cert3988711817852461013⟩,
   ⟨6243, cert3988711817852460973⟩,
   ⟨6303, cert3988711817852460913⟩,
   ⟨6383, cert3988711817852460833⟩,
   ⟨6425, cert3988711817852460791⟩,
   ⟨6443, cert3988711817852460773⟩,
   ⟨6467, cert3988711817852460749⟩,
   ⟨6525, cert3988711817852460691⟩,
   ⟨6623, cert3988711817852460593⟩,
   ⟨6669, cert3988711817852460547⟩,
   ⟨6683, cert3988711817852460533⟩,
   ⟨6717, cert3988711817852460499⟩,
   ⟨6729, cert3988711817852460487⟩,
   ⟨6747, cert3988711817852460469⟩,
   ⟨6753, cert3988711817852460463⟩,
   ⟨6773, cert3988711817852460443⟩,
   ⟨6813, cert3988711817852460403⟩,
   ⟨6827, cert3988711817852460389⟩,
   ⟨6849, cert3988711817852460367⟩,
   ⟨6875, cert3988711817852460341⟩,
   ⟨6887, cert3988711817852460329⟩,
   ⟨6927, cert3988711817852460289⟩,
   ⟨6969, cert3988711817852460247⟩,
   ⟨6987, cert3988711817852460229⟩,
   ⟨7065, cert3988711817852460151⟩,
   ⟨7073, cert3988711817852460143⟩,
   ⟨7095, cert3988711817852460121⟩,
   ⟨7163, cert3988711817852460053⟩,
   ⟨7187, cert3988711817852460029⟩,
   ⟨7223, cert3988711817852459993⟩,
   ⟨7247, cert3988711817852459969⟩,
   ⟨7277, cert3988711817852459939⟩,
   ⟨7295, cert3988711817852459921⟩,
   ⟨7307, cert3988711817852459909⟩,
   ⟨7313, cert3988711817852459903⟩,
   ⟨7403, cert3988711817852459813⟩,
   ⟨7457, cert3988711817852459759⟩,
   ⟨7533, cert3988711817852459683⟩,
   ⟨7733, cert3988711817852459483⟩,
   ⟨7743, cert3988711817852459473⟩,
   ⟨7755, cert3988711817852459461⟩,
   ⟨7809, cert3988711817852459407⟩,
   ⟨7893, cert3988711817852459323⟩,
   ⟨7985, cert3988711817852459231⟩,
   ⟨8163, cert3988711817852459053⟩]

theorem anchors_prime (s : ℕ) (hs : s ∈ offsets) : Nat.Prime (3988711817852467216-s) := by
  have hm : s ∈ certifiedOffsets.map Subtype.val := hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  exact x.property
end Block3988Anchors

open FiniteBitCertificate
namespace Block3988Sieve
def divisors : List ℕ := (List.range 2898).filter FastPrimeCheck.check
def width : ℕ := 8396770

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
    change q < 8396770 at hlt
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


end Block3988Sieve

namespace Block3988Complete
open FiniteBitCertificate Block3988Sieve Block3988Anchors

def targets : ℕ := unionBy (fun s => survivors >>> s) offsets
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 8388608 2 targets = true := by decide +kernel

theorem offset_bounds (s : ℕ) (hs : s ∈ offsets) : 2 ≤ s ∧ s ≤ 8163 := by
  have hc : offsets.all (fun s => decide (2 ≤ s ∧ s ≤ 8163)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hc) s hs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cover (n : ℕ) (hlo : 3988711817852467216 ≤ n) (hhi : n ≤ 3988711817860855822) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hh⟩ := he
  let k := half - 1994355908926233608
  have hn : n = 3988711817852467216 + 2*k := by dsimp [k]; omega
  have hk : 2*k < 8388608 := by omega
  have hb := multiples_in_mask targets_checked k hk
  obtain ⟨s, hs, hq⟩ := (unionBy_bit _ offsets (2*k)).mp hb
  rw [Nat.testBit_shiftRight] at hq
  have hbounds := offset_bounds s hs
  refine ⟨3988711817852467216-s,s+2*k,anchors_prime s hs,survivors_prime (by omega) ?_ hq,by omega⟩
  change _ < 8396770
  omega
end Block3988Complete

theorem Conjectures.Goldbach.FiniteStandard3988711817852467216Block : (∀ n : ℕ, 3988711817852467216 ≤ n → n ≤ 3988711817860855822 → Even n →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := Block3988Complete.cover
