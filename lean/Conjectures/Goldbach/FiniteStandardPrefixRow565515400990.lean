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

namespace PrefixRowAnchors

private theorem cert13346441 : Nat.Prime 13346441 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 23, 89, 163] }])


private theorem cert565515398053 : Nat.Prime 565515398053 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 107, 13346441] }]) [cert13346441]


private theorem cert17099 : Nat.Prime 17099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 83, 103] }])


private theorem cert39847 : Nat.Prime 39847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 29, 229] }])


private theorem cert565515397991 : Nat.Prime 565515397991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 83, 17099, 39847] }]) [cert17099, cert39847]


private theorem cert41149 : Nat.Prime 41149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 127] }])


private theorem cert565515397987 : Nat.Prime 565515397987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 11, 151, 197, 41149] }]) [cert41149]


private theorem cert1087 : Nat.Prime 1087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 181] }])


private theorem cert164429 : Nat.Prime 164429 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 37, 101] }])


private theorem cert565515397973 : Nat.Prime 565515397973 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 113, 1087, 164429] }]) [cert1087, cert164429]


private theorem cert1297 : Nat.Prime 1297 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3] }])


private theorem cert1979 : Nat.Prime 1979 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 43] }])


private theorem cert106867 : Nat.Prime 106867 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1979] }]) [cert1979]


private theorem cert641203 : Nat.Prime 641203 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 106867] }]) [cert106867]


private theorem cert8316402911 : Nat.Prime 8316402911 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1297, 641203] }]) [cert1297, cert641203]


private theorem cert565515397949 : Nat.Prime 565515397949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 8316402911] }]) [cert8316402911]


private theorem cert6263 : Nat.Prime 6263 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 101] }])


private theorem cert37579 : Nat.Prime 37579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 6263] }]) [cert6263]


private theorem cert1254059 : Nat.Prime 1254059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 139, 347] }])


private theorem cert565515397933 : Nat.Prime 565515397933 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 37579, 1254059] }]) [cert37579, cert1254059]


private theorem cert5668759 : Nat.Prime 5668759 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 113, 929] }])


private theorem cert565515397841 : Nat.Prime 565515397841 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29, 43, 5668759] }]) [cert5668759]


private theorem cert2377 : Nat.Prime 2377 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])


private theorem cert132173 : Nat.Prime 132173 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 173, 191] }])


private theorem cert565515397801 : Nat.Prime 565515397801 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 2377, 132173] }]) [cert2377, cert132173]


private theorem cert1129 : Nat.Prime 1129 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 47] }])


private theorem cert145441 : Nat.Prime 145441 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 101] }])


private theorem cert872647 : Nat.Prime 872647 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 145441] }]) [cert145441]


private theorem cert565515397763 : Nat.Prime 565515397763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 1129, 872647] }]) [cert1129, cert872647]


private theorem cert2621 : Nat.Prime 2621 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 131] }])


private theorem cert15727 : Nat.Prime 15727 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 2621] }]) [cert2621]


private theorem cert143833 : Nat.Prime 143833 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 13, 461] }])


private theorem cert565515397751 : Nat.Prime 565515397751 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 15727, 143833] }]) [cert15727, cert143833]


private theorem cert1163 : Nat.Prime 1163 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 83] }])


private theorem cert1033 : Nat.Prime 1033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43] }])


private theorem cert4133 : Nat.Prime 4133 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1033] }]) [cert1033]


private theorem cert565515397709 : Nat.Prime 565515397709 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 67, 439, 1163, 4133] }]) [cert1163, cert4133]


private theorem cert88609 : Nat.Prime 88609 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 13, 71] }])


private theorem cert99721 : Nat.Prime 99721 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 277] }])


private theorem cert565515397697 : Nat.Prime 565515397697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 88609, 99721] }]) [cert88609, cert99721]


private theorem cert1051 : Nat.Prime 1051 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7] }])


private theorem cert18919 : Nat.Prime 18919 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1051] }]) [cert1051]


private theorem cert538586093 : Nat.Prime 538586093 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 647, 18919] }]) [cert18919]


private theorem cert565515397651 : Nat.Prime 565515397651 := by
  primality (cert := .witnesses [.lucas { root := 22, primeFactors := [2, 3, 5, 7, 538586093] }]) [cert538586093]


private theorem cert10651 : Nat.Prime 10651 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 71] }])


private theorem cert234323 : Nat.Prime 234323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 10651] }]) [cert10651]


private theorem cert468647 : Nat.Prime 468647 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 234323] }]) [cert234323]


private theorem cert603349 : Nat.Prime 603349 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 137, 367] }])


private theorem cert565515397607 : Nat.Prime 565515397607 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 468647, 603349] }]) [cert468647, cert603349]


private theorem cert5209 : Nat.Prime 5209 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7, 31] }])


private theorem cert13883 : Nat.Prime 13883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 631] }])


private theorem cert565515397541 : Nat.Prime 565515397541 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 23, 5209, 13883] }]) [cert5209, cert13883]


private theorem cert19937 : Nat.Prime 19937 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 89] }])


private theorem cert5890785391 : Nat.Prime 5890785391 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 67, 19937] }]) [cert19937]


private theorem cert565515397537 : Nat.Prime 565515397537 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5890785391] }]) [cert5890785391]


private theorem cert12377 : Nat.Prime 12377 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 13, 17] }])


private theorem cert4777523 : Nat.Prime 4777523 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 193, 12377] }]) [cert12377]


private theorem cert565515397511 : Nat.Prime 565515397511 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 7, 19, 89, 4777523] }]) [cert4777523]


private theorem cert5689 : Nat.Prime 5689 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 79] }])


private theorem cert1604299 : Nat.Prime 1604299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 5689] }]) [cert5689]


private theorem cert565515397501 : Nat.Prime 565515397501 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 47, 1604299] }]) [cert1604299]


private theorem cert40227301 : Nat.Prime 40227301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 47, 317] }])


private theorem cert565515397459 : Nat.Prime 565515397459 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 71, 40227301] }]) [cert40227301]


private theorem cert58889 : Nat.Prime 58889 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 17, 433] }])


private theorem cert117779 : Nat.Prime 117779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 58889] }]) [cert58889]


private theorem cert20196978479 : Nat.Prime 20196978479 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 179, 479, 117779] }]) [cert117779]


private theorem cert40393956959 : Nat.Prime 40393956959 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 20196978479] }]) [cert20196978479]


private theorem cert565515397427 : Nat.Prime 565515397427 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 40393956959] }]) [cert40393956959]


private theorem cert1091 : Nat.Prime 1091 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 109] }])


private theorem cert34913 : Nat.Prime 34913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1091] }]) [cert1091]


private theorem cert385663 : Nat.Prime 385663 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 19, 199] }])


private theorem cert565515397399 : Nat.Prime 565515397399 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 7, 34913, 385663] }]) [cert34913, cert385663]


private theorem cert5039 : Nat.Prime 5039 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 11, 229] }])


private theorem cert33207011 : Nat.Prime 33207011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 659, 5039] }]) [cert5039]


private theorem cert565515397331 : Nat.Prime 565515397331 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13, 131, 33207011] }]) [cert33207011]


private theorem cert137029 : Nat.Prime 137029 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 19, 601] }])


private theorem cert188003789 : Nat.Prime 188003789 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 137029] }]) [cert137029]


private theorem cert565515397313 : Nat.Prime 565515397313 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 47, 188003789] }]) [cert188003789]


private theorem cert1361 : Nat.Prime 1361 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])


private theorem cert8167 : Nat.Prime 8167 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1361] }]) [cert1361]


private theorem cert49003 : Nat.Prime 49003 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 8167] }]) [cert8167]


private theorem cert565515397273 : Nat.Prime 565515397273 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 73, 941, 49003] }]) [cert49003]


private theorem cert2683 : Nat.Prime 2683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 149] }])


private theorem cert225373 : Nat.Prime 225373 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 2683] }]) [cert2683]


private theorem cert1483 : Nat.Prime 1483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 19] }])


private theorem cert418207 : Nat.Prime 418207 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47, 1483] }]) [cert1483]


private theorem cert565515397267 : Nat.Prime 565515397267 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 225373, 418207] }]) [cert225373, cert418207]


private theorem cert54413 : Nat.Prime 54413 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 61, 223] }])


private theorem cert565515397261 : Nat.Prime 565515397261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 29, 181, 54413] }]) [cert54413]


private theorem cert3061 : Nat.Prime 3061 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 17] }])


private theorem cert46141 : Nat.Prime 46141 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 769] }])


private theorem cert13196327 : Nat.Prime 13196327 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 13, 46141] }]) [cert46141]


private theorem cert565515397259 : Nat.Prime 565515397259 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 3061, 13196327] }]) [cert3061, cert13196327]


private theorem cert1567 : Nat.Prime 1567 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29] }])


private theorem cert25073 : Nat.Prime 25073 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1567] }]) [cert1567]


private theorem cert565515397189 : Nat.Prime 565515397189 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 3, 7, 37, 41, 59, 25073] }]) [cert25073]


private theorem cert5437 : Nat.Prime 5437 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 151] }])


private theorem cert195733 : Nat.Prime 195733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5437] }]) [cert5437]


private theorem cert1174399 : Nat.Prime 1174399 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 195733] }]) [cert195733]


private theorem cert1860248017 : Nat.Prime 1860248017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11, 1174399] }]) [cert1174399]


private theorem cert565515397169 : Nat.Prime 565515397169 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 1860248017] }]) [cert1860248017]


private theorem cert3137 : Nat.Prime 3137 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7] }])


private theorem cert7757 : Nat.Prime 7757 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 277] }])


private theorem cert282757698581 : Nat.Prime 282757698581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 83, 3137, 7757] }]) [cert3137, cert7757]


private theorem cert565515397163 : Nat.Prime 565515397163 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 282757698581] }]) [cert282757698581]


private theorem cert28051 : Nat.Prime 28051 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 17] }])


private theorem cert1481 : Nat.Prime 1481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 37] }])


private theorem cert2963 : Nat.Prime 2963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1481] }]) [cert1481]


private theorem cert3360043 : Nat.Prime 3360043 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 2963] }]) [cert2963]


private theorem cert565515397159 : Nat.Prime 565515397159 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 28051, 3360043] }]) [cert28051, cert3360043]


private theorem cert1999 : Nat.Prime 1999 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 37] }])


private theorem cert19991 : Nat.Prime 19991 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 1999] }]) [cert1999]


private theorem cert39983 : Nat.Prime 39983 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19991] }]) [cert19991]


private theorem cert168408397 : Nat.Prime 168408397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 39983] }]) [cert39983]


private theorem cert565515397127 : Nat.Prime 565515397127 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 23, 73, 168408397] }]) [cert168408397]


private theorem cert15271 : Nat.Prime 15271 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 509] }])


private theorem cert474769 : Nat.Prime 474769 := by
  primality (cert := .witnesses [.lucas { root := 29, primeFactors := [2, 3, 7, 157] }])


private theorem cert565515397123 : Nat.Prime 565515397123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 15271, 474769] }]) [cert15271, cert474769]


private theorem cert17977 : Nat.Prime 17977 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 107] }])


private theorem cert71909 : Nat.Prime 71909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17977] }]) [cert17977]


private theorem cert55226113 : Nat.Prime 55226113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71909] }]) [cert71909]


private theorem cert565515397121 : Nat.Prime 565515397121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 55226113] }]) [cert55226113]


private theorem cert2957 : Nat.Prime 2957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 739] }])


private theorem cert108711149 : Nat.Prime 108711149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 13, 101, 2957] }]) [cert2957]


private theorem cert565515397099 : Nat.Prime 565515397099 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 108711149] }]) [cert108711149]


private theorem cert1346465231 : Nat.Prime 1346465231 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 647, 18919] }]) [cert18919]


private theorem cert8078791387 : Nat.Prime 8078791387 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 1346465231] }]) [cert1346465231]


private theorem cert565515397091 : Nat.Prime 565515397091 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 5, 7, 8078791387] }]) [cert8078791387]


private theorem cert7121 : Nat.Prime 7121 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 89] }])


private theorem cert2113 : Nat.Prime 2113 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 11] }])


private theorem cert456409 : Nat.Prime 456409 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 2113] }]) [cert2113]


private theorem cert565515397087 : Nat.Prime 565515397087 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 29, 7121, 456409] }]) [cert7121, cert456409]


private theorem cert4391 : Nat.Prime 4391 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 5, 439] }])


private theorem cert6439483 : Nat.Prime 6439483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 149] }])


private theorem cert565515397061 : Nat.Prime 565515397061 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 4391, 6439483] }]) [cert4391, cert6439483]


private theorem cert1409 : Nat.Prime 1409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11] }])


private theorem cert2819 : Nat.Prime 2819 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1409] }]) [cert1409]


private theorem cert331875233 : Nat.Prime 331875233 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 283, 2819] }]) [cert2819]


private theorem cert141378849259 : Nat.Prime 141378849259 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 71, 331875233] }]) [cert331875233]


private theorem cert565515397037 : Nat.Prime 565515397037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 141378849259] }]) [cert141378849259]


private theorem cert565515397033 : Nat.Prime 565515397033 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 331875233] }]) [cert331875233]


private theorem cert4651 : Nat.Prime 4651 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 31] }])


private theorem cert42131 : Nat.Prime 42131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 383] }])


private theorem cert565515396967 : Nat.Prime 565515396967 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 37, 4651, 42131] }]) [cert4651, cert42131]


private theorem cert1713683021 : Nat.Prime 1713683021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 647, 18919] }]) [cert18919]


private theorem cert565515396931 : Nat.Prime 565515396931 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 11, 1713683021] }]) [cert1713683021]


private theorem cert1836733 : Nat.Prime 1836733 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 269, 569] }])


private theorem cert21750592187 : Nat.Prime 21750592187 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 31, 191, 1836733] }]) [cert1836733]


private theorem cert565515396863 : Nat.Prime 565515396863 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 21750592187] }]) [cert21750592187]


private theorem cert3019 : Nat.Prime 3019 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 503] }])


private theorem cert2729 : Nat.Prime 2729 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 31] }])


private theorem cert851449 : Nat.Prime 851449 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 13, 2729] }]) [cert2729]


private theorem cert565515396821 : Nat.Prime 565515396821 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 3019, 851449] }]) [cert3019, cert851449]


private theorem cert47533 : Nat.Prime 47533 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 17, 233] }])


private theorem cert285199 : Nat.Prime 285199 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 47533] }]) [cert47533]


private theorem cert154007461 : Nat.Prime 154007461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 285199] }]) [cert285199]


private theorem cert565515396793 : Nat.Prime 565515396793 := by
  primality (cert := .witnesses [.lucas { root := 30, primeFactors := [2, 3, 17, 154007461] }]) [cert154007461]


private theorem cert3847 : Nat.Prime 3847 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 641] }])


private theorem cert61553 : Nat.Prime 61553 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3847] }]) [cert3847]


private theorem cert861743 : Nat.Prime 861743 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 61553] }]) [cert61553]


private theorem cert565515396779 : Nat.Prime 565515396779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 41, 53, 151, 861743] }]) [cert861743]


private theorem cert1117 : Nat.Prime 1117 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31] }])


private theorem cert399887 : Nat.Prime 399887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 179, 1117] }]) [cert1117]


private theorem cert94252566127 : Nat.Prime 94252566127 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 163, 241, 399887] }]) [cert399887]


private theorem cert565515396763 : Nat.Prime 565515396763 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 94252566127] }]) [cert94252566127]


private theorem cert1951 : Nat.Prime 1951 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 13] }])


private theorem cert20341 : Nat.Prime 20341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 113] }])


private theorem cert565515396751 : Nat.Prime 565515396751 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 19, 1951, 20341] }]) [cert1951, cert20341]


private theorem cert3529 : Nat.Prime 3529 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 7] }])


private theorem cert2791 : Nat.Prime 2791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 31] }])


private theorem cert7177 : Nat.Prime 7177 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13, 23] }])


private theorem cert80124029 : Nat.Prime 80124029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2791, 7177] }]) [cert2791, cert7177]


private theorem cert565515396683 : Nat.Prime 565515396683 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3529, 80124029] }]) [cert3529, cert80124029]


private theorem cert241391 : Nat.Prime 241391 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 101, 239] }])


private theorem cert52140457 : Nat.Prime 52140457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 241391] }]) [cert241391]


private theorem cert565515396623 : Nat.Prime 565515396623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 17, 29, 52140457] }]) [cert52140457]


private theorem cert50857 : Nat.Prime 50857 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 13, 163] }])


private theorem cert565515396613 : Nat.Prime 565515396613 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 499, 619, 50857] }]) [cert50857]


private theorem cert6091 : Nat.Prime 6091 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 7, 29] }])


private theorem cert9635963 : Nat.Prime 9635963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 113, 6091] }]) [cert6091]


private theorem cert20196978449 : Nat.Prime 20196978449 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 131, 9635963] }]) [cert9635963]


private theorem cert40393956899 : Nat.Prime 40393956899 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 20196978449] }]) [cert20196978449]


private theorem cert565515396587 : Nat.Prime 565515396587 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 40393956899] }]) [cert40393956899]


private theorem cert362561 : Nat.Prime 362561 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 11, 103] }])


private theorem cert565515396581 : Nat.Prime 565515396581 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 167, 467, 362561] }]) [cert362561]


private theorem cert1987 : Nat.Prime 1987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 331] }])


private theorem cert25339 : Nat.Prime 25339 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 41, 103] }])


private theorem cert565515396577 : Nat.Prime 565515396577 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 13, 1987, 25339] }]) [cert1987, cert25339]


private theorem cert10069 : Nat.Prime 10069 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 839] }])


private theorem cert13147 : Nat.Prime 13147 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 313] }])


private theorem cert2340167 : Nat.Prime 2340167 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 89, 13147] }]) [cert13147]


private theorem cert565515396553 : Nat.Prime 565515396553 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 10069, 2340167] }]) [cert10069, cert2340167]


private theorem cert4397 : Nat.Prime 4397 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 157] }])


private theorem cert71820599 : Nat.Prime 71820599 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 4397, 8167] }]) [cert4397, cert8167]


private theorem cert565515396527 : Nat.Prime 565515396527 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 31, 127, 71820599] }]) [cert71820599]


private theorem cert59951 : Nat.Prime 59951 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 5, 11, 109] }])


private theorem cert48920017 : Nat.Prime 48920017 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 59951] }]) [cert59951]


private theorem cert565515396521 : Nat.Prime 565515396521 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 48920017] }]) [cert48920017]


private theorem cert18457 : Nat.Prime 18457 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 769] }])


private theorem cert212919953 : Nat.Prime 212919953 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 103, 18457] }]) [cert18457]


private theorem cert425839907 : Nat.Prime 425839907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 212919953] }]) [cert212919953]


private theorem cert565515396497 : Nat.Prime 565515396497 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 83, 425839907] }]) [cert425839907]


private theorem cert4481 : Nat.Prime 4481 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7] }])


private theorem cert8963 : Nat.Prime 8963 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 4481] }]) [cert4481]


private theorem cert179261 : Nat.Prime 179261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 8963] }]) [cert8963]


private theorem cert205791629 : Nat.Prime 205791629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 41, 179261] }]) [cert179261]


private theorem cert565515396493 : Nat.Prime 565515396493 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 229, 205791629] }]) [cert205791629]


private theorem cert565515396487 : Nat.Prime 565515396487 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 17, 223, 461, 17977] }]) [cert17977]


private theorem cert2851 : Nat.Prime 2851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 19] }])


private theorem cert3461 : Nat.Prime 3461 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 173] }])


private theorem cert8264869 : Nat.Prime 8264869 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 199, 3461] }]) [cert3461]


private theorem cert94252566077 : Nat.Prime 94252566077 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 2851, 8264869] }]) [cert2851, cert8264869]


private theorem cert565515396463 : Nat.Prime 565515396463 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 94252566077] }]) [cert94252566077]


private theorem cert1223 : Nat.Prime 1223 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 47] }])


private theorem cert17123 : Nat.Prime 17123 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 1223] }]) [cert1223]


private theorem cert185543 : Nat.Prime 185543 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 29, 457] }])


private theorem cert565515396443 : Nat.Prime 565515396443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 89, 17123, 185543] }]) [cert17123, cert185543]


private theorem cert3067 : Nat.Prime 3067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 73] }])


private theorem cert11237489 : Nat.Prime 11237489 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 229, 3067] }]) [cert3067]


private theorem cert565515396437 : Nat.Prime 565515396437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 23, 547, 11237489] }]) [cert11237489]


private theorem cert16991629 : Nat.Prime 16991629 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 47, 641] }])


private theorem cert565515396379 : Nat.Prime 565515396379 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 43, 16991629] }]) [cert16991629]


private theorem cert7219 : Nat.Prime 7219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 401] }])


private theorem cert216571 : Nat.Prime 216571 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7219] }]) [cert7219]


private theorem cert163727677 : Nat.Prime 163727677 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 7, 216571] }]) [cert216571]


private theorem cert565515396359 : Nat.Prime 565515396359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 11, 157, 163727677] }]) [cert163727677]


private theorem cert158269 : Nat.Prime 158269 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 109] }])


private theorem cert639723299 : Nat.Prime 639723299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43, 47, 158269] }]) [cert158269]


private theorem cert565515396317 : Nat.Prime 565515396317 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 17, 639723299] }]) [cert639723299]


private theorem cert1301 : Nat.Prime 1301 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13] }])


private theorem cert437137 : Nat.Prime 437137 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7, 1301] }]) [cert1301]


private theorem cert274522037 : Nat.Prime 274522037 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 157, 437137] }]) [cert437137]


private theorem cert565515396221 : Nat.Prime 565515396221 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 103, 274522037] }]) [cert274522037]


private theorem cert11661073 : Nat.Prime 11661073 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 379, 641] }])


private theorem cert565515396209 : Nat.Prime 565515396209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 433, 11661073] }]) [cert11661073]


private theorem cert19571 : Nat.Prime 19571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 19, 103] }])


private theorem cert565515396181 : Nat.Prime 565515396181 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 5, 7, 17, 19, 71, 19571] }]) [cert19571]


private theorem cert1571 : Nat.Prime 1571 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 157] }])


private theorem cert33479 : Nat.Prime 33479 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 19, 881] }])


private theorem cert66959 : Nat.Prime 66959 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 33479] }]) [cert33479]


private theorem cert14998817 : Nat.Prime 14998817 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 66959] }]) [cert66959]


private theorem cert565515396169 : Nat.Prime 565515396169 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 1571, 14998817] }]) [cert1571, cert14998817]


private theorem cert36637 : Nat.Prime 36637 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 43, 71] }])


private theorem cert3739 : Nat.Prime 3739 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 7, 89] }])


private theorem cert14957 : Nat.Prime 14957 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3739] }]) [cert3739]


private theorem cert1286303 : Nat.Prime 1286303 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 43, 14957] }]) [cert14957]


private theorem cert565515396133 : Nat.Prime 565515396133 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 36637, 1286303] }]) [cert36637, cert1286303]


private theorem cert1063 : Nat.Prime 1063 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 59] }])


private theorem cert31891 : Nat.Prime 31891 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 1063] }]) [cert1063]


private theorem cert382693 : Nat.Prime 382693 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 31891] }]) [cert31891]


private theorem cert12739 : Nat.Prime 12739 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 193] }])


private theorem cert738863 : Nat.Prime 738863 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 29, 12739] }]) [cert12739]


private theorem cert565515396119 : Nat.Prime 565515396119 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 382693, 738863] }]) [cert382693, cert738863]


private theorem cert4673 : Nat.Prime 4673 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 73] }])


private theorem cert3738401 : Nat.Prime 3738401 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 4673] }]) [cert4673]


private theorem cert565515396073 : Nat.Prime 565515396073 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 11, 191, 3738401] }]) [cert3738401]


private theorem cert6029 : Nat.Prime 6029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 137] }])


private theorem cert30747901 : Nat.Prime 30747901 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 17, 6029] }]) [cert6029]


private theorem cert676453823 : Nat.Prime 676453823 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 30747901] }]) [cert30747901]


private theorem cert565515396029 : Nat.Prime 565515396029 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 19, 676453823] }]) [cert676453823]


private theorem cert3889 : Nat.Prime 3889 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3] }])


private theorem cert855377 : Nat.Prime 855377 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 193, 277] }])


private theorem cert565515396011 : Nat.Prime 565515396011 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 17, 3889, 855377] }]) [cert3889, cert855377]


private theorem cert9133 : Nat.Prime 9133 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 761] }])


private theorem cert15708761 : Nat.Prime 15708761 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 43, 9133] }]) [cert9133]


private theorem cert565515396001 : Nat.Prime 565515396001 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 15708761] }]) [cert15708761]


private theorem cert3359 : Nat.Prime 3359 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 73] }])


private theorem cert161233 : Nat.Prime 161233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 3359] }]) [cert3359]


private theorem cert565515395987 : Nat.Prime 565515395987 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 79, 281, 161233] }]) [cert161233]


private theorem cert1907 : Nat.Prime 1907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 953] }])


private theorem cert5801 : Nat.Prime 5801 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 29] }])


private theorem cert14827357 : Nat.Prime 14827357 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 5801] }]) [cert5801]


private theorem cert565515395981 : Nat.Prime 565515395981 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 1907, 14827357] }]) [cert1907, cert14827357]


private theorem cert13183 : Nat.Prime 13183 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13] }])


private theorem cert56893 : Nat.Prime 56893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 431] }])


private theorem cert565515395927 : Nat.Prime 565515395927 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 13, 29, 13183, 56893] }]) [cert13183, cert56893]


private theorem cert183581 : Nat.Prime 183581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 67, 137] }])


private theorem cert565515395909 : Nat.Prime 565515395909 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 89, 509, 183581] }]) [cert183581]


private theorem cert13049 : Nat.Prime 13049 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 233] }])


private theorem cert21668917 : Nat.Prime 21668917 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29, 71, 877] }])


private theorem cert565515395867 : Nat.Prime 565515395867 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13049, 21668917] }]) [cert13049, cert21668917]


private theorem cert564973 : Nat.Prime 564973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 89] }])


private theorem cert25988759 : Nat.Prime 25988759 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 23, 564973] }]) [cert564973]


private theorem cert282757697921 : Nat.Prime 282757697921 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17, 25988759] }]) [cert25988759]


private theorem cert565515395843 : Nat.Prime 565515395843 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 282757697921] }]) [cert282757697921]


private theorem cert9437 : Nat.Prime 9437 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 337] }])


private theorem cert565515395833 : Nat.Prime 565515395833 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 67, 83, 449, 9437] }]) [cert9437]


private theorem cert3209 : Nat.Prime 3209 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 401] }])


private theorem cert7417 : Nat.Prime 7417 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 103] }])


private theorem cert1047250733 : Nat.Prime 1047250733 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 3209, 7417] }]) [cert3209, cert7417]


private theorem cert565515395821 : Nat.Prime 565515395821 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 1047250733] }]) [cert1047250733]


private theorem cert17851 : Nat.Prime 17851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 7, 17] }])


private theorem cert18850513193 : Nat.Prime 18850513193 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 109, 173, 17851] }]) [cert17851]


private theorem cert565515395791 : Nat.Prime 565515395791 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 18850513193] }]) [cert18850513193]


private theorem cert12097 : Nat.Prime 12097 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 7] }])


private theorem cert578236601 : Nat.Prime 578236601 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 239, 12097] }]) [cert12097]


private theorem cert565515395779 : Nat.Prime 565515395779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 163, 578236601] }]) [cert578236601]


private theorem cert11579 : Nat.Prime 11579 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 7, 827] }])


private theorem cert17747 : Nat.Prime 17747 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 467] }])


private theorem cert565515395777 : Nat.Prime 565515395777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 43, 11579, 17747] }]) [cert11579, cert17747]


private theorem cert3257 : Nat.Prime 3257 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 11, 37] }])


private theorem cert65141 : Nat.Prime 65141 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 3257] }]) [cert3257]


private theorem cert1954231 : Nat.Prime 1954231 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 65141] }]) [cert65141]


private theorem cert19542311 : Nat.Prime 19542311 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 5, 1954231] }]) [cert1954231]


private theorem cert565515395719 : Nat.Prime 565515395719 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 13, 53, 19542311] }]) [cert19542311]


private theorem cert141378848929 : Nat.Prime 141378848929 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 3, 41, 61, 113, 193] }])


private theorem cert565515395717 : Nat.Prime 565515395717 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 141378848929] }]) [cert141378848929]


private theorem cert3585611 : Nat.Prime 3585611 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 181, 283] }])


private theorem cert565515395699 : Nat.Prime 565515395699 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 11, 67, 107, 3585611] }]) [cert3585611]


private theorem cert2890001 : Nat.Prime 2890001 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 17] }])


private theorem cert565515395681 : Nat.Prime 565515395681 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 1223, 2890001] }]) [cert1223, cert2890001]


private theorem cert4441 : Nat.Prime 4441 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 37] }])


private theorem cert977021 : Nat.Prime 977021 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 4441] }]) [cert4441]


private theorem cert66437429 : Nat.Prime 66437429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 17, 977021] }]) [cert977021]


private theorem cert40393956833 : Nat.Prime 40393956833 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 19, 66437429] }]) [cert66437429]


private theorem cert565515395663 : Nat.Prime 565515395663 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 40393956833] }]) [cert40393956833]


private theorem cert2143 : Nat.Prime 2143 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 7, 17] }])


private theorem cert50131 : Nat.Prime 50131 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 557] }])


private theorem cert32986199 : Nat.Prime 32986199 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 7, 47, 50131] }]) [cert50131]


private theorem cert565515395657 : Nat.Prime 565515395657 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 2143, 32986199] }]) [cert2143, cert32986199]


private theorem cert7573 : Nat.Prime 7573 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 631] }])


private theorem cert10529 : Nat.Prime 10529 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 7, 47] }])


private theorem cert21059 : Nat.Prime 21059 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 10529] }]) [cert10529]


private theorem cert565515395623 : Nat.Prime 565515395623 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 197, 7573, 21059] }]) [cert7573, cert21059]


private theorem cert13913 : Nat.Prime 13913 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 47] }])


private theorem cert278261 : Nat.Prime 278261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 13913] }]) [cert13913]


private theorem cert9425256593 : Nat.Prime 9425256593 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 29, 73, 278261] }]) [cert278261]


private theorem cert565515395581 : Nat.Prime 565515395581 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 9425256593] }]) [cert9425256593]


private theorem cert2287 : Nat.Prime 2287 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 127] }])


private theorem cert565515395579 : Nat.Prime 565515395579 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 7, 29, 167, 521, 2287] }]) [cert2287]


private theorem cert26921 : Nat.Prime 26921 := by
  primality (cert := .witnesses [.lucas { root := 13, primeFactors := [2, 5, 673] }])


private theorem cert161527 : Nat.Prime 161527 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 26921] }]) [cert26921]


private theorem cert565515395567 : Nat.Prime 565515395567 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 11, 233, 683, 161527] }]) [cert161527]


private theorem cert315225973 : Nat.Prime 315225973 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 73, 39983] }]) [cert39983]


private theorem cert565515395563 : Nat.Prime 565515395563 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 23, 315225973] }]) [cert315225973]


private theorem cert16103 : Nat.Prime 16103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 83, 97] }])


private theorem cert5501 : Nat.Prime 5501 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11] }])


private theorem cert209039 : Nat.Prime 209039 := by
  primality (cert := .witnesses [.lucas { root := 17, primeFactors := [2, 19, 5501] }]) [cert5501]


private theorem cert418079 : Nat.Prime 418079 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 209039] }]) [cert209039]


private theorem cert565515395509 : Nat.Prime 565515395509 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7, 16103, 418079] }]) [cert16103, cert418079]


private theorem cert1103 : Nat.Prime 1103 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 19, 29] }])


private theorem cert33091 : Nat.Prime 33091 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 1103] }]) [cert1103]


private theorem cert1745417887 : Nat.Prime 1745417887 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 59, 149, 33091] }]) [cert33091]


private theorem cert10472507323 : Nat.Prime 10472507323 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 1745417887] }]) [cert1745417887]


private theorem cert565515395443 : Nat.Prime 565515395443 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 10472507323] }]) [cert10472507323]


private theorem cert5779 : Nat.Prime 5779 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 107] }])


private theorem cert1167359 : Nat.Prime 1167359 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 101, 5779] }]) [cert5779]


private theorem cert385228471 : Nat.Prime 385228471 := by
  primality (cert := .witnesses [.lucas { root := 11, primeFactors := [2, 3, 5, 11, 1167359] }]) [cert1167359]


private theorem cert565515395429 : Nat.Prime 565515395429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 367, 385228471] }]) [cert385228471]


private theorem cert18341 : Nat.Prime 18341 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 5, 7, 131] }])


private theorem cert95850067 : Nat.Prime 95850067 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 13, 67, 18341] }]) [cert18341]


private theorem cert11310307907 : Nat.Prime 11310307907 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 59, 95850067] }]) [cert95850067]


private theorem cert565515395351 : Nat.Prime 565515395351 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 5, 11310307907] }]) [cert11310307907]


private theorem cert565515395329 : Nat.Prime 565515395329 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 13, 71, 283, 2819] }]) [cert2819]


private theorem cert15708760981 : Nat.Prime 15708760981 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 11, 3209, 7417] }]) [cert3209, cert7417]


private theorem cert94252565887 : Nat.Prime 94252565887 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 15708760981] }]) [cert15708760981]


private theorem cert565515395323 : Nat.Prime 565515395323 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 94252565887] }]) [cert94252565887]


private theorem cert1984181 : Nat.Prime 1984181 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 11, 29, 311] }])


private theorem cert4488217423 : Nat.Prime 4488217423 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 13, 29, 1984181] }]) [cert1984181]


private theorem cert565515395299 : Nat.Prime 565515395299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 4488217423] }]) [cert4488217423]


private theorem cert6353 : Nat.Prime 6353 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 397] }])


private theorem cert37591 : Nat.Prime 37591 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 7, 179] }])


private theorem cert70689424409 : Nat.Prime 70689424409 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 37, 6353, 37591] }]) [cert6353, cert37591]


private theorem cert565515395273 : Nat.Prime 565515395273 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 70689424409] }]) [cert70689424409]


private theorem cert2749 : Nat.Prime 2749 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 229] }])


private theorem cert5669 : Nat.Prime 5669 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 13, 109] }])


private theorem cert2142883 : Nat.Prime 2142883 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 5669] }]) [cert5669]


private theorem cert565515395233 : Nat.Prime 565515395233 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 2749, 2142883] }]) [cert2749, cert2142883]


private theorem cert43853 : Nat.Prime 43853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 19, 577] }])


private theorem cert29851 : Nat.Prime 29851 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 199] }])


private theorem cert179107 : Nat.Prime 179107 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 29851] }]) [cert29851]


private theorem cert6447853 : Nat.Prime 6447853 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 179107] }]) [cert179107]


private theorem cert565515395219 : Nat.Prime 565515395219 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 43853, 6447853] }]) [cert43853, cert6447853]


private theorem cert11777 : Nat.Prime 11777 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 23] }])


private theorem cert1648781 : Nat.Prime 1648781 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 7, 11777] }]) [cert11777]


private theorem cert565515395191 : Nat.Prime 565515395191 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 5, 37, 103, 1648781] }]) [cert1648781]


private theorem cert277213429 : Nat.Prime 277213429 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 285199] }]) [cert285199]


private theorem cert565515395161 : Nat.Prime 565515395161 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 17, 277213429] }]) [cert277213429]


private theorem cert1579 : Nat.Prime 1579 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 263] }])


private theorem cert565515395149 : Nat.Prime 565515395149 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 11, 23, 223, 1579] }]) [cert1579]


private theorem cert1697 : Nat.Prime 1697 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 53] }])


private theorem cert13577 : Nat.Prime 13577 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 1697] }]) [cert1697]


private theorem cert72313 : Nat.Prime 72313 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 23, 131] }])


private theorem cert289253 : Nat.Prime 289253 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 72313] }]) [cert72313]


private theorem cert1735519 : Nat.Prime 1735519 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 289253] }]) [cert289253]


private theorem cert565515395113 : Nat.Prime 565515395113 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 13577, 1735519] }]) [cert13577, cert1735519]


private theorem cert53299 : Nat.Prime 53299 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 7, 47] }])


private theorem cert565515394957 : Nat.Prime 565515394957 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 17, 5779, 53299] }]) [cert5779, cert53299]


private theorem cert49166701 : Nat.Prime 49166701 := by
  primality (cert := .witnesses [.lucas { root := 21, primeFactors := [2, 3, 5, 11, 47, 317] }])


private theorem cert565515394903 : Nat.Prime 565515394903 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 3, 71, 49166701] }]) [cert49166701]


private theorem cert4261 : Nat.Prime 4261 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 5, 71] }])


private theorem cert1289 : Nat.Prime 1289 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 7, 23] }])


private theorem cert38671 : Nat.Prime 38671 := by
  primality (cert := .witnesses [.lucas { root := 6, primeFactors := [2, 3, 5, 1289] }]) [cert1289]


private theorem cert2010893 : Nat.Prime 2010893 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 38671] }]) [cert38671]


private theorem cert565515394819 : Nat.Prime 565515394819 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 11, 4261, 2010893] }]) [cert4261, cert2010893]


private theorem cert7283 : Nat.Prime 7283 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 11, 331] }])


private theorem cert41479 : Nat.Prime 41479 := by
  primality (cert := .witnesses [.lucas { root := 3, primeFactors := [2, 3, 31, 223] }])


private theorem cert7854380483 : Nat.Prime 7854380483 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 13, 7283, 41479] }]) [cert7283, cert41479]


private theorem cert565515394777 : Nat.Prime 565515394777 := by
  primality (cert := .witnesses [.lucas { root := 10, primeFactors := [2, 3, 7854380483] }]) [cert7854380483]


private theorem cert7949 : Nat.Prime 7949 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 1987] }]) [cert1987]


private theorem cert100268687 : Nat.Prime 100268687 := by
  primality (cert := .witnesses [.lucas { root := 5, primeFactors := [2, 7, 17, 53, 7949] }]) [cert7949]


private theorem cert565515394681 : Nat.Prime 565515394681 := by
  primality (cert := .witnesses [.lucas { root := 14, primeFactors := [2, 3, 5, 47, 100268687] }]) [cert100268687]


private theorem cert1237 : Nat.Prime 1237 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 3, 103] }])


private theorem cert1014341 : Nat.Prime 1014341 := by
  primality (cert := .witnesses [.lucas { root := 2, primeFactors := [2, 5, 41, 1237] }]) [cert1237]


private theorem cert565515394321 : Nat.Prime 565515394321 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 5, 23, 101, 1014341] }]) [cert1014341]


private theorem cert66529 : Nat.Prime 66529 := by
  primality (cert := .witnesses [.lucas { root := 19, primeFactors := [2, 3, 7, 11] }])


private theorem cert565515394237 : Nat.Prime 565515394237 := by
  primality (cert := .witnesses [.lucas { root := 7, primeFactors := [2, 3, 13, 41, 443, 66529] }]) [cert66529]


def offsets : List ℕ := [2937, 2999, 3003, 3017, 3041, 3057, 3149, 3189, 3227, 3239, 3281, 3293, 3339, 3383, 3449, 3453, 3479, 3489, 3531, 3563, 3591, 3659, 3677, 3717, 3723, 3729, 3731, 3801, 3821, 3827, 3831, 3863, 3867, 3869, 3891, 3899, 3903, 3929, 3953, 3957, 4023, 4059, 4127, 4169, 4197, 4211, 4227, 4239, 4307, 4367, 4377, 4403, 4409, 4413, 4437, 4463, 4469, 4493, 4497, 4503, 4527, 4547, 4553, 4611, 4631, 4673, 4769, 4781, 4809, 4821, 4857, 4871, 4917, 4961, 4979, 4989, 5003, 5009, 5063, 5081, 5123, 5147, 5157, 5169, 5199, 5211, 5213, 5271, 5273, 5291, 5309, 5327, 5333, 5367, 5409, 5411, 5423, 5427, 5481, 5547, 5561, 5639, 5661, 5667, 5691, 5717, 5757, 5771, 5799, 5829, 5841, 5877, 6033, 6087, 6171, 6213, 6309, 6669, 6753]

private def certifiedOffsets : List {s : ℕ // (565515400990-s).Prime} :=
  [⟨2937, cert565515398053⟩,
   ⟨2999, cert565515397991⟩,
   ⟨3003, cert565515397987⟩,
   ⟨3017, cert565515397973⟩,
   ⟨3041, cert565515397949⟩,
   ⟨3057, cert565515397933⟩,
   ⟨3149, cert565515397841⟩,
   ⟨3189, cert565515397801⟩,
   ⟨3227, cert565515397763⟩,
   ⟨3239, cert565515397751⟩,
   ⟨3281, cert565515397709⟩,
   ⟨3293, cert565515397697⟩,
   ⟨3339, cert565515397651⟩,
   ⟨3383, cert565515397607⟩,
   ⟨3449, cert565515397541⟩,
   ⟨3453, cert565515397537⟩,
   ⟨3479, cert565515397511⟩,
   ⟨3489, cert565515397501⟩,
   ⟨3531, cert565515397459⟩,
   ⟨3563, cert565515397427⟩,
   ⟨3591, cert565515397399⟩,
   ⟨3659, cert565515397331⟩,
   ⟨3677, cert565515397313⟩,
   ⟨3717, cert565515397273⟩,
   ⟨3723, cert565515397267⟩,
   ⟨3729, cert565515397261⟩,
   ⟨3731, cert565515397259⟩,
   ⟨3801, cert565515397189⟩,
   ⟨3821, cert565515397169⟩,
   ⟨3827, cert565515397163⟩,
   ⟨3831, cert565515397159⟩,
   ⟨3863, cert565515397127⟩,
   ⟨3867, cert565515397123⟩,
   ⟨3869, cert565515397121⟩,
   ⟨3891, cert565515397099⟩,
   ⟨3899, cert565515397091⟩,
   ⟨3903, cert565515397087⟩,
   ⟨3929, cert565515397061⟩,
   ⟨3953, cert565515397037⟩,
   ⟨3957, cert565515397033⟩,
   ⟨4023, cert565515396967⟩,
   ⟨4059, cert565515396931⟩,
   ⟨4127, cert565515396863⟩,
   ⟨4169, cert565515396821⟩,
   ⟨4197, cert565515396793⟩,
   ⟨4211, cert565515396779⟩,
   ⟨4227, cert565515396763⟩,
   ⟨4239, cert565515396751⟩,
   ⟨4307, cert565515396683⟩,
   ⟨4367, cert565515396623⟩,
   ⟨4377, cert565515396613⟩,
   ⟨4403, cert565515396587⟩,
   ⟨4409, cert565515396581⟩,
   ⟨4413, cert565515396577⟩,
   ⟨4437, cert565515396553⟩,
   ⟨4463, cert565515396527⟩,
   ⟨4469, cert565515396521⟩,
   ⟨4493, cert565515396497⟩,
   ⟨4497, cert565515396493⟩,
   ⟨4503, cert565515396487⟩,
   ⟨4527, cert565515396463⟩,
   ⟨4547, cert565515396443⟩,
   ⟨4553, cert565515396437⟩,
   ⟨4611, cert565515396379⟩,
   ⟨4631, cert565515396359⟩,
   ⟨4673, cert565515396317⟩,
   ⟨4769, cert565515396221⟩,
   ⟨4781, cert565515396209⟩,
   ⟨4809, cert565515396181⟩,
   ⟨4821, cert565515396169⟩,
   ⟨4857, cert565515396133⟩,
   ⟨4871, cert565515396119⟩,
   ⟨4917, cert565515396073⟩,
   ⟨4961, cert565515396029⟩,
   ⟨4979, cert565515396011⟩,
   ⟨4989, cert565515396001⟩,
   ⟨5003, cert565515395987⟩,
   ⟨5009, cert565515395981⟩,
   ⟨5063, cert565515395927⟩,
   ⟨5081, cert565515395909⟩,
   ⟨5123, cert565515395867⟩,
   ⟨5147, cert565515395843⟩,
   ⟨5157, cert565515395833⟩,
   ⟨5169, cert565515395821⟩,
   ⟨5199, cert565515395791⟩,
   ⟨5211, cert565515395779⟩,
   ⟨5213, cert565515395777⟩,
   ⟨5271, cert565515395719⟩,
   ⟨5273, cert565515395717⟩,
   ⟨5291, cert565515395699⟩,
   ⟨5309, cert565515395681⟩,
   ⟨5327, cert565515395663⟩,
   ⟨5333, cert565515395657⟩,
   ⟨5367, cert565515395623⟩,
   ⟨5409, cert565515395581⟩,
   ⟨5411, cert565515395579⟩,
   ⟨5423, cert565515395567⟩,
   ⟨5427, cert565515395563⟩,
   ⟨5481, cert565515395509⟩,
   ⟨5547, cert565515395443⟩,
   ⟨5561, cert565515395429⟩,
   ⟨5639, cert565515395351⟩,
   ⟨5661, cert565515395329⟩,
   ⟨5667, cert565515395323⟩,
   ⟨5691, cert565515395299⟩,
   ⟨5717, cert565515395273⟩,
   ⟨5757, cert565515395233⟩,
   ⟨5771, cert565515395219⟩,
   ⟨5799, cert565515395191⟩,
   ⟨5829, cert565515395161⟩,
   ⟨5841, cert565515395149⟩,
   ⟨5877, cert565515395113⟩,
   ⟨6033, cert565515394957⟩,
   ⟨6087, cert565515394903⟩,
   ⟨6171, cert565515394819⟩,
   ⟨6213, cert565515394777⟩,
   ⟨6309, cert565515394681⟩,
   ⟨6669, cert565515394321⟩,
   ⟨6753, cert565515394237⟩]

theorem anchors_prime (s : ℕ) (hs : s ∈ offsets) : Nat.Prime (565515400990-s) := by
  have hm : s ∈ certifiedOffsets.map Subtype.val := hs
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hm
  exact x.property
end PrefixRowAnchors

open FiniteBitCertificate
namespace PrefixRowSieve
def divisors : List ℕ := (List.range 2898).filter FastPrimeCheck.check
def width : ℕ := 8395360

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
    change q < 8395360 at hlt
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


end PrefixRowSieve

namespace PrefixRowComplete
open FiniteBitCertificate PrefixRowSieve PrefixRowAnchors

def targets : ℕ := unionBy (fun s => survivors >>> s) offsets
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 8388608 2 targets = true := by decide +kernel

theorem offset_bounds (s : ℕ) (hs : s ∈ offsets) : 2 ≤ s ∧ s ≤ 6753 := by
  have hc : offsets.all (fun s => decide (2 ≤ s ∧ s ≤ 6753)) = true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp hc) s hs)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cover (n : ℕ) (hlo : 565515400990 ≤ n) (hhi : n ≤ 565523789596) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hh⟩ := he
  let k := half - 282757700495
  have hn : n = 565515400990 + 2*k := by dsimp [k]; omega
  have hk : 2*k < 8388608 := by omega
  have hb := multiples_in_mask targets_checked k hk
  obtain ⟨s, hs, hq⟩ := (unionBy_bit _ offsets (2*k)).mp hb
  rw [Nat.testBit_shiftRight] at hq
  have hbounds := offset_bounds s hs
  refine ⟨565515400990-s,s+2*k,anchors_prime s hs,survivors_prime (by omega) ?_ hq,by omega⟩
  change _ < 8395360
  omega
end PrefixRowComplete

theorem Conjectures.Goldbach.FiniteStandardPrefixRow565515400990 : (∀ n : ℕ, 565515400990 ≤ n → n ≤ 565523789596 → Even n →
  ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n) := PrefixRowComplete.cover
