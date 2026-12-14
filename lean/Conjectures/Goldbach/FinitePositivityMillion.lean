import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.List.Range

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

namespace TinyCover
def witnesses : Array ℕ := #[2, 3, 3, 3, 5, 3, 3, 5, 3, 3, 5, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 3, 5, 7, 3, 5, 7, 3, 3, 5, 7, 3, 5, 3, 3, 5, 7, 3, 5, 3, 5, 7, 3, 5, 7, 19]

def checked (i : ℕ) : Bool :=
  let n := 2*i + 4
  let p := witnesses[i]!
  FastPrimeCheck.check p && FastPrimeCheck.check (n-p) && decide (p ≤ n)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem all_checked : (List.range 48).all checked = true := by
  decide +kernel

theorem cover (n : ℕ) (hlo : 4 ≤ n) (hhi : n < 100) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hh⟩ := he
  let i := half - 2
  have hi : i < 48 := by dsimp [i]; omega
  have hn : n = 2*i + 4 := by dsimp [i]; omega
  have hc := (List.all_eq_true.mp all_checked) i (List.mem_range.mpr hi)
  simp only [checked, Bool.and_eq_true] at hc
  have hp : (witnesses[i]!).Prime ∧ (2*i+4-witnesses[i]!).Prime ∧ witnesses[i]! ≤ 2*i+4 :=
    ⟨FastPrimeCheck.sound hc.1.1, FastPrimeCheck.sound hc.1.2, of_decide_eq_true hc.2⟩
  refine ⟨witnesses[i]!,n-witnesses[i]!,hp.1,?_,?_⟩
  · simpa only [hn] using hp.2.1
  · omega
end TinyCover

open FiniteBitCertificate
namespace SmallBitCover
def divisors : List ℕ := (List.range 45).filter FastPrimeCheck.check
def width : ℕ := 1999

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
  have hupper : q.minFac < 45 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 1999 at hlt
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


def anchors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem anchors_checked : anchors.all (fun p => FastPrimeCheck.check p && decide (p ≤ 73)) = true := by
  decide +kernel

def targets : ℕ := unionBy (fun p => survivors >>> (100 - p)) anchors
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 1900 2 targets = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 100000 in
theorem cover (n : ℕ) (hlo : 100 ≤ n) (hhi : n ≤ 1998) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hhalf⟩ := he
  let k := half - 50
  have hn : n = 100 + 2*k := by dsimp [k]; omega
  have hk : 2*k < 1900 := by omega
  have hb := multiples_in_mask targets_checked k hk
  obtain ⟨p, hp, hq⟩ := (unionBy_bit _ anchors (2*k)).mp hb
  rw [Nat.testBit_shiftRight] at hq
  have hc := (List.all_eq_true.mp anchors_checked) p hp
  simp only [Bool.and_eq_true] at hc
  have hprops : p.Prime ∧ p ≤ 73 := ⟨FastPrimeCheck.sound hc.1, of_decide_eq_true hc.2⟩
  refine ⟨p, (100-p) + 2*k, hprops.1, survivors_prime (by omega) ?_ hq, by omega⟩
  change _ < 1999
  omega
end SmallBitCover

open FiniteBitCertificate
namespace MillionCoverFast
def divisors : List ℕ := (List.range 1001).filter FastPrimeCheck.check
def width : ℕ := 1000001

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
  have hupper : q.minFac < 1001 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 1000001 at hlt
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


def anchors : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 349, 353, 359, 367, 373, 383, 389, 397, 409, 439, 523]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem anchors_checked : anchors.all (fun p => FastPrimeCheck.check p && decide (p ≤ 523)) = true := by
  decide +kernel

def targets : ℕ := unionBy (fun p => survivors >>> (2000 - p)) anchors
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem targets_checked : advances 998002 2 targets = true := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem cover (n : ℕ) (hlo : 2000 ≤ n) (hhi : n ≤ 1000000) (he : Even n) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n := by
  obtain ⟨half, hhalf⟩ := he
  let k := half - 1000
  have hn : n = 2000 + 2*k := by dsimp [k]; omega
  have hk : 2*k < 998002 := by omega
  have hb := multiples_in_mask targets_checked k hk
  obtain ⟨p, hp, hq⟩ := (unionBy_bit _ anchors (2*k)).mp hb
  rw [Nat.testBit_shiftRight] at hq
  have hc := (List.all_eq_true.mp anchors_checked) p hp
  simp only [Bool.and_eq_true] at hc
  have hprops : p.Prime ∧ p ≤ 523 := ⟨FastPrimeCheck.sound hc.1, of_decide_eq_true hc.2⟩
  refine ⟨p, (2000-p) + 2*k, hprops.1, survivors_prime (by omega) ?_ hq, by omega⟩
  change _ < 1000001
  omega
end MillionCoverFast


theorem Conjectures.Goldbach.FinitePositivityMillion : ∀ n : ℕ, 4 ≤ n → n ≤ 1000000 → Even n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  intro n hlo hhi he
  by_cases h : n < 100
  · exact TinyCover.cover n hlo h he
  by_cases h2 : n < 2000
  · have h1998 : n ≤ 1998 := by obtain ⟨k, hk⟩ := he; omega
    exact SmallBitCover.cover n (by omega) h1998 he
  · exact MillionCoverFast.cover n (by omega) hhi he
