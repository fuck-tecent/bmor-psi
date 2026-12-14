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

open FiniteBitCertificate
namespace RolledCommonSieve
def divisors : List ℕ := (List.range 2914).filter FastPrimeCheck.check
def width : ℕ := 8488607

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
  have hupper : q.minFac < 2914 := by
    by_contra! hlarge
    have hone := Nat.mul_le_mul hlarge hlarge
    rw [pow_two] at hsq
    change q < 8488607 at hlt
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


end RolledCommonSieve
