import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.FixedBasic
import Conjectures.Goldbach.AnfCesaroMossinghoffTrudgianOscillation.PiHalfCalc

/-!
# Dyadic phase certificates

The common denominator is `S k * 2^64`. Adding 4 before comparing the two
numerators lets the check use only natural numbers, even when the signed
angle represented by `R` is negative. The two comparisons with slack
`S k * 2^33` allow an error of at most `2⁻³¹` in the computed phase.
-/

namespace CesOsc
open Fixed

/-- Check a phase using a shared numerator `H` for π/2 at precision `k`. -/
def phaseCheckAt (k T H m l R : ℕ) : Bool :=
  let s := S k
  let a := Nat.add (Nat.mul m T) (Nat.mul (Nat.mul 4 s) (2 ^ 64))
  let b := Nat.add (Nat.mul (Nat.mul (Nat.add (Nat.mul 4 l) 2) H) (2 ^ 64))
    (Nat.mul (Nat.mul R s) (2 ^ 24))
  let e := Nat.mul s (2 ^ 33)
  Nat.ble 512 k && Nat.ble 1 T && Nat.ble T (S (Nat.sub k 330)) &&
    Nat.ble (Nat.mul 11 s) m && Nat.ble m (Nat.mul 1599 s) &&
    Nat.ble R (Nat.mul 8 (2 ^ 40)) &&
    Nat.ble (Nat.mul (Nat.add (Nat.mul 4 l) 2) (2 ^ 32)) s &&
    Nat.ble a (Nat.add b e) && Nat.ble b (Nat.add a e)

/-- Certificate for a nearby zero and a phase near an odd multiple of π. -/
def phaseCheck (k T m l R : ℕ) : Bool :=
  phaseCheckAt k T (pihalf k) m l R

theorem phaseCheckAt_iff {k T H m l R : ℕ} :
    phaseCheckAt k T H m l R = true ↔
      512 ≤ k ∧ 1 ≤ T ∧ T ≤ S (k - 330) ∧
      11 * S k ≤ m ∧ m ≤ 1599 * S k ∧ R ≤ 8 * 2 ^ 40 ∧
      (4 * l + 2) * 2 ^ 32 ≤ S k ∧
      m * T + 4 * S k * 2 ^ 64 ≤
        (4 * l + 2) * H * 2 ^ 64 + R * S k * 2 ^ 24 + S k * 2 ^ 33 ∧
      (4 * l + 2) * H * 2 ^ 64 + R * S k * 2 ^ 24 ≤
        m * T + 4 * S k * 2 ^ 64 + S k * 2 ^ 33 := by
  simp only [phaseCheckAt, Bool.and_eq_true, Nat.ble_eq, and_assoc]
  rfl

theorem phaseCheck_bounds {k T m l R : ℕ} (h : phaseCheck k T m l R = true) :
    512 ≤ k ∧ 1 ≤ T ∧ T ≤ S (k - 330) ∧
    11 ≤ (m : ℝ) / S k ∧ (m : ℝ) / S k ≤ 1599 := by
  obtain ⟨hk, ht, ht', hm, hm', _⟩ := phaseCheckAt_iff.mp h
  refine ⟨hk, ht, ht', (le_div_iff₀ (cast_S_pos k)).mpr ?_,
    (div_le_iff₀ (cast_S_pos k)).mpr ?_⟩
  · exact_mod_cast hm
  · exact_mod_cast hm'

end CesOsc
