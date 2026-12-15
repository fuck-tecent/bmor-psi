import Mathlib
import Conjectures.Erdos.Oai14Beal

namespace OpenAIBealBridgeAnon16LocalDyadic

def PositiveBeal : Prop :=
  ∀ a b c i j k : ℕ, 0 < a → 0 < b → 0 < c → 3 ≤ i → 3 ≤ j → 3 ≤ k →
    a ^ i + b ^ j = c ^ k → ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c

private theorem primitive_contradiction {a b c : ℕ}
    (h : Nat.gcd (Nat.gcd a b) c = 1)
    (common : ∃ p : ℕ, Nat.Prime p ∧ p ∣ a ∧ p ∣ b ∧ p ∣ c) : False := by
  obtain ⟨p, hp, ha, hb, hc⟩ := common
  have hd := Nat.dvd_gcd (Nat.dvd_gcd ha hb) hc
  rw [h] at hd
  exact hp.not_dvd_one hd

private theorem exclusion_from_absolute_sum (beal : PositiveBeal)
    {x y z i j k : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k)
    (hprim : Nat.gcd (Nat.gcd x y) z = 1)
    (signs : x ^ i + y ^ j = z ^ k ∨ x ^ i + z ^ k = y ^ j ∨ y ^ j + z ^ k = x ^ i) :
    False := by
  apply primitive_contradiction hprim
  rcases signs with h | h | h
  · exact beal _ _ _ _ _ _ hx hy hz hi hj hk h
  · obtain ⟨p, hp, hpx, hpz, hpy⟩ := beal _ _ _ _ _ _ hx hz hy hi hk hj h
    exact ⟨p, hp, hpx, hpy, hpz⟩
  · obtain ⟨p, hp, hpy, hpz, hpx⟩ := beal _ _ _ _ _ _ hy hz hx hj hk hi h
    exact ⟨p, hp, hpx, hpy, hpz⟩

theorem signed_exclusion (beal : PositiveBeal)
    {x y z : ℤ} {i j k : ℕ} (hi : 3 ≤ i) (hj : 3 ≤ j) (hk : 3 ≤ k)
    (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hnz : x * y * z ≠ 0) (he : x ^ i + y ^ j = z ^ k) : False := by
  have hx : 0 < x.natAbs := Int.natAbs_pos.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hnz))
  have hy : 0 < y.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hnz))
  have hz : 0 < z.natAbs := Int.natAbs_pos.mpr (right_ne_zero_of_mul hnz)
  have signs : (x ^ i).natAbs + (y ^ j).natAbs = (z ^ k).natAbs ∨
      (x ^ i).natAbs + (z ^ k).natAbs = (y ^ j).natAbs ∨
      (y ^ j).natAbs + (z ^ k).natAbs = (x ^ i).natAbs := by omega
  simp only [Int.natAbs_pow] at signs
  exact exclusion_from_absolute_sum beal hx hy hz hi hj hk hprim signs

theorem signed_cubic_quartic (beal : PositiveBeal)
    {x y z : ℤ} {p : ℕ} (hp : p % 24 = 13)
    (hprim : Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1)
    (hnz : x * y * z ≠ 0) (he : x ^ 3 + y ^ 4 = z ^ p) : False :=
  signed_exclusion beal (by decide) (by decide) (by omega) hprim hnz he

end OpenAIBealBridgeAnon16LocalDyadic

theorem Conjectures.Goldbach.Anon16LocalDyadic : (by
  classical
  exact
    ∀ p : ℕ, Nat.Prime p → p % 24 = 13 → ∀ x y z : ℤ, Nat.gcd (Nat.gcd x.natAbs y.natAbs) z.natAbs = 1 → x*y*z ≠ 0 → x^3 + y^4 = z^p → 2 ∣ x ∧ ¬ 4 ∣ x) := by
  intro p _ hp x y z hprim hnz he
  exact (OpenAIBealBridgeAnon16LocalDyadic.signed_cubic_quartic Conjectures.Erdos.Oai14Beal hp hprim hnz he).elim
