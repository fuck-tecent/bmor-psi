import Mathlib.Data.Int.GCD

namespace HeegnerForm

def Reduced (d : ℕ) (t : ℤ × ℤ × ℤ) : Prop :=
  0 < t.1 ∧ 0 < t.2.2 ∧
  Nat.gcd (Nat.gcd t.1.natAbs t.2.1.natAbs) t.2.2.natAbs = 1 ∧
  t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(d : ℤ) ∧
  -t.1 < t.2.1 ∧ t.2.1 ≤ t.1 ∧ t.1 ≤ t.2.2 ∧ (t.1 = t.2.2 → 0 ≤ t.2.1)

end HeegnerForm
