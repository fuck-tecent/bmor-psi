import Mathlib
namespace KummerLarge
def input (N d : ℕ) := (Finset.range (N/d)).filter fun k =>
  Nat.Prime (d*k+1) ∧ Nat.Prime (N-(d*k+1))
end KummerLarge
