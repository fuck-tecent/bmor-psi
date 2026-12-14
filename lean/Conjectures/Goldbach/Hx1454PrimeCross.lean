import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Basic

-- Problem from Zhou, Zou, Yang, Miao and Yang, Hexagon 2612.01454v1.
-- Independent proof using Mathlib.
theorem Conjectures.Goldbach.Hx1454PrimeCross : (by
  classical
  exact
    ∀ a b c d : ℕ, a.Prime → b.Prime → c.Prime → d.Prime → a ≠ c → a ≠ d → b ≠ c → b ≠ d → IsCoprime ((a:ℤ)*b) ((c:ℤ)*d)) := by
  intro a b c d ha hb hc hd hac had hbc hbd
  exact IsCoprime.mul_left
    (IsCoprime.mul_right ((Nat.coprime_primes ha hc).2 hac).isCoprime
      ((Nat.coprime_primes ha hd).2 had).isCoprime)
    (IsCoprime.mul_right ((Nat.coprime_primes hb hc).2 hbc).isCoprime
      ((Nat.coprime_primes hb hd).2 hbd).isCoprime)
