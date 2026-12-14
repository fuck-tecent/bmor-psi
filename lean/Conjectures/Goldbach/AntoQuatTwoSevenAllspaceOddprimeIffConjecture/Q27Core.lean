import Mathlib

-- Adapted from ji-jia, goldbach-proofs 9c332a37d, Q25Core.
-- Apache-2.0. Adapted for simultaneous odd prime values of the norm (1,2,7,14).

namespace Q27
structure Params where
  D : ℕ
  A : ℕ
  a : ℕ
  b : ℕ
  b4 : ℕ
  d : ℕ
  c : ℤ
  c' : ℤ
  b₂ : ℤ
  b₃ : ℤ
  bt : ℤ
  hD : 0 < D
  hA : 0 < A
  ha : 0 < a
  hb : 0 < b
  hb4 : 0 < b4
  hd : 0 < d
  hcop : Nat.Coprime D c.natAbs
  hcop' : Nat.Coprime D c'.natAbs
  hsmall : ∀ p : ℕ, p.Prime → p ≤ 10^12 → p ∣ D
  hbad : ∀ p : ℕ, p.Prime → p ∣ D → p ∣ a
  hsupp4 : ∀ p : ℕ, p.Prime → p ∣ b4 → p ∣ D
  hsupp : ∀ p : ℕ, p.Prime → p ∣ a * b * A → p ∣ D

def Params.F (P : Params) (u v z t : ℤ) : ℤ :=
  (P.a : ℤ) * u ^ 2 + u + (P.b : ℤ) * v ^ 2 + P.b₂ * v + (P.b4 : ℤ) * z ^ 2 +
    P.b₃ * z + (P.d : ℤ) * t ^ 2 + P.bt * t

def Params.left (P : Params) (u v z t : ℤ) : ℤ := P.c + P.D * P.F u v z t
def Params.right (P : Params) (u v z t : ℤ) : ℤ := P.c' + P.D * (P.F u v z t - P.A * t)

def Success (P : Params) : Prop :=
  ∃ u v z t : ℤ, 2 < P.left u v z t ∧ (P.left u v z t).natAbs.Prime ∧
    2 < P.right u v z t ∧ (P.right u v z t).natAbs.Prime
end Q27
