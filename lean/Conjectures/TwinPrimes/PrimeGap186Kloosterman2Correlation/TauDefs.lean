import Mathlib

/- Adapted for PrimeGap186 from Conjectures.Goldbach.FriedlanderIwaniec1985Tau3Ap58over115.TauDefs.
Source revision f4c721348ad9eaa771f94ca31ca511989fca50c4. Apache-2.0.
Local paths, restricted dependency set and the improved prime threshold. -/
/-!
The three box estimates used in Heath-Brown, *The divisor function d₃(n)
in arithmetic progressions*, Acta Arith. 47 (1986), §§2, 4–7. We compare
two unit classes directly, so no explicit main term is needed.
-/

noncomputable section

open Finset

namespace Dwork.Tau

def tau3 (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d.divisors.card

def N (q a : ℕ) (I J K : Finset ℕ) : ℝ :=
  ∑ x ∈ I, ∑ y ∈ J, ∑ z ∈ K, if x * y * z % q = a % q then 1 else 0

def Principal : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X q u U v V w W : ℕ, 2 ≤ X → 2 ≤ q → q ≤ X →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ ε * ((q : ℝ) ^ (5 / 6 : ℝ) +
        (q : ℝ) ^ (1 / 4 : ℝ) * Real.sqrt ((U : ℝ) * V) + Real.sqrt ((q : ℝ) * W))

def Small : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X q u U v V w W : ℕ, 2 ≤ X → 2 ≤ q → q ≤ X →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ ε * (Real.sqrt q * U)

def Large : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X q u U v V w W : ℕ, 2 ≤ X → 2 ≤ q → q ≤ X →
    u < U → v < V → w < W → U ≤ V → V ≤ W → U * V * W ≤ X →
    (U : ℝ) ≤ (X : ℝ) ^ (26 / 100 : ℝ) → (V : ℝ) ≤ (X : ℝ) ^ (29 / 100 : ℝ) →
    (U : ℝ) * V ≤ (X : ℝ) ^ (52 / 100 : ℝ) →
    (X : ℝ) ^ (30 / 100 : ℝ) ≤ (q : ℝ) →
    ∀ a b : ℕ, a.Coprime q → b.Coprime q →
      |N q a (Ioc u U) (Ioc v V) (Ioc w W) - N q b (Ioc u U) (Ioc v V) (Ioc w W)| ≤
      C * (X : ℝ) ^ ε * ((V : ℝ) ^ (3 / 4 : ℝ) * (U : ℝ) ^ (1 / 2 : ℝ) *
        (q : ℝ) ^ (1 / 4 : ℝ) * (1 + (U : ℝ) ^ (3 / 8 : ℝ) * (q : ℝ) ^ (-1 / 8 : ℝ)))

end Dwork.Tau
