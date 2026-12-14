import Conjectures.Goldbach.BealFourHeight.Short
import Conjectures.Goldbach.BealFourHeight.Parameters
namespace OAI.NumberTheory.Transcendence.Arith.Scl
open OAI.NumberTheory.ABC.Effective
noncomputable def tp (x : ℝ) (n : ℕ) := Classical.choose (show ∃ y : ℝ, y = x ^ n from ⟨_, rfl⟩)
theorem tp_eq (x : ℝ) (n : ℕ) : tp x n = x ^ n :=
  Classical.choose_spec (show ∃ y : ℝ, y = x ^ n from ⟨_, rfl⟩)
theorem tpnpowLit (b : Bool) (x : ℝ) (n : ℕ) (hn : Nat.ble 1 n = true) :
    (0 ≤ x → 0 ≤ tp x n) ∧ (0 < x → 0 < tp x n) ∧
    Rules.L b (tp x n) = ((↑(n : ℕ) : ℝ) * Rules.L b x) ∧
    (0 ≤ x → x ≤ 0 → tp x n = 0) := by
  rw [tp_eq]
  exact Rules.npowLit b x n hn
theorem tppowEvenRules (x : ℝ) (n : ℕ) (hn : Even n) :
    0 ≤ tp x n ∧ (x < 0 → 0 < tp x n) := by
  rw [tp_eq]
  exact Rules.powEvenRules x n hn
theorem tppowOddRules (x : ℝ) (n : ℕ) (hn : Odd n) :
    (x ≤ 0 → tp x n ≤ 0) ∧ (x < 0 → tp x n < 0) := by
  rw [tp_eq]
  exact Rules.powOddRules x n hn
open Real
theorem tbounds (P : Params) :
    10 ^ 10 ≤ (P.s : ℝ) ∧
    exp (tp P.s 300) ≤ P.k ∧
    exp (tp P.k 10000) ≤ P.X ∧
    P.H = P.X ^ 1000 ∧
    P.H ^ 3 ≤ P.q ∧
    (P.q : ℝ) ≤ P.H ^ 4 ∧
    (P.T : ℝ) = (1 / (P.s : ℝ)^3) * (P.k : ℝ)^6 * P.q ∧
    P.σ.S = P.s ∧ P.σ.n = P.k ^ 6 ∧ P.Q = P.k ^ 3 := by rw [tp_eq, tp_eq]; exact P.bounds
end OAI.NumberTheory.Transcendence.Arith.Scl
