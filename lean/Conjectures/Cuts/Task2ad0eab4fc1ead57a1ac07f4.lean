import Mathlib
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources84
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources87
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources89
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources90
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources91
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources93
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources94
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources96
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources98
import Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4.Sources99

theorem Conjectures.Cuts.Task2ad0eab4fc1ead57a1ac07f4 : (∀ (x1 x2 x3 : ℕ), (3 : ℕ) ≤ x1 → x1 ≤ (52 : ℕ) → Odd x1 → ¬Nat.Prime x1 → x2 < x1 → x2.Coprime x1 → (10 : ℕ) ^ (10 : ℕ) ≤ x3 → (10 : ℕ) ^ (11 : ℕ) < x3 → x3 ≤ (10 : ℕ) ^ (12 : ℕ) → |∑ x13 ∈ Finset.range (x3 + (1 : ℕ)) with x13 % x1 = x2 % x1, ArithmeticFunction.vonMangoldt x13 - ↑x3 / ↑x1.totient| ≤ (4 : ℝ) * √↑x3) := by
  exact Goldbach.SmallCompositeAP.frozen_of_bands
    Goldbach.SmallCompositeAP.affine_band9
    Goldbach.SmallCompositeAP.SortedRows.band15
    Goldbach.SmallCompositeAP.SortedRows.band21
    Goldbach.SmallCompositeAP.SortedRows.band25
    Goldbach.SmallCompositeAP.SortedRows.band27
    Goldbach.SmallCompositeAP.SortedRows.band33
    Goldbach.SmallCompositeAP.SortedRows.band35
    Goldbach.SmallCompositeAP.SortedRows.band39
    Goldbach.SmallCompositeAP.SortedRows.band45
    Goldbach.SmallCompositeAP.SortedRows.band49
    Goldbach.SmallCompositeAP.SortedRows.band51
