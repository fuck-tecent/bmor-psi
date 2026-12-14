import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteen125Final
import Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms.ConwayFifteenN1Final

/-! The nine ternary escalators suffice for the nine-value criterion.
The task modules adapt Kenta Kitamura’s formalization of the Conway–Schneeberger
fifteen theorem, based on Bhargava’s escalation argument. Upstream source:
https://github.com/KitaKen1/lean-eval-conway-schneeberger-fifteen
Revision 4fafb6bb0d8fb1129b11e348b7ede02330da8b5c, Apache License 2.0. -/

open LeanEval.NumberTheory.ConwaySchneebergerFifteenProblem

theorem Conjectures.Goldbach.Bhargava2000FifteenTheoremQuadraticForms : (letI := Classical.propDecidable;
∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ),
  1 ≤ m →
  (∀ i j : Fin m, A i j = A j i) →
  (∀ x : Fin m → ℤ, (∃ i : Fin m, x i ≠ 0) →
    0 < Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin m => A i j * x i * x j))) →
  (∀ k ∈ ({1, 2, 3, 5, 6, 7, 10, 14, 15} : Finset ℕ),
    ∃ x : Fin m → ℤ,
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin m => A i j * x i * x j)) = (k : ℤ)) →
  ∀ n : ℕ, 1 ≤ n →
    ∃ x : Fin m → ℤ,
      Finset.sum Finset.univ (fun i : Fin m => Finset.sum Finset.univ (fun j : Fin m => A i j * x i * x j)) = (n : ℤ)) := by
  classical
  intro m A _ hsymm hpos htest
  have hs : A.IsSymm := by
    ext i j
    exact hsymm j i
  have hp : IsPositiveQ A := by
    intro x hx
    apply hpos x
    by_contra! hz
    exact hx (funext hz)
  refine Fifteen.fifteen_reverse_of_nine Fifteen.nodeClosed_113 Fifteen.nodeClosed_123
    Fifteen.nodeClosed_125 Fifteen.nodeClosed_N1 A hs hp ?_
  intro k hk
  exact htest k (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hk)
