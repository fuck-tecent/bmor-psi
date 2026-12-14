import Conjectures.Goldbach.Anon03Single.AsDefs

open Finset
noncomputable section
namespace ASingle

structure SubPool {k : ℕ} (Q P : GoldbachQuasiRh.PrimePoolData k) : Prop where
  sub : ∀ i : Fin k, Q.pool i ⊆ P.pool i
  val : ∀ i : Fin k, Q.V i = ∑ p ∈ Q.pool i, (1 : ℝ) / p
  bd : ∀ i : Fin k, (1 / 8 : ℝ) ≤ Q.V i ∧ Q.V i ≤ 3

end ASingle
