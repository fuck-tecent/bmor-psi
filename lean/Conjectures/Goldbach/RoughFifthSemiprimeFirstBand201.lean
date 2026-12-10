import Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Core
import Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
import Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep002
import Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep001

theorem Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201 : (by
  classical
  exact
    let C := fun N : ℕ =>
      (Finset.range N).filter (fun p => p.Prime ∧ N < 3*p ∧ 3*p < 2*N ∧
        1 < N-p ∧ N < (N-p).minFac^5)
    ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
      (((C N).filter (fun p => ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ q ≤ r ∧
        N-p = q*r ∧ q^1000 ≤ N^201)).card : ℝ) ≤ (39/1000 : ℝ) * ((C N).card : ℝ)) :=
  RoughFifthSemi201.main Conjectures.Cuts.Task19b04fac3280ad8fa6b00a0b
    Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep002 Conjectures.Goldbach.RoughFifthSemiprimeFirstBand201.Dep001
