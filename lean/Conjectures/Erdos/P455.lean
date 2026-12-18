import Conjectures.Erdos.P455.Part4
import Conjectures.Erdos.P455.Logarithm
import Conjectures.EmberEdisonNumberTheory.OaiDirichletSevenEighthsZeroFree
/- Adapted for v4.36 from Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
Superquadratic growth of sequences of primes with nondecreasing gaps,
H0W4RD-dev/erdos-455-proof at 2d9c4cfe3adc4c772cda22c89b4123e03001fd2a. -/
namespace Bounty

theorem inputs : LogEst.Input where
  free := by
    intro m _ χ s hs hp
    exact Conjectures.EmberEdisonNumberTheory.OaiDirichletSevenEighthsZeroFree.1 m χ s hs hp
  logarithm := OAI.SevenEighths.LogarithmicControl.exists_holomorphic_log
  bc := OAI.SevenEighths.LogarithmicControl.borel_caratheodory_closedBall
  power := OAI.SevenEighths.LogarithmicControl.three_circles_power_bound

theorem target :
    True ↔
    ∀ (q : ℕ → ℕ), StrictMono q →
      (∀ n, Nat.Prime (q n) ∧ q (n+2) - q (n+1) ≥ q (n+1) - q n) →
      Filter.Tendsto (fun n => (q n : ℝ) / (n:ℝ)^2) Filter.atTop Filter.atTop :=
  Symbol.conclusion inputs

end Bounty

theorem Conjectures.Erdos.P455 : (letI := Classical.propDecidable;
open Filter ENNReal in
∀ q : ℕ → ℕ, StrictMono q →
    (∀ n, (q n).Prime ∧ q (n + 2) - q (n + 1) ≥ q (n + 1) - q n) →
    Tendsto (fun n : ℕ => (q n : ℝ) / n ^ 2) atTop atTop) := by
  exact Bounty.target.mp trivial
