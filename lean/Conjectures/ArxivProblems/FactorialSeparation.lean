import Conjectures.ArxivProblems.FactorialSeparation.Part24

/-!
The main analytic route uses Kika Zen-U Hotta, The Brocard–Ramanujan Equation and the
Separation of Factorials from Perfect Powers (https://hexagonmath.org/2612.02559v1),
following the displacement reduction of Valmir Krasniqi (https://arxiv.org/abs/2610.25661).
The adelic comparison comes from the verified community formalization of the spectral
Beal theorem. The packed modular windows adapt Alex Berish's checker for Erdős #398
(https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/main/lean/Conjectures/Erdos/P398/Check.lean).
The numeric inputs are checked by the kernel, including all window transitions.
-/

theorem Conjectures.ArxivProblems.FactorialSeparation : (by
  classical
  exact
    ∀ n m k : ℕ, 8 ≤ n → 2 ≤ m → 2 ≤ k → (n : ℤ) < |(n.factorial : ℤ) - (m : ℤ)^k|) := by
  apply FactorialSeparation.closeWithFiniteCertificates
  · intro n a m hn hlim ha had he
    exact FactorialSeparation.squareFiniteCertificate hn hlim ha had he
  · exact FactorialSeparation.squareBoxCertificate
  · intro n m q hlo hhi hnq hqn hq he
    exact FactorialSeparation.cubePrimeFinite hlo hhi hnq hqn hq he
  · intro n d x plus hlo hhi hd hdn hx he
    exact FactorialSeparation.cubeScaledFinite hlo hhi hd hdn hx he
  · exact FactorialSeparation.higherBoxCertificate
  · intro n m k q hn hhi hnq hqn hq hk he
    exact FactorialSeparation.higherPrimeFinite hn hhi hnq hqn hq hk he

