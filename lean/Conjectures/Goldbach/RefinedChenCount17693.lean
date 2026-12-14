import Mathlib
import Conjectures.Goldbach.ChenG3SwitchedUpper
import Conjectures.Goldbach.FiniteChenUnweightedCountPartition
import Conjectures.Goldbach.SwitchingSieveEdgeIntegrals
import Conjectures.Goldbach.RefinedChenCount17693.DuetAssembled

/-!
SPDX-License-Identifier: Apache-2.0

Count the prime complements satisfying r^500 <= q^377.
Use the ordinary lower bound from the companion Chen proof.
For each complementary semiprime outside this range we remove
the negligible diagonal and small products. The other pairs lie
above N^(42987/100000) on both sides. Use an ordered two-prime
switch, two levels of sieve, and log weights on the product to
bound the discarded count. This leaves 1/1000 of the same scale.
The target follows by exponent monotonicity.

Proof developed for Tazocin with Codex assistance. The strategy
of ordinary count minus a bad semiprime tail and its normalization
come from the community roadmap and the discussion by idyllic47.
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/c6a5a42cd0b842eec733443a0beacaa839792dba/research/checkpoint/弱结果拆分1.md
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/7288
An earlier upper bound for a different tail appears in
STARDUSTLC666, WeakChen17693SmallFactorTail (comparison only)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/91e1709fbd7c2f6e248650ac134e90926428ff82
This uses the project GRH result LFunction_eq_zero_re in Main.
https://github.com/lsernau/grh-lean
Uses and adapts the following Apache-2.0 work from Goldbach-Proofs.
nnzphy, PortWangSieveS1BaseCountLowerPremise (sieve input)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
qswsw, WeakChenLi2026S1SieveLower (distribution)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
LogTruSoul, Dyadic2kLitHighModulusGhClosure (moments)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ff8607e35d06ec684a7780f05b7d294d93a72f90
LogTruSoul, Dyadic2kLitP3starUpperSieveGrh (slicing)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8332c4292f8b04fce06b50c78e6e684d9d911f65
Sesame7, PortWangSieveS7ThirdBandSingleMarkUpper (moving sieve weights)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6c847e7d48167b245cec5f9f7c936532cb9fba5f
Tazocin, WeakChenUnrestrictedComplementMass (ordinary count and box tools)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1b36afb295a38f222ce166d8551ea4909361d3dc
Taken together with the issued G3 theorem, the legacy RoughFifthMass
module would repeat declarations from the prime gap library. To avoid
this collision use the compatible Suzuki and Mertens proofs from
EmberEdisonNumberTheory, along with the short density bridges from
RoughFifthMass. Adapt the affected S1, S7, Li and ordinary count
modules, keeping their other public dependencies. See the references in
each adapted file, including subfish-zhou/goldbach-lean, Apache-2.0.
UyNewNas, SuzukiSourceLargeLogBound
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8c7712436bbc9eb67372b90cdc3c6f214a9f7d17
UyNewNas, SuzukiUpperRosserDensity
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/23e69b5998a52aa54ef9c4e5d4d13406ac062af3
UyNewNas, SuzukiLowerRosserDensity
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/850081a88016f2c89d0db9b0e9b50f6e4b393962
UyNewNas, LiLiuGoldbachS3RosserUpper
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/fefbfde99ed947784dcbd5409cf6a2fb523896b2
subfish-zhou, RoughFifthMass (density bridges)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/96e0f860c918f0505792c37dfaf4ece104380e9f
Tchikrazi, RoughFifthMass (density bridges)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ea18e91132d2e4c9549b41fbed6c4138bc94688b
nnzphy, PortWangSieveS4S5S6SingleMarkUpperPremises (selection)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e267eda23a5cd0420d72355e981d39e928bc0333
LogTruSoul, Dyadic2kLitRiNarrowStripSieve (linear sieve)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0cfc678b73a212188ea876468ee4f516c7df9793
Nuittk, Chen1973SwitchedP3IntegralUpperBound (prime blocks and integral)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/91837c5fdcf229fbca54fbb9eea00d47343323bf
WeiKun, FareyCubeSqrtDensityRatio (Mertens input)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b1f578d0c524b69ed557d2350e601fea4f2b68e8
-/

theorem Conjectures.Goldbach.RefinedChenCount17693 : (letI := Classical.propDecidable;
let C₂ : ℝ := ∏' ℓ : Nat.Primes, if 2 < ℓ.1 then 1 - 1 / ((ℓ.1 : ℝ) - 1)^2 else 1;
let Θ : ℕ → ℝ := fun N =>
  C₂ * (∏ ℓ ∈ N.primeFactors.filter (2 < ·), ((ℓ : ℝ) - 1) / ((ℓ : ℝ) - 2)) *
    (N : ℝ) / (Real.log (N : ℝ))^2;
∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Even N →
  Θ N / 2000 ≤ (((Finset.range (N + 1)).filter fun p =>
    p.Prime ∧ ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧
      p + r * q = N ∧ r^10000 ≤ q^7693).card : ℝ)) := by
  obtain ⟨n, hn, he⟩ := DuetMass.target DuetMass.count_1754
  refine ⟨n,hn,fun N hN hev => ?_⟩
  have hi := he N hN hev
  unfold DuetMass.refined at hi
  convert! hi using 1 <;> congr!
