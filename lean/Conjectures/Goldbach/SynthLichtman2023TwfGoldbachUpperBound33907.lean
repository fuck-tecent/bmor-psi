import Mathlib
import Main
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWeighted
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuFlowTotal

/-!
SPDX-License-Identifier: Apache-2.0

Count the ordered Goldbach representations of every sufficiently
large even integer. The target is the moving-residue 3.3907 upper
bound in the normalization of the issued statement.
J. D. Lichtman, Primes in arithmetic progressions to large moduli
and Goldbach beyond the square-root barrier.
https://arxiv.org/abs/2309.08522

We give a direct route in the project GRH library. We use the
first double sieve inequality with three marks, following J. Wu,
Chen's double sieve, Goldbach's conjecture and the twin prime problem,
Acta Arithmetica 114 (2004).
https://www.impan.pl/shop/en/publication/transaction/download/product/82961

Use the power cutoffs 0.152 and 0.2445. Assign half a unit to each
marked prime factor in the intermediate interval. Switched sums with
four through six prime factors pay for the possible negative excess.
In the signed tree keep the distribution level 0.58245 up to the
first obstruction. Stop or lower the available level there. The first
four layers are controlled by a finite integral partition. All further
stops are controlled by two one-variable integral recursions with
a geometric bound outside their certified ranges. Every finite table
is checked by the proof kernel. The mesh can be refined after summing all
layers since pairs of factors sharing one cell have negligible cost.

The two final constants in units of H are 6.5919 and 0.189194,
with sum strictly below 6.7813. After removing the weights, compare
the infinite product and the full divisor factor to the two finite
products in the goal. The Dirichlet GRH input is LFunction_eq_zero_re
from the project's pinned Main module.

Proof developed for Tazocin with Codex assistance. The following
Goldbach-Proofs results and modules are used or adapted under
Apache-2.0. The Wang S2 and S3 estimates are adapted to the S1
environment to share declarations with the switched calculation.
See also the original notices in the individual modules, including
the Suzuki layers from subfish-zhou/goldbach-lean and Nous Research.
nnzphy, PortWangSieveS1BaseCountLowerPremise
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
nnzphy, PortWangSieveS2SecondCutoffBaseLower
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1094030a332c54bc5080856620eac6f5dc35ed90
nnzphy, PortWangSieveS3SingleMarkUpperPremise
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/2503eab00aaa5d529504bf384c45ea6314170a0a
nnzphy, PortWangSieveS4S5S6SingleMarkUpperPremises
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e267eda23a5cd0420d72355e981d39e928bc0333
Sesame7, PortWangSieveS7ThirdBandSingleMarkUpper
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6c847e7d48167b245cec5f9f7c936532cb9fba5f
LogTruSoul, Dyadic2kLitHighModulusGhClosure
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ff8607e35d06ec684a7780f05b7d294d93a72f90
qswsw, WeakChenLi2026S1SieveLower
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
subfish-zhou, RoughFifthMass
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/96e0f860c918f0505792c37dfaf4ece104380e9f
Tchikrazi, RoughFifthMass
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ea18e91132d2e4c9549b41fbed6c4138bc94688b
WeiKun, FareyCubeSqrtDensityRatio
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b1f578d0c524b69ed557d2350e601fea4f2b68e8
Tazocin, WeakChenUnrestrictedComplementMass
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/1b36afb295a38f222ce166d8551ea4909361d3dc
Tazocin, RefinedChenCount17693
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/5cfc693585fb33c5c6c252bf58e81ce85de34d93
-/

theorem Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907 : (letI := Classical.propDecidable;
∀ (ε : ℝ), 0 < ε →
  ∃ (N₀ : ℕ), 16 ≤ N₀ ∧
    ∀ (N : ℕ), N₀ ≤ N → 2 ∣ N →
      let P : ℕ := max 3 (Nat.floor (Real.log (N : ℝ)));
      let sing : ℝ :=
        2 * (∏ p ∈ (Finset.Icc 3 P).filter Nat.Prime, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
            (∏ p ∈ (Finset.Icc 3 P).filter (fun p : ℕ => Nat.Prime p ∧ p ∣ N),
              (((p : ℝ) - 1) / ((p : ℝ) - 2)));
      (((Finset.Icc 2 N).filter (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (N - p))).card : ℝ) ≤
        (((33907 : ℝ) / 10000) + ε) * sing * (N : ℝ) / ((Real.log (N : ℝ)) ^ 2)) := by
  exact WuChen.finish (WuChen.count_bound LFunction_eq_zero_re WuChen.Flow.account_bound)
