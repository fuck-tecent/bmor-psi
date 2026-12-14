import Mathlib
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenAssembled

/-!
SPDX-License-Identifier: Apache-2.0

Count primes in the full Chen window. Use the verified S1 lower
bound at 9/100, then remove small factors up to 1/10 using 100
parts. Cover the ordinary mark interval by 700 exact rational parts.
After removing large squares, count each mark with weight 1/2 and
each ordered switched triple with weight 1/4. Split dyadic boxes
according to the shorter side, use the project GRH theorem and
the level-0.565 distribution estimates, and sum with explicit
rational upper bounds. Compare both orientations of each triple box.
This gives at least 2.027 times the half
singular-series scale for sufficiently large even N.

This is a direct formal proof of the requested bound in
the project's GRH environment. The numerical target and normalization
are from Runbo Li, On Chen's theorem, Goldbach's conjecture and
almost prime twins II, Theorem 1.1.
https://doi.org/10.59277/mrar.2026.28.78.1.2.39
See also the Li-formalization discussion started by sq-zyd
on the full interval and the unit complement.
https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/10022

Proof developed for Tazocin with Codex assistance. The following
Goldbach-Proofs work is used or adapted under Apache-2.0.
Individual adapted files identify the associated arguments.
nnzphy, PortWangSieveS1BaseCountLowerPremise (S1 and packing)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/c46408e8cfc7ba278353f68faebb1587bc62b920
Sesame7, PortWangSieveS7ThirdBandSingleMarkUpper (mark and split)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/6c847e7d48167b245cec5f9f7c936532cb9fba5f
nnzphy, PortWangSieveS4S5S6SingleMarkUpperPremises (selection)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/e267eda23a5cd0420d72355e981d39e928bc0333
qswsw, WeakChenLi2026S1SieveLower (distribution and spectral boxes)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0d0371e439050f24097516f98ce9fdf93aacec4d
LogTruSoul, Dyadic2kLitHighModulusGhClosure (characters and moments)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ff8607e35d06ec684a7780f05b7d294d93a72f90
LogTruSoul, Dyadic2kLitP3starUpperSieveGrh (dyadic slicing)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/8332c4292f8b04fce06b50c78e6e684d9d911f65
LogTruSoul, Dyadic2kLitRiNarrowStripSieve (linear sieve)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/0cfc678b73a212188ea876468ee4f516c7df9793
Nuittk, Chen1973SwitchedP3IntegralUpperBound (prime blocks and integral)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/91837c5fdcf229fbca54fbb9eea00d47343323bf
subfish-zhou, RoughFifthMass (Suzuki bounds and prime distribution)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/96e0f860c918f0505792c37dfaf4ece104380e9f
Tchikrazi, RoughFifthMass (Suzuki bounds and prime distribution)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/ea18e91132d2e4c9549b41fbed6c4138bc94688b
WeiKun, FareyCubeSqrtDensityRatio (Mertens input)
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/b1f578d0c524b69ed557d2350e601fea4f2b68e8
LFunction_eq_zero_re from the pinned Main module
https://github.com/lsernau/grh-lean
-/

theorem Conjectures.Goldbach.WeakChenUnrestrictedComplementMass : (by
  classical
  exact
    let base : ℝ := ∏' l : Nat.Primes, if 2 < l.1 then
      1-1/((l.1 : ℝ)-1)^2 else 1
    let theta : ℕ → ℝ := fun N =>
      base * ((N.primeFactors.filter (fun l => 2 < l)).prod
        (fun l => ((l : ℝ)-1)/((l : ℝ)-2))) * (N : ℝ) / (Real.log (N : ℝ))^2
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let W := (Finset.range (N+1)).filter (fun p => p.Prime ∧
        ∃ r q : ℕ, (r = 1 ∨ r.Prime) ∧ q.Prime ∧ r ≤ q ∧ N = p+r*q)
      ((1233/625 : ℝ)-ε)*theta N ≤ (W.card : ℝ)) := by
  exact ChenMass.at_threshold ChenMass.ordinary_lower
