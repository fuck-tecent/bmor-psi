import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.MathlibNt.SieveTheory.Selberg.TruncatedOptimalWeights
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.NumberTheory.Divisors
import Conjectures.EmberEdisonNumberTheory.SuzukiUpperRosserDensity.AnalyticNumberTheory.Sieve.LinearSieve
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Sieve.SelbergIdentities
import Conjectures.EmberEdisonNumberTheory.LiLiuGoldbachS3RosserUpper.AnalyticNumberTheory.Sieve.WeightedPan

/-
SPDX-License-Identifier: Apache-2.0
SPDX-License-Identifier: Apache-2.0
Copyright 2026 UyNewNas.
https://github.com/subfish-zhou/goldbach-lean
Source AnalyticNumberTheory.Sieve.SelbergUpperBound (cached migration snapshot).
Adapted for Goldbach Proofs.
-/

namespace AnalyticNumberTheory.Sieve

open MathlibNt.SieveTheory.LiuWeight

open Finset Real

open scoped Classical
open scoped ArithmeticFunction.Moebius
open scoped ArithmeticFunction.zeta

theorem omega_upper_bound_via_mathlib
    (S : BoundingSieve) (w : ℕ → ℝ) (hw : w 1 = 1) :
    S.siftedSum ≤ S.totalMass * S.mainSum (BoundingSieve.lambdaSquared w) +
      S.errSum (BoundingSieve.lambdaSquared w) := by
  exact BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius _
    (BoundingSieve.upperMoebius_lambdaSquared w hw)

theorem mainSum_diag_via_mathlib
    (S : BoundingSieve) (w : ℕ → ℝ) :
    S.mainSum (BoundingSieve.lambdaSquared w) =
      ∑ l ∈ S.prodPrimes.divisors, (S.selbergTerms l)⁻¹ *
        (∑ d ∈ S.prodPrimes.divisors,
          if l ∣ d then S.nu d * w d else 0) ^ 2 := by
  exact S.mainSum_lambdaSquared_eq_sum_mul_sum_sq w

noncomputable def selbergMainTerm (S : BoundingSieve) : ℝ :=
  (∑ l ∈ S.prodPrimes.divisors, S.selbergTerms l)⁻¹

noncomputable def optimalSelbergX (S : BoundingSieve) (l : ℕ) : ℝ :=
  S.selbergTerms l * (μ l : ℝ) * selbergMainTerm S

noncomputable def optimalSelbergWeight (S : BoundingSieve) : ℕ → ℝ :=
  fun d =>
    if _hd : d ∣ S.prodPrimes then
      (∑ e ∈ S.prodPrimes.divisors,
        if d ∣ e then (μ (e / d) : ℝ) * optimalSelbergX S e else 0) / S.nu d
    else 0

private theorem fullSelbergCarrier_eq (S : BoundingSieve) :
    truncatedSelbergCarrier S S.prodPrimes = S.prodPrimes.divisors := by
  apply Finset.filter_eq_self.mpr
  intro d hd
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero S.prodPrimes_ne_zero)
    (Nat.mem_divisors.mp hd).1

private theorem selbergMainTerm_eq_truncated (S : BoundingSieve) :
    selbergMainTerm S = 1 / truncatedSelbergDenominator S S.prodPrimes := by
  simp only [selbergMainTerm, truncatedSelbergDenominator, fullSelbergCarrier_eq, one_div]

private theorem optimalSelbergX_eq_truncated (S : BoundingSieve) {l : ℕ}
    (hl : l ∣ S.prodPrimes) :
    optimalSelbergX S l = truncatedSelbergOptimalX S S.prodPrimes l := by
  have hlC : l ∈ truncatedSelbergCarrier S S.prodPrimes := by
    rw [fullSelbergCarrier_eq]
    exact Nat.mem_divisors.mpr ⟨hl, S.prodPrimes_ne_zero⟩
  rw [truncatedSelbergOptimalX, if_pos hlC, optimalSelbergX,
    selbergMainTerm_eq_truncated]
  ring

private theorem optimalSelbergWeight_eq_truncated (S : BoundingSieve) :
    optimalSelbergWeight S = truncatedSelbergOptimalLambda S S.prodPrimes := by
  funext d
  unfold optimalSelbergWeight truncatedSelbergOptimalLambda
  rw [fullSelbergCarrier_eq]
  by_cases hd : d ∣ S.prodPrimes
  · rw [dif_pos hd, if_pos (Nat.mem_divisors.mpr ⟨hd, S.prodPrimes_ne_zero⟩)]
    apply congrArg (fun x : ℝ => x / S.nu d)
    apply Finset.sum_congr rfl
    intro e he
    rw [optimalSelbergX_eq_truncated S (Nat.mem_divisors.mp he).1]
  · rw [dif_neg hd, if_neg (fun h => hd (Nat.mem_divisors.mp h).1)]

theorem optimalSelbergWeight_one (S : BoundingSieve) :
    optimalSelbergWeight S 1 = 1 := by
  rw [optimalSelbergWeight_eq_truncated]
  exact truncatedSelbergOptimalLambda_one S
    (Nat.one_le_iff_ne_zero.mpr S.prodPrimes_ne_zero)

theorem optimalSelbergX_eq_sum_nu_mul_weight (S : BoundingSieve) (l : ℕ)
    (hl : l ∣ S.prodPrimes) :
    optimalSelbergX S l =
      ∑ d ∈ S.prodPrimes.divisors, if l ∣ d then S.nu d * optimalSelbergWeight S d else 0 := by
  rw [optimalSelbergX_eq_truncated S hl, optimalSelbergWeight_eq_truncated]
  exact truncatedSelbergOptimalX_eq_sum_nu_mul_lambda S S.prodPrimes l
    (by rw [fullSelbergCarrier_eq]; exact Nat.mem_divisors.mpr ⟨hl, S.prodPrimes_ne_zero⟩)

theorem optimalSelbergMainSum_eq (S : BoundingSieve) :
    S.mainSum (BoundingSieve.lambdaSquared (optimalSelbergWeight S)) = selbergMainTerm S := by
  rw [optimalSelbergWeight_eq_truncated, selbergMainTerm_eq_truncated]
  exact mainSum_truncatedSelbergOptimalLambda S
    (Nat.one_le_iff_ne_zero.mpr S.prodPrimes_ne_zero)

theorem selberg_upper_bound_optimal (S : BoundingSieve) :
    ∃ w : ℕ → ℝ, w 1 = 1 ∧
      S.siftedSum ≤
        S.totalMass * (∑ l ∈ S.prodPrimes.divisors, S.selbergTerms l)⁻¹ +
          S.errSum (BoundingSieve.lambdaSquared w) := by
  refine ⟨optimalSelbergWeight S, optimalSelbergWeight_one S, ?_⟩
  have h := omega_upper_bound_via_mathlib S (optimalSelbergWeight S) (optimalSelbergWeight_one S)
  rw [optimalSelbergMainSum_eq S] at h
  simpa [selbergMainTerm] using h

end AnalyticNumberTheory.Sieve
