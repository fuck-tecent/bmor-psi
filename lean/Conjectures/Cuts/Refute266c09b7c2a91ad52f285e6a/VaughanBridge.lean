import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTAdditiveNumberTheoryCircleMethod
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTExponentialSumsVaughanIdentity
import Conjectures.Cuts.Refute266c09b7c2a91ad52f285e6a.ANTPrimeDistributionPrimeSumWeights

noncomputable section

open Finset AnalyticNumberTheory.AdditiveNumberTheory AnalyticNumberTheory.PrimeDistribution
open scoped ArithmeticFunction.vonMangoldt

namespace AnalyticNumberTheory.ExponentialSums

private def leanPrimeExpSum (x α : ℝ) : ℂ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, (Λ n : ℂ) * e (α*(n : ℝ))

def unweightedPrimeExpSum (x α : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, AdditiveNumberTheory.e (α*p)

def logPrimeExpSum (x α : ℝ) : ℂ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, (Real.log p : ℂ) * AdditiveNumberTheory.e (α*p)

def vaughanPrimeScale (x : ℝ) (q : ℕ) : ℝ :=
  x * (q : ℝ)^(-(1/2 : ℝ)) + x^(4/5 : ℝ) + x^(1/2 : ℝ) * (q : ℝ)^(1/2 : ℝ)

theorem vaughanPrimeScale_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (q : ℕ) :
    vaughanPrimeScale x q ≤ vaughanPrimeScale y q := by
  unfold vaughanPrimeScale
  gcongr

private lemma sqrt_le_scale {x : ℝ} (hx : 0 ≤ x) {q : ℕ} (hq : 1 ≤ q) :
    Real.sqrt x ≤ vaughanPrimeScale x q := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqpow := Real.one_le_rpow hq' (by norm_num : (0 : ℝ) ≤ 1/2)
  rw [Real.sqrt_eq_rpow]
  calc _ ≤ x^(1/2 : ℝ) * (q : ℝ)^(1/2 : ℝ) := le_mul_of_one_le_right (by positivity) hqpow
       _ ≤ _ := le_add_of_nonneg_left (by positivity)

theorem norm_primeExpSum_sub_logPrimeExpSum_le (x α : ℝ) :
    ‖leanPrimeExpSum x α - logPrimeExpSum x α‖ ≤ Chebyshev.psi x - Chebyshev.theta x :=
  norm_sum_vonMangoldt_sub_log_primes_le x (f := fun n => AdditiveNumberTheory.e (α*n))
    (fun _ => (AdditiveNumberTheory.norm_e _).le)

theorem norm_unweightedPrimeExpSum_sub_div_log_le {x : ℝ} (hx : 1 < x) (α : ℝ) :
    ‖unweightedPrimeExpSum x α - logPrimeExpSum x α / (Real.log x : ℂ)‖ ≤
      primePi x - Chebyshev.theta x / Real.log x :=
  norm_sum_primes_sub_log_primes_div_log_le hx (f := fun n => AdditiveNumberTheory.e (α*n))
    (fun _ => (AdditiveNumberTheory.norm_e _).le)

private lemma half_le_log {x : ℝ} (hx : 2 ≤ x) : 1/2 ≤ Real.log x := by
  have h := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  linarith [Real.log_two_gt_d9]

theorem logPrimeExpSum_vaughan_bound {x α : ℝ} (hx : 2 ≤ x) {a : ℤ} {q : ℕ}
    (hq : 1 ≤ q) (hcop : a.natAbs.Coprime q) (hα : |α-(a : ℝ)/q| ≤ 1/(q : ℝ)^2) :
    ‖logPrimeExpSum x α‖ ≤ 10016 * vaughanPrimeScale x q * (Real.log x)^4 := by
  have hx0 : 0 ≤ x := by linarith
  have hL := half_le_log hx
  have hL0 : 0 ≤ Real.log x := by linarith
  have hB := sqrt_le_scale hx0 hq
  have hB0 := (Real.sqrt_nonneg x).trans hB
  have hpow := one_le_pow₀ (show 1 ≤ 2*Real.log x by linarith) (n := 3)
  have hweight : 2 * Real.log x ≤ 16 * (Real.log x)^4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hpow hL0]
  have hV : ‖leanPrimeExpSum x α‖ ≤ 10000 * vaughanPrimeScale x q * (Real.log x)^4 :=
    by simpa only [leanPrimeExpSum, e, vaughanPrimeScale] using vinogradov_prime_exp_sum_bound hq hcop hα hx
  have hE := (norm_primeExpSum_sub_logPrimeExpSum_le x α).trans ((le_abs_self _).trans
    (abs_psi_sub_theta_le_sqrt_mul_log (by linarith : 1 ≤ x)))
  have h := norm_sub_le (leanPrimeExpSum x α) (leanPrimeExpSum x α - logPrimeExpSum x α)
  rw [sub_sub_cancel] at h
  apply h.trans
  nlinarith only [hV, hE, mul_le_mul_of_nonneg_right hB (show 0 ≤ 2*Real.log x by positivity),
    mul_le_mul_of_nonneg_left hweight hB0]

end AnalyticNumberTheory.ExponentialSums
