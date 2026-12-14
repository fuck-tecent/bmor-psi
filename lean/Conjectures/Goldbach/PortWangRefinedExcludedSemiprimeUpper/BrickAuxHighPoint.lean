import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh

/- BrickAuxHighPoint -/
section

/-! Upper sieve after the small-prime convolution. This uses the disjoint
prime supports argument in PortWangSieveS1BaseCountLowerPremise.SieveBlocks
and the coefficient estimate from WeakChenLi2026S2SieveLower.Packet
(Goldbach-Proofs contributors, Apache-2.0). -/

open Finset WangSieve Dyadic2k.RI
open Wang2.Pack (Small)
open private Dyadic2k.RI.sieveSetIndicator_union from
  Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.SieveBlocks

namespace EXBrick.High

private theorem indicator_nonneg (P : Finset ℕ) (n : ℕ) :
    0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem upper_point {L k : ℕ} {η : ℝ} (hs : BB.Blocks.Site k L)
    (hη : 0 < η) (hη' : η < 1/10^10)
    (hf : Sort.Frame 0.5949 k (level L) (ps η L))
    (hL : ∀ p ∈ ps η L, p < level L) {aU aL : ArithmeticFunction ℝ}
    (hp : SeedPair η (1/10^7) L aL aU) (test : Multiset ℝ → Prop) :
    let w := aU * Sort.outer test k (level L) (ps η L)
    (∀ n : ℕ, n ≠ 0 → 0 ≤ divisorSum w n) ∧ w 1 = 1 ∧ Small 1 w := by
  let b := Sort.outer test k (level L) (ps η L)
  have hband : η ∈ Set.Ioo 0 z := ⟨hη, hη'.trans (by norm_num [z])⟩
  have hpr : HasPrimeSupport (ps η L) b := by
    intro n hn
    exact (Cut.weight_support (Sort.allow k test) (ps η L) (level L)
      (fun _ h => band_info h) hn).2.2.2
  have hcop (x y : ℕ) : aU x ≠ 0 → b y ≠ 0 → x.Coprime y :=
    coprime_of_disjoint_prime_support (band_disjoint η z L) hp.upper.prime hpr
  have hmajor (n : ℕ) (hn : n ≠ 0) :
      sieveSetIndicator (primeSet z L) n ≤ divisorSum (aU*b : ArithmeticFunction ℝ) n := by
    rw [divisorSum_convolution_of_coprime hcop hn, ← band_union hs.pos hband.2.le,
      ← Dyadic2k.RI.sieveSetIndicator_union]
    exact vector_sieve_upper (indicator_nonneg _ _) (indicator_nonneg _ _)
      (hp.pointwise n hn).2
      (Cut.divisor_sum (Sort.allow k test) _ _ hn hf.prime hL hf.level₂)
  have hsmall : Small 1 (aU*b) := by
    apply Small.times (J := 0)
    · intro n
      rw [pow_zero]
      exact hp.upper.bounded n
    · intro n
      rw [pow_zero]
      exact Sort.outer_bound hf n
  refine ⟨fun n hn => (indicator_nonneg _ _).trans (hmajor n hn), ?_, hsmall⟩
  have h₁ := hmajor 1 one_ne_zero
  rw [sieveSetIndicator, ite_eq_left (fun p h => (primeSet_mem.mp h).1.not_dvd_one),
    divisorSum, Nat.divisors_one, sum_singleton] at h₁
  exact le_antisymm ((le_abs_self _).trans (by simpa using hsmall 1)) h₁

end EXBrick.High

end
