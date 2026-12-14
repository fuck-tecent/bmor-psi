import Conjectures.Goldbach.OaildGoldRough.FI.UpperDefs

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/UpperWeights.lean, Apache-2.0. -/

/-!
Support and pointwise bounds for the upper weights.
Adapted from logtrusoul's Dyadic2kLitRiNarrowStripSieve.RI.RosserDesign
and VectorSieve (Apache-2.0).
-/

noncomputable section
namespace FIGold
open Dyadic2k.RI Filter Finset

variable {η : ℝ} {H : ℕ} {s : ArithmeticFunction ℝ}

theorem upper_disjoint (η : ℝ) (H : ℕ) : Disjoint (upperP η H) (upperQ η H) := by
  refine disjoint_left.mpr fun p hp hq => ?_
  exact (mem_sdiff.mp (mem_filter.mp hq).1).2 (mem_filter.mp hp).1

theorem upperQ_info {p : ℕ} (hp : p ∈ upperQ η H) :
    p.Prime ∧ Odd p ∧ ¬p ∣ H ∧ (H : ℝ) ^ η ≤ p ∧ p ≤ upperZ H := by
  obtain ⟨hp, hn⟩ := mem_filter.mp hp
  obtain ⟨ha, hb⟩ := mem_sdiff.mp hp
  obtain ⟨hz, hpr, hod⟩ := mem_filter.mp ha
  refine ⟨hpr, hod, hn, ?_, by have := mem_range.mp hz; omega⟩
  apply le_of_not_gt
  intro hlt
  exact hb (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hlt.le)), hpr, hod⟩)

theorem upper_large_support (η : ℝ) (H : ℕ) :
    HasPrimeSupport (upperQ η H) (rosserArithmeticWeight (upperQ η H) (upperD H) true) :=
  fun _ hn => (rosserArithmeticWeight_support _ _ _ (fun _ hp =>
    ⟨(upperQ_info hp).1, (upperQ_info hp).2.1⟩) hn).2.2.2

theorem upper_large_level (η : ℝ) (H : ℕ) (n : ℕ) (hn : ¬ (Odd n ∧ n ≤ upperD H)) :
    rosserArithmeticWeight (upperQ η H) (upperD H) true n = 0 := by
  by_contra hne
  obtain ⟨_, ho, hl, _⟩ := rosserArithmeticWeight_support _ _ _ (fun _ hp =>
    ⟨(upperQ_info hp).1, (upperQ_info hp).2.1⟩) hne
  exact hn ⟨ho, hl.le⟩

private theorem upper_coprime {P : Finset ℕ} (hP : ∀ p ∈ P, ¬p ∣ H) {f : ArithmeticFunction ℝ}
    (h : HasPrimeSupport P f) {d : ℕ} (hd : f d ≠ 0) : Nat.Coprime H d := by
  apply Nat.coprime_of_dvd
  intro p hp hH hpd
  exact hP p (h d hd (Nat.mem_primeFactors.mpr ⟨hp, hpd, fun h0 => hd (by simp [h0])⟩)) hH

theorem upperW_coprime (h : UpperBrun η H s) {d : ℕ}
    (hd : upperW η H s d ≠ 0) : Nat.Coprime H d := by
  rw [upperW, presievedUpper, convolution_apply] at hd
  obtain ⟨a, ha, hne⟩ := exists_ne_zero_of_sum_ne_zero hd
  have h1 : Nat.Coprime H a :=
    upper_coprime (fun _ hp => (mem_filter.mp hp).2) h.prime (left_ne_zero_of_mul hne)
  have h2 : Nat.Coprime H (d / a) :=
    upper_coprime (fun _ hp => (mem_filter.mp hp).2) (upper_large_support η H)
      (right_ne_zero_of_mul hne)
  simpa only [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors ha)] using h1.mul_right h2

theorem upperW_support (h : UpperBrun η H s) {T : ℕ} (hT : upperA H * upperD H ≤ T)
    {d : ℕ} (hd : upperW η H s d ≠ 0) : Odd d ∧ d ≤ T := by
  by_contra hn
  exact hd (oddSupport_convolution hT h.support (upper_large_level η H) d hn)

theorem upperW_abs (h : UpperBrun η H s) (n : ℕ) : |upperW η H s n| ≤ (n.divisors.card : ℝ) := by
  simpa only [Nat.zero_add, pow_one, upperW, presievedUpper] using
    convolution_abs_le_divisors_pow (f := s)
      (g := rosserArithmeticWeight (upperQ η H) (upperD H) true) (J := 0) (K := 0)
      (fun m => by simpa using h.bounded m)
      (fun m => by simpa using rosserArithmeticWeight_abs_le_one (upperQ η H) (upperD H) true m) n

private theorem upper_indicator_nonneg (P : Finset ℕ) (n : ℕ) :
    0 ≤ sieveSetIndicator P n := by
  unfold sieveSetIndicator
  split <;> norm_num

theorem upperW_pointwise (h : UpperBrun η H s) (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) {m : ℕ} (hm : m ≠ 0) :
    sieveSetIndicator (upperP η H) m * sieveSetIndicator (upperQ η H) m ≤
      divisorSum (upperW η H s) m := by
  have hpr (p : ℕ) (hp : p ∈ upperQ η H) := (upperQ_info hp).1
  have hlt (p : ℕ) (hp : p ∈ upperQ η H) : p < upperD H :=
    (upperQ_info hp).2.2.2.2.trans_lt hlev
  have hw := rosser_divisor_sum_sandwich _ _ hm hpr hlt hD
  rw [upperW, presievedUpper, divisorSum_convolution_of_coprime
    (fun _ _ => coprime_of_disjoint_prime_support (upper_disjoint η H) h.prime
      (upper_large_support η H)) hm]
  exact vector_sieve_upper (upper_indicator_nonneg _ _) (upper_indicator_nonneg _ _)
    (h.pointwise m hm) hw.2

theorem upperW_nonneg (h : UpperBrun η H s) (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) {m : ℕ} (hm : m ≠ 0) :
    0 ≤ divisorSum (upperW η H s) m :=
  (mul_nonneg (upper_indicator_nonneg _ _) (upper_indicator_nonneg _ _)).trans
    (upperW_pointwise h hD hlev hm)

private theorem upper_indicator_prime {m : ℕ} (hm : m.Prime) {P : Finset ℕ}
    (hp : ∀ p ∈ P, p.Prime ∧ p < m) : sieveSetIndicator P m = 1 := by
  unfold sieveSetIndicator
  refine ite_eq_left ?_
  intro p hpp hdiv
  exact (hp p hpp).2.ne ((Nat.prime_dvd_prime_iff_eq (hp p hpp).1 hm).mp hdiv)

theorem upperW_prime (h : UpperBrun η H s) (hD : 1 < upperD H)
    (hlev : upperZ H < upperD H) (hz : ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H)
    {m : ℕ} (hm : m.Prime) (hmz : upperZ H < m) :
    1 ≤ divisorSum (upperW η H s) m := by
  have hp (p : ℕ) (h : p ∈ upperP η H) : p.Prime ∧ p < m := by
    obtain ⟨hp, hpr, _⟩ := mem_filter.mp (mem_filter.mp h).1
    exact ⟨hpr, (Nat.le_of_lt_succ (mem_range.mp hp)).trans_lt (hz.trans_lt hmz)⟩
  have hq (p : ℕ) (h : p ∈ upperQ η H) : p.Prime ∧ p < m :=
    ⟨(upperQ_info h).1, (upperQ_info h).2.2.2.2.trans_lt hmz⟩
  simpa only [upper_indicator_prime hm hp, upper_indicator_prime hm hq, one_mul] using
    upperW_pointwise h hD hlev hm.ne_zero

end FIGold
