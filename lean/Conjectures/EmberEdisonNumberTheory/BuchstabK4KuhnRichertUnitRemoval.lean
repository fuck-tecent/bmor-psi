import Conjectures.EmberEdisonNumberTheory.BuchstabK4KuhnRichertUnitRemoval.Weights

/-!
# The Kuhn–Richert finite reduction for a shifted sieve

The sifted set and the roughness proof come from Visio-Vanitas, `buchstab-switching`.
[Upstream Reduction.lean](https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/k4/lean/AllEvenOnePlusFour/AllEvenOnePlusFour/Reduction.lean)

The shift `N - p = 1` can occur only at `p = N - 1` and has weight one. A sum strictly
greater than one therefore gives a positive term with shift greater than one.
-/

open scoped ArithmeticFunction.Omega

namespace Conjectures.EmberEdisonNumberTheory.BuchstabK4KuhnRichertUnitRemoval

/-- The shift `a` survives sieving by primes below `z` that do not divide `N`. -/
def IsSifted (N : ℕ) (z : ℝ) (a : ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → (q : ℝ) < z → ¬ q ∣ N → ¬ q ∣ a

/-- The primes `p < N` with `p ∤ N` whose shift `N - p` survives the sieve. -/
noncomputable def siftedPrimes (N : ℕ) (z : ℝ) : Finset ℕ :=
  let eligible : ℕ → Prop := fun p =>
    p.Prime ∧ ¬ p ∣ N ∧ IsSifted N z (N - p)
  @Finset.filter ℕ eligible (fun p => Classical.propDecidable (eligible p)) (Finset.range N)

/-- The Kuhn–Richert weight summed over the sifted shifts. -/
noncomputable def weightedSum (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ p ∈ siftedPrimes N z, weight z y (N - p)

/-- The weight sum with the index of the possible unit shift erased. -/
noncomputable def weightedSumWithoutUnit (N : ℕ) (z y : ℝ) : ℝ :=
  ∑ p ∈ (siftedPrimes N z).erase (N - 1), weight z y (N - p)

/-- All prime factors of a sifted shift are at least `z`. Any prime dividing both
`N` and `N - p` would equal `p`, contradicting `p ∤ N`. -/
theorem rough_of_mem_siftedPrimes {N p : ℕ} {z : ℝ} (hp : p ∈ siftedPrimes N z) :
    ∀ q, q.Prime → q ∣ N - p → z ≤ q := by
  simp only [siftedPrimes, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, hpp, hpN', hsift⟩ := hp
  intro q hq hqa
  by_contra hqz
  push Not at hqz
  by_cases hqN : q ∣ N
  · have hqp : q ∣ p := by
      have h := Nat.dvd_sub hqN hqa
      rwa [Nat.sub_sub_self hpN.le] at h
    rw [(Nat.prime_dvd_prime_iff_eq hq hpp).mp hqp] at hqN
    exact hpN' hqN
  · exact hsift q hq hqz hqN hqa

private theorem weight_one (z y : ℝ) : weight z y 1 = 1 := by
  simp [weight, squareSwitchPrimes, switchPrimes]

/-- A positive weight sum after erasing the possible unit shift yields a prime
plus an integer greater than one with at most four prime factors counted with multiplicity. -/
theorem exists_prime_add_of_weightedSumWithoutUnit_pos {N : ℕ} {z y : ℝ}
    (hzy : (N : ℝ) ≤ z * y ^ 4) (hy : (N : ℝ) < y ^ 5)
    (hpos : 0 < weightedSumWithoutUnit N z y) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 4 := by
  obtain ⟨p, hp, hwp⟩ :
      ∃ p ∈ (siftedPrimes N z).erase (N - 1), 0 < weight z y (N - p) := by
    by_contra h
    push Not at h
    have hle : weightedSumWithoutUnit N z y ≤ 0 := by
      unfold weightedSumWithoutUnit
      exact Finset.sum_nonpos h
    linarith
  obtain ⟨hpne, hp⟩ := Finset.mem_erase.mp hp
  have hrough := rough_of_mem_siftedPrimes hp
  simp only [siftedPrimes, Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpN, hpp, -, -⟩ := hp
  have hm : 1 < N - p := by omega
  refine ⟨p, N - p, hpp, hm, (Nat.add_sub_of_le hpN.le).symm, ?_⟩
  exact cardFactors_le_four_of_weight_pos (by omega) hrough hzy hy
    (Nat.sub_lt (by omega) hpp.pos) hwp

/-- A full sifted weight sum strictly greater than one yields the same decomposition. -/
theorem exists_prime_add_of_weightedSum_gt_one {N : ℕ} {z y : ℝ}
    (hzy : (N : ℝ) ≤ z * y ^ 4) (hy : (N : ℝ) < y ^ 5)
    (hpos : 1 < weightedSum N z y) :
    ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ Ω m ≤ 4 := by
  apply exists_prime_add_of_weightedSumWithoutUnit_pos hzy hy
  by_cases hu : N - 1 ∈ siftedPrimes N z
  · have huN : N - 1 < N := by
      simp only [siftedPrimes, Finset.mem_filter, Finset.mem_range] at hu
      exact hu.1
    have hshift : N - (N - 1) = 1 := by omega
    have hsplit :
        weightedSumWithoutUnit N z y + weight z y (N - (N - 1)) = weightedSum N z y := by
      unfold weightedSumWithoutUnit weightedSum
      exact Finset.sum_erase_add _ _ hu
    rw [hshift, weight_one] at hsplit
    linarith
  · have herase : (siftedPrimes N z).erase (N - 1) = siftedPrimes N z := by
      ext p
      simp only [Finset.mem_erase]
      refine ⟨And.right, fun hp => ⟨?_, hp⟩⟩
      rintro rfl
      exact hu hp
    rw [weightedSumWithoutUnit, herase]
    change 0 < weightedSum N z y
    linarith

end Conjectures.EmberEdisonNumberTheory.BuchstabK4KuhnRichertUnitRemoval

/-- A shifted sieve weight sum strictly greater than one yields a prime plus an integer
greater than one with at most four prime factors counted with multiplicity. -/
theorem Conjectures.EmberEdisonNumberTheory.BuchstabK4KuhnRichertUnitRemoval :
    ∀ (N : ℕ) (z y : ℝ),
      (N : ℝ) ≤ z * y ^ 4 →
      (N : ℝ) < y ^ 5 →
      let eligible : ℕ → Prop := fun p =>
        p.Prime ∧ (¬ p ∣ N) ∧
          ∀ q : ℕ, q.Prime → (q : ℝ) < z → (¬ q ∣ N) → (¬ q ∣ N - p)
      let siftedPrimes :=
        @Finset.filter ℕ eligible (fun p => Classical.propDecidable (eligible p)) (Finset.range N)
      let switchPrimes : ℕ → Finset ℕ := fun a =>
        a.primeFactors.filter (fun q : ℕ => z ≤ (q : ℝ) ∧ (q : ℝ) < y)
      let squareSwitchPrimes : ℕ → Finset ℕ := fun a =>
        (switchPrimes a).filter (fun q : ℕ => q ^ 2 ∣ a)
      let weight := fun a : ℕ =>
        1 - (((switchPrimes a).card : ℝ) + ((squareSwitchPrimes a).card : ℝ)) / 2
      1 < Finset.sum siftedPrimes (fun p => weight (N - p)) →
        ∃ p m : ℕ, p.Prime ∧ 1 < m ∧ N = p + m ∧ ArithmeticFunction.cardFactors m ≤ 4 := by
  intro N z y hzy hy
  exact Conjectures.EmberEdisonNumberTheory.BuchstabK4KuhnRichertUnitRemoval.exists_prime_add_of_weightedSum_gt_one hzy hy

