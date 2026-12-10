import Conjectures.Goldbach.KcShiftThm115RTupleAverage.SmallSieve

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

theorem root_density_layer {r P : ℕ} (N : ℤ) (a : Fin r → ℕ) (hP : Squarefree P)
    (R : ℕ) (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N a p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1) :
    ∑ e ∈ P.divisors.filter (fun e => e.primeFactors.card = R + 1),
      ((roots N a e).card : ℝ) / e.totient ≤ Real.exp (-((R : ℝ) + 1)) := by
  classical
  let G := fun e : ℕ => ((roots N a e).card : ℝ) / e.totient
  have hmult (s : Finset ℕ) (hs : s ⊆ P.primeFactors) : G (∏ p ∈ s, p) = ∏ p ∈ s, G p := by
    have hpr : ∀ p ∈ s, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors (hs h)
    have hd : (∏ p ∈ s, p) ∣ P := by
      rw [← Nat.prod_primeFactors_of_squarefree hP]
      exact prod_dvd_prod_of_subset s P.primeFactors id hs
    have hc := card_roots_squarefree N a (hP.squarefree_of_dvd hd)
    rw [Nat.primeFactors_prod hpr] at hc
    dsimp [G]
    rw [hc, Nat.cast_prod, prod_div_distrib, totient_prod_primes s hpr, Nat.cast_prod]
    congr 1
    exact prod_congr rfl fun p hp => by rw [Nat.totient_prime (hpr p hp)]
  have hmass : Real.exp 2 * (∑ p ∈ P.primeFactors, G p) ≤ (R + 1 : ℕ) := by
    rw [Nat.cast_add_one]
    convert hR using 2
    apply sum_congr rfl
    intro p hp
    simp [G, Nat.totient_prime (Nat.prime_of_mem_primeFactors hp),
      Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]
  refine (sum_divisors_omega_le hP G hmult (fun _ _ => by dsimp [G]; positivity) (R+1)).trans ?_
  simpa only [Nat.cast_add_one] using pow_div_factorial_le_exp_neg
    (sum_nonneg (fun p (_ : p ∈ P.primeFactors) => (show 0 ≤ G p by dsimp [G]; positivity)))
    (Nat.le_add_left 1 R) hmass

/-- Estimate the Brun remainder by the prime progression discrepancy on the
next layer. After combining layers there is a single discrepancy sum. -/
theorem small_sieve_remainder {r P : ℕ} (N : ℤ) (a : Fin r → ℕ) (hP : Squarefree P)
    {lo hi : ℕ} (hlo : lo ≤ hi) {Y : ℝ} (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y)
    (hcop : ∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P) (R : ℕ)
    (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N a p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1) :
    let Q := (Ioc lo hi).filter Nat.Prime
    let E := ∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1))
    |((Q.filter (fun q : ℕ =>
      (∏ i : Fin r, ((a i : ℤ) * q + N)).natAbs.Coprime P)).card : ℝ) - E * Q.card| ≤
      4 * (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ R + 1),
        ((roots N a d).card : ℝ) *
          (ChenCore.maxPrimeAPError Y d + ChenCore.maxPrimeAPError Y 1 / d.totient)) +
      3 * Real.exp (-((R : ℝ) + 1)) * Q.card := by
  classical
  intro Q E
  let U := P.divisors.filter (fun d => d.primeFactors.card ≤ R)
  let V := P.divisors.filter (fun d => d.primeFactors.card = R + 1)
  let err := fun d : ℕ => ((roots N a d).card : ℝ) *
    (4 * (ChenCore.maxPrimeAPError Y d + ChenCore.maxPrimeAPError Y 1 / d.totient))
  let dens := fun d : ℕ => ((roots N a d).card : ℝ) / d.totient
  let cnt := fun d : ℕ => ((Q.filter (fun q => q % d ∈ roots N a d)).card : ℝ)
  have bound (d : ℕ) (hd : d ∈ V) : cnt d ≤ dens d * Q.card + err d := by
    have hs := hP.squarefree_of_dvd (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h := weighted_squarefree_progressions N a hs hlo hY hhi (B := 1) zero_le_one
      (fun _ => 1) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    have h' : |cnt d - dens d * Q.card| ≤ err d := by
      simpa only [cnt, dens, err, Q, filter_filter, sum_boole, ← card_roots_squarefree N a hs,
        mul_one] using h
    linarith [(abs_le.mp h').2]
  have hl := sum_le_sum bound
  rw [sum_add_distrib, ← sum_mul] at hl
  have hv := mul_le_mul_of_nonneg_right (root_density_layer N a hP R hR) (Nat.cast_nonneg Q.card)
  change (∑ d ∈ V, dens d) * Q.card ≤ _ at hv
  have hunion : Disjoint U V := by
    rw [disjoint_left]
    intro d hdU hdV
    have h₁ := (mem_filter.mp hdU).2; have h₂ := (mem_filter.mp hdV).2
    omega
  have heq : U ∪ V = P.divisors.filter (fun d => d.primeFactors.card ≤ R+1) := by
    ext d
    by_cases hd : d ∈ P.divisors <;> simp [U, V, hd]
    omega
  have ht := smallSieve N a hP hlo hY hhi hcop R hR
  change _ ≤ (∑ d ∈ V, cnt d) + (∑ d ∈ U, err d) + _ at ht
  have hsum : (∑ d ∈ U, err d) + (∑ d ∈ V, err d) =
      4 * (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ R+1),
        ((roots N a d).card : ℝ) *
          (ChenCore.maxPrimeAPError Y d + ChenCore.maxPrimeAPError Y 1 / d.totient)) := by
    rw [← sum_union hunion, heq, mul_sum]
    apply sum_congr rfl
    intros
    dsimp [err]; ring
  linarith only [ht, hl, hv, hsum]

end KcShiftTuple
