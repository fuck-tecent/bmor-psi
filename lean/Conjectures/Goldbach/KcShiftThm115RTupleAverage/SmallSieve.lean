import Conjectures.Goldbach.KcShiftThm115RTupleAverage.Brun

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

/-- Finite form of the small-level sieve in Lemma 15.2. The three errors are the
Brun remainder, the prime progression discrepancies, and the Euler product tail. -/
theorem smallSieve {r P : ℕ} (N : ℤ) (a : Fin r → ℕ) (hP : Squarefree P)
    {lo hi : ℕ} (hlo : lo ≤ hi) {Y : ℝ} (hY : 0 ≤ Y) (hhi : (hi : ℝ) ≤ Y)
    (hcop : ∀ q ∈ Ioc lo hi, q.Prime → q.Coprime P) (R : ℕ)
    (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N a p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1) :
    let Q := (Ioc lo hi).filter Nat.Prime
    let U := P.divisors.filter (fun d => d.primeFactors.card ≤ R)
    let V := P.divisors.filter (fun d => d.primeFactors.card = R + 1)
    let counts := fun d => ((Q.filter (fun q => q % d ∈ roots N a d)).card : ℝ)
    let err := fun d : ℕ => ((roots N a d).card : ℝ) * (4 *
      (ChenCore.maxPrimeAPError Y d + ChenCore.maxPrimeAPError Y 1 / d.totient))
    let E := ∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1))
    |((Q.filter (fun q : ℕ =>
      (∏ i : Fin r, ((a i : ℤ) * (q : ℤ) + N)).natAbs.Coprime P)).card : ℝ) - E * Q.card| ≤
      (∑ d ∈ V, counts d) + (∑ d ∈ U, err d) + 2 * Real.exp (-((R : ℝ) + 1)) * Q.card := by
  classical
  intro Q U V counts err E
  let ok := fun q : ℕ => (∏ i : Fin r, ((a i : ℤ) * (q : ℤ) + N)).natAbs.Coprime P
  let mu := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
  let ind := fun q d : ℕ => if q % d ∈ roots N a d then (1 : ℝ) else 0
  let density := fun d : ℕ => ((roots N a d).card : ℝ) / d.totient
  have counts_sum (d : ℕ) : counts d = ∑ q ∈ Q, ind q d := by simp [counts, ind]
  have point (q : ℕ) (hq : q ∈ Q) :
      |(if ok q then (1 : ℝ) else 0) - ∑ d ∈ U, mu d * ind q d| ≤ ∑ d ∈ V, ind q d := by
    have h := tuple_brun_truncation N a hP (hcop q (mem_filter.mp hq).1 (mem_filter.mp hq).2) R
    rw [abs_sub_comm]
    convert h using 1
    · congr 2
      simp only [U, mu, ind, sum_filter]
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp_all
    · simp [V, ind, filter_filter, and_comm]
  have sieve : |((Q.filter ok).card : ℝ) - ∑ d ∈ U, mu d * counts d| ≤ ∑ d ∈ V, counts d := by
    have h := (abs_sum_le_sum_abs (fun q => (if ok q then (1 : ℝ) else 0) -
      ∑ d ∈ U, mu d * ind q d) Q).trans (sum_le_sum point)
    rw [sum_sub_distrib, sum_boole, sum_comm, sum_comm (s := Q) (t := V)] at h
    simpa only [← mul_sum, ← counts_sum] using h
  have prog {d : ℕ} (hd : d ∈ U) :
      |counts d - density d * Q.card| ≤ err d := by
    have hs := hP.squarefree_of_dvd (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
    have h := weighted_squarefree_progressions N a hs hlo hY hhi (B := 1) zero_le_one
      (fun _ => 1) (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    simpa only [density, err, counts, Q, filter_filter, sum_boole, ← card_roots_squarefree N a hs,
      mul_one] using h
  have ap : |(∑ d ∈ U, mu d * counts d) - (∑ d ∈ U, mu d * density d) * Q.card| ≤
      ∑ d ∈ U, err d := by
    rw [sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro d hd
    rw [mul_assoc, ← mul_sub, abs_mul]
    have hm : |mu d| ≤ 1 := by
      dsimp [mu]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
      (by simpa only [one_mul] using prog hd)
  have tail : |(∑ d ∈ U, mu d * density d) * Q.card - E * Q.card| ≤
      2 * Real.exp (-((R : ℝ) + 1)) * Q.card := by
    have hcard : |(Q.card : ℝ)| = Q.card := abs_of_nonneg (Nat.cast_nonneg _)
    rw [← sub_mul, abs_mul, hcard]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    have h := truncated_root_density N a hP R hR
    simpa only [U, E, mu, density, div_mul_eq_mul_div, mul_div_assoc] using h
  exact (abs_sub_le _ _ _).trans ((add_le_add (abs_sub_le _ _ _) le_rfl).trans
    (add_le_add (add_le_add sieve ap) tail))

end KcShiftTuple
