import Conjectures.Goldbach.KcShiftThm115RTupleAverage.BrunRemainder

open Finset KcShiftP71.TypeI

namespace KcShiftTuple

/-- Weighted Brun truncation, including the first omitted layer. The test
weight can include fixed divisibility conditions on the original cofactor. -/
theorem weighted_brun_remainder {r P : ℕ} (N : ℤ) (a : Fin r → ℕ) (hP : Squarefree P)
    (Q : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ q ∈ Q, 0 ≤ w q) (hcop : ∀ q ∈ Q, q.Coprime P)
    (R : ℕ) (hR : Real.exp 2 * ∑ p ∈ P.primeFactors,
      ((roots N a p).card : ℝ) / ((p : ℝ) - 1) ≤ (R : ℝ) + 1)
    {M : ℝ} (hM : 0 ≤ M) (err : ℕ → ℝ)
    (hprogress : ∀ d ∈ P.divisors, d.primeFactors.card ≤ R+1 →
      |(∑ q ∈ Q, if q % d ∈ roots N a d then w q else 0) -
       ((roots N a d).card : ℝ) / d.totient * M| ≤ err d) :
    |(∑ q ∈ Q, if (∏ i : Fin r, ((a i : ℤ) * q + N)).natAbs.Coprime P then w q else 0) -
      (∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1))) * M| ≤
      (∑ d ∈ P.divisors.filter (fun d => d.primeFactors.card ≤ R+1), err d) +
      3 * Real.exp (-((R : ℝ) + 1)) * M := by
  classical
  let U := P.divisors.filter (fun d => d.primeFactors.card ≤ R)
  let V := P.divisors.filter (fun d => d.primeFactors.card = R+1)
  let ok := fun q : ℕ => (∏ i : Fin r, ((a i : ℤ)*q+N)).natAbs.Coprime P
  let mu := fun d : ℕ => (ArithmeticFunction.moebius d : ℝ)
  let ind := fun q d : ℕ => if q % d ∈ roots N a d then (1:ℝ) else 0
  let cnt := fun d => ∑ q ∈ Q, ind q d * w q
  let G := fun d : ℕ => ((roots N a d).card : ℝ) / d.totient
  let E := ∏ p ∈ P.primeFactors, (1 - ((roots N a p).card : ℝ) / ((p : ℝ) - 1))
  have hc (d : ℕ) (hd : d ∈ P.divisors) (hω : d.primeFactors.card ≤ R+1) :
      |cnt d - G d * M| ≤ err d := by
    simpa only [cnt,ind,G,ite_mul,one_mul,zero_mul] using hprogress d hd hω
  have point (q : ℕ) (hq : q ∈ Q) :
      |(if ok q then (1 : ℝ) else 0) - ∑ d ∈ U, mu d * ind q d| ≤ ∑ d ∈ V, ind q d := by
    have h := tuple_brun_truncation N a hP (hcop q hq) R
    rw [abs_sub_comm]
    convert h using 1
    · congr 2
      simp only [U, mu, ind, sum_filter]
      apply sum_congr rfl
      intro d _
      split_ifs <;> simp_all
    · simp [V, ind, filter_filter, and_comm]
  have sieve : |(∑ q ∈ Q, if ok q then w q else 0) - ∑ d ∈ U, mu d * cnt d| ≤ ∑ d ∈ V, cnt d := by
    have pw (q : ℕ) (hq : q ∈ Q) :
        |(if ok q then w q else 0) - ∑ d ∈ U, mu d * (ind q d * w q)| ≤
          ∑ d ∈ V, ind q d * w q := by
      have h := mul_le_mul_of_nonneg_right (point q hq) (hw q hq)
      rw [← abs_of_nonneg (hw q hq), ← abs_mul] at h
      simpa only [sub_mul,ite_mul,one_mul,zero_mul,sum_mul,mul_assoc,abs_of_nonneg (hw q hq)] using h
    have h := (abs_sum_le_sum_abs _ Q).trans (sum_le_sum pw)
    rw [sum_sub_distrib, sum_comm, sum_comm (s := Q) (t := V)] at h
    simpa only [cnt, ← mul_sum] using h
  have ap : |(∑ d ∈ U, mu d * cnt d) - (∑ d ∈ U, mu d * G d)*M| ≤ ∑ d ∈ U, err d := by
    rw [sum_mul, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro d hd
    rw [mul_assoc, ← mul_sub, abs_mul]
    have hm : |mu d| ≤ 1 := by
      dsimp [mu]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    exact (mul_le_mul_of_nonneg_right hm (abs_nonneg _)).trans
      (by simpa only [one_mul] using hc d (mem_filter.mp hd).1 ((mem_filter.mp hd).2.trans (Nat.le_succ _)))
  have tail : |(∑ d ∈ U, mu d * G d)*M - E*M| ≤ 2*Real.exp (-((R:ℝ)+1))*M := by
    rw [←sub_mul,abs_mul,abs_of_nonneg hM]
    apply mul_le_mul_of_nonneg_right _ hM
    simpa only [U,E,mu,G,div_mul_eq_mul_div,mul_div_assoc] using truncated_root_density N a hP R hR
  have layer (d : ℕ) (hd : d ∈ V) : cnt d ≤ G d * M + err d := by
    linarith [(abs_le.mp (hc d (mem_filter.mp hd).1 (mem_filter.mp hd).2.le)).2]
  have hl := sum_le_sum layer
  rw [sum_add_distrib, ← sum_mul] at hl
  have hv := mul_le_mul_of_nonneg_right (root_density_layer N a hP R hR) hM
  change (∑ d ∈ V, G d)*M ≤ _ at hv
  have dis : Disjoint U V := by
    rw [disjoint_left]
    intro d h₁ h₂
    have h₃ := (mem_filter.mp h₁).2; have h₄ := (mem_filter.mp h₂).2
    omega
  have un : U ∪ V = P.divisors.filter (fun d => d.primeFactors.card ≤ R+1) := by
    ext d
    by_cases hd : d ∈ P.divisors <;> simp [U,V,hd]
    omega
  rw [← un, sum_union dis]
  change |(∑ q ∈ Q, if ok q then w q else 0) - E*M| ≤ _
  have tri := (abs_sub_le _ _ _).trans ((add_le_add (abs_sub_le _ _ _) le_rfl).trans
    (add_le_add (add_le_add sieve ap) tail))
  linarith only [tri,hl,hv]

end KcShiftTuple
