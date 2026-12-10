import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

/-- Absorb the logarithmic factors in the square-root progression estimate uniformly in q. -/

private theorem sw_estimate (A n q : ℝ) (hA : 0 < A) (hn : 1 < n) (hq1 : 1 ≤ q)
    (hqn : q ≤ (Real.log n) ^ A) :
    Real.sqrt n * (Real.log (2*q*n))^2 ≤
      (64 * (A+2)^2 * Real.exp 1) * n * Real.exp (-Real.sqrt (Real.log n)) := by
  let L := Real.log n
  have hn0 : 0 < n := by linarith
  have hq : 0 < q := by linarith
  have hL : 0 < L := Real.log_pos hn
  have hqlog : Real.log q ≤ A * Real.log L := by
    simpa [Real.log_rpow hL, mul_comm, L] using Real.log_le_log hq hqn
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hlogL := Real.log_le_sub_one_of_pos hL
  have htwoqn : Real.log (2*q*n) ≤ (A+2) * (L+1) := by
    rw [Real.log_mul (by positivity) hn0.ne', Real.log_mul (by norm_num) hq.ne']
    change Real.log 2 + Real.log q + L ≤ _
    nlinarith [mul_le_mul_of_nonneg_left hlogL hA.le]
  have hlow : -( (A+2) * (L+1)) ≤ Real.log (2*q*n) := by
    have hprod : 1 ≤ 2*q*n := by nlinarith [mul_le_mul_of_nonneg_right hq1 hn0.le]
    have hnon := Real.log_nonneg hprod
    have hpos : 0 ≤ (A+2)*(L+1) := by positivity
    linarith
  have hbase : L+1 ≤ 8 * Real.exp (L/8) := by
    linarith [Real.add_one_le_exp (L/8)]
  have hs : Real.sqrt n = Real.exp (L/2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn0]
    congr 1
    dsimp [L]
    ring
  have hroot : Real.sqrt L ≤ L/4 + 1 := by
    nlinarith [Real.sq_sqrt hL.le, sq_nonneg (Real.sqrt L - 2)]
  have hpower : (Real.log (2*q*n))^2 ≤ ((A+2) * (8*Real.exp (L/8)))^2 := by
    apply sq_le_sq'
    · linarith [mul_le_mul_of_nonneg_left hbase (show 0 ≤ A+2 by linarith)]
    · exact htwoqn.trans (mul_le_mul_of_nonneg_left hbase (by linarith))
  rw [hs]
  calc
    _ ≤ Real.exp (L/2) * ((A+2) * (8*Real.exp (L/8)))^2 :=
      mul_le_mul_of_nonneg_left hpower (Real.exp_pos _).le
    _ = (64*(A+2)^2) * Real.exp (L/2 + (L/8 + L/8)) := by
      rw [Real.exp_add, Real.exp_add]; ring
    _ ≤ (64*(A+2)^2) * Real.exp (1 + (L + -Real.sqrt L)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = _ := by rw [Real.exp_add, Real.exp_add, show Real.exp L = n from Real.exp_log hn0]; ring

theorem Conjectures.Goldbach.SiegelWalfisz1936PrimesInApLogPower : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
    ∀ N q a : ℕ, 3 ≤ N → 1 ≤ q →
      (q : ℝ) ≤ (Real.log (N : ℝ)) ^ A →
      Nat.Coprime a q →
      |(Finset.sum ((Finset.Icc 1 N).filter (fun n : ℕ => n % q = a % q))
          (fun n => ArithmeticFunction.vonMangoldt n)) -
        ((N : ℝ) / (Nat.totient q : ℝ))| ≤
        C * (N : ℝ) * Real.exp (-c * Real.sqrt (Real.log (N : ℝ)))) := by
  classical
  intro A hA
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨C * (64*(A+2)^2*Real.exp 1), 1, by positivity, by norm_num, ?_⟩
  intro N q a hN hq hbound hcop
  have hbase := hAP q a N hq hcop (by omega)
  have hsets : Finset.range (N+1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  let S := (Finset.Icc 1 N).filter (fun k => k % q = a % q)
  have hsum : (∑ k ∈ (Finset.range (N+1)).filter (fun k => k % q = a % q),
      ArithmeticFunction.vonMangoldt k) = ∑ k ∈ S, ArithmeticFunction.vonMangoldt k := by
    rw [hsets, Finset.filter_insert]
    split <;> simp [S, Finset.sum_insert]
  rw [hsum] at hbase
  have h := mul_le_mul_of_nonneg_left
    (sw_estimate A N q hA (by exact_mod_cast (show 1 < N by omega)) (by exact_mod_cast hq) hbound) hC.le
  have h' : |(∑ k ∈ S, ArithmeticFunction.vonMangoldt k) - (N : ℝ) / q.totient| ≤
      C * (64*(A+2)^2*Real.exp 1) * N * Real.exp (-1 * Real.sqrt (Real.log N)) := by
    rw [neg_one_mul]
    exact hbase.trans (by linarith only [h])
  convert h' using 1
  congr 2
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext k
  simp [S]
