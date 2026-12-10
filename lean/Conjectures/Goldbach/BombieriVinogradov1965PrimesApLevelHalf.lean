import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

private theorem icc_sum_eq_range_sum (N q a : ℕ)
    {inst1 : DecidablePred (fun n : ℕ => n % q = a % q)}
    {inst2 : DecidablePred (fun k : ℕ => k % q = a % q)} :
    Finset.sum (@Finset.filter ℕ (fun n : ℕ => n % q = a % q) inst1 (Finset.Icc 1 N))
      (fun n => ArithmeticFunction.vonMangoldt n) =
    Finset.sum (@Finset.filter ℕ (fun k : ℕ => k % q = a % q) inst2 (Finset.range (N + 1)))
      (fun k => ArithmeticFunction.vonMangoldt k) := by
  rw [Subsingleton.elim inst1 inferInstance, Subsingleton.elim inst2 inferInstance]
  have hdisj : (0 : ℕ) ∉ Finset.Icc 1 N := by
    simp only [Finset.mem_Icc]
    omega
  have hins : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
    ext k
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [Finset.sum_filter, Finset.sum_filter, hins, Finset.sum_insert hdisj]
  simp only [ArithmeticFunction.map_zero, ite_self, zero_add]

private theorem log_two_mul_sq_le {N q : ℕ} (hN : 3 ≤ N) (hq1 : 1 ≤ q) (hqN : (q : ℝ) ≤ (N : ℝ)) :
    (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2 ≤ 9 * (Real.log (N : ℝ)) ^ 2 := by
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
  have hpos : 0 < 2 * (q : ℝ) * (N : ℝ) := by positivity
  have hcube : 2 * (q : ℝ) * (N : ℝ) ≤ (N : ℝ) ^ (3 : ℕ) := by
    have h2 : 2 * (q : ℝ) ≤ 2 * (N : ℝ) := by linarith
    have hN2 : 2 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) := by nlinarith
    calc
      2 * (q : ℝ) * (N : ℝ) ≤ (2 * (N : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right h2 (by linarith)
      _ ≤ ((N : ℝ) * (N : ℝ)) * (N : ℝ) :=
        mul_le_mul_of_nonneg_right hN2 (by linarith)
      _ = (N : ℝ) ^ (3 : ℕ) := by ring
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (N : ℝ)) :=
    Real.log_nonneg (by nlinarith)
  have hlog_le : Real.log (2 * (q : ℝ) * (N : ℝ)) ≤ 3 * Real.log (N : ℝ) := by
    have h1 : Real.log (2 * (q : ℝ) * (N : ℝ)) ≤ Real.log ((N : ℝ) ^ (3 : ℕ)) :=
      Real.log_le_log hpos hcube
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  nlinarith

theorem Conjectures.Goldbach.BombieriVinogradov1965PrimesApLevelHalf : (letI := Classical.propDecidable;
∀ A : ℝ, 0 < A →
  ∃ B C : ℝ, 0 < B ∧ 0 < C ∧
    ∀ N : ℕ, 3 ≤ N →
      ∀ a_choice : ℕ → ℕ, (∀ q : ℕ, 1 ≤ q → Nat.Coprime (a_choice q) q) →
        Finset.sum
          (Finset.Icc 1 (Nat.floor (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ B)))
          (fun q : ℕ =>
            |(Finset.sum ((Finset.Icc 1 N).filter (fun n : ℕ => n % q = a_choice q % q))
                (fun n => ArithmeticFunction.vonMangoldt n)) -
              ((N : ℝ) / (Nat.totient q : ℝ))|) ≤
          C * (N : ℝ) / (Real.log (N : ℝ)) ^ A) := by
  classical
  obtain ⟨C₀, hC₀, hGRH⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  intro A hA
  refine ⟨A + 2, 9 * C₀, by linarith, by positivity, ?_⟩
  intro N hN a_choice ha
  have hNR : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hL1 : (1 : ℝ) ≤ Real.log (N : ℝ) := by
    have he : Real.exp 1 ≤ (N : ℝ) := by linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hL_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le zero_lt_one hL1
  let Q : ℕ := Nat.floor (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 2))
  refine le_trans (Finset.sum_le_sum (fun q hq => ?_) :
      _ ≤ Finset.sum (Finset.Icc 1 Q)
        (fun _ : ℕ => 9 * C₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)) ?_
  · obtain ⟨hq1, hqQ⟩ := Finset.mem_Icc.mp hq
    have hLB1 : (1 : ℝ) ≤ (Real.log (N : ℝ)) ^ (A + 2) :=
      Real.one_le_rpow hL1 (by linarith)
    have hq_le_sqrt : (q : ℝ) ≤ Real.sqrt (N : ℝ) := by
      have h1 : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
      have h2 : (Q : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 2) :=
        Nat.floor_le (by positivity)
      have h3 : Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 2) ≤ Real.sqrt (N : ℝ) :=
        div_le_self (Real.sqrt_nonneg _) hLB1
      exact le_trans h1 (le_trans h2 h3)
    have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      calc
        Real.sqrt (N : ℝ) ≤ Real.sqrt ((N : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = (N : ℝ) := Real.sqrt_sq hN_nn
    have hqN : (q : ℝ) ≤ (N : ℝ) := le_trans hq_le_sqrt hsqrt_le_N
    have h0 := hGRH q (a_choice q) N (by omega) (ha q hq1) (by omega)
    have hlog := log_two_mul_sq_le hN hq1 hqN
    have hCsqrt : 0 ≤ C₀ * Real.sqrt (N : ℝ) := by positivity
    refine le_trans (le_of_eq_of_le
      (congrArg (fun s : ℝ => |s - ((N : ℝ) / (Nat.totient q : ℝ))|)
        (icc_sum_eq_range_sum N q (a_choice q))) h0) ?_
    calc
      C₀ * Real.sqrt (N : ℝ) * (Real.log (2 * (q : ℝ) * (N : ℝ))) ^ 2
        ≤ C₀ * Real.sqrt (N : ℝ) * (9 * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left hlog hCsqrt
      _ = 9 * C₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2 := by ring
  · have hcard : ((Finset.Icc 1 Q).card : ℝ) ≤ Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 2) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact Nat.floor_le (by positivity)
    have hpow : (Real.log (N : ℝ)) ^ (A + 2) = (Real.log (N : ℝ)) ^ A * (Real.log (N : ℝ)) ^ 2 := by
      rw [Real.rpow_add hL_pos, Real.rpow_ofNat]
    have hL2_ne : (Real.log (N : ℝ)) ^ 2 ≠ 0 := pow_ne_zero 2 hL_pos.ne'
    calc
      Finset.sum (Finset.Icc 1 Q)
          (fun _ : ℕ => 9 * C₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2)
        = ((Finset.Icc 1 Q).card : ℝ) * (9 * C₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt (N : ℝ) / (Real.log (N : ℝ)) ^ (A + 2)) *
            (9 * C₀ * Real.sqrt (N : ℝ) * (Real.log (N : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (9 * C₀ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ)) / (Real.log (N : ℝ)) ^ A) *
            ((Real.log (N : ℝ)) ^ 2 / (Real.log (N : ℝ)) ^ 2) := by
          rw [hpow, div_mul_eq_div_div]
          ring
      _ = 9 * C₀ * (N : ℝ) / (Real.log (N : ℝ)) ^ A := by
          rw [div_self hL2_ne, mul_one, Real.mul_self_sqrt hN_nn]
