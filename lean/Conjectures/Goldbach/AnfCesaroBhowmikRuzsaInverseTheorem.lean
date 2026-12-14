import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

private lemma lambda_eq_vonMangoldt (m : ℕ)
    [Decidable (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime)] :
    (if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0) = ArithmeticFunction.vonMangoldt m := by
  by_cases hpp : IsPrimePow m
  · rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hk, rfl⟩ := hpp
    have hmin : (p ^ k).minFac = p := by
      have hdvd : (p ^ k).minFac ∣ p ^ k := Nat.minFac_dvd (p ^ k)
      have hne1 : p ^ k ≠ 1 := by
        have h2 : 2 ≤ p := hp.two_le
        have hpow : 2 ≤ p ^ k := le_trans h2 (Nat.le_self_pow (by omega) p)
        omega
      have hmp : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow hdvd
      exact (Nat.prime_dvd_prime_iff_eq hmp hp).mp hdvd_p
    have hk_le : k ≤ p ^ k := le_of_lt (Nat.lt_pow_self hp.one_lt)
    have hcond : ∃ j ∈ Finset.Icc 1 (p ^ k), (p ^ k).minFac ^ j = p ^ k ∧ (p ^ k).minFac.Prime :=
      ⟨k, Finset.mem_Icc.mpr ⟨hk, hk_le⟩, by rw [hmin], by rw [hmin]; exact hp⟩
    rw [if_pos hcond, hmin, ArithmeticFunction.vonMangoldt_apply_pow (by omega),
      ArithmeticFunction.vonMangoldt_apply_prime hp]
  · have hcond : ¬ ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime := by
      rintro ⟨k, hk, heq, hpr⟩
      have hkpos : 0 < k := (Finset.mem_Icc.mp hk).1
      apply hpp
      rw [isPrimePow_nat_iff]
      exact ⟨m.minFac, k, hpr, hkpos, heq⟩
    rw [if_neg hcond, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]

theorem Conjectures.Goldbach.AnfCesaroBhowmikRuzsaInverseTheorem : (by
  classical
  let Λ : ℕ → ℝ := fun m =>
    if ∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime then
      Real.log (m.minFac : ℝ)
    else 0
  let R : ℕ → ℝ := fun n =>
    (Finset.Icc 1 n).sum (fun a => Λ a * Λ (n - a))
  exact
    ∀ Θ : ℝ, (1 : ℝ) / 2 ≤ Θ → Θ < 1 →
      (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum R) - (X : ℝ) ^ 2 / 2| ≤ C * (X : ℝ) ^ (1 + Θ + ε)) →
      (∀ ε : ℝ, 0 < ε → ∃ C' : ℝ, 0 < C' ∧
        ∀ X : ℕ, 2 ≤ X →
          |((Finset.Icc 1 X).sum Λ) - (X : ℝ)| ≤ C' * (X : ℝ) ^ (Θ + ε))) := by
  dsimp only
  intro Θ hΘ_lo _ _ ε hε
  obtain ⟨C, hC, hprog⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  set K : ℝ := (2 / ε) * (2 : ℝ) ^ (ε / 2) with hK_def
  have hK_pos : 0 < K := by positivity
  refine ⟨C * K ^ 2, by positivity, ?_⟩
  intro X hX
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by linarith
  have h2X_pos : (0 : ℝ) < 2 * (X : ℝ) := by linarith
  have h2X_ge1 : (1 : ℝ) ≤ 2 * (X : ℝ) := by linarith
  have hbase := hprog 1 1 X (by norm_num) (by simp) hX
  simp only [Nat.cast_one, mul_one, Nat.totient_one, div_one] at hbase
  have hfilt : (Finset.range (X + 1)).filter (fun k => k % 1 = 1 % 1) = Finset.range (X + 1) :=
    Finset.filter_true_of_mem (fun k _ => by omega)
  rw [hfilt] at hbase
  have hsum_eq :
      (Finset.Icc 1 X).sum (fun m =>
        @ite _ (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime)
          (Classical.propDecidable _) (Real.log (m.minFac : ℝ)) 0) =
      (Finset.range (X + 1)).sum (fun k => ArithmeticFunction.vonMangoldt k) := by
    have hcongr :
        (Finset.Icc 1 X).sum (fun m =>
          @ite _ (∃ k ∈ Finset.Icc 1 m, m.minFac ^ k = m ∧ m.minFac.Prime)
            (Classical.propDecidable _) (Real.log (m.minFac : ℝ)) 0) =
        (Finset.Icc 1 X).sum (fun m => ArithmeticFunction.vonMangoldt m) := by
      refine Finset.sum_congr rfl ?_
      intro m _
      exact @lambda_eq_vonMangoldt m (Classical.propDecidable _)
    rw [hcongr]
    have hsplit : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0not : (0 : ℕ) ∉ Finset.Icc 1 X := by simp
    rw [hsplit, Finset.sum_insert h0not]
    simp
  rw [hsum_eq]
  have hlog_le : Real.log (2 * (X : ℝ)) ≤ K * (X : ℝ) ^ (ε / 2) := by
    have h1 : Real.log ((2 * (X : ℝ)) ^ (ε / 2)) ≤ (2 * (X : ℝ)) ^ (ε / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (by positivity)) (by linarith)
    rw [Real.log_rpow h2X_pos] at h1
    have h2 : Real.log (2 * (X : ℝ)) ≤ (2 / ε) * (2 * (X : ℝ)) ^ (ε / 2) := by
      have hmul := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / ε by positivity)
      have hsimp : (2 / ε) * (ε / 2 * Real.log (2 * (X : ℝ))) = Real.log (2 * (X : ℝ)) := by
        field_simp
      rwa [hsimp] at hmul
    rw [Real.mul_rpow (by norm_num) (le_of_lt hX_pos)] at h2
    calc Real.log (2 * (X : ℝ))
        ≤ (2 / ε) * ((2 : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2)) := h2
      _ = K * (X : ℝ) ^ (ε / 2) := by rw [hK_def]; ring
  have hlog_sq : (Real.log (2 * (X : ℝ))) ^ 2 ≤ K ^ 2 * (X : ℝ) ^ ε := by
    have hnn : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg h2X_ge1
    have hsq := mul_le_mul hlog_le hlog_le hnn (by positivity)
    have hpow : (X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2) = (X : ℝ) ^ ε := by
      rw [← Real.rpow_add hX_pos]
      congr 1
      ring
    calc (Real.log (2 * (X : ℝ))) ^ 2
        = Real.log (2 * (X : ℝ)) * Real.log (2 * (X : ℝ)) := sq _
      _ ≤ (K * (X : ℝ) ^ (ε / 2)) * (K * (X : ℝ) ^ (ε / 2)) := hsq
      _ = K ^ 2 * ((X : ℝ) ^ (ε / 2) * (X : ℝ) ^ (ε / 2)) := by ring
      _ = K ^ 2 * (X : ℝ) ^ ε := by rw [hpow]
  have hsqrt : Real.sqrt (X : ℝ) * (X : ℝ) ^ ε ≤ (X : ℝ) ^ (Θ + ε) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX_pos]
    exact Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
  calc |(Finset.range (X + 1)).sum (fun k => ArithmeticFunction.vonMangoldt k) - (X : ℝ)|
      ≤ C * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 := hbase
    _ ≤ C * Real.sqrt (X : ℝ) * (K ^ 2 * (X : ℝ) ^ ε) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
    _ = C * K ^ 2 * (Real.sqrt (X : ℝ) * (X : ℝ) ^ ε) := by ring
    _ ≤ C * K ^ 2 * (X : ℝ) ^ (Θ + ε) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
