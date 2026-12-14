import Mathlib

theorem Conjectures.Goldbach.SynthB47ErdosKacWindowChebyshevConcentration : (letI := Classical.propDecidable;
∀ (N : ℕ) (L C_TK lam : ℝ),
  1 ≤ N → 0 < L → 0 < C_TK → 0 < lam →
  (Finset.sum (Finset.Icc 1 N) (fun n => ((n.primeFactors.card : ℝ) - L) ^ 2) ≤ C_TK * (N : ℝ) * L) →
  let tail : Finset ℕ := (Finset.Icc 1 N).filter (fun n => lam * Real.sqrt L ≤ |(n.primeFactors.card : ℝ) - L|);
  let central : Finset ℕ := (Finset.Icc 1 N).filter (fun n => |(n.primeFactors.card : ℝ) - L| < Real.sqrt (2 * C_TK) * Real.sqrt L);
  ((tail.card : ℝ) ≤ (C_TK / lam ^ 2) * (N : ℝ)) ∧
  ((N : ℝ) / 2 ≤ (central.card : ℝ))) := by
  intro N L C lam hN hL hC hlam hsum tail central
  have key : ∀ (S : Finset ℕ) (t : ℝ), 0 ≤ t → S ⊆ Finset.Icc 1 N →
      (∀ n ∈ S, t ≤ |(n.primeFactors.card : ℝ) - L|) → (S.card : ℝ) * t ^ 2 ≤ C * N * L := by
    intro S t ht hS hmem
    calc (S.card : ℝ) * t ^ 2 = ∑ n ∈ S, t ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S, ((n.primeFactors.card : ℝ) - L) ^ 2 := by
          apply Finset.sum_le_sum
          intro n hn
          have h0 : t ^ 2 ≤ |((n.primeFactors.card : ℝ) - L)| ^ 2 :=
            pow_le_pow_left₀ ht (hmem n hn) 2
          rw [sq_abs] at h0
          exact h0
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ((n.primeFactors.card : ℝ) - L) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => sq_nonneg _)
      _ ≤ C * N * L := hsum
  have hsL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL.le
  have hsC : Real.sqrt (2 * C) ^ 2 = 2 * C := Real.sq_sqrt (by linarith)
  constructor
  · have h := key tail (lam * Real.sqrt L) (by positivity) (Finset.filter_subset _ _)
      (fun n hn => (Finset.mem_filter.mp hn).2)
    rw [mul_pow, hsL] at h
    have hl2 : 0 < lam ^ 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    have h' : ((tail.card : ℝ) * lam ^ 2) * L ≤ (C * N) * L := by nlinarith
    exact le_of_mul_le_mul_right h' hL
  · have hsub : central ⊆ Finset.Icc 1 N := Finset.filter_subset _ _
    have h := key (Finset.Icc 1 N \ central) (Real.sqrt (2 * C) * Real.sqrt L) (by positivity)
      Finset.sdiff_subset
      (fun n hn => by
        rcases Finset.mem_sdiff.mp hn with ⟨h1, h2⟩
        by_contra hc
        exact h2 (Finset.mem_filter.mpr ⟨h1, lt_of_not_ge hc⟩))
    rw [mul_pow, hsL, hsC] at h
    have hcard := Finset.card_sdiff_add_card_eq_card hsub
    have hIcc : (Finset.Icc 1 N).card = N := by simp
    rw [hIcc] at hcard
    have hcard' : ((Finset.Icc 1 N \ central).card : ℝ) + (central.card : ℝ) = N := by
      exact_mod_cast hcard
    have h2 : ((Finset.Icc 1 N \ central).card : ℝ) * 2 * (C * L) ≤ (N : ℝ) * (C * L) := by
      nlinarith
    have hCL : 0 < C * L := mul_pos hC hL
    have h3 : ((Finset.Icc 1 N \ central).card : ℝ) * 2 ≤ N := le_of_mul_le_mul_right h2 hCL
    linarith
