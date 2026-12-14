import Mathlib

open Finset Real

namespace HarmonicDivisorMoment

noncomputable def tau (k : ℕ) : ℝ := (k.divisors.card : ℝ)

theorem tau_nonneg (n : ℕ) : 0 ≤ tau n := Nat.cast_nonneg _

theorem tau_mul_le (a b : ℕ) : tau (a * b) ≤ tau a * tau b := by
  unfold tau
  rw [Nat.divisors_mul]
  exact_mod_cast Finset.card_mul_le

theorem harmonic_le_one_add_log (N : ℕ) :
    ∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (max 1 (N : ℝ)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · simp
    · have hN1 : 1 ≤ N + 1 := by omega
      have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast hN1
      have hN2pos : (0 : ℝ) < (N + 2 : ℕ) := by positivity
      have hset : Icc 1 (N + 2) = insert (N + 2) (Icc 1 (N + 1)) := by
        ext x; simp only [mem_Icc, mem_insert]; omega
      have hnot : N + 2 ∉ Icc 1 (N + 1) := by simp
      rw [hset, Finset.sum_insert hnot]
      have hmax1 : max (1 : ℝ) ((N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast hN1)
      have hmax2 : max (1 : ℝ) ((N + 2 : ℕ) : ℝ) = ((N + 2 : ℕ) : ℝ) :=
        max_eq_right (by exact_mod_cast (show 1 ≤ N + 2 by omega))
      rw [hmax1] at ih
      rw [hmax2]
      have hlog_step : (1 : ℝ) / ((N + 2 : ℕ) : ℝ) ≤
          Real.log ((N + 2 : ℕ) : ℝ) - Real.log ((N + 1 : ℕ) : ℝ) := by
        rw [← Real.log_div hN2pos.ne' hNpos.ne']
        have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hN2pos hNpos)
        have h2 : 1 - (((N + 2 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))⁻¹ =
            1 / ((N + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith

theorem sum_dvd_Icc_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), f (d * k) := by
  have h1 : ∑ n ∈ Icc 1 N, tau n * f n =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then f n else 0 := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hnpos : 0 < n := by simp only [mem_Icc] at hn; omega
    have hNle : n ≤ N := (mem_Icc.1 hn).2
    have hsub : n.divisors = (Icc 1 N).filter (fun d => d ∣ n) := by
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Icc, hnpos.ne', and_true, ne_eq,
        not_false_eq_true]
      exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd hnpos, (Nat.le_of_dvd hnpos hd).trans hNle⟩, hd⟩,
        fun h => h.2⟩
    rw [← Finset.sum_filter, ← hsub, Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdpos : 0 < d := by simp only [mem_Icc] at hd; omega
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_Icc] at hn ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hdpos, Nat.div_le_div_right hn.1.2⟩
  · intro n₁ hn₁ n₂ hn₂ heq
    simp only [mem_filter] at hn₁ hn₂
    rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
  · intro k hk
    simp only [mem_Icc] at hk
    refine ⟨d * k, ?_, Nat.mul_div_cancel_left k hdpos⟩
    simp only [mem_filter, mem_Icc]
    refine ⟨⟨Nat.mul_pos hdpos hk.1, ?_⟩, dvd_mul_right d k⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hdpos).1 hk.2
  · intro n hn
    simp only [mem_filter] at hn
    rw [Nat.mul_div_cancel' hn.2]

theorem sum_tau_pow_div_le (r N : ℕ) :
    ∑ n ∈ Icc 1 N, tau n ^ r / (n : ℝ) ≤ (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r) := by
  induction r generalizing N with
  | zero =>
    simpa only [pow_zero, pow_one] using harmonic_le_one_add_log N
  | succ r ih =>
    have hsplit : ∑ n ∈ Icc 1 N, tau n ^ (r + 1) / (n : ℝ) =
        ∑ n ∈ Icc 1 N, tau n * (tau n ^ r / (n : ℝ)) :=
      Finset.sum_congr rfl fun n _ => by ring
    rw [hsplit, sum_dvd_Icc_eq N (fun n => tau n ^ r / (n : ℝ))]
    calc ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N / d), tau (d * k) ^ r / ((d * k : ℕ) : ℝ)
        ≤ ∑ d ∈ Icc 1 N, (tau d ^ r / (d : ℝ)) * ∑ k ∈ Icc 1 N, tau k ^ r / (k : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          rw [Finset.mul_sum]
          have hsub : Icc 1 (N / d) ⊆ Icc 1 N := Finset.Icc_subset_Icc_right (Nat.div_le_self N d)
          refine le_trans (Finset.sum_le_sum fun k _ => ?_)
            (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
              mul_nonneg (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
                (div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _)))
          have hτ : tau (d * k) ^ r ≤ tau d ^ r * tau k ^ r := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (tau_nonneg _) (tau_mul_le d k) r
          rw [Nat.cast_mul, show tau d ^ r / (d : ℝ) * (tau k ^ r / (k : ℝ)) =
            (tau d ^ r * tau k ^ r) / ((d : ℝ) * (k : ℝ)) by ring]
          exact div_le_div_of_nonneg_right hτ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = (∑ d ∈ Icc 1 N, tau d ^ r / (d : ℝ)) ^ 2 := by rw [← Finset.sum_mul, sq]
      _ ≤ ((1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r)) ^ 2 :=
          pow_le_pow_left₀
            (Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (tau_nonneg _) _) (Nat.cast_nonneg _))
            (ih N) 2
      _ = (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ (r + 1)) := by rw [← pow_mul, pow_succ]

end HarmonicDivisorMoment

theorem Conjectures.Goldbach.PortHarmonicDivisorMoment : (by
  classical
  exact
    ∀ r N : ℕ,
      (∑ n ∈ Finset.Icc 1 N, (n.divisors.card : ℝ)^r / (n : ℝ)) ≤
        (1 + Real.log (max 1 (N : ℝ))) ^ (2 ^ r : ℕ)) := by
  intro r N
  exact HarmonicDivisorMoment.sum_tau_pow_div_le r N
