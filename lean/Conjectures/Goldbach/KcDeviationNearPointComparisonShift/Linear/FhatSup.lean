import Mathlib
import Conjectures.Goldbach.KcDeviationNearPointComparisonShift.SourceComparison

/- Uses the original KcNpc majorant and the published P12 natural large sieve.
Original goldbach-frontier authors and contributors; Apache-2.0. -/
namespace KcNpcShift

open Finset KcNpc

noncomputable section

private theorem unitExp_eq_eK (x : ℝ) : Erdos12Proof.unitExp x = eK x := by
  unfold Erdos12Proof.unitExp eK
  congr 1
  push_cast
  ring

private theorem rational_grid_distance_of_lt {q i j : ℕ} (hq : 0 < q)
    (hij : i < j) (hj : j < q) (α : ℝ) :
    1 / (q : ℝ) ≤
      dist ((α - (i : ℝ) / q : ℝ) : UnitAddCircle)
        ((α - (j : ℝ) / q : ℝ) : UnitAddCircle) := by
  have hnot : ¬ q ∣ j - i :=
    Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hij) (by omega)
  have hs := Erdos12Proof.circle_norm_nat_fraction hq hnot
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  have he : (α - (i : ℝ) / q) - (α - (j : ℝ) / q) =
      ((j - i : ℕ) : ℝ) / q := by
    rw [Nat.cast_sub hij.le]
    ring
  rw [he]
  exact hs

theorem rational_grid_separation {q : ℕ} (hq : 0 < q) (α : ℝ) :
    ∀ i ∈ range q, ∀ j ∈ range q, i ≠ j →
      1 / (q : ℝ) ≤
        dist ((α - (i : ℝ) / q : ℝ) : UnitAddCircle)
          ((α - (j : ℝ) / q : ℝ) : UnitAddCircle) := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact rational_grid_distance_of_lt hq h (mem_range.mp hj) α
  · simpa only [dist_comm] using
      rational_grid_distance_of_lt hq h (mem_range.mp hi) α

theorem Kexp_grid_square_bound (q a0 b0 : ℕ) (hq : 0 < q) (ha0 : 1 ≤ a0) (α : ℝ) :
    (∑ a ∈ range q, ‖Kexp a0 b0 (α - (a : ℝ) / q)‖ ^ 2) ≤
      AnalyticNumberTheory.LargeSieve.largeSieveBound b0 (1 / (q : ℝ)) *
        ((Icc a0 b0).card : ℝ) := by
  have hs := Erdos12Proof.natural_large_sieve (range q)
    (fun a => α - (a : ℝ) / q) (1 / (q : ℝ))
    (by positivity) (rational_grid_separation hq α) (Icc a0 b0) b0
    (fun n hn => ⟨ha0.trans (mem_Icc.mp hn).1, (mem_Icc.mp hn).2⟩)
  simpa only [Kexp, unitExp_eq_eK] using hs

theorem largeSieveBound_rational_le (N q : ℕ) (hq : 0 < q) :
    AnalyticNumberTheory.LargeSieve.largeSieveBound N (1 / (q : ℝ)) ≤
      (N : ℝ) + 16 * (q : ℝ) ^ 2 := by
  have hqR : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hq1 : 1 ≤ (q : ℝ) := Nat.one_le_cast.mpr hq
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2p : 0 < Real.log 2 := by linarith
  have hlog : Real.log (q : ℝ) ≤ (q : ℝ) :=
    (Real.log_le_sub_one_of_pos hqR).trans (by linarith)
  have hc : Nat.ceil (Real.log (1 / (1 / (q : ℝ))) / Real.log 2) ≤ 2 * q := by
    apply Nat.ceil_le.mpr
    rw [one_div_one_div]
    push_cast
    apply (div_le_iff₀ hl2p).mpr
    nlinarith only [hlog, mul_le_mul_of_nonneg_left hl2 hqR.le]
  have hcR : (Nat.ceil (Real.log (1 / (1 / (q : ℝ))) / Real.log 2) : ℝ) ≤ 2 * (q : ℝ) := by
    exact_mod_cast hc
  unfold AnalyticNumberTheory.LargeSieve.largeSieveBound
  simp only [div_eq_mul_inv, one_mul, inv_inv] at hcR ⊢
  nlinarith only [hcR, hq1, mul_nonneg hqR.le (sub_nonneg.mpr hcR),
    mul_nonneg hqR.le (sub_nonneg.mpr hq1)]

theorem Kexp_grid_square_le_h {h : ℝ} {q a0 b0 : ℕ}
    (hq : 0 < q) (ha0 : 1 ≤ a0) (hb0 : (b0 : ℝ) ≤ h)
    (hq2 : (q : ℝ) ^ 2 ≤ h / 2) (α : ℝ) :
    (∑ a ∈ range q, ‖Kexp a0 b0 (α - (a : ℝ) / q)‖ ^ 2) ≤ 9 * h ^ 2 := by
  have hh : 0 ≤ h := (Nat.cast_nonneg b0).trans hb0
  have hc : ((Icc a0 b0).card : ℝ) ≤ h := by
    rw [Nat.card_Icc]
    have hn : b0 + 1 - a0 ≤ b0 := by omega
    exact (Nat.cast_le.mpr hn).trans hb0
  have hB : AnalyticNumberTheory.LargeSieve.largeSieveBound b0 (1 / (q : ℝ)) ≤ 9 * h := by
    have hb := largeSieveBound_rational_le b0 q hq
    linarith
  have hs := Kexp_grid_square_bound q a0 b0 hq ha0 α
  apply hs.trans
  have hm := mul_le_mul hB hc (Nat.cast_nonneg _) (by positivity : 0 ≤ 9 * h)
  nlinarith only [hm]

set_option maxHeartbeats 4000000 in
theorem fhat_uniform_square_bound :
    ∃ C h0 : ℝ, 0 < C ∧ 0 < h0 ∧ ∀ (h z : ℝ) (a0 b0 : ℕ) (α : ℝ),
      h0 ≤ h → 2 ≤ z → (Vz z : ℝ) ≤ Real.log h →
      1 ≤ a0 → b0 ≤ Nat.floor h → ‖fhat z a0 b0 α‖ ^ 2 ≤ C * h ^ 2 / z := by
  obtain ⟨CQ, hCQ, hQsum⟩ := qset_sum
  obtain ⟨hf0, hhf0, hF⟩ := fhat_bound
  obtain ⟨hq0, hhq0, hqcut⟩ := sieve_qcut
  refine ⟨18 * CQ + 6, max hf0 (max hq0 4), by positivity, ?_, ?_⟩
  · exact hhf0.trans_le (le_max_left _ _)
  intro h z a0 b0 α hh hz hVz ha0 hb0
  have hhF : hf0 ≤ h := (le_max_left _ _).trans hh
  have hhQ : hq0 ≤ h := (le_max_left _ _).trans ((le_max_right _ _).trans hh)
  have hh4 : 4 ≤ h := (le_max_right _ _).trans ((le_max_right _ _).trans hh)
  have hhp : 0 < h := by linarith
  have hzp : 0 < z := by linarith
  have hL : 1 ≤ Real.log h := by
    have he : Real.exp 1 ≤ h := by linarith [Real.exp_one_lt_d9]
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he
  have hzl : z ≤ 3 * Real.log h := by
    have h := z_le_V z hz
    linarith
  have hbR : (b0 : ℝ) ≤ h := (Nat.cast_le.mpr hb0).trans (Nat.floor_le hhp.le)
  have hQ2 := hqcut h hhQ
  have hsum : (∑ q ∈ Qset z (Qcut h), ∑ a ∈ range q,
      ‖Kexp a0 b0 (α - (a : ℝ) / q)‖ ^ 2 / (Nat.totient q : ℝ) ^ 2) ≤
      9 * h ^ 2 * (CQ / z) := by
    calc
      _ ≤ ∑ q ∈ Qset z (Qcut h), 9 * h ^ 2 * ((q : ℝ) / (Nat.totient q : ℝ) ^ 3) := by
        refine sum_le_sum fun q hq => ?_
        have hqm := mem_filter.mp hq
        have hqi := mem_Icc.mp hqm.1
        have hqp : 0 < q := hqi.1
        have hφ : 0 < (Nat.totient q : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr hqp)
        have hφq : (Nat.totient q : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr (Nat.totient_le q)
        have hqR : (q : ℝ) ≤ (Qcut h : ℝ) := Nat.cast_le.mpr hqi.2
        have hqq : (q : ℝ) ^ 2 ≤ h / 2 :=
          (pow_le_pow_left₀ (Nat.cast_nonneg q) hqR 2).trans hQ2
        have hs := Kexp_grid_square_le_h hqp ha0 hbR hqq α
        rw [← sum_div]
        calc
          _ ≤ (9 * h ^ 2) / (Nat.totient q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hs (sq_nonneg _)
          _ = (9 * h ^ 2) * (Nat.totient q : ℝ) / (Nat.totient q : ℝ) ^ 3 := by
            field_simp [hφ.ne']
            <;> ring
          _ ≤ (9 * h ^ 2) * (q : ℝ) / (Nat.totient q : ℝ) ^ 3 :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hφq (by positivity)) (by positivity)
          _ = _ := by ring
      _ = 9 * h ^ 2 * (∑ q ∈ Qset z (Qcut h), (q : ℝ) / (Nat.totient q : ℝ) ^ 3) :=
        (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hQsum z (Qcut h) hz) (by positivity)
  have hlog4 : Real.log h ≤ Real.log h ^ 4 := by
    simpa only [pow_one] using pow_le_pow_right₀ hL (show 1 ≤ 4 by omega)
  have hz4 : z ≤ 3 * Real.log h ^ 4 := by linarith
  have he : 2 * (h / Real.log h ^ 2) ^ 2 ≤ 6 * h ^ 2 / z := by
    have hlp : 0 < Real.log h := by linarith
    rw [div_pow]
    have hpow : (Real.log h ^ 2) ^ 2 = Real.log h ^ 4 := by ring
    rw [hpow]
    apply (le_div_iff₀ hzp).mpr
    apply (mul_le_mul_iff_right₀ (pow_pos hlp 4)).mp
    have hm := mul_le_mul_of_nonneg_left hz4 (show 0 ≤ 2 * h ^ 2 by positivity)
    have hcancel : Real.log h ^ 4 * (2 * (h ^ 2 / Real.log h ^ 4) * z) =
        2 * h ^ 2 * z := by
      field_simp [hlp.ne']
    rw [hcancel]
    nlinarith only [hm]
  have hs := hF h z a0 b0 α hhF hz hVz ha0 hb0
  have htotal := add_le_add (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)) he
  exact hs.trans (htotal.trans_eq (by ring))

end
end KcNpcShift
