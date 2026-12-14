import Conjectures.Erdos.P1201

namespace MrtShortVariance

open Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical

noncomputable section

def positiveShiftCount (S : Finset ℕ) (d : ℕ) : ℕ :=
  (S.filter (fun n => n + d ∈ S)).card

private theorem sum_shift_kernel (S : Finset ℕ) {M : ℕ} (hS : ∀ n ∈ S, n ≤ M) (K : ℕ → ℝ) :
    (∑ m ∈ S, ∑ n ∈ S, K (max (n - m) (m - n))) =
      (S.card : ℝ) * K 0 + 2 * ∑ d ∈ Ioc 0 M, K d * (positiveShiftCount S d : ℝ) := by
  let F := fun (m n : ℕ) => if m < n then K (n - m) else 0
  have hF (m : ℕ) : (∑ n ∈ S, F m n) =
      ∑ d ∈ Ioc 0 M, (if m + d ∈ S then K d else 0) := by
    unfold F
    rw [← sum_filter, ← sum_filter]
    apply sum_bij (fun n _ => n - m)
    · intro n hn
      obtain ⟨hnS, hmn⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.sub_pos_of_lt hmn, (Nat.sub_le _ _).trans (hS n hnS)⟩,
        by rwa [Nat.add_sub_of_le hmn.le]⟩
    · intro n hn n' hn' he
      have := (mem_filter.mp hn).2
      have := (mem_filter.mp hn').2
      omega
    · intro d hd
      obtain ⟨hdI, hdS⟩ := mem_filter.mp hd
      refine ⟨m + d, mem_filter.mpr ⟨hdS, by have := (mem_Ioc.mp hdI).1; omega⟩, by omega⟩
    · intro n _
      rfl
  have hFsum : (∑ m ∈ S, ∑ n ∈ S, F m n) =
      ∑ d ∈ Ioc 0 M, K d * (positiveShiftCount S d : ℝ) := by
    simp_rw [hF]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    rfl
  have he (m n : ℕ) : K (max (n - m) (m - n)) =
      (if n = m then K 0 else 0) + F m n + F n m := by
    rcases lt_trichotomy m n with h | rfl | h
    · simp [F, h, h.ne', h.not_gt, Nat.sub_eq_zero_of_le h.le]
    · simp [F]
    · simp [F, h, h.ne, h.not_gt, Nat.sub_eq_zero_of_le h.le]
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (s := S) (t := S) (f := fun m n => F n m), hFsum]
  simp [two_mul, add_assoc]

private theorem log_gap_lower {m n N : ℕ} (hm : 0 < m) (hmn : m ≤ n) (hn : n ≤ 2 * N) :
    ((n - m : ℕ) : ℝ) / (2 * (N : ℝ)) ≤ Real.log (n : ℝ) - Real.log (m : ℝ) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hn₀ : (0 : ℝ) < n := by exact_mod_cast hm.trans_le hmn
  have hNn : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hn₀ hm₀)
  rw [inv_div, Real.log_div hn₀.ne' hm₀.ne'] at hlog
  have he : 1 - (m : ℝ) / n = ((n - m : ℕ) : ℝ) / n := by
    rw [Nat.cast_sub hmn, sub_div, div_self hn₀.ne']
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hn₀ hNn).trans (he ▸ hlog)

private def shiftWeight (R : ℝ) (d : ℕ) : ℝ :=
  1 / (1 + ((d : ℝ) / R) ^ 2)

private theorem shiftWeight_nonneg (R : ℝ) (d : ℕ) : 0 ≤ shiftWeight R d := by
  unfold shiftWeight
  positivity

private theorem shiftWeight_le_one (R : ℝ) (d : ℕ) : shiftWeight R d ≤ 1 := by
  unfold shiftWeight
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

private theorem shiftWeight_tail {R : ℝ} (hR : 0 < R) {D M : ℕ} (hD : 0 < D) :
    (∑ d ∈ Ioc D M, shiftWeight R d) ≤ R ^ 2 / (D : ℝ) := by
  by_cases hDM : D ≤ M
  · have hD₀ : 0 < (D : ℝ) := by exact_mod_cast hD
    calc
      _ ≤ ∑ d ∈ Ioc D M, R ^ 2 * ((d : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro d hd
        have hd₀ : 0 < (d : ℝ) := by exact_mod_cast hD.trans (mem_Ioc.mp hd).1
        unfold shiftWeight
        calc
          _ ≤ 1 / ((d : ℝ) / R) ^ 2 :=
            div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos (div_pos hd₀ hR))
              (le_add_of_nonneg_left zero_le_one)
          _ = _ := by rw [div_pow, one_div, inv_div, div_eq_mul_inv]
      _ ≤ R ^ 2 * ((D : ℝ)⁻¹ - (M : ℝ)⁻¹) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_Ioc_inv_sq_le_sub hD.ne' hDM) (sq_nonneg _)
      _ ≤ _ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (sq_nonneg _)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hDM), sum_empty]
    positivity

private theorem shiftWeight_mass {R : ℝ} (hR : 0 < R) (M : ℕ) :
    (∑ d ∈ Ioc 0 M, shiftWeight R d) ≤ 2 * R + 1 := by
  let D := ⌈R⌉₊
  have hDlo : R ≤ (D : ℝ) := Nat.le_ceil _
  have hD : 0 < D := Nat.cast_pos.mp (hR.trans_le hDlo)
  have hDhi : (D : ℝ) < R + 1 := Nat.ceil_lt_add_one hR.le
  have hpos : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  let V := max D M
  calc
    _ ≤ ∑ d ∈ Ioc 0 V, shiftWeight R d :=
      sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (le_max_right _ _))
        (fun d _ _ => shiftWeight_nonneg R d)
    _ = (∑ d ∈ Ioc 0 D, shiftWeight R d) + ∑ d ∈ Ioc D V, shiftWeight R d :=
      (sum_Ioc_consecutive _ (Nat.zero_le _) (le_max_left _ _)).symm
    _ ≤ (D : ℝ) + R ^ 2 / D := by
      apply add_le_add _ (shiftWeight_tail hR hD)
      calc
        _ ≤ ∑ _d ∈ Ioc 0 D, (1 : ℝ) := sum_le_sum (fun d _ => shiftWeight_le_one R d)
        _ = _ := by simp
    _ ≤ _ := by
      have hh : R ^ 2 / (D : ℝ) ≤ R := (div_le_iff₀ hpos).mpr
        (by simpa only [sq] using mul_le_mul_of_nonneg_left hDlo hR.le)
      linarith

private theorem weighted_shift_count_le (S : Finset ℕ) {N D : ℕ} (hD : 0 < D)
    (hS : S ⊆ Ioc N (2 * N)) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hpair : ∀ d : ℕ, 0 < d → d ≤ D → (positiveShiftCount S d : ℝ) ≤ (N : ℝ) * ρ) :
    (∑ d ∈ Ioc 0 (2 * N), shiftWeight R d * (positiveShiftCount S d : ℝ)) ≤
      (2 * R + 1) * ((N : ℝ) * ρ) + (N : ℝ) * (R ^ 2 / D) := by
  let W := fun d => shiftWeight R d * (positiveShiftCount S d : ℝ)
  let M := max D (2 * N)
  have hSn : S.card ≤ N := by
    have hh := card_le_card hS
    rw [Nat.card_Ioc] at hh
    omega
  have hdiag (d : ℕ) : (positiveShiftCount S d : ℝ) ≤ N := by
    exact_mod_cast (card_filter_le _ _).trans hSn
  change (∑ d ∈ Ioc 0 (2 * N), W d) ≤ _
  calc
    _ ≤ ∑ d ∈ Ioc 0 M, W d := sum_le_sum_of_subset_of_nonneg
      (Ioc_subset_Ioc_right (le_max_right _ _))
      (fun d _ _ => mul_nonneg (shiftWeight_nonneg R d) (Nat.cast_nonneg _))
    _ = (∑ d ∈ Ioc 0 D, W d) + ∑ d ∈ Ioc D M, W d :=
      (sum_Ioc_consecutive W (Nat.zero_le _) (le_max_left _ _)).symm
    _ ≤ _ := by
      apply add_le_add
      · calc
          _ ≤ ∑ d ∈ Ioc 0 D, shiftWeight R d * ((N : ℝ) * ρ) := by
            apply sum_le_sum
            intro d hd
            exact mul_le_mul_of_nonneg_left (hpair d (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2)
              (shiftWeight_nonneg R d)
          _ ≤ _ := by
            rw [← sum_mul]
            exact mul_le_mul_of_nonneg_right (shiftWeight_mass hR D) (by positivity)
      · calc
          _ ≤ ∑ d ∈ Ioc D M, (N : ℝ) * shiftWeight R d := by
            apply sum_le_sum
            intro d _
            unfold W
            rw [mul_comm (N : ℝ)]
            exact mul_le_mul_of_nonneg_left (hdiag d) (shiftWeight_nonneg R d)
          _ ≤ _ := by
            rw [← mul_sum]
            exact mul_le_mul_of_nonneg_left (shiftWeight_tail hR hD) (by positivity)

private theorem pair_energy_above_lower_frequency (S : Finset ℕ) (a : ℕ → ℂ)
    {N D : ℕ} (hN : 0 < N) (hS : S ⊆ Ioc N (2 * N)) (ha : OneBounded a)
    {H T ρ : ℝ} (hH : 1 ≤ H) (hD : H ^ 2 ≤ (D : ℝ)) (hρ : 0 ≤ ρ)
    (hT : (N : ℝ) / H ≤ T) (hTN : T ≤ N)
    (hpair : ∀ d : ℕ, 0 < d → d ≤ D → (positiveShiftCount S d : ℝ) ≤ (N : ℝ) * ρ) :
    (∫ u in -T..T, ‖angularMellinPolynomial S a u‖ ^ 2) ≤
      20 * Real.exp 1 * ρ + 16 * Real.exp 1 / H + 2 * Real.exp 1 * T / N := by
  let R := 2 * (N : ℝ) / T
  let f := fun n => a n / (n : ℂ)
  let freq := fun n : ℕ => -Real.log (n : ℝ)
  have hH₀ : 0 < H := by linarith
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hT₀ : 0 < T := (div_pos hN₀ hH₀).trans_le hT
  have hD₀ : 0 < (D : ℝ) := (sq_pos_of_pos hH₀).trans_le hD
  have hR : 0 < R := by unfold R; positivity
  have hSn : (S.card : ℝ) ≤ N := by
    have hh := card_le_card hS
    rw [Nat.card_Ioc] at hh
    exact_mod_cast (show S.card ≤ N by omega)
  have hloc (n : ℕ) (hn : n ∈ S) : N < n ∧ n ≤ 2 * N := mem_Ioc.mp (hS hn)
  have hfreq (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      ((max (j - i) (i - j) : ℕ) : ℝ) / (2 * (N : ℝ)) ≤ |freq i - freq j| := by
    rcases le_total i j with hij | hij
    · rw [Nat.sub_eq_zero_of_le hij, max_eq_left (Nat.zero_le _)]
      exact (log_gap_lower (hN.trans (hloc i hi).1) hij (hloc j hj).2).trans
        (by unfold freq; rw [neg_sub_neg]; exact le_abs_self _)
    · rw [Nat.sub_eq_zero_of_le hij, zero_max, abs_sub_comm]
      exact (log_gap_lower (hN.trans (hloc j hj).1) hij (hloc i hi).2).trans
        (by unfold freq; rw [neg_sub_neg]; exact le_abs_self _)
  have hfun (n : ℕ) (hn : n ∈ S) : ‖f n‖ ≤ 1 / (N : ℝ) := by
    unfold f
    rw [norm_div, Complex.norm_natCast]
    exact (div_le_div_of_nonneg_right (ha n (hN.trans (hloc n hn).1)) (by positivity)).trans
      (one_div_le_one_div_of_le hN₀ (by exact_mod_cast (hloc n hn).1.le))
  have hpairSum := weighted_shift_count_le S (Nat.cast_pos.mp hD₀) hS hR hρ hpair
  have htotal := mrt_unweighted_mean_square_le S f freq hT₀
  change (∫ u in -T..T, ‖angularMellinPolynomial S a u‖ ^ 2) ≤ _ at htotal
  apply htotal.trans
  have hint := mrt_weighted_mean_square_le S f freq hT₀
  apply (mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le).trans
  have hs :
      (∑ i ∈ S, ∑ j ∈ S, ‖f i‖ * ‖f j‖ * (2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2))) ≤
        (2 * T / (N : ℝ) ^ 2) * ∑ i ∈ S, ∑ j ∈ S, shiftWeight R (max (j - i) (i - j)) := by
    simp only [mul_sum]
    apply sum_le_sum
    intro i hi
    apply sum_le_sum
    intro j hj
    let d := max (j - i) (i - j)
    have hgap := mul_le_mul_of_nonneg_left (hfreq i hi j hj) hT₀.le
    have he : (d : ℝ) / R = T * ((d : ℝ) / (2 * (N : ℝ))) := by unfold R; field_simp
    change T * ((d : ℝ) / (2 * (N : ℝ))) ≤ _ at hgap
    have hd : ((d : ℝ) / R) ^ 2 ≤ T ^ 2 * (freq i - freq j) ^ 2 := by
      rw [← he] at hgap
      simpa only [mul_pow, sq_abs] using pow_le_pow_left₀ (by positivity) hgap 2
    have hkl :
        2 * T / (1 + T ^ 2 * (freq i - freq j) ^ 2) ≤ 2 * T * shiftWeight R d := by
      rw [shiftWeight, mul_one_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (add_le_add le_rfl hd)
    have hk : 0 ≤ 2 * T * shiftWeight R d := mul_nonneg (by positivity) (shiftWeight_nonneg _ _)
    calc
      _ ≤ ((1 / (N : ℝ)) * (1 / (N : ℝ))) * (2 * T * shiftWeight R d) := by
        apply mul_le_mul (mul_le_mul (hfun i hi) (hfun j hj) (norm_nonneg _) (by positivity))
          hkl (by positivity) (by positivity)
      _ = _ := by change _ = 2 * T / (N : ℝ) ^ 2 * shiftWeight R d; ring
  apply (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans
  rw [sum_shift_kernel S (fun n hn => (hloc n hn).2), show shiftWeight R 0 = 1 by simp [shiftWeight],
    mul_one]
  have hT' : T / (N : ℝ) ≤ 1 := (div_le_one hN₀).mpr hTN
  have hT'' : (N : ℝ) / T ≤ H := (div_le_iff₀ hT₀).mpr
    (by simpa only [mul_comm T] using (div_le_iff₀ hH₀).mp hT)
  calc
    _ ≤ Real.exp 1 * (2 * T / (N : ℝ) ^ 2 * ((N : ℝ) +
        2 * ((2 * R + 1) * ((N : ℝ) * ρ) + (N : ℝ) * (R ^ 2 / D)))) := by
      gcongr
    _ = (16 * Real.exp 1 + 4 * Real.exp 1 * (T / (N : ℝ))) * ρ +
        16 * Real.exp 1 * ((N : ℝ) / T) / (D : ℝ) + 2 * Real.exp 1 * T / N := by
      unfold R
      field_simp
      ring
    _ ≤ _ := by
      have hh : ((N : ℝ) / T) / (D : ℝ) ≤ 1 / H := by
        apply (div_le_div_of_nonneg_right hT'' hD₀.le).trans
        apply (div_le_div_iff₀ hD₀ hH₀).mpr
        simpa only [sq, one_mul] using hD
      have h₁ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hT' (show 0 ≤ 4 * Real.exp 1 by positivity)) hρ
      have h₂ := mul_le_mul_of_nonneg_left hh (show 0 ≤ 16 * Real.exp 1 by positivity)
      linear_combination h₁ + h₂

theorem pair_count_mellin_energy (S : Finset ℕ) (a : ℕ → ℂ)
    {N D : ℕ} (hN : 0 < N) (hS : S ⊆ Ioc N (2 * N)) (ha : OneBounded a)
    {H T ρ : ℝ} (hH : 1 ≤ H) (hD : H ^ 2 ≤ (D : ℝ)) (hρ : 0 ≤ ρ)
    (hT : 0 ≤ T) (hTN : T ≤ N)
    (hpair : ∀ d : ℕ, 0 < d → d ≤ D → (positiveShiftCount S d : ℝ) ≤ (N : ℝ) * ρ) :
    (∫ u in -T..T, ‖angularMellinPolynomial S a u‖ ^ 2) ≤
      20 * Real.exp 1 * ρ + 18 * Real.exp 1 / H + 2 * Real.exp 1 * T / N := by
  let V := max T ((N : ℝ) / H)
  have hV : 0 ≤ V := hT.trans (le_max_left _ _)
  have hVN : V ≤ N := max_le hTN (div_le_self (Nat.cast_nonneg N) hH)
  have hTV : T ≤ V := le_max_left _ _
  have he := pair_energy_above_lower_frequency S a hN hS ha hH hD hρ (le_max_right T _) hVN hpair
  rw [intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
  apply (mrt_restricted_square_le_interval (angularMellinPolynomial_continuous S a) hV
      (Set.Ioc_subset_Ioc (by linarith : -V ≤ -T) hTV)).trans
  apply he.trans
  have hb : V ≤ T + (N : ℝ) / H := max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left hT)
  have hh := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hb (Nat.cast_nonneg N))
    (show 0 ≤ 2 * Real.exp 1 by positivity)
  have hcancel : ((N : ℝ) / H) / (N : ℝ) = 1 / H := by
    have hN₀ : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
  rw [add_div, hcancel] at hh
  linear_combination hh

end

end MrtShortVariance
