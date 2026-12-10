import Conjectures.Goldbach.KcDeviationPrescribedWindowPrimeSize.LowArcs

open Complex Real MeasureTheory Set Filter Finset
open SingleN2sMain SingleN2sSelberg
open scoped BigOperators

noncomputable section

namespace KcPWPS

-- =========================================================================
-- Section 5: Prime-power removal, prime count in (Y, 2Y], and duality
-- =========================================================================

lemma prime_power_window_diff {X n : ℕ} (hnX : X ≤ n) (hn2 : 2 ≤ n) (C_pp : ℝ)
    (hCpp : ∀ N : ℕ, ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ Nat.Prime k),
      ArithmeticFunction.vonMangoldt k ≤ C_pp * Real.sqrt (N : ℝ)) :
    (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
        ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (n - p)) -
      (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
        (if Nat.Prime p then Real.log (p : ℝ) else 0) *
        (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0)) ≤
      2 * C_pp * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rw [← Finset.sum_sub_distrib]
  let wP (k : ℕ) : ℝ := if Nat.Prime k then Real.log (k : ℝ) else 0
  have hterm : ∀ p ∈ Finset.Icc 1 X,
      tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (n - p) -
        tentW ((p : ℝ) / (X : ℝ)) * wP p * wP (n - p) ≤
      ((if ¬ Nat.Prime p then ArithmeticFunction.vonMangoldt p else 0) +
       (if ¬ Nat.Prime (n - p) then ArithmeticFunction.vonMangoldt (n - p) else 0)) * Real.log (n : ℝ) := by
    intro p hp
    have hpI := Finset.mem_Icc.mp hp
    have htw1 : tentW ((p : ℝ) / (X : ℝ)) ≤ 1 := tentW_le_one _
    have htw0 : 0 ≤ tentW ((p : ℝ) / (X : ℝ)) := tentW_nonneg _
    have hLp : ArithmeticFunction.vonMangoldt p ≤ Real.log (n : ℝ) :=
      (ArithmeticFunction.vonMangoldt_le_log (n := p)).trans
        (Real.log_le_log (by exact_mod_cast hpI.1) (by exact_mod_cast (hpI.2.trans hnX)))
    have hLq : ArithmeticFunction.vonMangoldt (n - p) ≤ Real.log (n : ℝ) := by
      by_cases h0 : n - p = 0
      · rw [h0, ArithmeticFunction.map_zero]; exact hlogn_nn
      · exact (ArithmeticFunction.vonMangoldt_le_log (n := n - p)).trans
          (Real.log_le_log (by exact_mod_cast (Nat.pos_of_ne_zero h0)) (by exact_mod_cast Nat.sub_le n p))
    by_cases hpp : Nat.Prime p
    · by_cases hpq : Nat.Prime (n - p)
      · have h1 : ArithmeticFunction.vonMangoldt p = wP p := by
          dsimp only [wP]; rw [if_pos hpp, ArithmeticFunction.vonMangoldt_apply_prime hpp]
        have h2 : ArithmeticFunction.vonMangoldt (n - p) = wP (n - p) := by
          dsimp only [wP]; rw [if_pos hpq, ArithmeticFunction.vonMangoldt_apply_prime hpq]
        rw [h1, h2, sub_self, if_neg (not_not.mpr hpp), if_neg (not_not.mpr hpq)]; simp
      · have h2 : wP (n - p) = 0 := by dsimp only [wP]; rw [if_neg hpq]
        rw [h2, mul_zero, sub_zero, if_neg (not_not.mpr hpp), if_pos hpq, zero_add]
        have h1 : tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p ≤ Real.log (n : ℝ) :=
          (mul_le_mul_of_nonneg_right htw1 ArithmeticFunction.vonMangoldt_nonneg).trans ((one_mul _).trans_le hLp)
        calc tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (n - p)
            ≤ Real.log (n : ℝ) * ArithmeticFunction.vonMangoldt (n - p) :=
              mul_le_mul_of_nonneg_right h1 ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt (n - p) * Real.log (n : ℝ) := mul_comm _ _
    · have h1 : wP p = 0 := by dsimp only [wP]; rw [if_neg hpp]
      rw [h1, mul_zero, zero_mul, sub_zero, if_pos hpp]
      have hnonneg : 0 ≤ if ¬ Nat.Prime (n - p) then ArithmeticFunction.vonMangoldt (n - p) else 0 := by
        by_cases hpq : Nat.Prime (n - p) <;> simp [hpq, ArithmeticFunction.vonMangoldt_nonneg]
      have h2 : tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p ≤ ArithmeticFunction.vonMangoldt p :=
        (mul_le_mul_of_nonneg_right htw1 ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)
      calc tentW ((p : ℝ) / (X : ℝ)) * ArithmeticFunction.vonMangoldt p * ArithmeticFunction.vonMangoldt (n - p)
          ≤ ArithmeticFunction.vonMangoldt p * Real.log (n : ℝ) :=
            mul_le_mul h2 hLq ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
        _ ≤ (ArithmeticFunction.vonMangoldt p + (if ¬ Nat.Prime (n - p) then ArithmeticFunction.vonMangoldt (n - p) else 0)) *
              Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hlogn_nn
  have hsum1 := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at hsum1
  have hS1 : (∑ p ∈ Finset.Icc 1 X, if ¬ Nat.Prime p then ArithmeticFunction.vonMangoldt p else 0) ≤
      C_pp * Real.sqrt (n : ℝ) := by
    rw [← Finset.sum_filter]
    have hsub : (Finset.Icc 1 X).filter (fun p => ¬ Nat.Prime p) ⊆
        (Finset.Icc 1 n).filter (fun p => ¬ Nat.Prime p) :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnX)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg).trans (hCpp n)
  have hS2 : (∑ p ∈ Finset.Icc 1 X, if ¬ Nat.Prime (n - p) then ArithmeticFunction.vonMangoldt (n - p) else 0) ≤
      C_pp * Real.sqrt (n : ℝ) := by
    rw [← Finset.sum_filter]
    have hinj : ∑ p ∈ (Finset.Icc 1 X).filter (fun p => ¬ Nat.Prime (n - p)), ArithmeticFunction.vonMangoldt (n - p) =
        ∑ q ∈ ((Finset.Icc 1 X).filter (fun p => ¬ Nat.Prime (n - p))).image (fun p => n - p),
          ArithmeticFunction.vonMangoldt q := by
      symm; refine Finset.sum_image fun a ha b hb hab => ?_
      have ha' := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
      have hb' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
      omega
    rw [hinj]
    have hsub : ((Finset.Icc 1 X).filter (fun p => ¬ Nat.Prime (n - p))).image (fun p => n - p) ⊆
        insert 0 ((Finset.Icc 1 n).filter (fun q => ¬ Nat.Prime q)) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      have hpf := Finset.mem_filter.mp hp
      have hpI := Finset.mem_Icc.mp hpf.1
      by_cases h0 : n - p = 0
      · rw [h0]; exact Finset.mem_insert_self 0 _
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hpf.2⟩)
    calc _ ≤ ∑ q ∈ insert 0 ((Finset.Icc 1 n).filter (fun q => ¬ Nat.Prime q)), ArithmeticFunction.vonMangoldt q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      _ = ∑ q ∈ (Finset.Icc 1 n).filter (fun q => ¬ Nat.Prime q), ArithmeticFunction.vonMangoldt q := by
            rw [Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      _ ≤ C_pp * Real.sqrt (n : ℝ) := hCpp n
  calc _ ≤ ((∑ p ∈ Finset.Icc 1 X, if ¬ Nat.Prime p then ArithmeticFunction.vonMangoldt p else 0) +
          (∑ p ∈ Finset.Icc 1 X, if ¬ Nat.Prime (n - p) then ArithmeticFunction.vonMangoldt (n - p) else 0)) *
          Real.log (n : ℝ) := hsum1
    _ ≤ (C_pp * Real.sqrt (n : ℝ) + C_pp * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) :=
        mul_le_mul_of_nonneg_right (add_le_add hS1 hS2) hlogn_nn
    _ = 2 * C_pp * Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by ring

/-- Primes in `(Y, 2Y]`. -/
def prsY (Y : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊2 * Y⌋₊).filter fun r => Y < (r : ℝ) ∧ (r : ℝ) ≤ 2 * Y ∧ Nat.Prime r

lemma prsY_card_lower (hGRH : GRHProp) :
    ∃ Y₀ : ℝ, 4 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → Y / (2 * Real.log (2 * Y)) ≤ ((prsY Y).card : ℝ) := by
  obtain ⟨C_g, hCg_pos, hGrh⟩ := Conjectures.Goldbach.GrhProgressionError hGRH
  obtain ⟨C_pp, hCpp_pos, hCpp⟩ := exists_prime_power_sum_le
  have hev : ∀ᶠ Y : ℝ in atTop,
      4 ≤ Y ∧
      16 * (C_g + C_pp + 2) * (Real.log (4 * Y)) ^ 2 ≤ Y ^ (1 / 4 : ℝ) ∧
      (4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) := by
    have hlog_pow : ∀ᶠ Y : ℝ in atTop,
        16 * (C_g + C_pp + 2) * (Real.log (4 * Y)) ^ 2 ≤ Y ^ (1 / 4 : ℝ) := by
      have h1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 8 by norm_num)
      have h2 := h1.bound (show (0 : ℝ) < (4 * Real.sqrt (16 * (C_g + C_pp + 2)))⁻¹ by positivity)
      filter_upwards [(tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually h2,
        eventually_ge_atTop (4 : ℝ)] with Y hY hY4
      simp only [id_eq, Real.norm_eq_abs] at hY
      have hlog_nn : 0 ≤ Real.log (4 * Y) := Real.log_nonneg (by linarith)
      have h4Y_nn : 0 ≤ (4 * Y) ^ (1 / 8 : ℝ) := by positivity
      rw [abs_of_nonneg hlog_nn, abs_of_nonneg h4Y_nn] at hY
      have h4pow : (4 * Y) ^ (1 / 8 : ℝ) ≤ 4 * Y ^ (1 / 8 : ℝ) := by
        rw [Real.mul_rpow (by norm_num) (by linarith)]
        have h418 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ 4 := by
          calc (4 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 4 := Real.rpow_one _
        exact mul_le_mul_of_nonneg_right h418 (by positivity)
      have hsq := pow_le_pow_left₀ hlog_nn (hY.trans (mul_le_mul_of_nonneg_left h4pow (by positivity))) 2
      rw [mul_pow, mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (Y ^ (1 / 8 : ℝ)) 2, ← Real.rpow_mul (by linarith)] at hsq
      norm_num at hsq
      have hc : (0 : ℝ) < 16 * (C_g + C_pp + 2) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hsq hc.le
      exact hmul.trans_eq (by field_simp [show C_g + C_pp + 2 ≠ 0 by positivity])
    have h4 : ∀ᶠ Y : ℝ in atTop, (4 : ℝ) ≤ Y ^ (1 / 4 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).eventually (eventually_ge_atTop 4)
    filter_upwards [eventually_ge_atTop (4 : ℝ), hlog_pow, h4] with Y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨Y1, hY1⟩ := Filter.eventually_atTop.mp hev
  refine ⟨max Y1 4, le_max_right _ _, fun Y hY => ?_⟩
  obtain ⟨hY4, hlogY, hY14⟩ := hY1 Y (le_trans (le_max_left _ _) hY)
  have hYpos : 0 < Y := by linarith
  set X₁ : ℕ := ⌊Y⌋₊
  set X₂ : ℕ := ⌊2 * Y⌋₊
  have hX1_ge : 2 ≤ X₁ := Nat.le_floor (by push_cast; linarith)
  have hX2_ge : 2 ≤ X₂ := Nat.le_floor (by push_cast; linarith)
  have hX1_le : X₁ ≤ X₂ := Nat.floor_mono (by linarith)
  have htheta : ∀ X : ℕ, 2 ≤ X → (X : ℝ) ≤ 2 * Y →
      |(∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ)) - (X : ℝ)| ≤
        (C_g + C_pp) * Real.sqrt (2 * Y) * (Real.log (4 * Y)) ^ 2 := by
    intro X hX hX2Y
    have hg := hGrh 1 1 X one_pos (Nat.coprime_one_left 1) hX
    simp only [Nat.mod_one, Finset.filter_true, Nat.totient_one, Nat.cast_one, div_one, mul_one] at hg
    have hr_eq : Finset.range (X + 1) = insert 0 (Finset.Icc 1 X) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hr_eq, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add] at hg
    have hsplit : ∑ k ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt k =
        (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ)) +
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime]
      congr 1; refine Finset.sum_congr rfl fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
    have hpp := hCpp X
    have hpp_nn : 0 ≤ ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k :=
      Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
    have hlog4_ge1 : 1 ≤ Real.log (4 * Y) := by
      rw [Real.le_log_iff_exp_le (by linarith)]; linarith [Real.exp_one_lt_d9]
    have hsq_le : Real.sqrt (X : ℝ) ≤ Real.sqrt (2 * Y) := Real.sqrt_le_sqrt hX2Y
    have hlog_le : (Real.log (2 * (X : ℝ))) ^ 2 ≤ (Real.log (4 * Y)) ^ 2 := by
      have h1 : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by
        have : (2 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
        linarith)
      exact pow_le_pow_left₀ h1 (Real.log_le_log (by positivity) (by linarith)) 2
    have h1 : |(∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ)) - (X : ℝ)| ≤
        |(∑ k ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt k) - (X : ℝ)| +
        ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k := by
      rw [hsplit, show (∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ)) - (X : ℝ) =
        ((∑ p ∈ (Finset.Icc 1 X).filter Nat.Prime, Real.log (p : ℝ)) +
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k - (X : ℝ)) -
          ∑ k ∈ (Finset.Icc 1 X).filter (fun k => ¬ Nat.Prime k), ArithmeticFunction.vonMangoldt k by ring]
      exact (abs_sub _ _).trans (by rw [abs_of_nonneg hpp_nn])
    have hg2 : C_g * Real.sqrt (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ 2 ≤
        C_g * Real.sqrt (2 * Y) * (Real.log (4 * Y)) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsq_le hCg_pos.le) hlog_le (sq_nonneg _) (by positivity)
    have hpp2 : C_pp * Real.sqrt (X : ℝ) ≤ C_pp * Real.sqrt (2 * Y) * (Real.log (4 * Y)) ^ 2 := by
      have hsq1 : (1 : ℝ) ≤ (Real.log (4 * Y)) ^ 2 := one_le_pow₀ hlog4_ge1
      calc C_pp * Real.sqrt (X : ℝ) ≤ C_pp * Real.sqrt (2 * Y) := mul_le_mul_of_nonneg_left hsq_le hCpp_pos.le
        _ ≤ C_pp * Real.sqrt (2 * Y) * (Real.log (4 * Y)) ^ 2 := le_mul_of_one_le_right (by positivity) hsq1
    linarith
  have he1 := htheta X₁ hX1_ge ((Nat.floor_le hYpos.le).trans (by linarith))
  have he2 := htheta X₂ hX2_ge (Nat.floor_le (by positivity))
  have hdiff_eq :
      (∑ p ∈ (Finset.Icc 1 X₂).filter Nat.Prime, Real.log (p : ℝ)) -
      (∑ p ∈ (Finset.Icc 1 X₁).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ p ∈ prsY Y, Real.log (p : ℝ) := by
    have hsub : (Finset.Icc 1 X₁).filter Nat.Prime ⊆ (Finset.Icc 1 X₂).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hX1_le)
    rw [← Finset.sum_sdiff_eq_sub hsub]
    congr 1; ext p
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, prsY]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, hp⟩, hnot⟩
      have hgt : X₁ < p := by by_contra hc; push_neg at hc; exact hnot ⟨⟨h1, hc⟩, hp⟩
      exact ⟨⟨h1, h2⟩, (Nat.floor_lt hYpos.le).mp hgt,
        (by exact_mod_cast h2 : (p : ℝ) ≤ (X₂ : ℝ)).trans (Nat.floor_le (by positivity)), hp⟩
    · rintro ⟨⟨h1, h2⟩, hlt, _, hp⟩
      refine ⟨⟨⟨h1, h2⟩, hp⟩, fun hc => ?_⟩
      have := (Nat.floor_lt hYpos.le).mpr hlt; omega
  have hX_diff : Y - 1 ≤ (X₂ : ℝ) - (X₁ : ℝ) := by
    have h1 := Nat.floor_le hYpos.le
    have h2 := Nat.lt_floor_add_one (2 * Y)
    dsimp only [X₁, X₂]; linarith
  have hsum_lo : Y / 2 ≤ ∑ p ∈ prsY Y, Real.log (p : ℝ) := by
    have hsqrt2 : Real.sqrt (2 * Y) ≤ 2 * Y ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow Y]
      have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have herr : 2 * (C_g + C_pp) * Real.sqrt (2 * Y) * (Real.log (4 * Y)) ^ 2 ≤ Y / 4 := by
      have h1 : 2 * (C_g + C_pp) * Real.sqrt (2 * Y) * (Real.log (4 * Y)) ^ 2 ≤
          4 * (C_g + C_pp) * Y ^ (1 / 2 : ℝ) * (Real.log (4 * Y)) ^ 2 := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2 (by positivity : 0 ≤ 2 * (C_g + C_pp)))
          (sq_nonneg (Real.log (4 * Y)))
        linarith
      have h2 : 4 * (C_g + C_pp) * (Real.log (4 * Y)) ^ 2 ≤ Y ^ (1 / 4 : ℝ) / 4 := by
        nlinarith only [hlogY, sq_nonneg (Real.log (4 * Y))]
      have h3 : (4 * (C_g + C_pp) * (Real.log (4 * Y)) ^ 2) * Y ^ (1 / 2 : ℝ) ≤
          (Y ^ (1 / 4 : ℝ) / 4) * Y ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      have h4 : (Y ^ (1 / 4 : ℝ) / 4) * Y ^ (1 / 2 : ℝ) ≤ Y / 4 := by
        have hp : Y ^ (1 / 4 : ℝ) * Y ^ (1 / 2 : ℝ) = Y ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hYpos]; norm_num
        have hle : Y ^ (3 / 4 : ℝ) ≤ Y := by
          calc Y ^ (3 / 4 : ℝ) ≤ Y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
            _ = Y := Real.rpow_one Y
        linarith
      linarith
    have hY4' : (1 : ℝ) ≤ Y / 4 := by linarith
    linarith [(abs_le.mp he1).2, (abs_le.mp he2).1, hdiff_eq, hX_diff, herr, hY4']
  have hsum_hi : ∑ p ∈ prsY Y, Real.log (p : ℝ) ≤ ((prsY Y).card : ℝ) * Real.log (2 * Y) := by
    calc ∑ p ∈ prsY Y, Real.log (p : ℝ)
        ≤ ∑ _p ∈ prsY Y, Real.log (2 * Y) := Finset.sum_le_sum fun p hp =>
          Real.log_le_log (by exact_mod_cast (Finset.mem_filter.mp hp).2.2.2.pos) (Finset.mem_filter.mp hp).2.2.1
      _ = ((prsY Y).card : ℝ) * Real.log (2 * Y) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hlog2Y_pos : 0 < Real.log (2 * Y) := Real.log_pos (by linarith)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- Generic polylog vs power asymptotic helper: `C * (Real.log x)^a ≤ x^b` eventually. -/
lemma eventually_log_rpow_le_rpow (C a b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ a ≤ x ^ b := by
  by_cases ha : a ≤ 0
  · filter_upwards [eventually_ge_atTop (Real.exp 1),
      (tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (max C 1))] with x hx1 hx2
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le (by linarith [Real.exp_pos 1])).mpr hx1
    have hpow1 : (Real.log x) ^ a ≤ 1 := by
      calc (Real.log x) ^ a ≤ (Real.log x) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hlog1 ha
        _ = 1 := Real.rpow_zero _
    have hC_le : C ≤ x ^ b := (le_max_left C 1).trans hx2
    have hxpos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx1
    rcases le_or_gt C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg (by linarith) a)).trans (Real.rpow_nonneg hxpos.le b)
    · exact (mul_le_mul_of_nonneg_left hpow1 hC0.le).trans ((mul_one C).trans_le hC_le)
  · push_neg at ha
    have h1 := isLittleO_log_rpow_atTop (show 0 < b / a by positivity)
    have h2 := h1.bound (show 0 < (max C 1) ^ (-(1 / a)) by positivity)
    filter_upwards [h2, eventually_ge_atTop (Real.exp 1)] with x hx hx1
    have hxpos : 0 < x := by linarith [Real.exp_pos 1]
    have hlog1 : 1 ≤ Real.log x := (Real.le_log_iff_exp_le hxpos).mpr hx1
    simp only [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ Real.log x),
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] at hx
    have hrp := Real.rpow_le_rpow (by linarith) hx ha.le
    rw [Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity), ← Real.rpow_mul hxpos.le] at hrp
    have he1 : -(1 / a) * a = -1 := by field_simp [ha.ne']
    have he2 : b / a * a = b := by field_simp [ha.ne']
    rw [he1, he2, Real.rpow_neg_one] at hrp
    have hmul := mul_le_mul_of_nonneg_left hrp (show 0 ≤ max C 1 by positivity)
    rw [← mul_assoc, mul_inv_cancel₀ (by positivity : max C 1 ≠ 0), one_mul] at hmul
    exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.rpow_nonneg (by linarith) a)).trans hmul

/-- Generic `log(log x)^a` vs `(log x)^b` asymptotic helper. -/
lemma eventually_loglog_rpow_le_log_rpow (C a b : ℝ) (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, C * (1 + Real.log (Real.log x)) ^ a ≤ (Real.log x) ^ b := by
  have h1 := eventually_log_rpow_le_rpow (max C 1 * (2 : ℝ) ^ (max a 0)) (max a 0) b hb
  filter_upwards [Real.tendsto_log_atTop.eventually h1,
    (Real.tendsto_log_atTop).eventually (eventually_ge_atTop (Real.exp 1))] with x hx hle
  have hLpos : 0 < Real.log x := by linarith [Real.exp_pos 1]
  have hLL1 : 1 ≤ Real.log (Real.log x) := (Real.le_log_iff_exp_le hLpos).mpr hle
  have h1LL : 1 + Real.log (Real.log x) ≤ 2 * Real.log (Real.log x) := by linarith
  have hpow : (1 + Real.log (Real.log x)) ^ a ≤ (2 : ℝ) ^ (max a 0) * (Real.log (Real.log x)) ^ (max a 0) := by
    calc (1 + Real.log (Real.log x)) ^ a
        ≤ (1 + Real.log (Real.log x)) ^ (max a 0) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_left a 0)
      _ ≤ (2 * Real.log (Real.log x)) ^ (max a 0) :=
          Real.rpow_le_rpow (by linarith) h1LL (le_max_right a 0)
      _ = (2 : ℝ) ^ (max a 0) * (Real.log (Real.log x)) ^ (max a 0) :=
          Real.mul_rpow (by norm_num) (by linarith)
  rcases le_or_gt C 0 with hC0 | hC0
  · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg (by linarith) a)).trans (by positivity)
  · calc C * (1 + Real.log (Real.log x)) ^ a
        ≤ max C 1 * ((2 : ℝ) ^ (max a 0) * (Real.log (Real.log x)) ^ (max a 0)) :=
          mul_le_mul (le_max_left C 1) hpow (by positivity) (by positivity)
      _ = max C 1 * (2 : ℝ) ^ (max a 0) * (Real.log (Real.log x)) ^ (max a 0) := by ring
      _ ≤ (Real.log x) ^ b := hx

set_option maxHeartbeats 800000 in
/-- Core bad-set bound for one sign (`plus = false`: `M - 2 r^2`; `plus = true`: `M + 2 r^2`). -/
lemma bad_set_lt_half_prs {M X H Q_F Q0 : ℕ} {Y C_E C_g C_pp : ℝ}
    (hCE_pos : 0 < C_E) (hCg_pos : 0 < C_g) (hCpp_pos : 0 < C_pp)
    (hMeven : Even M) (hX100 : 100 ≤ X) (hH400 : 400 ≤ H) (h2000 : 2000 * H ≤ X)
    (hQF_def : Q_F = ⌊Real.sqrt (H : ℝ) / 4⌋₊) (hQ0 : 2 ≤ Q0) (hQ0F : Q0 ≤ Q_F)
    (hQFX : Q_F ≤ X) (hY4 : 4 ≤ Y)
    (hXM : 2 * X + 10 ≤ M) (hHX : H ≤ X) (hQ0U : Q0 ≤ M + H)
    (hH_ge : ∀ r : ℕ, (r : ℝ) ≤ 2 * Y → 2 * r ^ 2 ≤ H / 2)
    (hH_le : (H : ℝ) ≤ 65 * Y ^ 2)
    (hW2_sum : ∑ m ∈ Finset.Icc (M - 2 * X) (M + H), ArithmeticFunction.vonMangoldt m ≤ 6 * (X : ℝ))
    (hW2_approx : ∀ (L U r c : ℕ) (η : ℝ),
      100 ≤ U → 3 ≤ L → L ≤ U → 1 ≤ r → r ≤ U → Nat.Coprime c r →
      ‖W2 L U ((c : ℝ) / (r : ℝ) + η) -
        (((ArithmeticFunction.moebius r : ℝ) / (Nat.totient r : ℝ) : ℝ) : ℂ) * V2 L U η‖ ≤
        (Nat.totient r : ℝ) * (2 + 2 * Real.pi * ((U - L : ℕ) : ℝ) * |η|) *
          (C_g * Real.sqrt (U : ℝ) * (Real.log (2 * (r : ℝ) * (U : ℝ))) ^ 2) +
          4 * (Real.log (U : ℝ)) ^ 2)
    (hE1_loc : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) →
      ∫ θ in a..b, ‖P X θ - M1 X Q_F θ‖ ^ 2 ≤
        C_E * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q_F : ℝ))
    (hCpp : ∀ N : ℕ, ∑ k ∈ (Finset.Icc 1 N).filter (fun k => ¬ Nat.Prime k),
      ArithmeticFunction.vonMangoldt k ≤ C_pp * Real.sqrt (N : ℝ))
    (hsep : 10000 * (Q0 : ℝ) ^ 2 * (Q_F : ℝ) ≤ (X : ℝ))
    (hcore_err :
      (Q0 : ℝ) ^ 2 * (350 * (1 + Real.log (5000 * (Q0 : ℝ))) *
        (C_g * Real.sqrt ((M + H : ℕ) : ℝ) * (Real.log (2 * (Q0 : ℝ) * ((M + H : ℕ) : ℝ))) ^ 2) +
        40 * (Real.log ((M + H : ℕ) : ℝ)) ^ 2) ≤ (1 / 100 : ℝ) * (X : ℝ))
    (hpp_small : 2 * C_pp * Real.sqrt ((M + H : ℕ) : ℝ) * Real.log ((M + H : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (X : ℝ))
    (hprs_lo : Y / (2 * Real.log (2 * Y)) ≤ ((prsY Y).card : ℝ))
    (hPiece1_small :
      20 * Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) *
        (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
        Y ^ (3 / 4 : ℝ) < Y / (8 * Real.log (2 * Y)))
    (hPiece2_small :
      20 * Real.sqrt (6 * Real.log ((M + H : ℕ) : ℝ)) *
        (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
          36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
        Y / Real.sqrt (Q0 : ℝ) < Y / (8 * Real.log (2 * Y)))
    (plus : Bool) :
    let B := (prsY Y).filter fun r =>
      let n := if plus then M + 2 * r ^ 2 else M - 2 * r ^ 2
      (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
        (if Nat.Prime p then Real.log (p : ℝ) else 0) *
        (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0)) = 0
    (B.card : ℝ) < ((prsY Y).card : ℝ) / 2 := by
  intro B
  set L_lo : ℕ := M - 2 * X
  set U_hi : ℕ := M + H
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hYpos : 0 < Y := by linarith
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hQF_ge5 : 5 ≤ Q_F := by
    rw [hQF_def]; apply Nat.le_floor
    have h400 : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
    have h20 : 20 ≤ Real.sqrt (H : ℝ) := by
      rw [show (20 : ℝ) = Real.sqrt 400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h400
    linarith
  have hQFpos : (0 : ℝ) < (Q_F : ℝ) := by exact_mod_cast (show 0 < Q_F by omega)
  have hQ0pos : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (show 0 < Q0 by omega)
  have hUL_le : ((U_hi - L_lo + 1 : ℕ) : ℝ) ≤ 4 * (X : ℝ) := by
    have : U_hi - L_lo + 1 ≤ 4 * X := by omega
    exact_mod_cast this
  have hW2_sup : ∀ α : ℝ, ‖W2 L_lo U_hi α‖ ≤ 6 * (X : ℝ) := fun α =>
    (norm_W2_le_sum L_lo U_hi α).trans hW2_sum
  have hlogU_nn : 0 ≤ Real.log (U_hi : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ U_hi by omega))
  -- Step 1: Per-r lower bound: (1/20) * X ≤ Re ∫_0^1 (M1Low - P X) * W2 * e(-n α)
  have hper_r : ∀ r ∈ B,
      (1 / 20 : ℝ) * (X : ℝ) ≤
        (∫ α in (0 : ℝ)..1, (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α *
          e (-(((if plus then M + 2 * r ^ 2 else M - 2 * r ^ 2 : ℕ) : ℝ) * α))).re := by
    intro r hr
    have hrf := Finset.mem_filter.mp hr
    have hrp := Finset.mem_filter.mp hrf.1
    set n : ℕ := if plus then M + 2 * r ^ 2 else M - 2 * r ^ 2
    have h2r2 : 2 * r ^ 2 ≤ H / 2 := hH_ge r hrp.2.2.1
    have hn_even : Even n := by
      cases plus
      · dsimp only [n]; simp only [Bool.false_eq_true, ↓reduceIte]
        exact (Nat.even_sub (by omega)).2 (iff_of_true hMeven (even_two_mul _))
      · dsimp only [n]; simp only [↓reduceIte]; exact hMeven.add (even_two_mul _)
    have hnL : L_lo + X ≤ n := by cases plus <;> dsimp only [n, L_lo] <;> simp <;> omega
    have hnU : n ≤ U_hi := by cases plus <;> dsimp only [n, U_hi] <;> simp <;> omega
    have hlow := low_arc_pointwise_lower C_g hCg_pos hW2_approx hX100 (by omega) (by omega)
      hnL hnU hn_even hQ0 hQ0F hQ0U hUL_le hW2_sup hsep hcore_err
    have hPcoef := coef_P_mul_W2 (X := X) (L := L_lo) (U := U_hi) hnL hnU
    have hpp_n := prime_power_window_diff (X := X) (n := n) (by omega) (by omega) C_pp hCpp
    have hR0 : (∑ p ∈ Finset.Icc 1 X, tentW ((p : ℝ) / (X : ℝ)) *
        (if Nat.Prime p then Real.log (p : ℝ) else 0) *
        (if Nat.Prime (n - p) then Real.log ((n - p : ℕ) : ℝ) else 0)) = 0 := hrf.2
    rw [hR0, sub_zero] at hpp_n
    have hpp_n_le : 2 * C_pp * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤ (1 / 100 : ℝ) * (X : ℝ) := by
      have hsq : Real.sqrt (n : ℝ) ≤ Real.sqrt (U_hi : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hnU)
      have hlog : Real.log (n : ℝ) ≤ Real.log (U_hi : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnU)
      have h1 : 2 * C_pp * Real.sqrt (n : ℝ) * Real.log (n : ℝ) ≤
          2 * C_pp * Real.sqrt (U_hi : ℝ) * Real.log (U_hi : ℝ) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq (by positivity)) hlog
          (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))) (by positivity)
      exact h1.trans hpp_small
    obtain ⟨BM, _, hBM⟩ := norm_M1Per_le_const X Q_F (fun r => decide (r ≤ Q0))
    have hi1 : IntervalIntegrable (fun α => M1Low X Q_F Q0 α * W2 L_lo U_hi α * e (-((n : ℝ) * α))) volume 0 1 :=
      (intervalIntegrable_const (c := BM * (6 * (X : ℝ)))).mono_fun'
        (((measurable_M1Per X Q_F _).mul (continuous_W2 L_lo U_hi).measurable).mul
          (continuous_e.comp (continuous_const.mul continuous_id).neg).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [norm_mul, norm_mul, norm_e, mul_one]
          exact mul_le_mul (hBM α) (hW2_sup α) (norm_nonneg _) ((norm_nonneg _).trans (hBM 0)))
    have hi2 : IntervalIntegrable (fun α => P X α * W2 L_lo U_hi α * e (-((n : ℝ) * α))) volume 0 1 :=
      (((continuous_P X).mul (continuous_W2 L_lo U_hi)).mul
        (continuous_e.comp (continuous_const.mul continuous_id).neg)).intervalIntegrable 0 1
    have hsplit : (∫ α in (0 : ℝ)..1, (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * e (-((n : ℝ) * α))) =
        (∫ α in (0 : ℝ)..1, M1Low X Q_F Q0 α * W2 L_lo U_hi α * e (-((n : ℝ) * α))) -
        (∫ α in (0 : ℝ)..1, P X α * W2 L_lo U_hi α * e (-((n : ℝ) * α))) := by
      rw [← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun α _ => by ring
    rw [hsplit, Complex.sub_re, hPcoef, Complex.ofReal_re]
    linarith
  -- Step 2: Sum over B and split M1Low - P X = -(P X - M1 X Q_F) - M1Hi X Q_F Q0
  set sgn : ℤ := if plus then -1 else 1
  have hsgn : sgn = 1 ∨ sgn = -1 := by cases plus <;> simp [sgn]
  let K : ℝ → ℂ := fun α => ∑ r ∈ B, e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)
  let Kfull : ℝ → ℂ := fun α => ∑ r ∈ B, e (-(((if plus then M + 2 * r ^ 2 else M - 2 * r ^ 2 : ℕ) : ℝ) * α))
  have hKfull_norm : ∀ α : ℝ, ‖Kfull α‖ = ‖K α‖ := fun α => by
    have heq : Kfull α = e (-((M : ℝ) * α)) * K α := by
      dsimp only [Kfull, K]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have h2r2 : 2 * r ^ 2 ≤ H / 2 := hH_ge r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.1
      rw [← e_add]; congr 1
      cases plus
      · simp only [Bool.false_eq_true, ↓reduceIte, sgn]
        rw [Nat.cast_sub (by omega : 2 * r ^ 2 ≤ M)]; push_cast; ring
      · simp only [↓reduceIte, sgn]; push_cast; ring
    rw [heq, norm_mul, norm_e, one_mul]
  have hK_cont : Continuous K := continuous_sum_finset _ _ fun r _ =>
    continuous_e.comp (continuous_const.mul continuous_id)
  have hK_bd : ∀ α : ℝ, ‖K α‖ ≤ (B.card : ℝ) := fun α => by
    calc ‖K α‖ ≤ ∑ r ∈ B, ‖e (((sgn * ((2 * r ^ 2 : ℕ) : ℤ) : ℤ) : ℝ) * α)‖ := norm_sum_le _ _
      _ = (B.card : ℝ) := by simp [norm_e]
  have hsum_B : (B.card : ℝ) * ((1 / 20 : ℝ) * (X : ℝ)) ≤
      (∫ α in (0 : ℝ)..1, ‖P X α - M1 X Q_F α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖) +
      (∫ α in (0 : ℝ)..1, ‖M1Hi X Q_F Q0 α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖) := by
    have h1 := Finset.card_nsmul_le_sum B _ ((1 / 20 : ℝ) * (X : ℝ)) hper_r
    rw [nsmul_eq_mul, ← Complex.re_sum] at h1
    obtain ⟨BM_l, _, hBM_l⟩ := norm_M1Per_le_const X Q_F (fun r => decide (r ≤ Q0))
    obtain ⟨BM_h, _, hBM_h⟩ := norm_M1Per_le_const X Q_F (fun r => decide (Q0 < r))
    obtain ⟨BM_a, _, hBM_a⟩ := norm_M1Per_le_const X Q_F (fun _ => true)
    obtain ⟨BP, hBP⟩ : ∃ BP : ℝ, ∀ α : ℝ, ‖P X α‖ ≤ BP :=
      ⟨∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n, fun α => by
        unfold P; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, norm_e, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
        exact (mul_le_mul_of_nonneg_right (tentW_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)⟩
    have hi_r : ∀ r ∈ B, IntervalIntegrable
        (fun α => (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α *
          e (-(((if plus then M + 2 * r ^ 2 else M - 2 * r ^ 2 : ℕ) : ℝ) * α))) volume 0 1 := fun r _ =>
      (intervalIntegrable_const (c := (BM_l + BP) * (6 * (X : ℝ)))).mono_fun'
        ((((measurable_M1Per X Q_F _).sub (continuous_P X).measurable).mul (continuous_W2 L_lo U_hi).measurable).mul
          (continuous_e.comp (continuous_const.mul continuous_id).neg).measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [norm_mul, norm_mul, norm_e, mul_one]
          exact mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hBM_l α) (hBP α))) (hW2_sup α)
            (norm_nonneg _) (by linarith [norm_nonneg (M1Low X Q_F Q0 0), hBM_l 0, norm_nonneg (P X 0), hBP 0]))
    rw [← intervalIntegral_sum_finset B _ 0 1 hi_r] at h1
    have hsum_eq : (fun α => ∑ r ∈ B, (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α *
        e (-(((if plus then M + 2 * r ^ 2 else M - 2 * r ^ 2 : ℕ) : ℝ) * α))) =
        fun α => (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * Kfull α := by
      ext α; dsimp only [Kfull]; rw [← Finset.mul_sum]
    rw [hsum_eq] at h1
    have hre_le : (∫ α in (0 : ℝ)..1, (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * Kfull α).re ≤
        ∫ α in (0 : ℝ)..1, ‖(M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * Kfull α‖ :=
      (Complex.re_le_norm _).trans (intervalIntegral.norm_integral_le_integral_norm zero_le_one)
    have hpt : ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ‖(M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * Kfull α‖ ≤
        ‖P X α - M1 X Q_F α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖ +
        ‖M1Hi X Q_F Q0 α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖ := fun α _ => by
      rw [norm_mul, norm_mul, hKfull_norm α]
      have hsub : M1Low X Q_F Q0 α - P X α = -(P X α - M1 X Q_F α) - M1Hi X Q_F Q0 α := by
        rw [M1_eq_low_add_hi X Q_F Q0 α]; ring
      have htri : ‖M1Low X Q_F Q0 α - P X α‖ ≤ ‖P X α - M1 X Q_F α‖ + ‖M1Hi X Q_F Q0 α‖ := by
        rw [hsub]; exact (norm_sub_le _ _).trans (by rw [norm_neg])
      have hnn : 0 ≤ ‖W2 L_lo U_hi α‖ * ‖K α‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      calc ‖M1Low X Q_F Q0 α - P X α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖
          = ‖M1Low X Q_F Q0 α - P X α‖ * (‖W2 L_lo U_hi α‖ * ‖K α‖) := by ring
        _ ≤ (‖P X α - M1 X Q_F α‖ + ‖M1Hi X Q_F Q0 α‖) * (‖W2 L_lo U_hi α‖ * ‖K α‖) :=
            mul_le_mul_of_nonneg_right htri hnn
        _ = _ := by ring
    have hiA : IntervalIntegrable (fun α => ‖P X α - M1 X Q_F α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖) volume 0 1 :=
      (intervalIntegrable_const (c := (BP + BM_a) * (6 * (X : ℝ)) * (B.card : ℝ))).mono_fun'
        ((((continuous_P X).measurable.sub (measurable_M1Per X Q_F _)).norm.mul (continuous_W2 L_lo U_hi).norm.measurable).mul
          hK_cont.norm.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hBP α) (hBM_a α))) (hW2_sup α) (norm_nonneg _)
            (by linarith [norm_nonneg (P X 0), hBP 0, norm_nonneg (M1 X Q_F 0), hBM_a 0])) (hK_bd α) (norm_nonneg _)
            (mul_nonneg (by linarith [norm_nonneg (P X 0), hBP 0, norm_nonneg (M1 X Q_F 0), hBM_a 0]) (by positivity)))
    have hiB : IntervalIntegrable (fun α => ‖M1Hi X Q_F Q0 α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖) volume 0 1 :=
      (intervalIntegrable_const (c := BM_h * (6 * (X : ℝ)) * (B.card : ℝ))).mono_fun'
        (((measurable_M1Per X Q_F _).norm.mul (continuous_W2 L_lo U_hi).norm.measurable).mul
          hK_cont.norm.measurable).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (mul_le_mul (hBM_h α) (hW2_sup α) (norm_nonneg _) ((norm_nonneg _).trans (hBM_h 0)))
            (hK_bd α) (norm_nonneg _) (by positivity))
    have hiL_raw : IntervalIntegrable (fun α => (M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * Kfull α) volume 0 1 := by
      rw [← hsum_eq]; exact intervalIntegrable_sum_finset B _ 0 1 hi_r
    have hiL : IntervalIntegrable (fun α => ‖(M1Low X Q_F Q0 α - P X α) * W2 L_lo U_hi α * Kfull α‖) volume 0 1 :=
      hiL_raw.norm
    have hm := intervalIntegral.integral_mono_on zero_le_one hiL (hiA.add hiB) hpt
    rw [intervalIntegral.integral_add hiA hiB] at hm
    exact (h1.trans hre_le).trans hm
  -- Step 3: Bound both integrals via Cauchy-Schwarz + dlp_quad_bound + fourth_moment_squares!
  have hW2_L2 : Real.sqrt (∫ α in (0 : ℝ)..1, ‖W2 L_lo U_hi α‖ ^ 2) ≤
      Real.sqrt (6 * Real.log (U_hi : ℝ)) * Real.sqrt (X : ℝ) := by
    have h1 := (W2_L2_le (L := L_lo) (U := U_hi) (by omega) (by omega)).trans
      (mul_le_mul_of_nonneg_right hW2_sum hlogU_nn)
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by linarith)
  set N2Y : ℕ := ⌊2 * Y⌋₊
  have hN2Y_ge1 : 1 ≤ N2Y := Nat.le_floor (by push_cast; linarith)
  have hN2Y_le : (N2Y : ℝ) ≤ 2 * Y := Nat.floor_le (by positivity)
  have hB_sub : B ⊆ Finset.Icc 1 N2Y := fun r hr => (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).1
  have hK4_le : ∫ α in (0 : ℝ)..1, ‖K α‖ ^ 4 ≤ 36 * Y ^ 2 * (1 + Real.log (2 * Y)) := by
    have h1 := fourth_moment_squares B N2Y hN2Y_ge1 hB_sub sgn hsgn
    have hN2 : (N2Y : ℝ) ^ 2 ≤ 4 * Y ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg N2Y) hN2Y_le 2
      linarith
    have hlogN : Real.log (N2Y : ℝ) ≤ Real.log (2 * Y) :=
      Real.log_le_log (by exact_mod_cast hN2Y_ge1) hN2Y_le
    have hlog_nn : 0 ≤ Real.log (N2Y : ℝ) := Real.log_nonneg (by exact_mod_cast hN2Y_ge1)
    calc _ ≤ 9 * (N2Y : ℝ) ^ 2 * (1 + Real.log (N2Y : ℝ)) := h1
      _ ≤ 9 * (4 * Y ^ 2) * (1 + Real.log (2 * Y)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hN2 (by norm_num)) (by linarith) (by linarith) (by positivity)
      _ = 36 * Y ^ 2 * (1 + Real.log (2 * Y)) := by ring
  have hQF_ge_fifth : Real.sqrt (H : ℝ) / 5 ≤ (Q_F : ℝ) := by
    have h1 := Nat.lt_floor_add_one (Real.sqrt (H : ℝ) / 4)
    have h2 : (20 : ℝ) ≤ Real.sqrt (H : ℝ) := by
      have : (400 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH400
      rw [show (20 : ℝ) = Real.sqrt 400 by rw [show (400 : ℝ) = 20 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt this
    rw [hQF_def]; linarith
  have hHQF : (H : ℝ) / (Q_F : ℝ) ≤ 5 * Real.sqrt (H : ℝ) := by
    rw [div_le_iff₀ hQFpos]
    have hsq := Real.mul_self_sqrt hHpos.le
    nlinarith [hQF_ge_fifth, Real.sqrt_nonneg (H : ℝ)]
  -- Piece 1 bound
  have hP1 : ∫ α in (0 : ℝ)..1, ‖P X α - M1 X Q_F α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖ ≤
      (X : ℝ) * (Real.sqrt (6 * Real.log (U_hi : ℝ)) *
        (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
        Y ^ (3 / 4 : ℝ)) := by
    obtain ⟨BM_a, _, hBM_a⟩ := norm_M1Per_le_const X Q_F (fun _ => true)
    obtain ⟨BP, hBP⟩ : ∃ BP : ℝ, ∀ α : ℝ, ‖P X α‖ ≤ BP :=
      ⟨∑ n ∈ Finset.Icc 1 X, ArithmeticFunction.vonMangoldt n, fun α => by
        unfold P; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
        rw [norm_mul, norm_e, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (tentW_nonneg _) ArithmeticFunction.vonMangoldt_nonneg)]
        exact (mul_le_mul_of_nonneg_right (tentW_le_one _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (one_mul _)⟩
    have hrew : (fun α => ‖P X α - M1 X Q_F α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖) =
        fun α => ‖W2 L_lo U_hi α‖ * (‖P X α - M1 X Q_F α‖ * ‖K α‖) := by ext α; ring
    rw [hrew]
    have hiEK2 : IntervalIntegrable (fun α => (‖P X α - M1 X Q_F α‖ * ‖K α‖) ^ 2) volume 0 1 :=
      (intervalIntegrable_const (c := ((BP + BM_a) * (B.card : ℝ)) ^ 2)).mono_fun'
        ((((continuous_P X).measurable.sub (measurable_M1Per X Q_F _)).norm.mul hK_cont.norm.measurable).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hBP α) (hBM_a α)))
            (hK_bd α) (norm_nonneg _) (by linarith [norm_nonneg (P X 0), hBP 0, norm_nonneg (M1 X Q_F 0), hBM_a 0])) 2)
    have hiWEK : IntervalIntegrable (fun α => ‖W2 L_lo U_hi α‖ * (‖P X α - M1 X Q_F α‖ * ‖K α‖)) volume 0 1 :=
      (intervalIntegrable_const (c := (6 * (X : ℝ)) * ((BP + BM_a) * (B.card : ℝ)))).mono_fun'
        ((continuous_W2 L_lo U_hi).norm.measurable.mul
          (((continuous_P X).measurable.sub (measurable_M1Per X Q_F _)).norm.mul hK_cont.norm.measurable)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hW2_sup α) (mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hBP α) (hBM_a α)))
            (hK_bd α) (norm_nonneg _) (by linarith [norm_nonneg (P X 0), hBP 0, norm_nonneg (M1 X Q_F 0), hBM_a 0]))
            (by positivity) (by positivity))
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun _ => norm_nonneg _) (fun _ => by positivity)
      ((continuous_W2 L_lo U_hi).norm.pow 2 |>.intervalIntegrable 0 1) hiEK2 hiWEK
    have hmul_sq : (fun α => (‖P X α - M1 X Q_F α‖ * ‖K α‖) ^ 2) =
        fun α => ‖P X α - M1 X Q_F α‖ ^ 2 * ‖K α‖ ^ 2 := by ext α; ring
    rw [hmul_sq] at hcs
    have hdlp := dlp_quad_bound (H := H) (by omega)
      (((continuous_P X).measurable.sub (measurable_M1Per X Q_F _)).norm.pow_const 2)
      (fun θ => by dsimp only [Pi.sub_apply]; rw [show P X (θ + 1) = P X θ from by simpa using P_periodic X θ 1, M1Per_periodic])
      (fun _ => sq_nonneg _)
      (Bf := (BP + BM_a) ^ 2)
      (fun θ => pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hBP θ) (hBM_a θ))) 2)
      (E1_L1_le (by omega) hQFX) hE1_loc B
      (fun r hr => hH_ge r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.1) sgn hsgn
    -- Simplify √(√(54 * H * (C_E X (log X)^2 / Q_F) * (36 X log X)) * √(36 Y^2 (1 + log 2Y)))
    have hdlp2 : ∫ θ in (0 : ℝ)..1, ‖P X θ - M1 X Q_F θ‖ ^ 2 * ‖K θ‖ ^ 2 ≤
        (X : ℝ) * (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 2 : ℝ) *
          Y ^ (3 / 2 : ℝ) := by
      have hinner1 : 54 * (H : ℝ) * (C_E * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q_F : ℝ)) *
            (36 * (X : ℝ) * Real.log (X : ℝ)) ≤
          (X : ℝ) ^ 2 * (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3) * Y := by
        have hsqrtH_le : Real.sqrt (H : ℝ) ≤ 65 * Y := by
          have h1 := Real.sqrt_le_sqrt hH_le
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hYpos.le] at h1
          have h65 : Real.sqrt 65 ≤ 65 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
          nlinarith only [h1, h65, hYpos]
        have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
        have hrew1 : 54 * (H : ℝ) * (C_E * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q_F : ℝ)) *
              (36 * (X : ℝ) * Real.log (X : ℝ)) =
            (X : ℝ) ^ 2 * (54 * C_E * 36 * (Real.log (X : ℝ)) ^ 3) * ((H : ℝ) / (Q_F : ℝ)) := by ring
        rw [hrew1]
        have hHQY : (H : ℝ) / (Q_F : ℝ) ≤ 5 * (65 * Y) := hHQF.trans (mul_le_mul_of_nonneg_left hsqrtH_le (by norm_num))
        calc _ ≤ (X : ℝ) ^ 2 * (54 * C_E * 36 * (Real.log (X : ℝ)) ^ 3) * (5 * (65 * Y)) :=
              mul_le_mul_of_nonneg_left hHQY (by positivity)
          _ = (X : ℝ) ^ 2 * (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3) * Y := by ring
      have hprod :
          Real.sqrt (54 * (H : ℝ) * (C_E * (X : ℝ) * (Real.log (X : ℝ)) ^ 2 / (Q_F : ℝ)) *
            (36 * (X : ℝ) * Real.log (X : ℝ))) * Real.sqrt (∫ α in (0 : ℝ)..1, ‖K α‖ ^ 4) ≤
          Real.sqrt ((X : ℝ) ^ 2 * (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3) * Y) *
            Real.sqrt (36 * Y ^ 2 * (1 + Real.log (2 * Y))) :=
        mul_le_mul (Real.sqrt_le_sqrt hinner1) (Real.sqrt_le_sqrt hK4_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      refine (hdlp.trans hprod).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      have hlogY_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
      have hcomb : (X : ℝ) ^ 2 * (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3) * Y *
            (36 * Y ^ 2 * (1 + Real.log (2 * Y))) =
          (X : ℝ) ^ 2 * (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) * Y ^ 3 := by ring
      rw [hcomb, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hXpos.le,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast Y 3, ← Real.rpow_mul hYpos.le]
      norm_num
    have hsqrt_dlp := Real.sqrt_le_sqrt hdlp2
    have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
    have hlogY_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_eq_rpow ((54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity), Real.sqrt_eq_rpow (Y ^ (3 / 2 : ℝ)), ← Real.rpow_mul hYpos.le,
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num,
      show (3 / 2 : ℝ) * (1 / 2 : ℝ) = 3 / 4 by norm_num] at hsqrt_dlp
    have hcomb := hcs.trans (mul_le_mul hW2_L2 hsqrt_dlp (Real.sqrt_nonneg _) (by positivity))
    refine hcomb.trans_eq ?_
    have hXsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    calc Real.sqrt (6 * Real.log (U_hi : ℝ)) * Real.sqrt (X : ℝ) *
          (Real.sqrt (X : ℝ) *
            (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
            Y ^ (3 / 4 : ℝ))
        = (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (Real.sqrt (6 * Real.log (U_hi : ℝ)) *
            (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
            Y ^ (3 / 4 : ℝ)) := by ring
      _ = _ := by rw [hXsq]
  -- Piece 2 bound
  have hP2 : ∫ α in (0 : ℝ)..1, ‖M1Hi X Q_F Q0 α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖ ≤
      (X : ℝ) * (Real.sqrt (6 * Real.log (U_hi : ℝ)) *
        (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
          36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ)) := by
    obtain ⟨BM_h, _, hBM_h⟩ := norm_M1Per_le_const X Q_F (fun r => decide (Q0 < r))
    have hrew : (fun α => ‖M1Hi X Q_F Q0 α‖ * ‖W2 L_lo U_hi α‖ * ‖K α‖) =
        fun α => ‖W2 L_lo U_hi α‖ * (‖M1Hi X Q_F Q0 α‖ * ‖K α‖) := by ext α; ring
    rw [hrew]
    have hiMK2 : IntervalIntegrable (fun α => (‖M1Hi X Q_F Q0 α‖ * ‖K α‖) ^ 2) volume 0 1 :=
      (intervalIntegrable_const (c := (BM_h * (B.card : ℝ)) ^ 2)).mono_fun'
        (((measurable_M1Per X Q_F _).norm.mul hK_cont.norm.measurable).pow_const 2).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (by positivity) (mul_le_mul (hBM_h α) (hK_bd α) (norm_nonneg _)
            ((norm_nonneg _).trans (hBM_h 0))) 2)
    have hiWMK : IntervalIntegrable (fun α => ‖W2 L_lo U_hi α‖ * (‖M1Hi X Q_F Q0 α‖ * ‖K α‖)) volume 0 1 :=
      (intervalIntegrable_const (c := (6 * (X : ℝ)) * (BM_h * (B.card : ℝ)))).mono_fun'
        ((continuous_W2 L_lo U_hi).norm.measurable.mul
          ((measurable_M1Per X Q_F _).norm.mul hK_cont.norm.measurable)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun α => by
          dsimp only
          rw [Real.norm_of_nonneg (by positivity)]
          exact mul_le_mul (hW2_sup α) (mul_le_mul (hBM_h α) (hK_bd α) (norm_nonneg _)
            ((norm_nonneg _).trans (hBM_h 0))) (by positivity) (by positivity))
    have hcs := integral_mul_le_sqrt_mul_sqrt (fun _ => norm_nonneg _) (fun _ => by positivity)
      ((continuous_W2 L_lo U_hi).norm.pow 2 |>.intervalIntegrable 0 1) hiMK2 hiWMK
    have hmul_sq : (fun α => (‖M1Hi X Q_F Q0 α‖ * ‖K α‖) ^ 2) =
        fun α => ‖M1Hi X Q_F Q0 α‖ ^ 2 * ‖K α‖ ^ 2 := by ext α; ring
    rw [hmul_sq] at hcs
    have hMhi_loc : ∀ a b : ℝ, 0 ≤ b - a → b - a ≤ 1 / (H : ℝ) →
        ∫ θ in a..b, ‖M1Hi X Q_F Q0 θ‖ ^ 2 ≤
          4 * (X : ℝ) * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2 := by
      intro a b hab hlen
      have := M1Hi_local_le (X := X) hH400 hQ0 hab hlen
      rwa [← hQF_def] at this
    have hdlp := dlp_quad_bound (H := H) (by omega)
      ((measurable_M1Per X Q_F _).norm.pow_const 2)
      (fun θ => by dsimp only; rw [M1Per_periodic])
      (fun _ => sq_nonneg _)
      (Bf := BM_h ^ 2)
      (fun θ => pow_le_pow_left₀ (norm_nonneg _) (hBM_h θ) 2)
      (M1Per_L2_le (X := X) (by omega) (fun r => decide (Q0 < r))) hMhi_loc B
      (fun r hr => hH_ge r (Finset.mem_filter.mp (Finset.mem_filter.mp hr).1).2.2.1) sgn hsgn
    have hlogQF_nn : 0 ≤ Real.log (Q_F : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q_F by omega))
    have hlogY_nn : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
    have hdlp2 : ∫ θ in (0 : ℝ)..1, ‖M1Hi X Q_F Q0 θ‖ ^ 2 * ‖K θ‖ ^ 2 ≤
        (X : ℝ) * (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
          36 * (1 + Real.log (2 * Y))) ^ (1 / 2 : ℝ) * Y ^ 2 / (Q0 : ℝ) := by
      have hinner :
          54 * (H : ℝ) * (4 * (X : ℝ) * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2) *
            (12 * (X : ℝ) * Real.log (Q_F : ℝ)) ≤
          (X : ℝ) ^ 2 * (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ)) *
            Y ^ 2 / (Q0 : ℝ) ^ 2 := by
        have hrew1 : 54 * (H : ℝ) * (4 * (X : ℝ) * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 / (Q0 : ℝ) ^ 2) *
              (12 * (X : ℝ) * Real.log (Q_F : ℝ)) =
            ((X : ℝ) ^ 2 * (54 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ)) / (Q0 : ℝ) ^ 2) *
              (H : ℝ) := by ring
        rw [hrew1]
        calc _ ≤ ((X : ℝ) ^ 2 * (54 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ)) / (Q0 : ℝ) ^ 2) *
              (65 * Y ^ 2) := mul_le_mul_of_nonneg_left hH_le (by positivity)
          _ = _ := by ring
      have hprod := mul_le_mul (Real.sqrt_le_sqrt hinner) (Real.sqrt_le_sqrt hK4_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      refine (hdlp.trans hprod).trans_eq ?_
      rw [← Real.sqrt_mul (by positivity)]
      have hcomb : (X : ℝ) ^ 2 * (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ)) *
            Y ^ 2 / (Q0 : ℝ) ^ 2 * (36 * Y ^ 2 * (1 + Real.log (2 * Y))) =
          ((X : ℝ) ^ 2 * (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
            36 * (1 + Real.log (2 * Y))) * (Y ^ 2) ^ 2) / (Q0 : ℝ) ^ 2 := by ring
      rw [hcomb, Real.sqrt_div (by positivity), Real.sqrt_sq hQ0pos.le,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq hXpos.le, Real.sqrt_sq (sq_nonneg Y), Real.sqrt_eq_rpow]
    have hsqrt_dlp := Real.sqrt_le_sqrt hdlp2
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
      Real.sqrt_sq hYpos.le,
      Real.sqrt_eq_rpow ((54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
        36 * (1 + Real.log (2 * Y))) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 by norm_num] at hsqrt_dlp
    have hcomb := hcs.trans (mul_le_mul hW2_L2 hsqrt_dlp (Real.sqrt_nonneg _) (by positivity))
    refine hcomb.trans_eq ?_
    have hXsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
    calc Real.sqrt (6 * Real.log (U_hi : ℝ)) * Real.sqrt (X : ℝ) *
          (Real.sqrt (X : ℝ) *
            (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
              36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ))
        = (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (Real.sqrt (6 * Real.log (U_hi : ℝ)) *
            (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
              36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ)) := by ring
      _ = _ := by rw [hXsq]
  -- Step 4: Divide by (1/20) * X and conclude B.card < prsY.card / 2
  have hB_le : (B.card : ℝ) * (X : ℝ) < (X : ℝ) * (Y / (4 * Real.log (2 * Y))) := by
    have htot := hsum_B.trans (add_le_add hP1 hP2)
    have h20 : (B.card : ℝ) * (X : ℝ) ≤ (X : ℝ) * (20 * Real.sqrt (6 * Real.log (U_hi : ℝ)) *
        (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
        Y ^ (3 / 4 : ℝ) +
      20 * Real.sqrt (6 * Real.log (U_hi : ℝ)) *
        (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
          36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ)) := by
      have hrew20 : 20 * ((X : ℝ) * (Real.sqrt (6 * Real.log (U_hi : ℝ)) *
          (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
          Y ^ (3 / 4 : ℝ)) +
        (X : ℝ) * (Real.sqrt (6 * Real.log (U_hi : ℝ)) *
          (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
            36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ))) =
        (X : ℝ) * (20 * Real.sqrt (6 * Real.log (U_hi : ℝ)) *
          (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
          Y ^ (3 / 4 : ℝ) +
        20 * Real.sqrt (6 * Real.log (U_hi : ℝ)) *
          (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
            36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ)) := by ring
      linarith [htot, hrew20]
    have hsum_lt : 20 * Real.sqrt (6 * Real.log (U_hi : ℝ)) *
          (54 * 65 * 5 * C_E * 36 * (Real.log (X : ℝ)) ^ 3 * 36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) *
          Y ^ (3 / 4 : ℝ) +
        20 * Real.sqrt (6 * Real.log (U_hi : ℝ)) *
          (54 * 65 * 4 * (2 * Real.log (Q_F : ℝ) + 1) ^ 2 * 12 * Real.log (Q_F : ℝ) *
            36 * (1 + Real.log (2 * Y))) ^ (1 / 4 : ℝ) * Y / Real.sqrt (Q0 : ℝ) <
        Y / (4 * Real.log (2 * Y)) := by
      have hadd := add_lt_add hPiece1_small hPiece2_small
      have h84 : Y / (8 * Real.log (2 * Y)) + Y / (8 * Real.log (2 * Y)) = Y / (4 * Real.log (2 * Y)) := by ring
      linarith
    exact h20.trans_lt (mul_lt_mul_of_pos_left hsum_lt hXpos)
  have hB_lt : (B.card : ℝ) < Y / (4 * Real.log (2 * Y)) := by
    nlinarith [hB_le, hXpos]
  have h24 : Y / (2 * Real.log (2 * Y)) / 2 = Y / (4 * Real.log (2 * Y)) := by ring
  linarith [hprs_lo, hB_lt, h24]


end KcPWPS

end
