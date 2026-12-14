import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.PropSmallDivisorExp

open scoped BigOperators Classical
open Real

namespace Conjectures.Goldbach.Maynard11over21

section PropSmallDivisor



















private lemma log_le_rpow_div {x α : ℝ} (hx : 0 < x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have h1 : Real.log (x ^ α) ≤ x ^ α - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx α)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hα]
  linarith only [h1]

lemma h5PropSmallDivisor_log_rpow_le_const_rpow {E α : ℝ} (hE : 0 < E) (hα : 0 < α) :
    ∀ x : ℝ, 1 ≤ x → (Real.log x) ^ E ≤ (E / α) ^ E * x ^ α := by
  intro x hx
  have hx_pos : 0 < x := by linarith only [hx]
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ (E / α) * x ^ (α / E) := by
    have h0 := log_le_rpow_div hx_pos (div_pos hα hE)
    exact h0.trans_eq (by field_simp [hα.ne', hE.ne'])
  calc (Real.log x) ^ E
      ≤ ((E / α) * x ^ (α / E)) ^ E := Real.rpow_le_rpow hlog_nn h1 hE.le
    _ = (E / α) ^ E * (x ^ (α / E)) ^ E := Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _)
    _ = (E / α) ^ E * x ^ α := by rw [← Real.rpow_mul hx_pos.le, div_mul_cancel₀ _ hE.ne']

lemma h5PropSmallDivisor_y0Param_le_rpow {x η : ℝ} (hη : 0 < η)
    (hx : max 16 (Real.exp (Real.exp (1 / η))) ≤ x) :
    y0Param x ≤ x ^ η := by
  have hx16 : 16 ≤ x := (le_max_left _ _).trans hx
  have hxe : Real.exp (Real.exp (1 / η)) ≤ x := (le_max_right _ _).trans hx
  have hlogx : Real.exp (1 / η) ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hxe
  have hloglogx : 1 / η ≤ Real.log (Real.log x) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hlogx
  have hll_pos : 0 < Real.log (Real.log x) := lt_of_lt_of_le (by positivity) hloglogx
  have hexp : 1 / Real.log (Real.log x) ≤ η := by
    rw [div_le_iff₀ hll_pos]
    have h1 : 1 ≤ η * Real.log (Real.log x) := by
      have := (div_le_iff₀ hη).mp hloglogx
      linarith only [this]
    linarith only [h1]
  unfold y0Param
  exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx16]) hexp

lemma h5PropSmallDivisor_const_le_rpow_of_ge {C η x : ℝ} (hC : 0 < C) (hη : 0 < η)
    (hx : max 1 (C ^ (1 / η)) ≤ x) :
    C ≤ x ^ η := by
  have h1 : C ^ (1 / η) ≤ x := (le_max_right _ _).trans hx
  have h2 : (C ^ (1 / η)) ^ η ≤ x ^ η := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h1 hη.le
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel hη.ne', Real.rpow_one] at h2
  exact h2

private lemma dispersionE1_zero_H1 (a : ℤ) (Q R M N : ℝ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ) :
    dispersionE1 a Q R M N 0 lam α = 0 := by
  unfold dispersionE1
  apply Finset.sum_eq_zero; intro q _
  rw [mul_eq_zero]; right
  apply Finset.sum_eq_zero; intro r₁ _
  apply Finset.sum_eq_zero; intro r₂ _
  rw [mul_eq_zero]; right
  apply Finset.sum_eq_zero; intro n₁ _
  apply Finset.sum_eq_zero; intro n₂ _
  rw [mul_eq_zero]; right
  simp

private lemma dispersionE2_scale
    (a : ℤ) (Q R M N Δ : ℝ) (H₂ : ℕ) (lam : ℕ → ℕ → ℂ) (α : ℕ → ℂ)
    {S_l S_a : ℝ} (hSl : 0 < S_l) (hSa : 0 < S_a) :
    ‖dispersionE2 a Q R M N Δ H₂ lam α‖ =
      S_l ^ 2 * S_a ^ 2 *
        ‖dispersionE2 a Q R M N Δ H₂ (fun q r => lam q r / (S_l : ℂ))
          (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0)‖ := by
  have hSlC : (S_l : ℂ) ≠ 0 := by exact_mod_cast hSl.ne'
  have hSaC : (S_a : ℂ) ≠ 0 := by exact_mod_cast hSa.ne'
  have heq : dispersionE2 a Q R M N Δ H₂ lam α =
      (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ)) *
        dispersionE2 a Q R M N Δ H₂ (fun q r => lam q r / (S_l : ℂ))
          (fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0) := by
    unfold dispersionE2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q _
    rw [← mul_assoc, mul_comm (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ)), mul_assoc]
    apply congrArg (((SwitchSqrt.bumpFun ((q : ℝ) / Q) : ℝ) : ℂ) * ·)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro r₂ _
    rw [← mul_assoc, Finset.mul_sum]
    have hsplit : ∀ n₁ ∈ (dyadicIoc N).filter (fun n₁ => Nat.Coprime n₁ (q * r₁)),
        (lam q r₁ * starRingEnd ℂ (lam q r₂) / ((q * r₁ * r₂ : ℕ) : ℂ)) *
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            α n₁ * starRingEnd ℂ (α n₂) *
            ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
              SwitchSqrt.eC (
                ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) =
        (((S_l ^ 2 * S_a ^ 2 : ℝ) : ℂ) *
          ((lam q r₁ / (S_l : ℂ)) * starRingEnd ℂ (lam q r₂ / (S_l : ℂ)) / ((q * r₁ * r₂ : ℕ) : ℂ))) *
          (∑ n₂ ∈ (dyadicIoc N).filter (fun n₂ =>
              Nat.Coprime n₂ (q * r₂) ∧ Nat.Coprime n₁ n₂ ∧
              (q : ℤ) ∣ ((n₁ : ℤ) - (n₂ : ℤ)) ∧ Δ ≤ |(n₁ : ℝ) - (n₂ : ℝ)|),
            (if n₁ ∈ dyadicIoc N then α n₁ / (S_a : ℂ) else 0) *
              starRingEnd ℂ (if n₂ ∈ dyadicIoc N then α n₂ / (S_a : ℂ) else 0) *
            ∑ h ∈ (Finset.Icc (-(H₂ : ℤ)) (H₂ : ℤ)).erase 0,
              SwitchSqrt.bumpHat ((h : ℝ) * M / ((q * r₁ * r₂ : ℕ) : ℝ)) *
              SwitchSqrt.eC (
                ((a : ℝ) * (h : ℝ) * ((((n₁ * r₂ : ℕ) : ZMod (q * r₁))⁻¹).val : ℝ)) / ((q * r₁ : ℕ) : ℝ) +
                ((a : ℝ) * (h : ℝ) * ((((n₂ * q * r₁ : ℕ) : ZMod r₂)⁻¹).val : ℝ)) / (r₂ : ℝ))) := by
      intro n₁ hn₁
      have hn₁_dy : n₁ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₁).1
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro n₂ hn₂
      have hn₂_dy : n₂ ∈ dyadicIoc N := (Finset.mem_filter.mp hn₂).1
      rw [ite_eq_left hn₁_dy, ite_eq_left hn₂_dy, map_div₀, map_div₀,
        Complex.conj_ofReal, Complex.conj_ofReal]
      simp only [← mul_assoc]
      apply congrArg (· * _)
      push_cast
      field_simp [hSlC, hSaC]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hsplit
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]



noncomputable def h5PropSmallDivisor_shellD1 (k : ℕ) : ℝ := (2 : ℝ) ^ k / 2

noncomputable def h5PropSmallDivisor_shellD (D₁ D₂ : ℝ) (bD : Bool) : ℝ :=
  if bD then 2 * D₁ * D₂ else D₁ * D₂

noncomputable def h5PropSmallDivisor_shellU (Q₁ D₁ : ℝ) (bU : Bool) : ℝ :=
  if bU then Q₁ / D₁ else Q₁ / (2 * D₁)

noncomputable def h5PropSmallDivisor_shellV (Q₂ D₂ : ℝ) (bV : Bool) : ℝ :=
  if bV then Q₂ / D₂ else Q₂ / (2 * D₂)

noncomputable def h5PropSmallDivisor_shellR (U V : ℝ) (bR : Bool) : ℝ :=
  if bR then 2 * U * V else U * V

private lemma dyadic_smooth_cover {x : ℝ} (hx : 16 ≤ x) {d : ℕ} (hd1 : 1 ≤ d)
    (hdy : (d : ℝ) < y0Param x) :
    ∃ k ∈ Finset.range (⌊2 * Real.log x⌋₊ + 2),
      d ∈ dyadicIoc (h5PropSmallDivisor_shellD1 k) ∧ h5PropSmallDivisor_shellD1 k < y0Param x ∧ (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD1 k := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hy0_le_x : y0Param x ≤ x := by
    have hlog16 : 1 < Real.log (16 : ℝ) := by
      have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
      simpa using Real.log_lt_log (Real.exp_pos 1) h1
    have hlogx : 1 < Real.log x := hlog16.trans_le (Real.log_le_log (by norm_num) hx)
    have hll_ge1 : 1 ≤ Real.log (Real.log x) := by
      have hlog2 := Real.log_two_gt_d9
      have hlog16_val : Real.log (16 : ℝ) = 4 * Real.log 2 := by
        have : (16 : ℝ) = 2 ^ 4 := by norm_num
        rw [this, Real.log_pow]; norm_num
      have hlogx_gt : Real.exp 1 < Real.log x := by
        have := Real.exp_one_lt_d9
        have := Real.log_le_log (by norm_num) hx
        linarith
      exact (by simpa using Real.log_lt_log (Real.exp_pos 1) hlogx_gt : 1 < Real.log (Real.log x)).le
    unfold y0Param
    conv_rhs => rw [← Real.rpow_one x]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hx])
      (div_le_one_of_le₀ hll_ge1 (by linarith only [hll_ge1]))
  by_cases hd_eq1 : d = 1
  · subst hd_eq1
    refine ⟨0, Finset.mem_range.mpr (by omega), ?_, ?_, ?_⟩
    · unfold dyadicIoc h5PropSmallDivisor_shellD1
      have hfl1 : ⌊((2 : ℝ) ^ 0 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
      have hfl2 : ⌊2 * ((2 : ℝ) ^ 0 / 2 : ℝ)⌋₊ = 1 := by norm_num
      rw [hfl1, hfl2]; exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    · dsimp only [h5PropSmallDivisor_shellD1]; norm_num; push_cast at hdy; linarith only [hdy]
    · dsimp only [h5PropSmallDivisor_shellD1]; norm_num
  · have hd2 : 2 ≤ d := by omega
    set m : ℕ := Nat.log 2 (d - 1)
    set k : ℕ := m + 1
    have hpow_lo : 2 ^ m < d := by
      have h1 : 2 ^ m ≤ d - 1 := Nat.pow_log_le_self 2 (by omega : d - 1 ≠ 0)
      omega
    have hpow_hi : d ≤ 2 ^ k := by
      have h1 : d - 1 < 2 ^ k := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (d - 1)
      omega
    have hD1_eq : h5PropSmallDivisor_shellD1 k = ((2 ^ m : ℕ) : ℝ) := by
      dsimp only [h5PropSmallDivisor_shellD1, k]; rw [pow_succ]; push_cast; ring
    have h2D1_eq : 2 * h5PropSmallDivisor_shellD1 k = ((2 ^ k : ℕ) : ℝ) := by
      dsimp only [h5PropSmallDivisor_shellD1]; push_cast; ring
    have hm_lt : (m : ℝ) < 2 * Real.log x := by
      have h1 : ((2 ^ m : ℕ) : ℝ) < x := lt_of_lt_of_le (lt_trans (by exact_mod_cast hpow_lo) hdy) hy0_le_x
      have hlog_pow : Real.log ((2 ^ m : ℕ) : ℝ) < Real.log x :=
        Real.log_lt_log (by positivity) h1
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat] at hlog_pow
      have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      nlinarith only [hlog_pow, hlog2, show (0 : ℝ) ≤ (m : ℝ) by positivity]
    have hk_lt : k < ⌊2 * Real.log x⌋₊ + 2 := by
      have hm_le : m ≤ ⌊2 * Real.log x⌋₊ := Nat.le_floor hm_lt.le
      omega
    refine ⟨k, Finset.mem_range.mpr hk_lt, ?_, ?_, ?_⟩
    · unfold dyadicIoc
      rw [h2D1_eq, hD1_eq, Nat.floor_natCast, Nat.floor_natCast]
      exact Finset.mem_Ioc.mpr ⟨hpow_lo, hpow_hi⟩
    · rw [hD1_eq]; exact lt_trans (by exact_mod_cast hpow_lo) hdy
    · rw [hD1_eq]
      have h1 : (1 : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow m 2 (by norm_num)
      linarith only [h1]

private lemma binary_prod_cover {A B : ℝ} (hA : (1 : ℝ) / 2 ≤ A) (hB : (1 : ℝ) / 2 ≤ B)
    {a b : ℕ} (ha : a ∈ dyadicIoc A) (hb : b ∈ dyadicIoc B) :
    ∃ bit : Bool,
      let S := if bit then 2 * A * B else A * B
      (1 : ℝ) / 2 ≤ S ∧ a * b ∈ dyadicIoc S := by
  have hA_pos : 0 < A := by linarith only [hA]
  have hB_pos : 0 < B := by linarith only [hB]
  have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
  have hb1 : 1 ≤ b := by have := (Finset.mem_Ioc.mp hb).1; omega
  have ha_gt : A < (a : ℝ) := by
    have h1 : (⌊A⌋₊ : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp ha).1
    linarith [Nat.lt_floor_add_one A]
  have hb_gt : B < (b : ℝ) := by
    have h1 : (⌊B⌋₊ : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hb).1
    linarith [Nat.lt_floor_add_one B]
  have ha_le : (a : ℝ) ≤ 2 * A := (Nat.cast_le.mpr (Finset.mem_Ioc.mp ha).2).trans (Nat.floor_le (by positivity))
  have hb_le : (b : ℝ) ≤ 2 * B := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hb).2).trans (Nat.floor_le (by positivity))
  have hab_gt : A * B < ((a * b : ℕ) : ℝ) := by
    push_cast; exact mul_lt_mul'' ha_gt hb_gt hA_pos.le hB_pos.le
  have hab_le : ((a * b : ℕ) : ℝ) ≤ 4 * A * B := by
    push_cast
    have hm := mul_le_mul ha_le hb_le (Nat.cast_nonneg _) (by positivity)
    linarith only [hm]
  by_cases hlo : a * b ≤ ⌊2 * A * B⌋₊
  · refine ⟨false, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 ≤ ⌊2 * A * B⌋₊ := le_trans (Nat.mul_pos ha1 hb1) hlo
      have h2 : (1 : ℝ) ≤ 2 * A * B := (by exact_mod_cast h1 : (1 : ℝ) ≤ (⌊2 * A * B⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
      linarith only [h2]
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold dyadicIoc
      have hlt : ⌊A * B⌋₊ < a * b := by
        have h1 : (⌊A * B⌋₊ : ℝ) < ((a * b : ℕ) : ℝ) := (Nat.floor_le (by positivity)).trans_lt hab_gt
        exact_mod_cast h1
      refine Finset.mem_Ioc.mpr ⟨hlt, ?_⟩
      simpa only [mul_assoc] using hlo
  · refine ⟨true, ?_, ?_⟩
    · simp only [↓reduceIte]; nlinarith only [hA, hB]
    · simp only [↓reduceIte]; unfold dyadicIoc
      have hle4 : a * b ≤ ⌊2 * (2 * A * B)⌋₊ := Nat.le_floor (by linarith only [hab_le])
      exact Finset.mem_Ioc.mpr ⟨by omega, hle4⟩

private lemma binary_quot_cover {Q D₁ : ℝ} (hQ : (1 : ℝ) / 2 ≤ Q) (hD₁ : (1 : ℝ) / 2 ≤ D₁)
    {q d u : ℕ} (hq : q ∈ dyadicIoc Q) (hd : d ∈ dyadicIoc D₁) (hmul : d * u = q) :
    ∃ bit : Bool,
      let U := if bit then Q / D₁ else Q / (2 * D₁)
      (1 : ℝ) / 2 ≤ U ∧ u ∈ dyadicIoc U := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hD₁_pos : 0 < D₁ := by linarith only [hD₁]
  have hq1 : 1 ≤ q := by have := (Finset.mem_Ioc.mp hq).1; omega
  have hd1 : 1 ≤ d := by have := (Finset.mem_Ioc.mp hd).1; omega
  have hu1 : 1 ≤ u := by
    by_contra h0; push Not at h0; have : u = 0 := by omega
    rw [this, mul_zero] at hmul; omega
  have hq_gt : Q < (q : ℝ) := by
    have h1 : (⌊Q⌋₊ : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hq).1
    linarith [Nat.lt_floor_add_one Q]
  have hq_le : (q : ℝ) ≤ 2 * Q := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hq).2).trans (Nat.floor_le (by positivity))
  have hd_gt : D₁ < (d : ℝ) := by
    have h1 : (⌊D₁⌋₊ : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
    linarith [Nat.lt_floor_add_one D₁]
  have hd_le : (d : ℝ) ≤ 2 * D₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd).2).trans (Nat.floor_le (by positivity))
  have hmulR : (d : ℝ) * (u : ℝ) = (q : ℝ) := by exact_mod_cast hmul
  have hu_gt : Q / (2 * D₁) < (u : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]
    have h1 : (d : ℝ) * (u : ℝ) ≤ (2 * D₁) * (u : ℝ) := mul_le_mul_of_nonneg_right hd_le (Nat.cast_nonneg _)
    linarith only [hq_gt, hmulR, h1]
  have hu_lt : (u : ℝ) < 2 * Q / D₁ := by
    rw [lt_div_iff₀ hD₁_pos]
    have h1 : (u : ℝ) * D₁ < (u : ℝ) * (d : ℝ) := mul_lt_mul_of_pos_left hd_gt (by positivity)
    linarith only [hq_le, hmulR, h1]
  by_cases hlo : u ≤ ⌊Q / D₁⌋₊
  · refine ⟨false, ?_, ?_⟩
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : 1 ≤ ⌊Q / D₁⌋₊ := le_trans hu1 hlo
      have h2 : (1 : ℝ) ≤ Q / D₁ := (by exact_mod_cast h1 : (1 : ℝ) ≤ (⌊Q / D₁⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
      rw [show Q / (2 * D₁) = (Q / D₁) / 2 by ring]
      linarith only [h2]
    · simp only [Bool.false_eq_true, ↓reduceIte]; unfold dyadicIoc
      have hlt : ⌊Q / (2 * D₁)⌋₊ < u := by
        have h1 : (⌊Q / (2 * D₁)⌋₊ : ℝ) < (u : ℝ) := (Nat.floor_le (by positivity)).trans_lt hu_gt
        exact_mod_cast h1
      have h2eq : 2 * (Q / (2 * D₁)) = Q / D₁ := by field_simp [hD₁_pos.ne']
      rw [h2eq]
      exact Finset.mem_Ioc.mpr ⟨hlt, hlo⟩
  · refine ⟨true, ?_, ?_⟩
    · simp only [↓reduceIte]
      have hd_le_q : (d : ℝ) ≤ (q : ℝ) := by
        have : d ≤ q := by rw [← hmul]; exact Nat.le_mul_of_pos_right d (by omega)
        exact_mod_cast this
      rw [le_div_iff₀ hD₁_pos]
      linarith only [hd_gt, hd_le_q, hq_le]
    · simp only [↓reduceIte]; unfold dyadicIoc
      have hle2 : u ≤ ⌊2 * (Q / D₁)⌋₊ := Nat.le_floor (by rw [← mul_div_assoc]; exact hu_lt.le)
      exact Finset.mem_Ioc.mpr ⟨by omega, hle2⟩



private noncomputable def sdSgn (a : ℤ) (M N : ℝ) (α β : ℕ → ℂ) (q₁ q₂ : ℕ) : ℂ :=
  if bilinearDisc a (q₁ * q₂) M N α β = 0 then 0
  else starRingEnd ℂ (bilinearDisc a (q₁ * q₂) M N α β) /
    ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ)

private lemma norm_sdSgn_le_one (a : ℤ) (M N : ℝ) (α β : ℕ → ℂ) (q₁ q₂ : ℕ) :
    ‖sdSgn a M N α β q₁ q₂‖ ≤ 1 := by
  unfold sdSgn
  split_ifs with h0
  · simp
  · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr h0)]

private lemma sdSgn_mul_bilinearDisc (a : ℤ) (M N : ℝ) (α β : ℕ → ℂ) (q₁ q₂ : ℕ) :
    sdSgn a M N α β q₁ q₂ * bilinearDisc a (q₁ * q₂) M N α β =
      ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) := by
  unfold sdSgn
  split_ifs with h0
  · simp [h0]
  · set z := bilinearDisc a (q₁ * q₂) M N α β
    have hzn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
    rw [div_mul_eq_mul_div, Complex.conj_mul', sq, mul_div_cancel_left₀ _ hzn]

private noncomputable def sdShellC (a : ℤ) (x M N Q₁ Q₂ D₁ D₂ : ℝ) (α β : ℕ → ℂ)
    (d u v : ℕ) : ℂ :=
  ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
    if d₁ * d₂ = d ∧
       d₁ * u ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
       d₂ * v ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
       smoothPart (z0Param x) (d₁ * u) = d₁ ∧
       smoothPart (z0Param x) (d₂ * v) = d₂ ∧
       IsRoughGt (z0Param x) u ∧ IsRoughGt (z0Param x) v ∧
       (d₁ : ℝ) < y0Param x ∧ (d₂ : ℝ) < y0Param x
    then sdSgn a M N α β (d₁ * u) (d₂ * v) else 0

private noncomputable def sdShellLam (a : ℤ) (x M N Q₁ Q₂ D₁ D₂ U V : ℝ) (α β : ℕ → ℂ)
    (d b : ℕ) : ℂ :=
  ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
    if u * v = b then sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v else 0

private lemma norm_sdShellC_le (a : ℤ) (x M N Q₁ Q₂ D₁ D₂ : ℝ) (α β : ℕ → ℂ)
    {d u v : ℕ} (hd : 1 ≤ d) :
    ‖sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v‖ ≤ (d.divisors.card : ℝ) := by
  unfold sdShellC
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ d₁ ∈ dyadicIoc D₁, ‖∑ d₂ ∈ dyadicIoc D₂,
        if d₁ * d₂ = d ∧ d₁ * u ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
           d₂ * v ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
           smoothPart (z0Param x) (d₁ * u) = d₁ ∧ smoothPart (z0Param x) (d₂ * v) = d₂ ∧
           IsRoughGt (z0Param x) u ∧ IsRoughGt (z0Param x) v ∧
           (d₁ : ℝ) < y0Param x ∧ (d₂ : ℝ) < y0Param x
        then sdSgn a M N α β (d₁ * u) (d₂ * v) else 0‖ ≤
      ∑ d₁ ∈ (dyadicIoc D₁).filter (fun d₁ => d₁ ∣ d), (1 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun d₁ hd₁ => ?_
    have hd₁1 : 1 ≤ d₁ := by have := (Finset.mem_Ioc.mp hd₁).1; omega
    by_cases hdvd : d₁ ∣ d
    · rw [ite_eq_left hdvd]
      refine (norm_sum_le _ _).trans ?_
      have hcol : ∑ d₂ ∈ dyadicIoc D₂, ‖if d₁ * d₂ = d ∧
            d₁ * u ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
            d₂ * v ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
            smoothPart (z0Param x) (d₁ * u) = d₁ ∧ smoothPart (z0Param x) (d₂ * v) = d₂ ∧
            IsRoughGt (z0Param x) u ∧ IsRoughGt (z0Param x) v ∧
            (d₁ : ℝ) < y0Param x ∧ (d₂ : ℝ) < y0Param x
          then sdSgn a M N α β (d₁ * u) (d₂ * v) else 0‖ ≤
          ∑ d₂ ∈ dyadicIoc D₂, if d₂ = d / d₁ then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun d₂ _ => ?_
        split_ifs with h1c h2c
        · exact norm_sdSgn_le_one a M N α β (d₁ * u) (d₂ * v)
        · exfalso; apply h2c
          have : d₁ * d₂ = d := h1c.1
          rw [← this, Nat.mul_div_cancel_left _ (by omega)]
        · rw [norm_zero]; exact zero_le_one
        · rw [norm_zero]
      refine hcol.trans ?_
      rw [Finset.sum_ite_eq']
      split_ifs <;> norm_num
    · rw [ite_eq_right hdvd]
      have hz : ∀ d₂ ∈ dyadicIoc D₂, (if d₁ * d₂ = d ∧
            d₁ * u ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
            d₂ * v ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
            smoothPart (z0Param x) (d₁ * u) = d₁ ∧ smoothPart (z0Param x) (d₂ * v) = d₂ ∧
            IsRoughGt (z0Param x) u ∧ IsRoughGt (z0Param x) v ∧
            (d₁ : ℝ) < y0Param x ∧ (d₂ : ℝ) < y0Param x
          then sdSgn a M N α β (d₁ * u) (d₂ * v) else 0) = 0 := fun d₂ _ =>
        ite_eq_right (fun hall => hdvd ⟨d₂, hall.1.symm⟩)
      rw [Finset.sum_eq_zero hz, norm_zero]
  refine h1.trans ?_
  have hsub : (dyadicIoc D₁).filter (fun d₁ => d₁ ∣ d) ⊆ d.divisors := fun d₁ hd₁ =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hd₁).2, by omega⟩
  simpa using (Nat.cast_le (α := ℝ).mpr (Finset.card_le_card hsub))

private lemma sdShellC_eq_zero_of_gt {a : ℤ} {x M N Q₁ Q₂ D₁ D₂ : ℝ} {α β : ℕ → ℂ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) {d u v : ℕ} (hgt : 4 * D₁ * D₂ < (d : ℝ)) :
    sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v = 0 := by
  unfold sdShellC
  apply Finset.sum_eq_zero; intro d₁ hd₁
  apply Finset.sum_eq_zero; intro d₂ hd₂
  refine ite_eq_right (fun hall => ?_)
  have h1 : (d₁ : ℝ) ≤ 2 * D₁ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd₁).2).trans (Nat.floor_le (by positivity))
  have h2 : (d₂ : ℝ) ≤ 2 * D₂ := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hd₂).2).trans (Nat.floor_le (by positivity))
  have hmul : (d : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by rw [← hall.1]; push_cast; rfl
  have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
  linarith only [hgt, hmul, hm]

private lemma norm_sdShellLam_le (a : ℤ) (x M N Q₁ Q₂ D₁ D₂ U V : ℝ) (α β : ℕ → ℂ)
    {d b : ℕ} (hd : 1 ≤ d) (hb : 1 ≤ b) :
    ‖sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β d b‖ ≤ (d.divisors.card : ℝ) * (b.divisors.card : ℝ) := by
  unfold sdShellLam
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ u ∈ dyadicIoc U, ‖∑ v ∈ dyadicIoc V,
        if u * v = b then sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v else 0‖ ≤
      ∑ u ∈ (dyadicIoc U).filter (fun u => u ∣ b), (d.divisors.card : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun u hu => ?_
    have hu1 : 1 ≤ u := by have := (Finset.mem_Ioc.mp hu).1; omega
    by_cases hdvd : u ∣ b
    · rw [ite_eq_left hdvd]
      refine (norm_sum_le _ _).trans ?_
      have hcol : ∑ v ∈ dyadicIoc V, ‖if u * v = b then sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v else 0‖ ≤
          ∑ v ∈ dyadicIoc V, if v = b / u then (d.divisors.card : ℝ) else 0 := by
        refine Finset.sum_le_sum fun v _ => ?_
        split_ifs with h1c h2c
        · exact norm_sdShellC_le a x M N Q₁ Q₂ D₁ D₂ α β hd
        · exfalso; apply h2c; rw [← h1c, Nat.mul_div_cancel_left _ (by omega)]
        · rw [norm_zero]; exact Nat.cast_nonneg _
        · rw [norm_zero]
      refine hcol.trans ?_
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact le_rfl
      · exact Nat.cast_nonneg _
    · rw [ite_eq_right hdvd]
      have hz : ∀ v ∈ dyadicIoc V, (if u * v = b then sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v else 0) = 0 :=
        fun v _ => ite_eq_right (fun h => hdvd ⟨v, h.symm⟩)
      rw [Finset.sum_eq_zero hz, norm_zero]
  refine h1.trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsub : (dyadicIoc U).filter (fun u => u ∣ b) ⊆ b.divisors := fun u hu =>
    Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hu).2, by omega⟩
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg _)

private lemma sdShellLam_eq_zero_of_gt {a : ℤ} {x M N Q₁ Q₂ D₁ D₂ U V : ℝ} {α β : ℕ → ℂ}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) (hU : 0 ≤ U) (hV : 0 ≤ V) {d b : ℕ}
    (hgt : 4 * D₁ * D₂ < (d : ℝ) ∨ 4 * U * V < (b : ℝ)) :
    sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β d b = 0 := by
  unfold sdShellLam
  apply Finset.sum_eq_zero; intro u hu
  apply Finset.sum_eq_zero; intro v hv
  rcases hgt with hgt_d | hgt_b
  · split_ifs
    · exact sdShellC_eq_zero_of_gt hD₁ hD₂ hgt_d
    · rfl
  · refine ite_eq_right (fun hmul => ?_)
    have h1 : (u : ℝ) ≤ 2 * U := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hu).2).trans (Nat.floor_le (by positivity))
    have h2 : (v : ℝ) ≤ 2 * V := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hv).2).trans (Nat.floor_le (by positivity))
    have hmulR : (b : ℝ) = (u : ℝ) * (v : ℝ) := by rw [← hmul]; push_cast; rfl
    have hm := mul_le_mul h1 h2 (Nat.cast_nonneg _) (by positivity)
    linarith only [hgt_b, hmulR, hm]

private lemma sdShellLam_divisorBounded {a : ℤ} {x M N Q₁ Q₂ D₁ D₂ U V B₀' : ℝ}
    (hB : 2 ≤ B₀') (α β : ℕ → ℂ) :
    LamDivisorBounded B₀' (sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β) := by
  intro d b hd hb
  refine (norm_sdShellLam_le a x M N Q₁ Q₂ D₁ D₂ U V α β hd hb).trans ?_
  have hd_le : (d.divisors.card : ℝ) ≤ ((d * b).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos hd hb).ne' (dvd_mul_right d b))
  have hb_le : (b.divisors.card : ℝ) ≤ ((d * b).divisors.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd (Nat.mul_pos hd hb).ne' (dvd_mul_left b d))
  have h1 : (1 : ℝ) ≤ ((d * b).divisors.card : ℝ) := by
    exact_mod_cast divisors_card_pos_of_pos (Nat.mul_pos hd hb)
  calc (d.divisors.card : ℝ) * (b.divisors.card : ℝ)
      ≤ ((d * b).divisors.card : ℝ) * ((d * b).divisors.card : ℝ) :=
        mul_le_mul hd_le hb_le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ = ((d * b).divisors.card : ℝ) ^ (2 : ℝ) := by rw [← sq, Real.rpow_two]
    _ ≤ ((d * b).divisors.card : ℝ) ^ B₀' := Real.rpow_le_rpow_of_exponent_le h1 hB

private lemma sdShellLam_roughSupported (a : ℤ) (x M N Q₁ Q₂ D₁ D₂ U V : ℝ) (α β : ℕ → ℂ) :
    LamRoughSupported (z0Param x) (sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β) := by
  intro d b hne
  unfold sdShellLam at hne
  obtain ⟨u, _, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨v, _, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hmul : u * v = b := by by_contra h; exact hv (ite_eq_right h)
  have hc_ne : sdShellC a x M N Q₁ Q₂ D₁ D₂ α β d u v ≠ 0 := by
    rw [ite_eq_left hmul] at hv; exact hv
  unfold sdShellC at hc_ne
  obtain ⟨d₁, _, hd₁⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc_ne
  obtain ⟨d₂, _, hd₂⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd₁
  have hcond : d₁ * d₂ = d ∧
      d₁ * u ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs) ∧
      d₂ * v ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs) ∧
      smoothPart (z0Param x) (d₁ * u) = d₁ ∧
      smoothPart (z0Param x) (d₂ * v) = d₂ ∧
      IsRoughGt (z0Param x) u ∧ IsRoughGt (z0Param x) v ∧
      (d₁ : ℝ) < y0Param x ∧ (d₂ : ℝ) < y0Param x := by
    by_contra hnc; exact hd₂ (ite_eq_right hnc)
  intro p hp hdvd
  rw [← hmul] at hdvd
  rcases hp.dvd_mul.mp hdvd with hpu | hpv
  · exact hcond.2.2.2.2.2.1 p hp hpu
  · exact hcond.2.2.2.2.2.2.1 p hp hpv

private lemma sdShell_sum_identity
    (a : ℤ) (x M N Q₁ Q₂ D₁ D₂ D U V R : ℝ) (α β : ℕ → ℂ) :
    let Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
    let Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
    ((∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        if smoothPart (z0Param x) q₁ ∈ dyadicIoc D₁ ∧
           smoothPart (z0Param x) q₂ ∈ dyadicIoc D₂ ∧
           smoothPart (z0Param x) q₁ * smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
           roughPart (z0Param x) q₁ ∈ dyadicIoc U ∧
           roughPart (z0Param x) q₂ ∈ dyadicIoc V ∧
           roughPart (z0Param x) q₁ * roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
           (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧
           (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
        then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0 : ℝ) : ℂ) =
    ∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
      ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
        sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β d b * (1 : ℂ) *
          ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (d * b) (m * n) := by
  dsimp only
  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  set z₀ := z0Param x
  set y₀ := y0Param x

  have hbil_eq : ∀ q : ℕ,
      (∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a q (m * n)) =
      bilinearDisc a q M N α β := fun q => by
    unfold bilinearDisc
    apply Finset.sum_congr rfl; intro m _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; ring

  have hrhs_exp :
      (∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
        ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
          sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β d b * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (d * b) (m * n)) =
      ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
        if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
           d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
           smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
           IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧
           (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
        then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0 := by
    simp_rw [hbil_eq, mul_one]
    unfold sdShellLam sdShellC

    have h1 : (∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
        ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
          (∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
            if u * v = b then
              (∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
                if d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                   smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                   IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧
                   (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                then sdSgn a M N α β (d₁ * u) (d₂ * v) else 0)
            else 0) * bilinearDisc a (d * b) M N α β) =
      ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
        ∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
          ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
            if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
               smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
               IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧
               (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
            then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0 := by
      have hpush : ∀ d b,
          (∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
            if u * v = b then
              (∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
                if d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                   smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                   IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧
                   (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                then sdSgn a M N α β (d₁ * u) (d₂ * v) else 0)
            else 0) * bilinearDisc a (d * b) M N α β =
          ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
            if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
               smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
               IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧
               (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
            then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0 := by
        intro d b
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro v _
        by_cases huv : u * v = b
        · rw [ite_eq_left huv, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro d₁ _
          rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro d₂ _
          by_cases hc : d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
              smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
              IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          · rw [ite_eq_left hc, ite_eq_left ⟨huv, hc⟩]
          · rw [ite_eq_right hc, zero_mul, ite_eq_right (fun h => hc h.2)]
        · rw [ite_eq_right huv, zero_mul]; symm
          apply Finset.sum_eq_zero; intro d₁ _
          apply Finset.sum_eq_zero; intro d₂ _
          exact ite_eq_right (fun h => huv h.1)
      simp_rw [hpush]

      have hswap_b : ∀ d,
          (∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
            ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
              if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                 smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                 IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
              then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0) =
          ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
            ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
              if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                 smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                 IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
              then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0 := by
        intro d
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d₁ _
        exact Finset.sum_comm
      simp_rw [hswap_b]
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro v _
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d₁ _
      exact Finset.sum_comm
    rw [h1]

    have hcol : ∀ u ∈ dyadicIoc U, ∀ v ∈ dyadicIoc V, ∀ d₁ ∈ dyadicIoc D₁, ∀ d₂ ∈ dyadicIoc D₂,
        (∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
          ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
            if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
               smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
               IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
            then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0) =
        if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
           d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
           smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
           IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
        then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0 := by
      intro u _ v _ d₁ _ d₂ _
      by_cases hc : d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
          d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
          smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
          IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
      · rw [ite_eq_left hc]
        have hcop_1 : Nat.Coprime (d₁ * u) a.natAbs := (Finset.mem_filter.mp hc.1).2
        have hcop_2 : Nat.Coprime (d₂ * v) a.natAbs := (Finset.mem_filter.mp hc.2.1).2
        have hcop_d : Nat.Coprime (d₁ * d₂) a.natAbs :=
          (hcop_1.coprime_dvd_left (dvd_mul_right d₁ u)).mul_left (hcop_2.coprime_dvd_left (dvd_mul_right d₂ v))
        have hcop_b : Nat.Coprime (u * v) a.natAbs :=
          (hcop_1.coprime_dvd_left (dvd_mul_left u d₁)).mul_left (hcop_2.coprime_dvd_left (dvd_mul_left v d₂))
        have hd_mem : d₁ * d₂ ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs) :=
          Finset.mem_filter.mpr ⟨hc.2.2.1, hcop_d⟩
        have hb_mem : u * v ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs) :=
          Finset.mem_filter.mpr ⟨hc.2.2.2.1, hcop_b⟩
        have hinner : ∀ d,
            (∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
              if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                 smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                 IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
              then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0) =
            if d₁ * d₂ = d then
              sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * (u * v)) M N α β
            else 0 := by
          intro d
          by_cases hd_eq : d₁ * d₂ = d
          · rw [ite_eq_left hd_eq]
            have hstep : ∀ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
                (if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                    smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                    IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                 then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0) =
                if u * v = b then
                  sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β
                else 0 := fun b _ => by
              by_cases hbe : u * v = b
              · rw [ite_eq_left hbe, ite_eq_left ⟨hbe, hd_eq, hc.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
                  hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
              · rw [ite_eq_right hbe, ite_eq_right (fun h => hbe h.1)]
            rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq _ (u * v), ite_eq_left hb_mem]
          · rw [ite_eq_right hd_eq]
            apply Finset.sum_eq_zero; intro b _; exact ite_eq_right (fun h => hd_eq h.2.1)
        simp_rw [hinner]
        rw [Finset.sum_ite_eq _ (d₁ * d₂), ite_eq_left hd_mem]
        have hmul_eq : (d₁ * d₂) * (u * v) = (d₁ * u) * (d₂ * v) := by ring
        rw [hmul_eq, sdSgn_mul_bilinearDisc]
      · rw [ite_eq_right hc]
        apply Finset.sum_eq_zero; intro d hd
        apply Finset.sum_eq_zero; intro b hb
        refine ite_eq_right (fun hall => hc ?_)
        have hd_dy : d₁ * d₂ ∈ dyadicIoc D := hall.2.1 ▸ (Finset.mem_filter.mp hd).1
        have hb_dy : u * v ∈ dyadicIoc R := hall.1 ▸ (Finset.mem_filter.mp hb).1
        exact ⟨hall.2.2.1, hall.2.2.2.1, hd_dy, hb_dy, hall.2.2.2.2.1, hall.2.2.2.2.2.1,
          hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2⟩
    have h2 : (∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
          ∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
            ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
              if u * v = b ∧ d₁ * d₂ = d ∧ d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
                 smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
                 IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
              then sdSgn a M N α β (d₁ * u) (d₂ * v) * bilinearDisc a (d * b) M N α β else 0) =
        ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
          if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
             d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0 :=
      Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv =>
        Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hcol u hu v hv d₁ hd₁ d₂ hd₂
    rw [h2]

    have hsw1 : ∀ u, (∑ v ∈ dyadicIoc V, ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂,
          if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
             d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0) =
        ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂, ∑ v ∈ dyadicIoc V,
          if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
             d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0 := fun u => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d₁ _; exact Finset.sum_comm
    simp_rw [hsw1]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro d₁ _
    exact Finset.sum_comm
  rw [hrhs_exp]

  push_cast
  have hmid : (∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
        if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
           d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
           smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
           IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
        then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0) =
      ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
        ∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧
             d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := by
    have hins : ∀ d₁ d₂ u v,
        (if d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
            d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
            smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
            IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
         then ((‖bilinearDisc a ((d₁ * u) * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0) =
        ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧
             d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := by
      intro d₁ d₂ u v
      by_cases hc : d₁ * u ∈ Qset₁ ∧ d₂ * v ∈ Qset₂ ∧
          d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
          smoothPart z₀ (d₁ * u) = d₁ ∧ smoothPart z₀ (d₂ * v) = d₂ ∧
          IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
      · rw [ite_eq_left hc]; symm
        have hq1_inner : ∀ q₁ ∈ Qset₁,
            (∑ q₂ ∈ Qset₂,
              if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧
                 d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
                 smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
                 IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
              then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
            if d₁ * u = q₁ then ((‖bilinearDisc a (q₁ * (d₂ * v)) M N α β‖ : ℝ) : ℂ) else 0 := by
          intro q₁ _
          by_cases hq1e : d₁ * u = q₁
          · rw [ite_eq_left hq1e]
            have hq2s : ∀ q₂ ∈ Qset₂,
                (if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧
                    d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
                    smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
                    IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                 then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
                if d₂ * v = q₂ then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := fun q₂ _ => by
              by_cases hq2e : d₂ * v = q₂
              · rw [ite_eq_left hq2e, ite_eq_left ⟨hq1e, hq2e, hc.2.2.1, hc.2.2.2.1,
                  hq1e ▸ hc.2.2.2.2.1, hq2e ▸ hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1,
                  hc.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2⟩]
              · rw [ite_eq_right hq2e, ite_eq_right (fun h => hq2e h.2.1)]
            rw [Finset.sum_congr rfl hq2s, Finset.sum_ite_eq _ (d₂ * v), ite_eq_left hc.2.1]
          · rw [ite_eq_right hq1e]
            apply Finset.sum_eq_zero; intro q₂ _; exact ite_eq_right (fun h => hq1e h.1)
        rw [Finset.sum_congr rfl hq1_inner, Finset.sum_ite_eq _ (d₁ * u), ite_eq_left hc.1]
      · rw [ite_eq_right hc]; symm
        apply Finset.sum_eq_zero; intro q₁ hq₁
        apply Finset.sum_eq_zero; intro q₂ hq₂
        refine ite_eq_right (fun hall => hc ?_)
        exact ⟨hall.1.symm ▸ hq₁, hall.2.1.symm ▸ hq₂, hall.2.2.1, hall.2.2.2.1,
          hall.1.symm ▸ hall.2.2.2.2.1, hall.2.1.symm ▸ hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1,
          hall.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2.2.2⟩
    simp_rw [hins]

    have hsw_v : ∀ d₁ d₂ u,
        (∑ v ∈ dyadicIoc V, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
        ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ v ∈ dyadicIoc V,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := fun _ _ _ => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q₁ _; exact Finset.sum_comm
    simp_rw [hsw_v]
    have hsw_u : ∀ d₁ d₂,
        (∑ u ∈ dyadicIoc U, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ v ∈ dyadicIoc V,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
        ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := fun _ _ => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q₁ _; exact Finset.sum_comm
    simp_rw [hsw_u]
    have hsw_d2 : ∀ d₁,
        (∑ d₂ ∈ dyadicIoc D₂, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
        ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ d₂ ∈ dyadicIoc D₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
          if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
             smoothPart z₀ q₁ = d₁ ∧ smoothPart z₀ q₂ = d₂ ∧
             IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
          then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := fun _ => by
      rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q₁ _; exact Finset.sum_comm
    simp_rw [hsw_d2]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro q₁ _; exact Finset.sum_comm
  rw [hmid]
  apply Finset.sum_congr rfl; intro q₁ hq₁
  apply Finset.sum_congr rfl; intro q₂ hq₂
  have hq₁_ne : q₁ ≠ 0 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₁).1).1; omega
  have hq₂_ne : q₂ ≠ 0 := by have := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq₂).1).1; omega
  set s₁ := smoothPart z₀ q₁
  set s₂ := smoothPart z₀ q₂
  set r₁ := roughPart z₀ q₁
  set r₂ := roughPart z₀ q₂
  have hs₁_pos : 0 < s₁ := smoothPart_pos z₀ hq₁_ne
  have hs₂_pos : 0 < s₂ := smoothPart_pos z₀ hq₂_ne
  have hmul1 : s₁ * r₁ = q₁ := smoothPart_mul_roughPart z₀ hq₁_ne
  have hmul2 : s₂ * r₂ = q₂ := smoothPart_mul_roughPart z₀ hq₂_ne
  have hrg1 : IsRoughGt z₀ r₁ := roughPart_isRoughGt z₀ hq₁_ne
  have hrg2 : IsRoughGt z₀ r₂ := roughPart_isRoughGt z₀ hq₂_ne
  have huniq : ∀ d₁ d₂ u v,
      (d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
        s₁ = d₁ ∧ s₂ = d₂ ∧ IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀) ↔
      (d₁ = s₁ ∧ d₂ = s₂ ∧ u = r₁ ∧ v = r₂ ∧
        s₁ * s₂ ∈ dyadicIoc D ∧ r₁ * r₂ ∈ dyadicIoc R ∧ (s₁ : ℝ) < y₀ ∧ (s₂ : ℝ) < y₀) := by
    intro d₁ d₂ u v
    constructor
    · intro ⟨h1, h2, hD_, hR_, hs1, hs2, _, _, hy1, hy2⟩
      subst hs1; subst hs2
      have hu_eq : u = r₁ := Nat.eq_of_mul_eq_mul_left hs₁_pos (h1.trans hmul1.symm)
      have hv_eq : v = r₂ := Nat.eq_of_mul_eq_mul_left hs₂_pos (h2.trans hmul2.symm)
      subst hu_eq; subst hv_eq
      exact ⟨rfl, rfl, rfl, rfl, hD_, hR_, hy1, hy2⟩
    · intro ⟨hd1, hd2, hu, hv, hD_, hR_, hy1, hy2⟩
      subst hd1; subst hd2; subst hu; subst hv
      exact ⟨hmul1, hmul2, hD_, hR_, rfl, rfl, hrg1, hrg2, hy1, hy2⟩
  symm
  have hcol4 : (∑ d₁ ∈ dyadicIoc D₁, ∑ d₂ ∈ dyadicIoc D₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
        if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
           s₁ = d₁ ∧ s₂ = d₂ ∧ IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
        then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
      if s₁ ∈ dyadicIoc D₁ ∧ s₂ ∈ dyadicIoc D₂ ∧ s₁ * s₂ ∈ dyadicIoc D ∧
         r₁ ∈ dyadicIoc U ∧ r₂ ∈ dyadicIoc V ∧ r₁ * r₂ ∈ dyadicIoc R ∧
         (s₁ : ℝ) < y₀ ∧ (s₂ : ℝ) < y₀
      then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := by
    by_cases hall : s₁ ∈ dyadicIoc D₁ ∧ s₂ ∈ dyadicIoc D₂ ∧ s₁ * s₂ ∈ dyadicIoc D ∧
        r₁ ∈ dyadicIoc U ∧ r₂ ∈ dyadicIoc V ∧ r₁ * r₂ ∈ dyadicIoc R ∧
        (s₁ : ℝ) < y₀ ∧ (s₂ : ℝ) < y₀
    · rw [ite_eq_left hall]
      have hstep : ∀ d₁ ∈ dyadicIoc D₁,
          (∑ d₂ ∈ dyadicIoc D₂, ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
            if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
               s₁ = d₁ ∧ s₂ = d₂ ∧ IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
            then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
          if d₁ = s₁ then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := by
        intro d₁ _
        by_cases hd1 : d₁ = s₁
        · rw [ite_eq_left hd1]
          have hstep2 : ∀ d₂ ∈ dyadicIoc D₂,
              (∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V,
                if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
                   s₁ = d₁ ∧ s₂ = d₂ ∧ IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
              if d₂ = s₂ then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := by
            intro d₂ _
            by_cases hd2 : d₂ = s₂
            · rw [ite_eq_left hd2]
              have hstep3 : ∀ u ∈ dyadicIoc U,
                  (∑ v ∈ dyadicIoc V,
                    if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
                       s₁ = d₁ ∧ s₂ = d₂ ∧ IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                    then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
                  if u = r₁ then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := by
                intro u _
                by_cases hu : u = r₁
                · rw [ite_eq_left hu]
                  have hstep4 : ∀ v ∈ dyadicIoc V,
                      (if d₁ * u = q₁ ∧ d₂ * v = q₂ ∧ d₁ * d₂ ∈ dyadicIoc D ∧ u * v ∈ dyadicIoc R ∧
                          s₁ = d₁ ∧ s₂ = d₂ ∧ IsRoughGt z₀ u ∧ IsRoughGt z₀ v ∧ (d₁ : ℝ) < y₀ ∧ (d₂ : ℝ) < y₀
                       then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0) =
                      if v = r₂ then ((‖bilinearDisc a (q₁ * q₂) M N α β‖ : ℝ) : ℂ) else 0 := fun v _ => by
                    by_cases hv : v = r₂
                    · rw [ite_eq_left hv, ite_eq_left ((huniq d₁ d₂ u v).mpr
                        ⟨hd1, hd2, hu, hv, hall.2.2.1, hall.2.2.2.2.2.1, hall.2.2.2.2.2.2.1, hall.2.2.2.2.2.2.2⟩)]
                    · rw [ite_eq_right hv, ite_eq_right (fun h => hv ((huniq d₁ d₂ u v).mp h).2.2.2.1)]
                  rw [Finset.sum_congr rfl hstep4, Finset.sum_ite_eq' _ r₂, ite_eq_left hall.2.2.2.2.1]
                · rw [ite_eq_right hu]
                  apply Finset.sum_eq_zero; intro v _
                  exact ite_eq_right (fun h => hu ((huniq d₁ d₂ u v).mp h).2.2.1)
              rw [Finset.sum_congr rfl hstep3, Finset.sum_ite_eq' _ r₁, ite_eq_left hall.2.2.2.1]
            · rw [ite_eq_right hd2]
              apply Finset.sum_eq_zero; intro u _; apply Finset.sum_eq_zero; intro v _
              exact ite_eq_right (fun h => hd2 ((huniq d₁ d₂ u v).mp h).2.1)
          rw [Finset.sum_congr rfl hstep2, Finset.sum_ite_eq' _ s₂, ite_eq_left hall.2.1]
        · rw [ite_eq_right hd1]
          apply Finset.sum_eq_zero; intro d₂ _; apply Finset.sum_eq_zero; intro u _
          apply Finset.sum_eq_zero; intro v _
          exact ite_eq_right (fun h => hd1 ((huniq d₁ d₂ u v).mp h).1)
      rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq' _ s₁, ite_eq_left hall.1]
    · rw [ite_eq_right hall]
      apply Finset.sum_eq_zero; intro d₁ hd₁
      apply Finset.sum_eq_zero; intro d₂ hd₂
      apply Finset.sum_eq_zero; intro u hu
      apply Finset.sum_eq_zero; intro v hv
      refine ite_eq_right (fun h => hall ?_)
      obtain ⟨e1, e2, e3, e4, hD_, hR_, hy1, hy2⟩ := (huniq d₁ d₂ u v).mp h
      exact ⟨e1 ▸ hd₁, e2 ▸ hd₂, hD_, e3 ▸ hu, e4 ▸ hv, hR_, hy1, hy2⟩
  rw [hcol4]
  split_ifs <;> simp



private lemma small_divisor_shell_E2_bound
    {a : ℤ} (ha : a ≠ 0) {ε B₀ c₁ C_sd C_l C_a : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 1000) (_hB₀ : 1 ≤ B₀) (hc₁ : 0 < c₁)
    (hCsd : 0 < C_sd) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hsd : ∀ (x D U V R M N Δ : ℝ) (H₂ : ℕ)
      (lam : ℕ → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      16 ≤ x → (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ U → (1 : ℝ) / 2 ≤ V → (1 : ℝ) / 2 ≤ R →
      U * V ≤ R → R ≤ 2 * U * V → 1 ≤ M → 1 ≤ N →
      D ≤ x → U ≤ x → V ≤ x → R ≤ x → M ≤ x → N ≤ x →
      (H₂ : ℝ) ≤ x ^ 4 → 0 < Δ →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c q u v‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      (∀ d ∈ (Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ∀ r₂ ∈ dyadicIoc R,
          lam d r₂ = ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, if u * v = r₂ then c d u v else 0) →
      ‖dispersionE2 a D R M N Δ H₂ lam α‖ ≤
        C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) *
          (Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) +
           N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4)) +
           (H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ B₀) ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D₁ D₂ D U V R Δ : ℝ} {H₂ : ℕ}
    (hx : 16 ≤ x) (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : (1 : ℝ) / 2 ≤ Q₂)
    (hN : 3 ≤ N) (hM : 1 ≤ M) (hQQ_hi : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hNM_lo : c₁ * x ≤ N * M)
    (hcond1 : N ^ 6 * Q₁ ^ 7 * Q₂ ^ 8 < x ^ (4 - 13 * ε))
    (hcond2 : Q₁ ^ 2 * Q₂ < x ^ (1 - 7 * ε) * N)
    (hD₁ : (1 : ℝ) / 2 ≤ D₁) (hD₂ : (1 : ℝ) / 2 ≤ D₂) (hD₂_y : D₂ < y0Param x)
    (hD : (1 : ℝ) / 2 ≤ D) (hD_lo : D₁ * D₂ ≤ D) (hD_hi : D ≤ 2 * D₁ * D₂)
    (hU : (1 : ℝ) / 2 ≤ U) (hU_hi : U ≤ Q₁ / D₁)
    (hV : (1 : ℝ) / 2 ≤ V) (hV_hi : V ≤ Q₂ / D₂)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_lo : U * V ≤ R) (hR_hi : R ≤ 2 * U * V)
    (hDx : D ≤ x) (hUx : U ≤ x) (hVx : V ≤ x) (hRx : R ≤ x) (hMx : M ≤ x) (hNx : N ≤ x)
    (hD_le_N : D ≤ N) (hN_ub12 : N ≤ 2 * x ^ ((1 : ℝ) / 12))
    (hR_le_8QQ : R ≤ 8 * Q₁ * Q₂) (hx_y0 : y0Param x ≤ x ^ (ε / 10))
    (hH₂_def : H₂ = ⌊D * R ^ 2 * x ^ (ε / 100) / M⌋₊)
    (hH₂_le : (H₂ : ℝ) ≤ x ^ 4) (hΔ : 0 < Δ)
    {α β : ℕ → ℂ} (hα : DivisorBounded B₀ α) :
    D * ‖dispersionE2 a D R M N Δ H₂ (sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β) α‖ / N ^ 2 ≤
      (max 1 (C_l * 4 ^ (ε / 100))) ^ 4 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2) *
        x ^ (-(2 * ε)) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hD₁_pos : 0 < D₁ := by linarith only [hD₁]
  have hD₂_pos : 0 < D₂ := by linarith only [hD₂]
  have hD_pos : 0 < D := by linarith only [hD]
  have hU_pos : 0 < U := by linarith only [hU]
  have hV_pos : 0 < V := by linarith only [hV]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have hM_pos : 0 < M := by linarith only [hM]
  have hQ₁_pos : 0 < Q₁ := by linarith only [hQ₁]
  have hQ₂_pos : 0 < Q₂ := by linarith only [hQ₂]
  have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
  set K_l : ℝ := max 1 (C_l * 4 ^ (ε / 100))
  set K_a : ℝ := max 1 (C_a * 2 ^ (ε / 100))
  set S_l : ℝ := K_l ^ 2 * x ^ (ε / 50)
  set S_a : ℝ := K_a * x ^ (ε / 100)
  have hKl1 : 1 ≤ K_l := le_max_left _ _
  have hKa1 : 1 ≤ K_a := le_max_left _ _
  have hKl_pos : 0 < K_l := by linarith only [hKl1]
  have hKa_pos : 0 < K_a := by linarith only [hKa1]
  have hSl_pos : 0 < S_l := by positivity
  have hSa_pos : 0 < S_a := by positivity
  set lam := sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β
  set c := sdShellC a x M N Q₁ Q₂ D₁ D₂ α β
  set lam' : ℕ → ℕ → ℂ := fun q r => lam q r / (S_l : ℂ)
  set c' : ℕ → ℕ → ℕ → ℂ := fun q u v => c q u v / (S_l : ℂ)
  set α' : ℕ → ℂ := fun n => if n ∈ dyadicIoc N then α n / (S_a : ℂ) else 0
  have hx_eps100_ge1 : (1 : ℝ) ≤ x ^ (ε / 100) := Real.one_le_rpow hx1 (by positivity)
  have hKl_bound : C_l * (4 * x) ^ (ε / 100) ≤ K_l * x ^ (ε / 100) := by
    rw [Real.mul_rpow (by norm_num) hx_pos.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
  have hKl_le_Sl : K_l * x ^ (ε / 100) ≤ S_l := by
    dsimp only [S_l]
    have hsq : (K_l * x ^ (ε / 100)) ^ 2 = K_l ^ 2 * x ^ (ε / 50) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx_pos.le]
      congr 2; push_cast; ring
    have hge1 : 1 ≤ K_l * x ^ (ε / 100) := by nlinarith only [hKl1, hx_eps100_ge1]
    nlinarith only [hsq, hge1]
  have hSl_eq_sq : (K_l * x ^ (ε / 100)) ^ 2 = S_l := by
    dsimp only [S_l]
    rw [mul_pow, ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx_pos.le]
    congr 2; push_cast; ring
  have hnorm_c' : ∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c' q u v‖ ≤ 1 := by
    intro q u v hq _ _
    dsimp only [c']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSl_pos.le, div_le_one hSl_pos]
    by_cases hgt : 4 * D₁ * D₂ < (q : ℝ)
    · dsimp only [c]; rw [sdShellC_eq_zero_of_gt hD₁_pos.le hD₂_pos.le hgt, norm_zero]; exact hSl_pos.le
    · push Not at hgt
      have hqx : (q : ℝ) ≤ 4 * x := by linarith only [hgt, hD_lo, hDx]
      have h1 : ‖c q u v‖ ≤ (q.divisors.card : ℝ) := norm_sdShellC_le a x M N Q₁ Q₂ D₁ D₂ α β hq
      have h2 : (q.divisors.card : ℝ) ≤ C_l * (q : ℝ) ^ (ε / 100) := hτ_l q hq
      have h3 : C_l * (q : ℝ) ^ (ε / 100) ≤ C_l * (4 * x) ^ (ε / 100) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hqx (by positivity)) hCl.le
      exact h1.trans (h2.trans (h3.trans (hKl_bound.trans hKl_le_Sl)))
  have hnorm_lam' : ∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam' q r‖ ≤ 1 := by
    intro q r hq hr
    dsimp only [lam']
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hSl_pos.le, div_le_one hSl_pos]
    by_cases hgt : 4 * D₁ * D₂ < (q : ℝ) ∨ 4 * U * V < (r : ℝ)
    · dsimp only [lam]; rw [sdShellLam_eq_zero_of_gt hD₁_pos.le hD₂_pos.le hU_pos.le hV_pos.le hgt, norm_zero]
      exact hSl_pos.le
    · push Not at hgt
      have hqx : (q : ℝ) ≤ 4 * x := by linarith only [hgt.1, hD_lo, hDx]
      have hrx : (r : ℝ) ≤ 4 * x := by linarith only [hgt.2, hR_lo, hRx]
      have hq_bd : (q.divisors.card : ℝ) ≤ K_l * x ^ (ε / 100) :=
        (hτ_l q hq).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hqx (by positivity)) hCl.le).trans hKl_bound)
      have hr_bd : (r.divisors.card : ℝ) ≤ K_l * x ^ (ε / 100) :=
        (hτ_l r hr).trans ((mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (Nat.cast_nonneg _) hrx (by positivity)) hCl.le).trans hKl_bound)
      have h1 : ‖lam q r‖ ≤ (q.divisors.card : ℝ) * (r.divisors.card : ℝ) :=
        norm_sdShellLam_le a x M N Q₁ Q₂ D₁ D₂ U V α β hq hr
      have h2 : (q.divisors.card : ℝ) * (r.divisors.card : ℝ) ≤ (K_l * x ^ (ε / 100)) ^ 2 := by
        rw [sq]; exact mul_le_mul hq_bd hr_bd (Nat.cast_nonneg _) (by positivity)
      exact h1.trans (h2.trans_eq hSl_eq_sq)
  have hnorm_α' : ∀ n : ℕ, 1 ≤ n → ‖α' n‖ ≤ 1 := by
    intro n hn
    dsimp only [α']
    by_cases hmem : n ∈ dyadicIoc N
    · rw [ite_eq_left hmem, norm_div, Complex.norm_real, Real.norm_of_nonneg hSa_pos.le, div_le_one hSa_pos]
      have hn_le : (n : ℝ) ≤ 2 * x := by
        have h1 : (n : ℝ) ≤ 2 * N := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hmem).2).trans (Nat.floor_le (by positivity))
        linarith only [h1, hNx]
      have h1 : ‖α n‖ ≤ ((n.divisors.card : ℝ) ^ B₀) := hα n hn
      have h2 : ((n.divisors.card : ℝ) ^ B₀) ≤ C_a * (n : ℝ) ^ (ε / 100) := hτ_a n hn
      have h3 : C_a * (n : ℝ) ^ (ε / 100) ≤ C_a * (2 * x) ^ (ε / 100) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hn_le (by positivity)) hCa.le
      have h4 : C_a * (2 * x) ^ (ε / 100) ≤ S_a := by
        dsimp only [S_a]
        rw [Real.mul_rpow (by norm_num) hx_pos.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hx_pos.le _)
      exact h1.trans (h2.trans (h3.trans h4))
    · rw [ite_eq_right hmem, norm_zero]; exact zero_le_one
  have hconv' : ∀ d ∈ (Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
      ∀ r₂ ∈ dyadicIoc R,
        lam' d r₂ = ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, if u * v = r₂ then c' d u v else 0 := by
    intro d _ r₂ _
    dsimp only [lam', c', lam, sdShellLam, c]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro u _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> simp

  have hE2_bd : ‖dispersionE2 a D R M N Δ H₂ lam α‖ ≤
      S_l ^ 2 * S_a ^ 2 * (C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) *
        (Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) +
         N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4)) +
         (H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2))) := by
    rw [dispersionE2_scale a D R M N Δ H₂ lam α hSl_pos hSa_pos]
    exact mul_le_mul_of_nonneg_left
      (hsd x D U V R M N Δ H₂ lam' c' α' hx hD hU hV hR hR_lo hR_hi hM (by linarith only [hN])
        hDx hUx hVx hRx hMx hNx hH₂_le hΔ hnorm_lam' hnorm_c' hnorm_α' hconv')
      (by positivity)

  have hH₂_bd : (H₂ : ℝ) ≤ (1 / c₁) * D * R ^ 2 * N * x ^ (ε / 100 - 1) := by
    have hfl : (H₂ : ℝ) ≤ D * R ^ 2 * x ^ (ε / 100) / M := by
      rw [hH₂_def]; exact Nat.floor_le (by positivity)
    have hinvM : 1 / M ≤ N / (c₁ * x) := by
      rw [div_le_div_iff₀ hM_pos (mul_pos hc₁ hx_pos)]
      linarith only [hNM_lo]
    have h1 : D * R ^ 2 * x ^ (ε / 100) / M = (D * R ^ 2 * x ^ (ε / 100)) * (1 / M) := by ring
    have h2 : (D * R ^ 2 * x ^ (ε / 100)) * (1 / M) ≤ (D * R ^ 2 * x ^ (ε / 100)) * (N / (c₁ * x)) :=
      mul_le_mul_of_nonneg_left hinvM (by positivity)
    have hrsub : x ^ (ε / 100 - 1) = x ^ (ε / 100) / x := by
      rw [Real.rpow_sub hx_pos, Real.rpow_one]
    have heq : (D * R ^ 2 * x ^ (ε / 100)) * (N / (c₁ * x)) =
        (1 / c₁) * D * R ^ 2 * N * x ^ (ε / 100 - 1) := by
      rw [hrsub]; field_simp [hc₁.ne', hx_pos.ne']
    exact hfl.trans (h1.trans_le (h2.trans_eq heq))
  have h4ND : 4 * N / D + 1 ≤ 5 * N / D := by
    have h1 : (1 : ℝ) ≤ N / D := (one_le_div hD_pos).mpr hD_le_N
    linarith only [h1, show 4 * N / D + N / D = 5 * N / D by ring]

  have hT1 : D * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 2 ≤
      Real.sqrt (80 / c₁) * x ^ (-(5 * ε / 2)) := by
    have hrad : D ^ 2 * (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 4 ≤
        (80 / c₁) * x ^ (-(5 * ε)) := by
      have hs1 : N * (4 * N / D + 1) * (H₂ : ℝ) / V ≤
          N * (5 * N / D) * ((1 / c₁) * D * R ^ 2 * N * x ^ (ε / 100 - 1)) / V := by
        refine div_le_div_of_nonneg_right ?_ hV_pos.le
        exact mul_le_mul (mul_le_mul_of_nonneg_left h4ND hN_pos.le) hH₂_bd (Nat.cast_nonneg _) (by positivity)
      have hs2 : D ^ 2 * (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 4 ≤
          (5 / c₁) * D ^ 2 * (R ^ 2 / V) * x ^ (ε / 100 - 1) / N := by
        have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 (sq_nonneg D)) (pow_nonneg hN_pos.le 4)
        refine hm.trans_eq ?_
        field_simp [hD_pos.ne', hV_pos.ne', hN_pos.ne', hc₁.ne']
      have hRV : R ^ 2 / V ≤ 4 * U ^ 2 * V := by
        have hR2 : R ^ 2 ≤ (2 * U * V) ^ 2 := pow_le_pow_left₀ hR_pos.le hR_hi 2
        rw [div_le_iff₀ hV_pos]
        linarith only [hR2, show (2 * U * V) ^ 2 = 4 * U ^ 2 * V * V by ring]
      have hDUV : D ^ 2 * U ^ 2 * V ≤ 4 * D₂ * Q₁ ^ 2 * Q₂ := by
        have hD2 : D ^ 2 ≤ (2 * D₁ * D₂) ^ 2 := pow_le_pow_left₀ hD_pos.le hD_hi 2
        have hU2 : U ^ 2 ≤ (Q₁ / D₁) ^ 2 := pow_le_pow_left₀ hU_pos.le hU_hi 2
        have hm1 : D ^ 2 * U ^ 2 ≤ (2 * D₁ * D₂) ^ 2 * (Q₁ / D₁) ^ 2 :=
          mul_le_mul hD2 hU2 (sq_nonneg U) (by positivity)
        have hm2 : (D ^ 2 * U ^ 2) * V ≤ ((2 * D₁ * D₂) ^ 2 * (Q₁ / D₁) ^ 2) * (Q₂ / D₂) :=
          mul_le_mul hm1 hV_hi hV_pos.le (by positivity)
        refine hm2.trans_eq ?_
        field_simp [hD₁_pos.ne', hD₂_pos.ne']
        ring
      have hD₂_x : D₂ ≤ x ^ (ε / 10) := hD₂_y.le.trans hx_y0
      have hs3 : (5 / c₁) * D ^ 2 * (R ^ 2 / V) * x ^ (ε / 100 - 1) / N ≤
          (80 / c₁) * (x ^ (ε / 10) * (x ^ (1 - 7 * ε) * N)) * x ^ (ε / 100 - 1) / N := by
        have hstep1 : D ^ 2 * (R ^ 2 / V) ≤ 4 * (D ^ 2 * U ^ 2 * V) := by
          have := mul_le_mul_of_nonneg_left hRV (sq_nonneg D)
          linarith only [this]
        have hstep2 : 4 * (D ^ 2 * U ^ 2 * V) ≤ 16 * (x ^ (ε / 10) * (x ^ (1 - 7 * ε) * N)) := by
          have hq := mul_le_mul hD₂_x hcond2.le (by positivity) (Real.rpow_nonneg hx_pos.le _)
          linarith only [hDUV, hq]
        have hstep3 := mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (show (0 : ℝ) ≤ 5 / c₁ by positivity)
        have hstep4 := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hstep3 (Real.rpow_nonneg hx_pos.le (ε / 100 - 1))) hN_pos.le
        exact (le_of_eq (by ring)).trans (hstep4.trans_eq (by ring))
      have hs4 : (80 / c₁) * (x ^ (ε / 10) * (x ^ (1 - 7 * ε) * N)) * x ^ (ε / 100 - 1) / N ≤
          (80 / c₁) * x ^ (-(5 * ε)) := by
        have hcancel : (80 / c₁) * (x ^ (ε / 10) * (x ^ (1 - 7 * ε) * N)) * x ^ (ε / 100 - 1) / N =
            (80 / c₁) * (x ^ (ε / 10) * x ^ (1 - 7 * ε) * x ^ (ε / 100 - 1)) := by
          field_simp [hN_pos.ne']
        rw [hcancel, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
      exact hs2.trans (hs3.trans hs4)
    have hlhs_eq : D * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 2 =
        Real.sqrt (D ^ 2 * (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 4) := by
      symm
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg D), Real.sqrt_sq hD_pos.le,
        show N ^ 4 = (N ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg N)]
    have hrhs_eq : Real.sqrt ((80 / c₁) * x ^ (-(5 * ε))) = Real.sqrt (80 / c₁) * x ^ (-(5 * ε / 2)) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (x ^ (-(5 * ε))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    rw [hlhs_eq, ← hrhs_eq]
    exact Real.sqrt_le_sqrt hrad

  have hT2 : D * (N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4))) / N ^ 2 ≤
      (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) * x ^ (-(5 * ε / 2)) := by
    set T2 : ℝ := D * (N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4))) / N ^ 2
    have hT2_nn : 0 ≤ T2 := by positivity
    have hT2_eq : T2 = N ^ ((1 : ℝ) / 2) * (H₂ : ℝ) / U ^ ((1 : ℝ) / 4) := by
      dsimp only [T2]
      have hN52 : N ^ ((5 : ℝ) / 2) = N ^ ((1 : ℝ) / 2) * N ^ 2 := by
        rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN_pos]; congr 1; norm_num
      rw [hN52]
      field_simp [hD_pos.ne', hN_pos.ne', (Real.rpow_pos_of_pos hU_pos _).ne']
    have hT2_pow4 : T2 ^ 4 = N ^ 2 * (H₂ : ℝ) ^ 4 / U := by
      rw [hT2_eq, div_pow, mul_pow,
        ← Real.rpow_natCast (N ^ ((1 : ℝ) / 2)) 4, ← Real.rpow_mul hN_pos.le,
        ← Real.rpow_natCast (U ^ ((1 : ℝ) / 4)) 4, ← Real.rpow_mul hU_pos.le]
      have h1 : ((1 : ℝ) / 2) * ((4 : ℕ) : ℝ) = (2 : ℕ) := by push_cast; norm_num
      have h2 : ((1 : ℝ) / 4) * ((4 : ℕ) : ℝ) = 1 := by push_cast; norm_num
      rw [h1, h2, Real.rpow_natCast, Real.rpow_one]
    have hH2_UV : (H₂ : ℝ) ≤ (4 / c₁) * D * U ^ 2 * V ^ 2 * N * x ^ (ε / 100 - 1) := by
      have hR2 : R ^ 2 ≤ 4 * U ^ 2 * V ^ 2 := by
        have := pow_le_pow_left₀ hR_pos.le hR_hi 2; linarith only [this, show (2 * U * V) ^ 2 = 4 * U ^ 2 * V ^ 2 by ring]
      have hm := mul_le_mul_of_nonneg_left hR2 (show (0 : ℝ) ≤ (1 / c₁) * D by positivity)
      have hm2 := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ N * x ^ (ε / 100 - 1) by positivity)
      refine hH₂_bd.trans (le_trans (le_of_eq (by ring)) (hm2.trans_eq (by ring)))
    have hDUV4 : D ^ 4 * U ^ 7 * V ^ 8 ≤ 2048 * Q₁ ^ 7 * Q₂ ^ 8 := by
      have hD4 : D ^ 4 ≤ (2 * D₁ * D₂) ^ 4 := pow_le_pow_left₀ hD_pos.le hD_hi 4
      have hU7 : U ^ 7 ≤ (Q₁ / D₁) ^ 7 := pow_le_pow_left₀ hU_pos.le hU_hi 7
      have hV8 : V ^ 8 ≤ (Q₂ / D₂) ^ 8 := pow_le_pow_left₀ hV_pos.le hV_hi 8
      have hm1 : D ^ 4 * U ^ 7 ≤ (2 * D₁ * D₂) ^ 4 * (Q₁ / D₁) ^ 7 :=
        mul_le_mul hD4 hU7 (by positivity) (by positivity)
      have hm2 : (D ^ 4 * U ^ 7) * V ^ 8 ≤ ((2 * D₁ * D₂) ^ 4 * (Q₁ / D₁) ^ 7) * (Q₂ / D₂) ^ 8 :=
        mul_le_mul hm1 hV8 (by positivity) (by positivity)
      have hsimp : ((2 * D₁ * D₂) ^ 4 * (Q₁ / D₁) ^ 7) * (Q₂ / D₂) ^ 8 =
          16 * Q₁ ^ 7 * Q₂ ^ 8 / (D₁ ^ 3 * D₂ ^ 4) := by
        field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
      have hDlb : (1 : ℝ) / 128 ≤ D₁ ^ 3 * D₂ ^ 4 := by
        have h1 : ((1 : ℝ) / 2) ^ 3 ≤ D₁ ^ 3 := pow_le_pow_left₀ (by norm_num) hD₁ 3
        have h2 : ((1 : ℝ) / 2) ^ 4 ≤ D₂ ^ 4 := pow_le_pow_left₀ (by norm_num) hD₂ 4
        exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' (by norm_num)
      have hdiv_bd : 16 * Q₁ ^ 7 * Q₂ ^ 8 / (D₁ ^ 3 * D₂ ^ 4) ≤ 2048 * Q₁ ^ 7 * Q₂ ^ 8 := by
        rw [div_le_iff₀ (by positivity)]
        have hm := mul_le_mul_of_nonneg_left hDlb (show (0 : ℝ) ≤ 2048 * Q₁ ^ 7 * Q₂ ^ 8 by positivity)
        linarith only [hm]
      exact hm2.trans (hsimp.trans_le hdiv_bd)
    have hT2_4_bd : T2 ^ 4 ≤ (524288 / c₁ ^ 4) * x ^ (-(10 * ε)) := by
      rw [hT2_pow4]
      have hH4 : (H₂ : ℝ) ^ 4 ≤ ((4 / c₁) * D * U ^ 2 * V ^ 2 * N * x ^ (ε / 100 - 1)) ^ 4 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hH2_UV 4
      have hH4_eq : ((4 / c₁) * D * U ^ 2 * V ^ 2 * N * x ^ (ε / 100 - 1)) ^ 4 =
          (256 / c₁ ^ 4) * D ^ 4 * U ^ 8 * V ^ 8 * N ^ 4 * x ^ (4 * (ε / 100 - 1)) := by
        rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_pow,
          ← Real.rpow_natCast (x ^ (ε / 100 - 1)) 4, ← Real.rpow_mul hx_pos.le]
        have hexp : (ε / 100 - 1) * ((4 : ℕ) : ℝ) = 4 * (ε / 100 - 1) := by push_cast; ring
        rw [hexp]; ring
      have hs1 : N ^ 2 * (H₂ : ℝ) ^ 4 / U ≤
          (256 / c₁ ^ 4) * (D ^ 4 * U ^ 7 * V ^ 8) * N ^ 6 * x ^ (4 * (ε / 100 - 1)) := by
        have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hH4.trans_eq hH4_eq) (sq_nonneg N)) hU_pos.le
        refine hm.trans_eq ?_
        field_simp [hU_pos.ne', hc₁.ne']
      have hs2 : (256 / c₁ ^ 4) * (D ^ 4 * U ^ 7 * V ^ 8) * N ^ 6 * x ^ (4 * (ε / 100 - 1)) ≤
          (524288 / c₁ ^ 4) * (N ^ 6 * Q₁ ^ 7 * Q₂ ^ 8) * x ^ (4 * (ε / 100 - 1)) := by
        have hm := mul_le_mul_of_nonneg_left hDUV4 (show (0 : ℝ) ≤ 256 / c₁ ^ 4 by positivity)
        have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (pow_nonneg hN_pos.le 6))
          (Real.rpow_nonneg hx_pos.le (4 * (ε / 100 - 1)))
        refine hm2.trans_eq ?_; ring
      have hs3 : (524288 / c₁ ^ 4) * (N ^ 6 * Q₁ ^ 7 * Q₂ ^ 8) * x ^ (4 * (ε / 100 - 1)) ≤
          (524288 / c₁ ^ 4) * x ^ (-(10 * ε)) := by
        have hm := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcond1.le (show (0 : ℝ) ≤ 524288 / c₁ ^ 4 by positivity))
          (Real.rpow_nonneg hx_pos.le (4 * (ε / 100 - 1)))
        refine hm.trans ?_
        rw [mul_assoc, ← Real.rpow_add hx_pos]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])) (by positivity)
      exact hs1.trans (hs2.trans hs3)
    have hT2_rpow : T2 = (T2 ^ 4) ^ ((1 : ℝ) / 4) := by
      rw [← Real.rpow_natCast T2 4, ← Real.rpow_mul hT2_nn]
      have h1 : ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 := by push_cast; norm_num
      rw [h1, Real.rpow_one]
    rw [hT2_rpow]
    calc (T2 ^ 4) ^ ((1 : ℝ) / 4)
        ≤ ((524288 / c₁ ^ 4) * x ^ (-(10 * ε))) ^ ((1 : ℝ) / 4) :=
          Real.rpow_le_rpow (pow_nonneg hT2_nn 4) hT2_4_bd (by norm_num)
      _ = (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) * (x ^ (-(10 * ε))) ^ ((1 : ℝ) / 4) :=
          Real.mul_rpow (by positivity) (Real.rpow_nonneg hx_pos.le _)
      _ = (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) * x ^ (-(5 * ε / 2)) := by
          rw [← Real.rpow_mul hx_pos.le]; congr 2; ring

  have hT3 : D * ((H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)) / N ^ 2 ≤
      (320 / c₁ ^ 2) * x ^ (-(5 * ε / 2)) := by
    have hDR : D * R ≤ 4 * Q₁ * Q₂ := by
      have hm1 : D * R ≤ (2 * D₁ * D₂) * (2 * U * V) := mul_le_mul hD_hi hR_hi hR_pos.le (by positivity)
      have hm2 : U * V ≤ (Q₁ / D₁) * (Q₂ / D₂) := mul_le_mul hU_hi hV_hi hV_pos.le (by positivity)
      have hm3 : (2 * D₁ * D₂) * (2 * (U * V)) ≤ (2 * D₁ * D₂) * (2 * ((Q₁ / D₁) * (Q₂ / D₂))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity)
      have hsimp : (2 * D₁ * D₂) * (2 * ((Q₁ / D₁) * (Q₂ / D₂))) = 4 * Q₁ * Q₂ := by
        field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
      linarith only [hm1, hm3, hsimp]
    have hH2_sq : (H₂ : ℝ) ^ 2 ≤ ((1 / c₁) * D * R ^ 2 * N * x ^ (ε / 100 - 1)) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hH₂_bd 2
    have hH2_sq_eq : ((1 / c₁) * D * R ^ 2 * N * x ^ (ε / 100 - 1)) ^ 2 =
        (1 / c₁ ^ 2) * D ^ 2 * R ^ 4 * N ^ 2 * x ^ (2 * (ε / 100 - 1)) := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, div_pow,
        ← Real.rpow_natCast (x ^ (ε / 100 - 1)) 2, ← Real.rpow_mul hx_pos.le]
      have hexp : (ε / 100 - 1) * ((2 : ℕ) : ℝ) = 2 * (ε / 100 - 1) := by push_cast; ring
      rw [hexp]; ring
    have hs1 : D * ((H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)) / N ^ 2 ≤
        (5 / c₁ ^ 2) * ((D * R) * R) * N * x ^ (2 * (ε / 100 - 1)) := by
      have hm := mul_le_mul (hH2_sq.trans_eq hH2_sq_eq) h4ND (by positivity) (by positivity)
      have hm2 := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (show (0 : ℝ) ≤ D * R ^ 2 by positivity)) hD_pos.le)
        (sq_nonneg N)
      refine hm2.trans_eq ?_
      field_simp [hD_pos.ne', hR_pos.ne', hN_pos.ne', hc₁.ne']
    have hDRR : (D * R) * R ≤ 32 * (Q₁ * Q₂) ^ 2 := by
      have hm := mul_le_mul hDR hR_le_8QQ hR_pos.le (by positivity)
      linarith only [hm, show 4 * Q₁ * Q₂ * (8 * Q₁ * Q₂) = 32 * (Q₁ * Q₂) ^ 2 by ring]
    have hQQ2 : (Q₁ * Q₂) ^ 2 ≤ x ^ ((22 : ℝ) / 21) := by
      calc (Q₁ * Q₂) ^ 2 ≤ (x ^ ((11 : ℝ) / 21)) ^ 2 := pow_le_pow_left₀ (by positivity) hQQ_hi 2
        _ = x ^ ((22 : ℝ) / 21) := by
          rw [← Real.rpow_natCast (x ^ ((11 : ℝ) / 21)) 2, ← Real.rpow_mul hx_pos.le]
          congr 1; push_cast; norm_num
    have hs2 : (5 / c₁ ^ 2) * ((D * R) * R) * N * x ^ (2 * (ε / 100 - 1)) ≤
        (320 / c₁ ^ 2) * x ^ ((22 : ℝ) / 21) * x ^ ((1 : ℝ) / 12) * x ^ (2 * (ε / 100 - 1)) := by
      have hm1 : ((D * R) * R) * N ≤ (32 * x ^ ((22 : ℝ) / 21)) * (2 * x ^ ((1 : ℝ) / 12)) :=
        mul_le_mul (hDRR.trans (mul_le_mul_of_nonneg_left hQQ2 (by norm_num))) hN_ub12 hN_pos.le (by positivity)
      have hm2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hm1 (show (0 : ℝ) ≤ 5 / c₁ ^ 2 by positivity))
        (Real.rpow_nonneg hx_pos.le (2 * (ε / 100 - 1)))
      refine (le_of_eq (by ring)).trans (hm2.trans_eq (by ring))
    have hs3 : (320 / c₁ ^ 2) * x ^ ((22 : ℝ) / 21) * x ^ ((1 : ℝ) / 12) * x ^ (2 * (ε / 100 - 1)) ≤
        (320 / c₁ ^ 2) * x ^ (-(5 * ε / 2)) := by
      rw [mul_assoc, mul_assoc, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])) (by positivity)
    exact hs1.trans (hs2.trans hs3)

  have hS_pow : S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50) = K_l ^ 4 * K_a ^ 2 * x ^ (2 * ε / 25) := by
    dsimp only [S_l, S_a]
    rw [mul_pow, mul_pow,
      ← Real.rpow_natCast (x ^ (ε / 50)) 2, ← Real.rpow_mul hx_pos.le,
      ← Real.rpow_natCast (x ^ (ε / 100)) 2, ← Real.rpow_mul hx_pos.le]
    have hre : (K_l ^ 2) ^ 2 * x ^ (ε / 50 * ((2 : ℕ) : ℝ)) * (K_a ^ 2 * x ^ (ε / 100 * ((2 : ℕ) : ℝ))) * x ^ (ε / 50) =
        K_l ^ 4 * K_a ^ 2 * (x ^ (ε / 50 * ((2 : ℕ) : ℝ)) * x ^ (ε / 100 * ((2 : ℕ) : ℝ)) * x ^ (ε / 50)) := by ring
    rw [hre, ← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]
    congr 2; push_cast; ring
  have hpre : D * ‖dispersionE2 a D R M N Δ H₂ lam α‖ / N ^ 2 ≤
      S_l ^ 2 * S_a ^ 2 * (C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
        (D * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 2 +
         D * (N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4))) / N ^ 2 +
         D * ((H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)) / N ^ 2) := by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hE2_bd hD_pos.le) (sq_nonneg N)
    refine hm.trans_eq ?_; ring
  have hsum3 : D * Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) / N ^ 2 +
        D * (N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4))) / N ^ 2 +
        D * ((H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)) / N ^ 2 ≤
      (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2) * x ^ (-(5 * ε / 2)) := by
    linarith only [hT1, hT2, hT3]
  have hcomb : S_l ^ 2 * S_a ^ 2 * (C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
        ((Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2) * x ^ (-(5 * ε / 2))) ≤
      K_l ^ 4 * K_a ^ 2 * C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2) * x ^ (-(2 * ε)) := by
    have hre1 : S_l ^ 2 * S_a ^ 2 * (C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50)) *
        ((Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2) * x ^ (-(5 * ε / 2))) =
        (S_l ^ 2 * S_a ^ 2 * x ^ (ε / 50)) * (C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2)) * x ^ (-(5 * ε / 2)) := by ring
    rw [hre1, hS_pow]
    have hre2 : K_l ^ 4 * K_a ^ 2 * x ^ (2 * ε / 25) *
        (C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2)) * x ^ (-(5 * ε / 2)) =
        K_l ^ 4 * K_a ^ 2 * C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
          (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2) *
          (x ^ (2 * ε / 25) * x ^ (-(5 * ε / 2))) := by ring
    rw [hre2, ← Real.rpow_add hx_pos]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε]))
      (by positivity)
  exact hpre.trans ((mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans hcomb)

lemma h5PropSmallDivisor_small_divisor_single_shell
    {a : ℤ} (ha : a ≠ 0) {ε A B₀ c₁ c₂ : ℝ} {C_SW : ℝ → ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ (1 : ℝ) / 1000) (hB₀ : 1 ≤ B₀)
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    {C_exp : ℕ} {C_disp C_sd C_l C_a : ℝ}
    (hCdisp : 0 < C_disp) (hCsd : 0 < C_sd) (hCl : 0 < C_l) (hCa : 0 < C_a)
    (hgd : ∀ (x Q R M N Δ : ℝ),
      16 ≤ x → (10 : ℝ) ≤ x ^ (ε / 100) →
      (1 : ℝ) / 2 ≤ Q → (1 : ℝ) / 2 ≤ R → 16 ≤ N → 1 ≤ M →
      Q ≤ x → R ≤ x → N ≤ x → M ≤ x →
      Real.log x ≤ (2 / ε) * Real.log N →
      Q * (Real.log x) ^ C_exp ≤ N →
      (Real.log x) ^ C_exp ≤ M →
      0 < Δ → Δ ≤ N / (Real.log x) ^ C_exp →
      2 * (a.natAbs : ℝ) < M * N →
      ∀ (lam : ℕ → ℕ → ℂ) (γ β α : ℕ → ℂ),
        LamDivisorBounded (max B₀ 2) lam → LamRoughSupported (z0Param x) lam →
        DivisorBounded (max B₀ 2) γ → DivisorBounded (max B₀ 2) β →
        DivisorBounded (max B₀ 2) α → RoughSupported (z0Param x) α →
        SiegelWalfiszAt (max B₀ 2) C_SW N α →
        ‖∑ q ∈ (dyadicIoc Q).filter (fun q : ℕ => Nat.Coprime q a.natAbs),
            ∑ r ∈ (dyadicIoc R).filter (fun r : ℕ => Nat.Coprime r a.natAbs),
              lam q r * γ q *
              ∑ m ∈ dyadicIoc M, β m *
                ∑ n ∈ dyadicIoc N, α n * apWeightC a (q * r) (m * n)‖ ≤
          C_disp * M * N / (Real.log x) ^ (A + 4) +
          C_disp * M * Real.sqrt Q * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) *
            (Real.sqrt ‖dispersionE1 a Q R M N ⌊Q * R * x ^ (ε / 100) / M⌋₊ lam α‖ +
             Real.sqrt ‖dispersionE2 a Q R M N Δ ⌊Q * R ^ 2 * x ^ (ε / 100) / M⌋₊ lam α‖))
    (hsd : ∀ (x D U V R M N Δ : ℝ) (H₂ : ℕ)
      (lam : ℕ → ℕ → ℂ) (c : ℕ → ℕ → ℕ → ℂ) (α : ℕ → ℂ),
      16 ≤ x → (1 : ℝ) / 2 ≤ D → (1 : ℝ) / 2 ≤ U → (1 : ℝ) / 2 ≤ V → (1 : ℝ) / 2 ≤ R →
      U * V ≤ R → R ≤ 2 * U * V → 1 ≤ M → 1 ≤ N →
      D ≤ x → U ≤ x → V ≤ x → R ≤ x → M ≤ x → N ≤ x →
      (H₂ : ℝ) ≤ x ^ 4 → 0 < Δ →
      (∀ q r : ℕ, 1 ≤ q → 1 ≤ r → ‖lam q r‖ ≤ 1) →
      (∀ q u v : ℕ, 1 ≤ q → 1 ≤ u → 1 ≤ v → ‖c q u v‖ ≤ 1) →
      (∀ n : ℕ, 1 ≤ n → ‖α n‖ ≤ 1) →
      (∀ d ∈ (Finset.Icc 1 (⌊3 * D⌋₊ + 1)).filter (fun q => Nat.Coprime q a.natAbs),
        ∀ r₂ ∈ dyadicIoc R,
          lam d r₂ = ∑ u ∈ dyadicIoc U, ∑ v ∈ dyadicIoc V, if u * v = r₂ then c d u v else 0) →
      ‖dispersionE2 a D R M N Δ H₂ lam α‖ ≤
        C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) * x ^ (ε / 50) *
          (Real.sqrt (N * (4 * N / D + 1) * (H₂ : ℝ) / V) +
           N ^ ((5 : ℝ) / 2) * (H₂ : ℝ) / (D * U ^ ((1 : ℝ) / 4)) +
           (H₂ : ℝ) ^ 2 * (4 * N / D + 1) / (D * R ^ 2)))
    (hτ_l : ∀ n : ℕ, 1 ≤ n → (n.divisors.card : ℝ) ≤ C_l * (n : ℝ) ^ (ε / 100))
    (hτ_a : ∀ n : ℕ, 1 ≤ n → ((n.divisors.card : ℝ) ^ B₀) ≤ C_a * (n : ℝ) ^ (ε / 100))
    {x N M Q₁ Q₂ D₁ D₂ D U V R : ℝ}
    (hx : 16 ≤ x) (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : (1 : ℝ) / 2 ≤ Q₂)
    (hN : 3 ≤ N) (hM : 1 ≤ M) (hN_lb : x ^ ε ≤ N)
    (hQQ_lo : x ^ ((1 : ℝ) / 2 - ε / 2) ≤ Q₁ * Q₂) (hQQ_hi : Q₁ * Q₂ ≤ x ^ ((11 : ℝ) / 21))
    (hNM_lo : c₁ * x ≤ N * M) (hNM_hi : N * M ≤ c₂ * x)
    (hcond1 : N ^ 6 * Q₁ ^ 7 * Q₂ ^ 8 < x ^ (4 - 13 * ε))
    (hcond2 : Q₁ ^ 2 * Q₂ < x ^ (1 - 7 * ε) * N)
    (hD₁ : (1 : ℝ) / 2 ≤ D₁) (hD₂ : (1 : ℝ) / 2 ≤ D₂)
    (hD₁_y : D₁ < y0Param x) (hD₂_y : D₂ < y0Param x)
    (hD : (1 : ℝ) / 2 ≤ D) (hD_lo : D₁ * D₂ ≤ D) (hD_hi : D ≤ 2 * D₁ * D₂)
    (hU : (1 : ℝ) / 2 ≤ U) (hU_hi : U ≤ Q₁ / D₁)
    (hV : (1 : ℝ) / 2 ≤ V) (hV_hi : V ≤ Q₂ / D₂)
    (hR : (1 : ℝ) / 2 ≤ R) (hR_lo : U * V ≤ R) (hR_hi : R ≤ 2 * U * V)
    (hx_10 : (10 : ℝ) ≤ x ^ (ε / 100))
    (hx_16 : (16 : ℝ) ≤ x ^ ε)
    (hx_c2 : c₂ ≤ x ^ ε)
    (hx_y0 : y0Param x ≤ x ^ (ε / 10))
    (hx_a : 2 * (a.natAbs : ℝ) < c₁ * x)
    (hx_Q1 : (16 : ℝ) ≤ x ^ ((10 : ℝ) / 21))
    (hx_N : (2 : ℝ) ^ 15 ≤ x ^ 2)
    (hx_DN : 2 * (Real.log x) ^ C_exp ≤ x ^ (ε / 2))
    (hx_M : (Real.log x) ^ C_exp ≤ (c₁ / 2) * x ^ ((11 : ℝ) / 12))
    (hx_H1 : (8 / c₁) * x ^ (-((1 : ℝ) / 3) + ε / 100) < 1)
    (hx_fin : C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) * (Real.log x) ^ (A + 4) *
      Real.sqrt ((max 1 (C_l * 4 ^ (ε / 100))) ^ 4 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
        C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
        (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2)) ≤ x ^ ε)
    {α β : ℕ → ℂ} (hα : DivisorBounded B₀ α) (hβ : DivisorBounded B₀ β)
    (hα_r : RoughSupported (z0Param x) α) (hsw : SiegelWalfiszAt B₀ C_SW N α) :
    ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        (if smoothPart (z0Param x) q₁ ∈ dyadicIoc D₁ ∧
            smoothPart (z0Param x) q₂ ∈ dyadicIoc D₂ ∧
            smoothPart (z0Param x) q₁ * smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
            roughPart (z0Param x) q₁ ∈ dyadicIoc U ∧
            roughPart (z0Param x) q₂ ∈ dyadicIoc V ∧
            roughPart (z0Param x) q₁ * roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
            (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧
            (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
         then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 4) := by
  have hx_pos : 0 < x := by linarith only [hx]
  have hx1 : 1 ≤ x := by linarith only [hx]
  have hc₂ : 0 < c₂ := by linarith only [hc₁, hc₁₂]
  have hD₁_pos : 0 < D₁ := by linarith only [hD₁]
  have hD₂_pos : 0 < D₂ := by linarith only [hD₂]
  have hD_pos : 0 < D := by linarith only [hD]
  have hU_pos : 0 < U := by linarith only [hU]
  have hV_pos : 0 < V := by linarith only [hV]
  have hR_pos : 0 < R := by linarith only [hR]
  have hN_pos : 0 < N := by linarith only [hN]
  have hM_pos : 0 < M := by linarith only [hM]
  have hQ₁_pos : 0 < Q₁ := by linarith only [hQ₁]
  have hQ₂_pos : 0 < Q₂ := by linarith only [hQ₂]
  have hlogx_gt1 : 1 < Real.log x := by
    have h1 : Real.exp 1 < 16 := by have := Real.exp_one_lt_d9; linarith
    simpa using Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le h1 hx)
  have hlogx_pos : 0 < Real.log x := by linarith only [hlogx_gt1]
  have hD_le_y : D ≤ 2 * x ^ (ε / 5) := by
    have hy_sq : D₁ * D₂ ≤ (x ^ (ε / 10)) ^ 2 := by
      have h1 : D₁ ≤ x ^ (ε / 10) := hD₁_y.le.trans hx_y0
      have h2 : D₂ ≤ x ^ (ε / 10) := hD₂_y.le.trans hx_y0
      rw [sq]; exact mul_le_mul h1 h2 hD₂_pos.le (Real.rpow_nonneg hx_pos.le _)
    have hsq_eq : (x ^ (ε / 10)) ^ 2 = x ^ (ε / 5) := by
      rw [← Real.rpow_natCast (x ^ (ε / 10)) 2, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    linarith only [hD_hi, hy_sq, hsq_eq]
  have hDx : D ≤ x := by
    have h1 : x ^ (ε / 5) ≤ x ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])
    have h2 : 2 * x ^ ((1 : ℝ) / 2) ≤ x := by
      have hsq : (2 * x ^ ((1 : ℝ) / 2)) ^ 2 ≤ x ^ 2 := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hx_pos.le]
        norm_num; nlinarith only [hx]
      exact le_of_sq_le_sq hsq hx_pos.le
    linarith only [hD_le_y, h1, h2]
  have hQ1_le : Q₁ ≤ 2 * Q₁ * Q₂ := by nlinarith only [hQ₁_pos, hQ₂]
  have hQ2_le : Q₂ ≤ 2 * Q₁ * Q₂ := by nlinarith only [hQ₂_pos, hQ₁]
  have h4QQ_le_x : 4 * Q₁ * Q₂ ≤ x := by
    have h4 : (4 : ℝ) ≤ x ^ ((10 : ℝ) / 21) := by linarith only [hx_Q1]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx_pos.le ((11 : ℝ) / 21))
    rw [← Real.rpow_add hx_pos] at h5
    have heq : (10 : ℝ) / 21 + 11 / 21 = 1 := by norm_num
    rw [heq, Real.rpow_one] at h5
    linarith only [hQQ_hi, h5]
  have hUx : U ≤ x := by
    have h1 : U ≤ 2 * Q₁ := hU_hi.trans ((div_le_iff₀ hD₁_pos).mpr (by nlinarith only [hQ₁_pos, hD₁]))
    linarith only [h1, hQ1_le, h4QQ_le_x]
  have hVx : V ≤ x := by
    have h1 : V ≤ 2 * Q₂ := hV_hi.trans ((div_le_iff₀ hD₂_pos).mpr (by nlinarith only [hQ₂_pos, hD₂]))
    linarith only [h1, hQ2_le, h4QQ_le_x]
  have hR_le_8QQ : R ≤ 8 * Q₁ * Q₂ := by
    have hUV : U * V ≤ (Q₁ / D₁) * (Q₂ / D₂) := mul_le_mul hU_hi hV_hi hV_pos.le (by positivity)
    have hD12 : (1 : ℝ) / 4 ≤ D₁ * D₂ := by nlinarith only [hD₁, hD₂]
    have hquot : (Q₁ / D₁) * (Q₂ / D₂) ≤ 4 * Q₁ * Q₂ := by
      rw [div_mul_div_comm, div_le_iff₀ (mul_pos hD₁_pos hD₂_pos)]
      have hm := mul_le_mul_of_nonneg_left hD12 (show (0 : ℝ) ≤ 4 * Q₁ * Q₂ by positivity)
      linarith only [hm]
    linarith only [hR_hi, hUV, hquot]
  have hRx : R ≤ x := by
    have h4 : (8 : ℝ) ≤ x ^ ((10 : ℝ) / 21) := by linarith only [hx_Q1]
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hx_pos.le ((11 : ℝ) / 21))
    rw [← Real.rpow_add hx_pos] at h5
    have heq : (10 : ℝ) / 21 + 11 / 21 = 1 := by norm_num
    rw [heq, Real.rpow_one] at h5
    linarith only [hR_le_8QQ, hQQ_hi, h5]
  have hNx : N ≤ x := by
    have hq_lb : ((1 : ℝ) / 2) ^ 15 ≤ Q₁ ^ 7 * Q₂ ^ 8 := by
      have h1 : ((1 : ℝ) / 2) ^ 7 ≤ Q₁ ^ 7 := pow_le_pow_left₀ (by norm_num) hQ₁ 7
      have h2 : ((1 : ℝ) / 2) ^ 8 ≤ Q₂ ^ 8 := pow_le_pow_left₀ (by norm_num) hQ₂ 8
      exact (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' (by norm_num)
    have hN6 : N ^ 6 < (2 : ℝ) ^ 15 * x ^ 4 := by
      have h1 : x ^ (4 - 13 * ε) ≤ x ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
      have h2 : N ^ 6 * ((1 : ℝ) / 2) ^ 15 < x ^ 4 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hq_lb (by positivity))
          (by convert hcond1.trans_le h1 using 1; ring)
      have h3 : (2 : ℝ) ^ 15 * (N ^ 6 * ((1 : ℝ) / 2) ^ 15) = N ^ 6 := by ring
      nlinarith only [h2, h3]
    have hN6x : N ^ 6 ≤ x ^ 6 := by
      have hm := mul_le_mul_of_nonneg_right hx_N (pow_nonneg hx_pos.le 4)
      have heq : x ^ 2 * x ^ 4 = x ^ 6 := by ring
      linarith only [hN6, hm, heq]
    by_contra hgt; push Not at hgt
    have := pow_lt_pow_left₀ hgt hx_pos.le (by norm_num : 6 ≠ 0)
    linarith only [hN6x, this]
  have hMx : M ≤ x := by
    have h1 : x ^ ε * M ≤ c₂ * x := (mul_le_mul_of_nonneg_right hN_lb hM_pos.le).trans hNM_hi
    have h2 : c₂ * x ≤ x ^ ε * x := mul_le_mul_of_nonneg_right hx_c2 hx_pos.le
    exact le_of_mul_le_mul_left (h1.trans h2) (Real.rpow_pos_of_pos hx_pos ε)
  have hN16 : 16 ≤ N := hx_16.trans hN_lb
  have hlogN_ge : Real.log x ≤ (2 / ε) * Real.log N := by
    have h1 : Real.log (x ^ ε) ≤ Real.log N := Real.log_le_log (Real.rpow_pos_of_pos hx_pos ε) hN_lb
    rw [Real.log_rpow hx_pos] at h1
    have h2 : Real.log x ≤ (1 / ε) * Real.log N := by
      rw [one_div_mul_eq_div, le_div_iff₀ hε]; linarith only [h1]
    have hlogN_nn : 0 ≤ Real.log N := Real.log_nonneg (by linarith only [hN])
    have h12 : (1 / ε) ≤ (2 / ε) := div_le_div_of_nonneg_right (by norm_num) hε.le
    exact h2.trans (mul_le_mul_of_nonneg_right h12 hlogN_nn)
  have hDN_exp : D * (Real.log x) ^ C_exp ≤ N := by
    have h1 : D * (Real.log x) ^ C_exp ≤ (2 * x ^ (ε / 5)) * (Real.log x) ^ C_exp :=
      mul_le_mul_of_nonneg_right hD_le_y (by positivity)
    have h2 : (2 * x ^ (ε / 5)) * (Real.log x) ^ C_exp = x ^ (ε / 5) * (2 * (Real.log x) ^ C_exp) := by ring
    have h3 : x ^ (ε / 5) * (2 * (Real.log x) ^ C_exp) ≤ x ^ (ε / 5) * x ^ (ε / 2) :=
      mul_le_mul_of_nonneg_left hx_DN (Real.rpow_nonneg hx_pos.le _)
    have h4 : x ^ (ε / 5) * x ^ (ε / 2) ≤ x ^ ε := by
      rw [← Real.rpow_add hx_pos]; exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
    exact h1.trans (h2.trans_le (h3.trans (h4.trans hN_lb)))
  have hD_le_N : D ≤ N := by
    have hlog_ge1 : (1 : ℝ) ≤ (Real.log x) ^ C_exp := one_le_pow₀ hlogx_gt1.le
    exact (le_mul_of_one_le_right hD_pos.le hlog_ge1).trans hDN_exp
  have hN_ub12 : N ≤ 2 * x ^ ((1 : ℝ) / 12) := by
    have h1 : (x ^ ((1 : ℝ) / 2 - ε / 2)) ^ 7 ≤ (Q₁ * Q₂) ^ 7 :=
      pow_le_pow_left₀ (Real.rpow_nonneg hx_pos.le _) hQQ_lo 7
    have h1' : (x ^ ((1 : ℝ) / 2 - ε / 2)) ^ 7 = x ^ ((7 : ℝ) / 2 - 7 * ε / 2) := by
      rw [← Real.rpow_natCast _ 7, ← Real.rpow_mul hx_pos.le]; congr 1; push_cast; ring
    have h2 : N ^ 6 * (x ^ ((7 : ℝ) / 2 - 7 * ε / 2) * ((1 : ℝ) / 2)) < x ^ (4 - 13 * ε) := by
      have hm := mul_le_mul (h1'.symm.trans_le h1) hQ₂ (by norm_num) (by positivity)
      have hm' := mul_le_mul_of_nonneg_left hm (pow_nonneg hN_pos.le 6)
      exact lt_of_le_of_lt hm' (by convert hcond1 using 1; ring)
    have hN6_lt : N ^ 6 < 2 * x ^ ((1 : ℝ) / 2) := by
      have hden_pos : 0 < x ^ ((7 : ℝ) / 2 - 7 * ε / 2) * ((1 : ℝ) / 2) := by positivity
      have hlt : N ^ 6 < x ^ (4 - 13 * ε) / (x ^ ((7 : ℝ) / 2 - 7 * ε / 2) * ((1 : ℝ) / 2)) :=
        (lt_div_iff₀ hden_pos).mpr h2
      have hdiv_eq : x ^ (4 - 13 * ε) / (x ^ ((7 : ℝ) / 2 - 7 * ε / 2) * ((1 : ℝ) / 2)) =
          2 * (x ^ (4 - 13 * ε) / x ^ ((7 : ℝ) / 2 - 7 * ε / 2)) := by
        field_simp [(Real.rpow_pos_of_pos hx_pos _).ne']
      have hdiv_le : x ^ (4 - 13 * ε) / x ^ ((7 : ℝ) / 2 - 7 * ε / 2) ≤ x ^ ((1 : ℝ) / 2) := by
        rw [← Real.rpow_sub hx_pos]
        exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
      linarith only [hlt, hdiv_eq, hdiv_le]
    have h64 : (2 * x ^ ((1 : ℝ) / 12)) ^ 6 = 64 * x ^ ((1 : ℝ) / 2) := by
      rw [mul_pow, ← Real.rpow_natCast (x ^ ((1 : ℝ) / 12)) 6, ← Real.rpow_mul hx_pos.le]
      have h1 : ((1 : ℝ) / 12) * ((6 : ℕ) : ℝ) = (1 : ℝ) / 2 := by push_cast; norm_num
      rw [h1]; norm_num
    by_contra hgt; push Not at hgt
    have hp := pow_lt_pow_left₀ hgt (by positivity) (by norm_num : 6 ≠ 0)
    have hx12_pos : 0 < x ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hx_pos _
    linarith only [hp, h64, hN6_lt, hx12_pos]
  have hM_exp : (Real.log x) ^ C_exp ≤ M := by
    have h1 : c₁ * x ≤ (2 * x ^ ((1 : ℝ) / 12)) * M := hNM_lo.trans (mul_le_mul_of_nonneg_right hN_ub12 hM_pos.le)
    have hsplit : x = x ^ ((1 : ℝ) / 12) * x ^ ((11 : ℝ) / 12) := by
      rw [← Real.rpow_add hx_pos]; norm_num
    have h2 : (c₁ / 2) * x ^ ((11 : ℝ) / 12) ≤ M := by
      have hpos : 0 < 2 * x ^ ((1 : ℝ) / 12) := by positivity
      have hm : (2 * x ^ ((1 : ℝ) / 12)) * ((c₁ / 2) * x ^ ((11 : ℝ) / 12)) ≤ (2 * x ^ ((1 : ℝ) / 12)) * M := by
        calc (2 * x ^ ((1 : ℝ) / 12)) * ((c₁ / 2) * x ^ ((11 : ℝ) / 12))
            = c₁ * (x ^ ((1 : ℝ) / 12) * x ^ ((11 : ℝ) / 12)) := by ring
          _ = c₁ * x := by rw [← hsplit]
          _ ≤ (2 * x ^ ((1 : ℝ) / 12)) * M := h1
      exact le_of_mul_le_mul_left hm hpos
    exact hx_M.trans h2
  have hH1_zero : ⌊D * R * x ^ (ε / 100) / M⌋₊ = 0 := by
    apply Nat.floor_eq_zero.mpr
    have hDR : D * R ≤ 4 * Q₁ * Q₂ := by
      have hm1 : D * R ≤ (2 * D₁ * D₂) * (2 * U * V) := mul_le_mul hD_hi hR_hi hR_pos.le (by positivity)
      have hm2 : U * V ≤ (Q₁ / D₁) * (Q₂ / D₂) := mul_le_mul hU_hi hV_hi hV_pos.le (by positivity)
      have hm3 : (2 * D₁ * D₂) * (2 * (U * V)) ≤ (2 * D₁ * D₂) * (2 * ((Q₁ / D₁) * (Q₂ / D₂))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm2 (by norm_num)) (by positivity)
      have hsimp : (2 * D₁ * D₂) * (2 * ((Q₁ / D₁) * (Q₂ / D₂))) = 4 * Q₁ * Q₂ := by
        field_simp [hD₁_pos.ne', hD₂_pos.ne']; ring
      linarith only [hm1, hm3, hsimp]
    have hQQN : Q₁ * Q₂ * N < 2 * x ^ ((2 : ℝ) / 3) := by
      have hq3 : (1 : ℝ) / 8 ≤ Q₁ * Q₂ ^ 2 := by
        have h2 : ((1 : ℝ) / 2) ^ 2 ≤ Q₂ ^ 2 := pow_le_pow_left₀ (by norm_num) hQ₂ 2
        nlinarith only [hQ₁, h2]
      have hpow : (Q₁ * Q₂ * N) ^ 6 * ((1 : ℝ) / 8) < x ^ 4 := by
        have h1 : x ^ (4 - 13 * ε) ≤ x ^ (4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε])
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
        have hm := mul_le_mul_of_nonneg_left hq3 (pow_nonneg (by positivity : 0 ≤ Q₁ * Q₂ * N) 6)
        exact lt_of_le_of_lt hm ((by convert hcond1 using 1; ring : (Q₁ * Q₂ * N) ^ 6 * (Q₁ * Q₂ ^ 2) < x ^ (4 - 13 * ε)).trans_le h1)
      have h64 : (2 * x ^ ((2 : ℝ) / 3)) ^ 6 = 64 * x ^ 4 := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ ((2 : ℝ) / 3)) 6, ← Real.rpow_mul hx_pos.le]
        have h1 : ((2 : ℝ) / 3) * ((6 : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by push_cast; norm_num
        rw [h1, Real.rpow_natCast]; norm_num
      by_contra hge; push Not at hge
      have hp := pow_le_pow_left₀ (by positivity) hge 6
      have hx4_pos : 0 < x ^ 4 := pow_pos hx_pos 4
      linarith only [hp, h64, hpow, hx4_pos]
    have hinvM : 1 / M ≤ N / (c₁ * x) := by
      rw [div_le_div_iff₀ hM_pos (mul_pos hc₁ hx_pos)]; linarith only [hNM_lo]
    have hs1 : D * R * x ^ (ε / 100) / M ≤ (4 / c₁) * (Q₁ * Q₂ * N) * (x ^ (ε / 100) / x) := by
      have h1 : D * R * x ^ (ε / 100) / M = (D * R * x ^ (ε / 100)) * (1 / M) := by ring
      have h2 : (D * R * x ^ (ε / 100)) * (1 / M) ≤ (4 * Q₁ * Q₂ * x ^ (ε / 100)) * (N / (c₁ * x)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hDR (Real.rpow_nonneg hx_pos.le _)) hinvM (by positivity) (by positivity)
      exact h1.trans_le (h2.trans_eq (by ring))
    have hs2 : (4 / c₁) * (Q₁ * Q₂ * N) * (x ^ (ε / 100) / x) ≤
        (8 / c₁) * x ^ (-((1 : ℝ) / 3) + ε / 100) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hQQN.le (show (0 : ℝ) ≤ 4 / c₁ by positivity)) (by positivity : 0 ≤ x ^ (ε / 100) / x)
      refine hm.trans_eq ?_
      have hr : x ^ ((2 : ℝ) / 3) * (x ^ (ε / 100) / x) = x ^ (-((1 : ℝ) / 3) + ε / 100) := by
        rw [← mul_div_assoc, ← Real.rpow_add hx_pos]
        have h1 : x ^ ((2 : ℝ) / 3 + ε / 100) / x = x ^ ((2 : ℝ) / 3 + ε / 100) / x ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_sub hx_pos]; congr 1; ring
      rw [show 4 / c₁ * (2 * x ^ ((2 : ℝ) / 3)) * (x ^ (ε / 100) / x) =
          (8 / c₁) * (x ^ ((2 : ℝ) / 3) * (x ^ (ε / 100) / x)) by ring, hr]
    exact lt_of_le_of_lt (hs1.trans hs2) hx_H1
  set H₂ : ℕ := ⌊D * R ^ 2 * x ^ (ε / 100) / M⌋₊
  have hH₂_le : (H₂ : ℝ) ≤ x ^ 4 := by
    have hfl : (H₂ : ℝ) ≤ D * R ^ 2 * x ^ (ε / 100) / M := Nat.floor_le (by positivity)
    have hxe : x ^ (ε / 100) ≤ x := by
      conv_rhs => rw [← Real.rpow_one x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [hε_le])
    have hnum : D * R ^ 2 * x ^ (ε / 100) ≤ x ^ 4 := by
      have hR2 : R ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hR_pos.le hRx 2
      have h1 : D * R ^ 2 ≤ x * x ^ 2 := mul_le_mul hDx hR2 (sq_nonneg R) hx_pos.le
      have h2 := mul_le_mul h1 hxe (Real.rpow_nonneg hx_pos.le _) (by positivity)
      linarith only [h2, show x * x ^ 2 * x = x ^ 4 by ring]
    exact hfl.trans ((div_le_self (by positivity) hM).trans hnum)
  set Δ : ℝ := N / (Real.log x) ^ C_exp
  have hΔ_pos : 0 < Δ := by positivity

  have hB_le : B₀ ≤ max B₀ 2 := le_max_left B₀ 2
  have hα_B : DivisorBounded (max B₀ 2) α := fun n hn => by
    have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
    exact (hα n hn).trans (Real.rpow_le_rpow_of_exponent_le h1 hB_le)
  have hβ_B : DivisorBounded (max B₀ 2) β := fun n hn => by
    have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
    exact (hβ n hn).trans (Real.rpow_le_rpow_of_exponent_le h1 hB_le)
  have hγ_B : DivisorBounded (max B₀ 2) (fun _ => (1 : ℂ)) := fun n hn => by
    simp only [norm_one]
    have h1 : (1 : ℝ) ≤ (n.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hn
    exact Real.one_le_rpow h1 (by linarith only [hB₀, hB_le])
  have hsw_B : SiegelWalfiszAt (max B₀ 2) C_SW N α := by
    intro A' hA' d q hd hq b hcop
    have h0 := hsw A' hA' d q hd hq b hcop
    refine h0.trans ?_
    have hd1 : (1 : ℝ) ≤ (d.divisors.card : ℝ) := by exact_mod_cast divisors_card_pos_of_pos hd
    have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith only [hN])
    have hpow_le : (d.divisors.card : ℝ) ^ (max B₀ 1) ≤ (d.divisors.card : ℝ) ^ (max (max B₀ 2) 1) :=
      Real.rpow_le_rpow_of_exponent_le hd1 (max_le_max_right 1 hB_le)
    have hcoeff_nn : 0 ≤ C_SW A' * N / (Real.log N) ^ A' := by
      have hnn : 0 ≤ C_SW A' * N * (d.divisors.card : ℝ) ^ (max B₀ 1) / (Real.log N) ^ A' :=
        (norm_nonneg _).trans h0
      have hpos_d : 0 < (d.divisors.card : ℝ) ^ (max B₀ 1) := Real.rpow_pos_of_pos (by linarith only [hd1]) _
      have heq : C_SW A' * N * (d.divisors.card : ℝ) ^ (max B₀ 1) / (Real.log N) ^ A' =
          (C_SW A' * N / (Real.log N) ^ A') * (d.divisors.card : ℝ) ^ (max B₀ 1) := by ring
      rw [heq] at hnn
      exact nonneg_of_mul_nonneg_left hnn hpos_d
    have hmul := mul_le_mul_of_nonneg_left hpow_le hcoeff_nn
    simpa only [mul_div_right_comm] using hmul

  set lam := sdShellLam a x M N Q₁ Q₂ D₁ D₂ U V α β
  have hsum_nn : 0 ≤ ∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
      ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
        (if smoothPart (z0Param x) q₁ ∈ dyadicIoc D₁ ∧
            smoothPart (z0Param x) q₂ ∈ dyadicIoc D₂ ∧
            smoothPart (z0Param x) q₁ * smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
            roughPart (z0Param x) q₁ ∈ dyadicIoc U ∧
            roughPart (z0Param x) q₂ ∈ dyadicIoc V ∧
            roughPart (z0Param x) q₁ * roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
            (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧
            (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
         then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hlhs_norm :
      (∑ q₁ ∈ (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs),
        ∑ q₂ ∈ (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs),
          (if smoothPart (z0Param x) q₁ ∈ dyadicIoc D₁ ∧
              smoothPart (z0Param x) q₂ ∈ dyadicIoc D₂ ∧
              smoothPart (z0Param x) q₁ * smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
              roughPart (z0Param x) q₁ ∈ dyadicIoc U ∧
              roughPart (z0Param x) q₂ ∈ dyadicIoc V ∧
              roughPart (z0Param x) q₁ * roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
              (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧
              (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
           then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0)) =
      ‖∑ d ∈ (dyadicIoc D).filter (fun d => Nat.Coprime d a.natAbs),
        ∑ b ∈ (dyadicIoc R).filter (fun b => Nat.Coprime b a.natAbs),
          lam d b * (1 : ℂ) *
            ∑ m ∈ dyadicIoc M, β m * ∑ n ∈ dyadicIoc N, α n * apWeightC a (d * b) (m * n)‖ := by
    have hid := sdShell_sum_identity a x M N Q₁ Q₂ D₁ D₂ D U V R α β
    dsimp only at hid
    rw [← hid, Complex.norm_real, Real.norm_of_nonneg hsum_nn]
  rw [hlhs_norm]
  have hdisp := hgd x D R M N Δ hx hx_10 hD hR hN16 hM hDx hRx hNx hMx hlogN_ge hDN_exp hM_exp
    hΔ_pos le_rfl (by linarith only [hx_a, hNM_lo]) lam (fun _ => (1 : ℂ)) β α
    (sdShellLam_divisorBounded (le_max_right B₀ 2) α β)
    (sdShellLam_roughSupported a x M N Q₁ Q₂ D₁ D₂ U V α β)
    hγ_B hβ_B hα_B hα_r hsw_B
  rw [hH1_zero, dispersionE1_zero_H1, norm_zero, Real.sqrt_zero, zero_add] at hdisp
  refine hdisp.trans ?_
  have hmain_le : C_disp * M * N / (Real.log x) ^ (A + 4) ≤ C_disp * c₂ * x / (Real.log x) ^ (A + 4) := by
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg hlogx_pos.le _)
    have hm := mul_le_mul_of_nonneg_left hNM_hi hCdisp.le
    linarith only [hm]
  have hE2_ratio := small_divisor_shell_E2_bound (β := β) ha hε hε_le hB₀ hc₁ hCsd hCl hCa hsd hτ_l hτ_a
    hx hQ₁ hQ₂ hN hM hQQ_hi hNM_lo hcond1 hcond2 hD₁ hD₂ hD₂_y hD hD_lo hD_hi hU hU_hi hV hV_hi
    hR hR_lo hR_hi hDx hUx hVx hRx hMx hNx hD_le_N hN_ub12 hR_le_8QQ hx_y0 rfl hH₂_le hΔ_pos hα
  set B_fac : ℝ := (max 1 (C_l * 4 ^ (ε / 100))) ^ 4 * (max 1 (C_a * 2 ^ (ε / 100))) ^ 2 *
    C_sd * (a.natAbs : ℝ) ^ (1 + ε / 50) *
    (Real.sqrt (80 / c₁) + (524288 / c₁ ^ 4) ^ ((1 : ℝ) / 4) + 320 / c₁ ^ 2)
  have hBfac_nn : 0 ≤ B_fac := by positivity
  have hsqrt_E2 : Real.sqrt D * Real.sqrt ‖dispersionE2 a D R M N Δ H₂ lam α‖ / N ≤
      Real.sqrt B_fac * x ^ (-ε) := by
    have h1 : Real.sqrt D * Real.sqrt ‖dispersionE2 a D R M N Δ H₂ lam α‖ / N =
        Real.sqrt (D * ‖dispersionE2 a D R M N Δ H₂ lam α‖ / N ^ 2) := by
      symm
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hD_pos.le, Real.sqrt_sq hN_pos.le]
    have h2 : Real.sqrt (B_fac * x ^ (-(2 * ε))) = Real.sqrt B_fac * x ^ (-ε) := by
      rw [Real.sqrt_mul hBfac_nn, Real.sqrt_eq_rpow (x ^ (-(2 * ε))), ← Real.rpow_mul hx_pos.le]
      congr 2; ring
    rw [h1, ← h2]
    exact Real.sqrt_le_sqrt hE2_ratio
  have herr_le : C_disp * M * Real.sqrt D * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) *
      Real.sqrt ‖dispersionE2 a D R M N Δ H₂ lam α‖ ≤ x / (Real.log x) ^ (A + 4) := by
    have hre : C_disp * M * Real.sqrt D * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) *
        Real.sqrt ‖dispersionE2 a D R M N Δ H₂ lam α‖ =
        (C_disp * (N * M) * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊))) *
          (Real.sqrt D * Real.sqrt ‖dispersionE2 a D R M N Δ H₂ lam α‖ / N) := by
      field_simp [hN_pos.ne']
    rw [hre]
    have hs1 : (C_disp * (N * M) * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊))) *
        (Real.sqrt D * Real.sqrt ‖dispersionE2 a D R M N Δ H₂ lam α‖ / N) ≤
        (C_disp * (c₂ * x) * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊))) * (Real.sqrt B_fac * x ^ (-ε)) :=
      mul_le_mul
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNM_hi hCdisp.le) (by positivity))
        hsqrt_E2 (by positivity) (by positivity)
    refine hs1.trans ?_
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlogx_pos _)]
    have hre2 : C_disp * (c₂ * x) * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) *
        (Real.sqrt B_fac * x ^ (-ε)) * (Real.log x) ^ (A + 4) =
        (C_disp * c₂ * (Real.log x) ^ (2 ^ (2 * ⌈max B₀ 2⌉₊)) * (Real.log x) ^ (A + 4) * Real.sqrt B_fac) *
          (x * x ^ (-ε)) := by ring
    rw [hre2]
    have hm := mul_le_mul_of_nonneg_right hx_fin (by positivity : 0 ≤ x * x ^ (-ε))
    refine hm.trans_eq ?_
    rw [show x ^ ε * (x * x ^ (-ε)) = x * (x ^ ε * x ^ (-ε)) by ring,
      ← Real.rpow_add hx_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  have hsum_eq : C_disp * c₂ * x / (Real.log x) ^ (A + 4) + x / (Real.log x) ^ (A + 4) =
      (C_disp * c₂ + 1) * x / (Real.log x) ^ (A + 4) := by ring
  linarith only [hmain_le, herr_le, hsum_eq]

noncomputable def h5PropSmallDivisor_sdShellTerm (a : ℤ) (x M N Q₁ Q₂ : ℝ) (α β : ℕ → ℂ)
    (k₁ k₂ : ℕ) (bD bU bV bR : Bool) (q₁ q₂ : ℕ) : ℝ :=
  let D₁ := h5PropSmallDivisor_shellD1 k₁
  let D₂ := h5PropSmallDivisor_shellD1 k₂
  let D := h5PropSmallDivisor_shellD D₁ D₂ bD
  let U := h5PropSmallDivisor_shellU Q₁ D₁ bU
  let V := h5PropSmallDivisor_shellV Q₂ D₂ bV
  let R := h5PropSmallDivisor_shellR U V bR
  if (1 : ℝ) / 2 ≤ D₁ ∧ (1 : ℝ) / 2 ≤ D₂ ∧ D₁ < y0Param x ∧ D₂ < y0Param x ∧
     (1 : ℝ) / 2 ≤ D ∧ (1 : ℝ) / 2 ≤ U ∧ (1 : ℝ) / 2 ≤ V ∧ (1 : ℝ) / 2 ≤ R then
    (if smoothPart (z0Param x) q₁ ∈ dyadicIoc D₁ ∧
        smoothPart (z0Param x) q₂ ∈ dyadicIoc D₂ ∧
        smoothPart (z0Param x) q₁ * smoothPart (z0Param x) q₂ ∈ dyadicIoc D ∧
        roughPart (z0Param x) q₁ ∈ dyadicIoc U ∧
        roughPart (z0Param x) q₂ ∈ dyadicIoc V ∧
        roughPart (z0Param x) q₁ * roughPart (z0Param x) q₂ ∈ dyadicIoc R ∧
        (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧
        (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
     then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0)
  else 0

private lemma sdShellTerm_nonneg (a : ℤ) (x M N Q₁ Q₂ : ℝ) (α β : ℕ → ℂ)
    (k₁ k₂ : ℕ) (bD bU bV bR : Bool) (q₁ q₂ : ℕ) :
    0 ≤ h5PropSmallDivisor_sdShellTerm a x M N Q₁ Q₂ α β k₁ k₂ bD bU bV bR q₁ q₂ := by
  unfold h5PropSmallDivisor_sdShellTerm; dsimp only
  split_ifs <;> [exact norm_nonneg _; exact le_rfl; exact le_rfl]

lemma h5PropSmallDivisor_sd_main_shell_cover
    {a : ℤ} {x M N Q₁ Q₂ : ℝ} (hx : 16 ≤ x) (hQ₁ : (1 : ℝ) / 2 ≤ Q₁) (hQ₂ : (1 : ℝ) / 2 ≤ Q₂)
    (α β : ℕ → ℂ) :
    let Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
    let Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
    let K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
    (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
      if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
      then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
    ∑ k₁ ∈ K_rng, ∑ k₂ ∈ K_rng,
      ∑ bD ∈ (Finset.univ : Finset Bool), ∑ bU ∈ (Finset.univ : Finset Bool),
        ∑ bV ∈ (Finset.univ : Finset Bool), ∑ bR ∈ (Finset.univ : Finset Bool),
          ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂,
            h5PropSmallDivisor_sdShellTerm a x M N Q₁ Q₂ α β k₁ k₂ bD bU bV bR q₁ q₂ := by
  dsimp only
  set Qset₁ := (dyadicIoc Q₁).filter (fun q₁ => Nat.Coprime q₁ a.natAbs)
  set Qset₂ := (dyadicIoc Q₂).filter (fun q₂ => Nat.Coprime q₂ a.natAbs)
  set K_rng : Finset ℕ := Finset.range (⌊2 * Real.log x⌋₊ + 2)
  set B_set : Finset Bool := Finset.univ
  set f := h5PropSmallDivisor_sdShellTerm a x M N Q₁ Q₂ α β
  have hf_nn : ∀ k₁ k₂ bD bU bV bR q₁ q₂, 0 ≤ f k₁ k₂ bD bU bV bR q₁ q₂ :=
    sdShellTerm_nonneg a x M N Q₁ Q₂ α β
  have hpoint : ∀ q₁ ∈ Qset₁, ∀ q₂ ∈ Qset₂,
      (if (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
       then ‖bilinearDisc a (q₁ * q₂) M N α β‖ else 0) ≤
      ∑ k₁ ∈ K_rng, ∑ k₂ ∈ K_rng,
        ∑ bD ∈ B_set, ∑ bU ∈ B_set, ∑ bV ∈ B_set, ∑ bR ∈ B_set,
          f k₁ k₂ bD bU bV bR q₁ q₂ := by
    intro q₁ hq₁ q₂ hq₂
    by_cases hy : (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧ (smoothPart (z0Param x) q₂ : ℝ) < y0Param x
    · rw [ite_eq_left hy]
      have hq₁_dy : q₁ ∈ dyadicIoc Q₁ := (Finset.mem_filter.mp hq₁).1
      have hq₂_dy : q₂ ∈ dyadicIoc Q₂ := (Finset.mem_filter.mp hq₂).1
      have hq₁_pos : 1 ≤ q₁ := by have := (Finset.mem_Ioc.mp hq₁_dy).1; omega
      have hq₂_pos : 1 ≤ q₂ := by have := (Finset.mem_Ioc.mp hq₂_dy).1; omega
      have hsm₁_pos : 1 ≤ smoothPart (z0Param x) q₁ := smoothPart_pos (z0Param x) (by omega)
      have hsm₂_pos : 1 ≤ smoothPart (z0Param x) q₂ := smoothPart_pos (z0Param x) (by omega)
      obtain ⟨k₁, hk₁_mem, hsm₁_dy, hD₁_y, hD₁_lo⟩ := dyadic_smooth_cover hx hsm₁_pos hy.1
      obtain ⟨k₂, hk₂_mem, hsm₂_dy, hD₂_y, hD₂_lo⟩ := dyadic_smooth_cover hx hsm₂_pos hy.2
      obtain ⟨bD, hD_ge, hD_dy⟩ := binary_prod_cover hD₁_lo hD₂_lo hsm₁_dy hsm₂_dy
      obtain ⟨bU, hU_ge, hU_dy⟩ :=
        binary_quot_cover hQ₁ hD₁_lo hq₁_dy hsm₁_dy (smoothPart_mul_roughPart (z0Param x) (by omega : q₁ ≠ 0))
      obtain ⟨bV, hV_ge, hV_dy⟩ :=
        binary_quot_cover hQ₂ hD₂_lo hq₂_dy hsm₂_dy (smoothPart_mul_roughPart (z0Param x) (by omega : q₂ ≠ 0))
      obtain ⟨bR, hR_ge, hR_dy⟩ := binary_prod_cover hU_ge hV_ge hU_dy hV_dy
      have hval : ‖bilinearDisc a (q₁ * q₂) M N α β‖ = f k₁ k₂ bD bU bV bR q₁ q₂ := by
        dsimp only [f, h5PropSmallDivisor_sdShellTerm]
        have hcondA : (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD1 k₁ ∧ (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD1 k₂ ∧
            h5PropSmallDivisor_shellD1 k₁ < y0Param x ∧ h5PropSmallDivisor_shellD1 k₂ < y0Param x ∧
            (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellD (h5PropSmallDivisor_shellD1 k₁) (h5PropSmallDivisor_shellD1 k₂) bD ∧
            (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU ∧
            (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV ∧
            (1 : ℝ) / 2 ≤ h5PropSmallDivisor_shellR (h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU) (h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV) bR :=
          ⟨hD₁_lo, hD₂_lo, hD₁_y, hD₂_y, hD_ge, hU_ge, hV_ge, hR_ge⟩
        have hcondB : smoothPart (z0Param x) q₁ ∈ dyadicIoc (h5PropSmallDivisor_shellD1 k₁) ∧
            smoothPart (z0Param x) q₂ ∈ dyadicIoc (h5PropSmallDivisor_shellD1 k₂) ∧
            smoothPart (z0Param x) q₁ * smoothPart (z0Param x) q₂ ∈
              dyadicIoc (h5PropSmallDivisor_shellD (h5PropSmallDivisor_shellD1 k₁) (h5PropSmallDivisor_shellD1 k₂) bD) ∧
            roughPart (z0Param x) q₁ ∈ dyadicIoc (h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU) ∧
            roughPart (z0Param x) q₂ ∈ dyadicIoc (h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV) ∧
            roughPart (z0Param x) q₁ * roughPart (z0Param x) q₂ ∈
              dyadicIoc (h5PropSmallDivisor_shellR (h5PropSmallDivisor_shellU Q₁ (h5PropSmallDivisor_shellD1 k₁) bU) (h5PropSmallDivisor_shellV Q₂ (h5PropSmallDivisor_shellD1 k₂) bV) bR) ∧
            (smoothPart (z0Param x) q₁ : ℝ) < y0Param x ∧
            (smoothPart (z0Param x) q₂ : ℝ) < y0Param x :=
          ⟨hsm₁_dy, hsm₂_dy, hD_dy, hU_dy, hV_dy, hR_dy, hy.1, hy.2⟩
        rw [ite_eq_left hcondA, ite_eq_left hcondB]
      rw [hval]
      have h6 : f k₁ k₂ bD bU bV bR q₁ q₂ ≤ ∑ bR' ∈ B_set, f k₁ k₂ bD bU bV bR' q₁ q₂ :=
        Finset.single_le_sum (fun bR' _ => hf_nn k₁ k₂ bD bU bV bR' q₁ q₂) (Finset.mem_univ bR)
      have h5 : ∑ bR' ∈ B_set, f k₁ k₂ bD bU bV bR' q₁ q₂ ≤
          ∑ bV' ∈ B_set, ∑ bR' ∈ B_set, f k₁ k₂ bD bU bV' bR' q₁ q₂ :=
        Finset.single_le_sum (fun bV' _ => Finset.sum_nonneg fun bR' _ => hf_nn k₁ k₂ bD bU bV' bR' q₁ q₂)
          (Finset.mem_univ bV)
      have h4 : ∑ bV' ∈ B_set, ∑ bR' ∈ B_set, f k₁ k₂ bD bU bV' bR' q₁ q₂ ≤
          ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set, f k₁ k₂ bD bU' bV' bR' q₁ q₂ :=
        Finset.single_le_sum (fun bU' _ => Finset.sum_nonneg fun bV' _ => Finset.sum_nonneg fun bR' _ =>
          hf_nn k₁ k₂ bD bU' bV' bR' q₁ q₂) (Finset.mem_univ bU)
      have h3 : ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set, f k₁ k₂ bD bU' bV' bR' q₁ q₂ ≤
          ∑ bD' ∈ B_set, ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set, f k₁ k₂ bD' bU' bV' bR' q₁ q₂ :=
        Finset.single_le_sum (fun bD' _ => Finset.sum_nonneg fun bU' _ => Finset.sum_nonneg fun bV' _ =>
          Finset.sum_nonneg fun bR' _ => hf_nn k₁ k₂ bD' bU' bV' bR' q₁ q₂) (Finset.mem_univ bD)
      have h2 : ∑ bD' ∈ B_set, ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set, f k₁ k₂ bD' bU' bV' bR' q₁ q₂ ≤
          ∑ k₂' ∈ K_rng, ∑ bD' ∈ B_set, ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set,
            f k₁ k₂' bD' bU' bV' bR' q₁ q₂ :=
        Finset.single_le_sum (fun k₂' _ => Finset.sum_nonneg fun bD' _ => Finset.sum_nonneg fun bU' _ =>
          Finset.sum_nonneg fun bV' _ => Finset.sum_nonneg fun bR' _ => hf_nn k₁ k₂' bD' bU' bV' bR' q₁ q₂)
          hk₂_mem
      have h1 : ∑ k₂' ∈ K_rng, ∑ bD' ∈ B_set, ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set,
            f k₁ k₂' bD' bU' bV' bR' q₁ q₂ ≤
          ∑ k₁' ∈ K_rng, ∑ k₂' ∈ K_rng, ∑ bD' ∈ B_set, ∑ bU' ∈ B_set, ∑ bV' ∈ B_set, ∑ bR' ∈ B_set,
            f k₁' k₂' bD' bU' bV' bR' q₁ q₂ :=
        Finset.single_le_sum (fun k₁' _ => Finset.sum_nonneg fun k₂' _ => Finset.sum_nonneg fun bD' _ =>
          Finset.sum_nonneg fun bU' _ => Finset.sum_nonneg fun bV' _ => Finset.sum_nonneg fun bR' _ =>
            hf_nn k₁' k₂' bD' bU' bV' bR' q₁ q₂) hk₁_mem
      exact h6.trans (h5.trans (h4.trans (h3.trans (h2.trans h1))))
    · rw [ite_eq_right hy]
      exact Finset.sum_nonneg fun k₁ _ => Finset.sum_nonneg fun k₂ _ =>
        Finset.sum_nonneg fun bD _ => Finset.sum_nonneg fun bU _ =>
          Finset.sum_nonneg fun bV _ => Finset.sum_nonneg fun bR _ => hf_nn k₁ k₂ bD bU bV bR q₁ q₂
  have hsum_pt := Finset.sum_le_sum fun q₁ hq₁ => Finset.sum_le_sum fun q₂ hq₂ => hpoint q₁ hq₁ q₂ hq₂
  refine hsum_pt.trans_eq ?_
  have hswap1 : ∀ (g : ℕ → ℕ → ℕ → ℝ),
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ k ∈ K_rng, g k q₁ q₂) =
      ∑ k ∈ K_rng, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, g k q₁ q₂ := fun g => by
    have h1 : ∀ q₁, (∑ q₂ ∈ Qset₂, ∑ k ∈ K_rng, g k q₁ q₂) = ∑ k ∈ K_rng, ∑ q₂ ∈ Qset₂, g k q₁ q₂ :=
      fun q₁ => Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  have hswapB : ∀ (g : Bool → ℕ → ℕ → ℝ),
      (∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, ∑ b ∈ B_set, g b q₁ q₂) =
      ∑ b ∈ B_set, ∑ q₁ ∈ Qset₁, ∑ q₂ ∈ Qset₂, g b q₁ q₂ := fun g => by
    have h1 : ∀ q₁, (∑ q₂ ∈ Qset₂, ∑ b ∈ B_set, g b q₁ q₂) = ∑ b ∈ B_set, ∑ q₂ ∈ Qset₂, g b q₁ q₂ :=
      fun q₁ => Finset.sum_comm
    simp_rw [h1]; exact Finset.sum_comm
  rw [hswap1]
  apply Finset.sum_congr rfl; intro k₁ _
  rw [hswap1]
  apply Finset.sum_congr rfl; intro k₂ _
  rw [hswapB]
  apply Finset.sum_congr rfl; intro bD _
  rw [hswapB]
  apply Finset.sum_congr rfl; intro bU _
  rw [hswapB]
  apply Finset.sum_congr rfl; intro bV _
  exact hswapB _




end PropSmallDivisor
end Conjectures.Goldbach.Maynard11over21
