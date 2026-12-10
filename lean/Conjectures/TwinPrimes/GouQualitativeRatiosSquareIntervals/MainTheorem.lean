import Mathlib
import Conjectures.TwinPrimes.GouQualitativeRatiosSquareIntervals.DyadicBlock

open Complex Filter MeasureTheory Set
open scoped Topology Interval

noncomputable section

namespace GouQualitativeRatiosSquareIntervals

/-- Elementary log-ratio bound: `log (q / p) ≤ (q - p) / p` for `0 < p ≤ q`. -/
private theorem log_div_le_sub_div {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    Real.log (q / p) ≤ (q - p) / p := by
  have h1 := Real.log_le_sub_one_of_pos (div_pos (hp.trans_le hpq) hp)
  have h2 : q / p - 1 = (q - p) / p := by field_simp [hp.ne']
  linarith

/-- Elementary log-vs-power bound: `log x ≤ x ^ α / α` for `1 ≤ x` and `0 < α`. -/
private theorem log_le_rpow_div {x α : ℝ} (hx : 1 ≤ x) (hα : 0 < α) :
    Real.log x ≤ x ^ α / α := by
  have hxpos : 0 < x := by linarith
  have h1 : α * Real.log x = Real.log (x ^ α) := (Real.log_rpow hxpos α).symm
  have h2 : Real.log (x ^ α) ≤ x ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos α)
  rw [le_div_iff₀ hα]
  linarith

/-- Exact dyadic tiling of `[0, T]` with zero fractional-block remainder. -/
theorem dyadic_tiling_norm_le {f : ℝ → ℂ} {Q₀ T : ℝ}
    (hQ₀ : 0 < Q₀) (hQT : Q₀ ≤ T) (hf : ContinuousOn f (Set.Icc 0 T)) :
    ∃ (M : ℕ) (Qs : ℝ),
      Q₀ ≤ Qs ∧ Qs < 2 * Q₀ ∧ (2 : ℝ) ^ M * Qs = T ∧
      (M : ℝ) ≤ Real.log (T / Q₀) / Real.log 2 ∧
      ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ ≤
        ‖∫ t : ℝ in (0 : ℝ)..Qs, f t‖ +
        ∑ j ∈ Finset.range M,
          ‖∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖ := by
  have hratio_ge : 1 ≤ T / Q₀ := (one_le_div hQ₀).mpr hQT
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx_nn : 0 ≤ Real.log (T / Q₀) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratio_ge) hlog2.le
  let M : ℕ := Nat.floor (Real.log (T / Q₀) / Real.log 2)
  let Qs : ℝ := T / (2 : ℝ) ^ M
  have hM_le : (M : ℝ) ≤ Real.log (T / Q₀) / Real.log 2 := Nat.floor_le hx_nn
  have hM_lt : Real.log (T / Q₀) / Real.log 2 < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := by positivity
  have h2M_le : (2 : ℝ) ^ M ≤ T / Q₀ := by
    have h1 : (M : ℝ) * Real.log 2 ≤ Real.log (T / Q₀) := (le_div_iff₀ hlog2).mp hM_le
    have h2 : Real.exp ((M : ℝ) * Real.log 2) ≤ Real.exp (Real.log (T / Q₀)) :=
      Real.exp_le_exp.mpr h1
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2),
      Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge)] at h2
    exact h2
  have h2M_gt : T / Q₀ < 2 * (2 : ℝ) ^ M := by
    have h1 : Real.log (T / Q₀) < ((M : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hM_lt
    have h2 : Real.exp (Real.log (T / Q₀)) < Real.exp (((M : ℝ) + 1) * Real.log 2) :=
      Real.exp_lt_exp.mpr h1
    have h3 : Real.exp (((M : ℝ) + 1) * Real.log 2) = 2 * (2 : ℝ) ^ M := by
      rw [add_mul, one_mul, Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_comm]
    rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hratio_ge), h3] at h2
    exact h2
  have hQs_ge : Q₀ ≤ Qs := by
    dsimp [Qs]; rw [le_div_iff₀ h2M_pos]
    have := (le_div_iff₀ hQ₀).mp h2M_le; linarith
  have hQs_lt : Qs < 2 * Q₀ := by
    dsimp [Qs]; rw [div_lt_iff₀ h2M_pos]
    have := (div_lt_iff₀ hQ₀).mp h2M_gt; linarith
  have hQs_pos : 0 < Qs := lt_of_lt_of_le hQ₀ hQs_ge
  have h2M_Qs : (2 : ℝ) ^ M * Qs = T := by
    dsimp [Qs]; field_simp [h2M_pos.ne']
  have hsplit : ∀ k : ℕ, k ≤ M →
      (∫ t : ℝ in (0 : ℝ)..((2 : ℝ) ^ k * Qs), f t) =
        (∫ t : ℝ in (0 : ℝ)..Qs, f t) +
        ∑ j ∈ Finset.range k,
          ∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ M := Nat.le_of_succ_le hk
      have hpow_le : (2 : ℝ) ^ (k + 1) * Qs ≤ T := by
        calc (2 : ℝ) ^ (k + 1) * Qs ≤ (2 : ℝ) ^ M * Qs :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) hQs_pos.le
          _ = T := h2M_Qs
      have hpowk_le : (2 : ℝ) ^ k * Qs ≤ (2 : ℝ) ^ (k + 1) * Qs := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k]
      have hi1 : IntervalIntegrable f volume 0 ((2 : ℝ) ^ k * Qs) :=
        (hf.mono (by
          rw [Set.uIcc_of_le (by positivity)]
          exact Set.Icc_subset_Icc le_rfl (hpowk_le.trans hpow_le))).intervalIntegrable
      have hi2 : IntervalIntegrable f volume ((2 : ℝ) ^ k * Qs) ((2 : ℝ) ^ (k + 1) * Qs) :=
        (hf.mono (by
          rw [Set.uIcc_of_le hpowk_le]
          exact Set.Icc_subset_Icc (by positivity) hpow_le)).intervalIntegrable
      have hsucc_eq : (2 : ℝ) ^ (k + 1) * Qs = 2 * ((2 : ℝ) ^ k * Qs) := by
        rw [pow_succ]; ring
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ih hk_le,
        Finset.sum_range_succ, hsucc_eq, add_assoc]
  have hfull := hsplit M le_rfl
  rw [h2M_Qs] at hfull
  refine ⟨M, Qs, hQs_ge, hQs_lt, h2M_Qs, hM_le, ?_⟩
  rw [hfull]
  calc ‖(∫ t : ℝ in (0 : ℝ)..Qs, f t) +
          ∑ j ∈ Finset.range M,
            ∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖
      ≤ ‖∫ t : ℝ in (0 : ℝ)..Qs, f t‖ +
        ‖∑ j ∈ Finset.range M,
            ∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖ := norm_add_le _ _
    _ ≤ ‖∫ t : ℝ in (0 : ℝ)..Qs, f t‖ +
        ∑ j ∈ Finset.range M,
            ‖∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖ :=
        (add_le_add le_rfl (norm_sum_le _ _))

/-- Uniform low-height bound on `[0, Qs]` (`Qs ≤ 2 * X^(1/2)`) at `δ = 4 / log X` under RH. -/
private theorem integral_low_range_uniform_RH (hRH : RiemannHypothesis) :
    ∃ Cl : ℝ, 0 < Cl ∧ ∀ ⦃X a b c d Qs : ℝ⦄,
      Real.exp 100 ≤ X →
      X ^ 2 / 2 ≤ a → a < b → b ≤ c → c < d → b - a = d - c → d - a ≤ 5 * X →
      0 ≤ Qs → Qs ≤ 2 * X ^ (1 / 2 : ℝ) →
      let δ := 4 / Real.log X
      ‖∫ t : ℝ in (0 : ℝ)..Qs,
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
        Cl * (Real.log X ^ 2 + 1) * X ^ (1 / 2 : ℝ) := by
  obtain ⟨Cu, hCu, hbdu⟩ := norm_negLogDerivZeta_uniform_RH hRH
  refine ⟨80 * Real.exp 8 * Cu, by positivity, ?_⟩
  intro X a b c d Qs hXexp ha_lo hab hbc hcd heq hda_hi hQs0 hQs_le δ
  have hlogX_ge : (100 : ℝ) ≤ Real.log X := by
    calc (100 : ℝ) = Real.log (Real.exp 100) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hXexp
  have hX16 : (16 : ℝ) ≤ X := by have := Real.add_one_le_exp (100 : ℝ); linarith
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by
    dsimp [δ]; rw [div_le_iff₀ hlogX_pos]; linarith
  have ha : 0 < a := by nlinarith
  have hX2d : X ^ (2 * δ) = Real.exp 8 := by
    rw [Real.rpow_def_of_pos hXpos]
    dsimp [δ]; congr 1; field_simp [hlogX_pos.ne']; ring
  have ha_pow : a ^ (δ - 1 / 2) ≤ 2 * X ^ (2 * δ - 1) := by
    have h1 : a ^ (δ - 1 / 2) ≤ (X ^ 2 / 2) ^ (δ - 1 / 2) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) ha_lo (by linarith)
    have h2 : (X ^ 2 / 2) ^ (δ - 1 / 2) = 2 ^ (1 / 2 - δ) * X ^ (2 * δ - 1) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show -(δ - 1 / 2) = 1 / 2 - δ by ring,
        show X ^ 2 = X ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hXpos.le,
        show (2 : ℝ) * (δ - 1 / 2) = 2 * δ - 1 by ring, mul_comm]
    have h3 : (2 : ℝ) ^ (1 / 2 - δ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / 2 - δ ≤ 1)).trans_eq (Real.rpow_one 2)
    exact (h2 ▸ h1).trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hm_bd (t : ℝ) : ‖mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 10 * Real.exp 8 := by
    rw [mellinTrap_eq_cpow_mul_phiFull hδ0 ha hab hbc hcd heq t, norm_mul,
      Complex.norm_cpow_eq_rpow_re_of_pos ha]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, Real.rpow_zero, one_mul]
    have hmul : X * X ^ (2 * δ - 1) = X ^ (2 * δ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    calc ‖phiFull δ a b c d t‖ ≤ (d - a) * a ^ (δ - 1 / 2) :=
          norm_phiFull_le (by linarith) ha hab hbc hcd heq t
      _ ≤ (5 * X) * (2 * X ^ (2 * δ - 1)) := mul_le_mul hda_hi ha_pow (by positivity) (by positivity)
      _ = 10 * (X * X ^ (2 * δ - 1)) := by ring
      _ = 10 * Real.exp 8 := by rw [hmul, hX2d]
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) Qs,
      ‖negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (40 * Real.exp 8 * Cu) * (Real.log X ^ 2 + 1) := by
    intro t ht; rw [Set.uIoc_of_le hQs0] at ht
    have hs1 : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    have hu := hbdu (σ := 1 / 2 + δ) (t := t) (by linarith) (by linarith) hs1
    have ht_le_X : |t| + 2 ≤ X := by
      rw [abs_of_pos ht.1]
      have hsq_ge : (4 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
        calc (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
          _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hX16 (by norm_num)
      have hsq : X ^ (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) = X := by
        rw [← Real.rpow_add hXpos]; norm_num
      nlinarith [ht.2]
    have hterm1 : Real.log (|t| + 2) / (1 / 2 + δ - 1 / 2) ≤ Real.log X ^ 2 / 4 := by
      rw [show (1 / 2 : ℝ) + δ - 1 / 2 = δ by ring]
      have hlg : Real.log (|t| + 2) ≤ Real.log X := Real.log_le_log (by linarith [abs_nonneg t]) ht_le_X
      calc Real.log (|t| + 2) / δ ≤ Real.log X / (4 / Real.log X) := div_le_div_of_nonneg_right hlg hδ0.le
        _ = Real.log X ^ 2 / 4 := by field_simp [hlogX_pos.ne']
    have hterm2 : 1 / ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 4 := by
      have hre : 1 / 4 ≤ ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖ := by
        have h1 := Complex.abs_re_le_norm (((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)
        have hre_eq : (((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I).re = δ - 1 / 2 := by simp; ring
        rw [hre_eq, abs_of_neg (by linarith)] at h1
        linarith
      calc 1 / ‖(((1 / 2 + δ - 1 : ℝ) : ℂ) + (t : ℂ) * I)‖
          ≤ 1 / (1 / 4) := one_div_le_one_div_of_le (by norm_num) hre
        _ = 4 := by norm_num
    have hz_le : ‖negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ 4 * Cu * (Real.log X ^ 2 + 1) := by
      calc _ ≤ Cu * (Real.log X ^ 2 / 4 + 4) :=
            hu.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hCu.le)
        _ ≤ Cu * (4 * (Real.log X ^ 2 + 1)) :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (Real.log X)]) hCu.le
        _ = 4 * Cu * (Real.log X ^ 2 + 1) := by ring
    rw [norm_mul]
    calc _ ≤ (4 * Cu * (Real.log X ^ 2 + 1)) * (10 * Real.exp 8) :=
          mul_le_mul hz_le (hm_bd t) (norm_nonneg _) (by positivity)
      _ = (40 * Real.exp 8 * Cu) * (Real.log X ^ 2 + 1) := by ring
  have hni := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [sub_zero, abs_of_nonneg hQs0] at hni
  calc ‖∫ t : ℝ in (0 : ℝ)..Qs,
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖
      ≤ (40 * Real.exp 8 * Cu) * (Real.log X ^ 2 + 1) * Qs := hni
    _ ≤ (40 * Real.exp 8 * Cu) * (Real.log X ^ 2 + 1) * (2 * X ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hQs_le (by positivity)
    _ = (80 * Real.exp 8 * Cu) * (Real.log X ^ 2 + 1) * X ^ (1 / 2 : ℝ) := by ring

set_option maxHeartbeats 400000 in
/-- Unified square-root dyadic block bound from `dyadic_block_bound_qual`. -/
private lemma single_block_sqrt_le
    {Cblk A₀ ε Q₀ X U c MΦ MΦ' : ℝ} {Φ Φ' : ℝ → ℂ}
    (hCblk : 0 < Cblk) (hA₀ : 1 ≤ A₀) (hε : 0 < ε) (_hQ₀ : Real.exp 10000 ≤ Q₀)
    (hX_exp : Real.exp 100000 ≤ X) (hX_A₀ : (16 * A₀) ^ 4 ≤ X)
    (hU_Q₀ : Q₀ ≤ U) (hU_lo : X ^ (1 / 2 : ℝ) ≤ U) (hU_hi : U ≤ X ^ (21 / 20 : ℝ))
    (hc_lo : X ^ 2 / 2 ≤ c) (hc_hi : c ≤ 4 * X ^ 2) (hMΦ : 0 ≤ MΦ) (hMΦ' : 0 ≤ MΦ')
    (hblk : ∀ ⦃δ U' L c' MΦ₀ MΦ₀' : ℝ⦄ {Ψ Ψ' : ℝ → ℂ},
      Q₀ ≤ U' → 1 / Real.log U' ≤ δ → δ ≤ 8 / Real.log (2 * U') →
      1 ≤ L → L ≤ U' / 2 → L ≤ (2 * A₀) * Real.log U' →
      16 ≤ c' → 2 * L ≤ c' ^ (1 / 4 : ℝ) → 0 ≤ MΦ₀ → 0 ≤ MΦ₀' →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), HasDerivAt Ψ (Ψ' t) t) →
      ContinuousOn Ψ' (Set.Icc (U' / 2) (3 * U')) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ t‖ ≤ MΦ₀) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ' t‖ ≤ MΦ₀') →
      ‖∫ t : ℝ in U'..(2 * U'),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (c' : ℂ) ^ ((t : ℂ) * I) * Ψ t‖ ^ 2 ≤
        Cblk * U' ^ 2 *
          ((Real.log (2 * c') / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ₀ + L * MΦ₀') ^ 2 +
           (1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε) * (MΦ₀ ^ 2 + U' * MΦ₀ * MΦ₀')))
    (hΦd : ∀ t ∈ Set.Icc (U / 2) (3 * U), HasDerivAt Φ (Φ' t) t)
    (hΦ'c : ContinuousOn Φ' (Set.Icc (U / 2) (3 * U)))
    (hΦbd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ t‖ ≤ MΦ)
    (hΦ'bd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖Φ' t‖ ≤ MΦ') :
    let δ := 4 / Real.log X
    let κ := 6 / A₀ ^ (3 / 4 : ℝ) + ε
    ‖∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        (c : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ≤
      Real.sqrt (2 * Cblk * κ) * U * (MΦ + U * MΦ') := by
  intro δ κ
  have hlogX_ge : (100000 : ℝ) ≤ Real.log X := by
    calc (100000 : ℝ) = Real.log (Real.exp 100000) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hX_exp
  have hX100 : (100 : ℝ) ≤ X := by have := Real.add_one_le_exp (100000 : ℝ); linarith
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hUpos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hU_lo
  set L : ℝ := A₀ * Real.log X
  have hL1 : 1 ≤ L := by dsimp [L]; nlinarith
  have hlogU_lo : (1 / 2) * Real.log X ≤ Real.log U := by
    calc (1 / 2) * Real.log X = Real.log (X ^ (1 / 2 : ℝ)) := (Real.log_rpow hXpos _).symm
      _ ≤ Real.log U := Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hU_lo
  have hlogU_pos : 0 < Real.log U := by linarith
  have hδ_lo : 1 / Real.log U ≤ δ := by
    dsimp [δ]; rw [div_le_div_iff₀ hlogU_pos hlogX_pos]; linarith
  have h2U_le : 2 * U ≤ X ^ (2 : ℝ) := by
    have h2X : (2 : ℝ) ≤ X ^ (1 / 2 : ℝ) := by
      calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ X ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
    calc 2 * U ≤ X ^ (1 / 2 : ℝ) * X ^ (21 / 20 : ℝ) := mul_le_mul h2X hU_hi hUpos.le (by positivity)
      _ = X ^ (31 / 20 : ℝ) := by rw [← Real.rpow_add hXpos]; congr 1; norm_num
      _ ≤ X ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hlog2U_hi : Real.log (2 * U) ≤ 2 * Real.log X := by
    calc Real.log (2 * U) ≤ Real.log (X ^ (2 : ℝ)) := Real.log_le_log (by positivity) h2U_le
      _ = 2 * Real.log X := by rw [Real.log_rpow hXpos]
  have hδ_hi : δ ≤ 8 / Real.log (2 * U) := by
    dsimp [δ]
    have hlog2U_pos : 0 < Real.log (2 * U) := lt_of_lt_of_le hlogU_pos (Real.log_le_log hUpos (by linarith))
    rw [div_le_div_iff₀ hlogX_pos hlog2U_pos]; linarith
  have hL_Xhalf : 4 * L ≤ X ^ (1 / 2 : ℝ) := by
    have hlog_pw : Real.log X ≤ 4 * X ^ (1 / 4 : ℝ) := by
      have h := log_le_rpow_div (by linarith : (1 : ℝ) ≤ X) (by norm_num : (0 : ℝ) < 1 / 4)
      linarith
    have hA4 : 16 * A₀ ≤ X ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hX_A₀ (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hsq : X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hXpos]; congr 1; norm_num
    dsimp [L]
    calc 4 * (A₀ * Real.log X) ≤ 4 * (A₀ * (4 * X ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_pw (by linarith)) (by norm_num)
      _ = (16 * A₀) * X ^ (1 / 4 : ℝ) := by ring
      _ ≤ X ^ (1 / 4 : ℝ) * X ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right hA4 (by positivity)
      _ = X ^ (1 / 2 : ℝ) := hsq
  have hL_half : L ≤ U / 2 := by linarith only [hL_Xhalf, hU_lo, hL1]
  have hLA : L ≤ (2 * A₀) * Real.log U := by dsimp [L]; nlinarith only [hA₀, hlogU_lo]
  have hc16 : 16 ≤ c := by
    have hX2 : (100 : ℝ) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ (by norm_num) hX100 2
    linarith only [hc_lo, hX2]
  have h2Lc4 : 2 * L ≤ c ^ (1 / 4 : ℝ) := by
    have h1 : (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ) ≤ c ^ (1 / 4 : ℝ) := by
      have h2q : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≥ 1 / 2 := by
        rw [Real.rpow_neg two_pos.le]
        have hlt : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)
        have hinv := inv_anti₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ)) hlt
        simpa [one_div] using hinv
      calc (1 / 2 : ℝ) * X ^ (1 / 2 : ℝ)
          ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2q (by positivity)
        _ = (X ^ 2 / 2) ^ (1 / 4 : ℝ) := by
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show X ^ 2 = X ^ (2 : ℝ) by norm_cast,
              ← Real.rpow_mul hXpos.le, mul_comm]
            congr 2; norm_num
        _ ≤ c ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hc_lo (by norm_num)
    linarith only [hL_Xhalf, h1]
  have hsq := hblk hU_Q₀ hδ_lo hδ_hi hL1 hL_half hLA hc16 h2Lc4 hMΦ hMΦ' hΦd hΦ'c hΦbd hΦ'bd
  -- Bound both brackets by κ
  have hA34_pos : 0 < A₀ ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos (by linarith only [hA₀]) _
  have hA34_le : A₀ ^ (3 / 4 : ℝ) ≤ A₀ :=
    (Real.rpow_le_rpow_of_exponent_le hA₀ (by norm_num : (3 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one A₀)
  have h1A_le : 1 / A₀ ≤ 1 / A₀ ^ (3 / 4 : ℝ) := one_div_le_one_div_of_le hA34_pos hA34_le
  have hlog2c : Real.log (2 * c) ≤ 3 * Real.log X := by
    have h2c_le : 2 * c ≤ X ^ (3 : ℝ) := by
      have hX3 : 8 * X ^ 2 ≤ X ^ 3 := by
        have hX2p : 0 < X ^ 2 := pow_pos hXpos 2
        nlinarith only [hX100, hX2p]
      rw [show X ^ (3 : ℝ) = X ^ 3 by norm_cast]
      linarith only [hc_hi, hX3]
    calc Real.log (2 * c) ≤ Real.log (X ^ (3 : ℝ)) := Real.log_le_log (by linarith only [hc16]) h2c_le
      _ = 3 * Real.log X := by rw [Real.log_rpow hXpos]
  have hδL : δ * L = 4 * A₀ := by dsimp [δ, L]; field_simp [hlogX_pos.ne']
  have hbr1 : Real.log (2 * c) / L + 1 / (δ ^ 2 * L ^ 2) ≤ κ := by
    have ht1 : Real.log (2 * c) / L ≤ 3 / A₀ := by
      dsimp [L]; rw [div_le_div_iff₀ (by positivity) (by linarith only [hA₀])]; nlinarith only [hA₀, hlog2c]
    have ht2 : 1 / (δ ^ 2 * L ^ 2) ≤ 1 / A₀ := by
      have heq : δ ^ 2 * L ^ 2 = (δ * L) ^ 2 := by ring
      rw [heq, hδL]
      exact one_div_le_one_div_of_le (by linarith only [hA₀]) (by nlinarith only [hA₀])
    have h3 : (3 : ℝ) / A₀ = 3 * (1 / A₀) := by ring
    have h6 : (6 : ℝ) / A₀ ^ (3 / 4 : ℝ) = 6 * (1 / A₀ ^ (3 / 4 : ℝ)) := by ring
    have hAnn : 0 ≤ 1 / A₀ ^ (3 / 4 : ℝ) := by positivity
    dsimp [κ]; rw [h6]; rw [h3] at ht1; linarith only [ht1, ht2, h1A_le, hAnn, hε]
  have hbr2 : 1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε ≤ κ := by
    have ht1 : 1 / (δ * L) ≤ 1 / A₀ := by rw [hδL]; exact one_div_le_one_div_of_le (by linarith only [hA₀]) (by linarith only [hA₀])
    have ht2 : L ^ (-(3 / 4 : ℝ)) ≤ 1 / A₀ ^ (3 / 4 : ℝ) := by
      rw [one_div, ← Real.rpow_neg (by linarith only [hA₀])]
      exact Real.rpow_le_rpow_of_nonpos (by linarith only [hA₀]) (by dsimp [L]; nlinarith only [hA₀, hlogX_ge]) (by norm_num)
    have h6 : (6 : ℝ) / A₀ ^ (3 / 4 : ℝ) = 6 * (1 / A₀ ^ (3 / 4 : ℝ)) := by ring
    have hAnn : 0 ≤ 1 / A₀ ^ (3 / 4 : ℝ) := by positivity
    dsimp [κ]; rw [h6]; linarith only [ht1, ht2, h1A_le, hAnn]
  have hΦ_br1 : (MΦ + L * MΦ') ^ 2 ≤ (MΦ + U * MΦ') ^ 2 :=
    pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith) hMΦ')) 2
  have hΦ_br2 : MΦ ^ 2 + U * MΦ * MΦ' ≤ (MΦ + U * MΦ') ^ 2 := by
    have hnn : 0 ≤ U * MΦ * MΦ' := by positivity
    nlinarith [sq_nonneg (U * MΦ')]
  have hκ_pos : 0 < κ := by dsimp [κ]; positivity
  have hsq_final : ‖∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        (c : ℂ) ^ ((t : ℂ) * I) * Φ t‖ ^ 2 ≤
      (Real.sqrt (2 * Cblk * κ) * U * (MΦ + U * MΦ')) ^ 2 := by
    have hrhs : (Real.sqrt (2 * Cblk * κ) * U * (MΦ + U * MΦ')) ^ 2 =
        Cblk * U ^ 2 * (κ * (MΦ + U * MΦ') ^ 2 + κ * (MΦ + U * MΦ') ^ 2) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    rw [hrhs]
    refine hsq.trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul hbr1 hΦ_br1 (sq_nonneg _) hκ_pos.le)
      (mul_le_mul hbr2 hΦ_br2 (by positivity) hκ_pos.le)) (by positivity))
  exact le_of_sq_le_sq hsq_final (by positivity)

/-- Dyadic block bound in Regime 1 (`U ≤ X`), via `phiFull`. -/
private lemma block_regime1_le
    {Cblk A₀ ε Q₀ X U a b c d : ℝ}
    (hCblk : 0 < Cblk) (hA₀ : 1 ≤ A₀) (hε : 0 < ε) (hQ₀ : Real.exp 10000 ≤ Q₀)
    (hX_exp : Real.exp 100000 ≤ X) (hX_A₀ : (16 * A₀) ^ 4 ≤ X)
    (hU_Q₀ : Q₀ ≤ U) (hU_lo : X ^ (1 / 2 : ℝ) ≤ U) (hU_hi : U ≤ X)
    (ha_lo : X ^ 2 / 2 ≤ a) (hab : a < b) (hbc : b ≤ c) (hcd : c < d)
    (heq : b - a = d - c) (hd_hi : d ≤ 4 * X ^ 2) (hda_hi : d - a ≤ 5 * X)
    (hblk : ∀ ⦃δ U' L c' MΦ₀ MΦ₀' : ℝ⦄ {Ψ Ψ' : ℝ → ℂ},
      Q₀ ≤ U' → 1 / Real.log U' ≤ δ → δ ≤ 8 / Real.log (2 * U') →
      1 ≤ L → L ≤ U' / 2 → L ≤ (2 * A₀) * Real.log U' →
      16 ≤ c' → 2 * L ≤ c' ^ (1 / 4 : ℝ) → 0 ≤ MΦ₀ → 0 ≤ MΦ₀' →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), HasDerivAt Ψ (Ψ' t) t) →
      ContinuousOn Ψ' (Set.Icc (U' / 2) (3 * U')) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ t‖ ≤ MΦ₀) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ' t‖ ≤ MΦ₀') →
      ‖∫ t : ℝ in U'..(2 * U'),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (c' : ℂ) ^ ((t : ℂ) * I) * Ψ t‖ ^ 2 ≤
        Cblk * U' ^ 2 *
          ((Real.log (2 * c') / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ₀ + L * MΦ₀') ^ 2 +
           (1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε) * (MΦ₀ ^ 2 + U' * MΦ₀ * MΦ₀'))) :
    let δ := 4 / Real.log X
    let κ := 6 / A₀ ^ (3 / 4 : ℝ) + ε
    ‖∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (110 * Real.exp 8 * Real.sqrt (2 * Cblk * κ)) * U := by
  intro δ κ
  have hlogX_ge : (100000 : ℝ) ≤ Real.log X := by
    calc (100000 : ℝ) = Real.log (Real.exp 100000) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hX_exp
  have hX100 : (100 : ℝ) ≤ X := by have := Real.add_one_le_exp (100000 : ℝ); linarith
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_iff₀ hlogX_pos]; linarith
  have ha : 0 < a := by nlinarith
  have had : a ≤ d := hab.le.trans (hbc.trans hcd.le)
  have hU_T : U ≤ X ^ (21 / 20 : ℝ) :=
    hU_hi.trans ((Real.rpow_one X).symm.trans_le
      (Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X) (by norm_num : (1 : ℝ) ≤ 21 / 20)))
  have hX2d : X ^ (2 * δ) = Real.exp 8 := by
    rw [Real.rpow_def_of_pos hXpos]; dsimp [δ]; congr 1; field_simp [hlogX_pos.ne']; ring
  set MΦ : ℝ := (d - a) * a ^ (δ - 1 / 2)
  set MΦ' : ℝ := (d - a) * Real.log (d / a) * a ^ (δ - 1 / 2)
  have hMΦ_nn : 0 ≤ MΦ := mul_nonneg (sub_nonneg.mpr had) (Real.rpow_nonneg ha.le _)
  have hlog_nn : 0 ≤ Real.log (d / a) := Real.log_nonneg ((one_le_div ha).mpr had)
  have hMΦ'_nn : 0 ≤ MΦ' := by dsimp [MΦ']; positivity
  have hcongr : (∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        (a : ℂ) ^ ((t : ℂ) * I) * phiFull δ a b c d t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mellinTrap_eq_cpow_mul_phiFull hδ0 ha hab hbc hcd heq t, mul_assoc]
  rw [hcongr]
  have h1 := single_block_sqrt_le hCblk hA₀ hε hQ₀ hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
    ha_lo (had.trans hd_hi) hMΦ_nn hMΦ'_nn hblk
    (fun t _ ↦ hasDerivAt_phiFull hδ2 ha hab hbc hcd heq t)
    (continuous_phiFullDeriv hδ2 ha hab hbc hcd heq).continuousOn
    (fun t _ ↦ norm_phiFull_le hδ2 ha hab hbc hcd heq t)
    (fun t _ ↦ norm_phiFullDeriv_le hδ2 ha hab hbc hcd heq t)
  have ha_pow : a ^ (δ - 1 / 2) ≤ 2 * X ^ (2 * δ - 1) := by
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) ha_lo (by linarith : δ - 1 / 2 ≤ 0)
    have h3 : (X ^ 2 / 2) ^ (δ - 1 / 2) = 2 ^ (1 / 2 - δ) * X ^ (2 * δ - 1) := by
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), show -(δ - 1 / 2) = 1 / 2 - δ by ring,
        show X ^ 2 = X ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hXpos.le,
        show (2 : ℝ) * (δ - 1 / 2) = 2 * δ - 1 by ring, mul_comm]
    have h4 : (2 : ℝ) ^ (1 / 2 - δ) ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / 2 - δ ≤ 1)).trans_eq (Real.rpow_one 2)
    exact (h3 ▸ h2).trans (mul_le_mul_of_nonneg_right h4 (by positivity))
  have hMΦ_le : MΦ ≤ 10 * Real.exp 8 := by
    have hmul : X * X ^ (2 * δ - 1) = X ^ (2 * δ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one X]
      rw [← Real.rpow_add hXpos]; congr 1; ring
    calc MΦ ≤ (5 * X) * (2 * X ^ (2 * δ - 1)) := mul_le_mul hda_hi ha_pow (by positivity) (by positivity)
      _ = 10 * (X * X ^ (2 * δ - 1)) := by ring
      _ = 10 * Real.exp 8 := by rw [hmul, hX2d]
  have hlog_da : Real.log (d / a) ≤ 10 / X := by
    calc Real.log (d / a) ≤ (d - a) / a := log_div_le_sub_div ha had
      _ ≤ (5 * X) / (X ^ 2 / 2) := div_le_div₀ (by positivity) hda_hi (by positivity) ha_lo
      _ = 10 / X := by field_simp [hXpos.ne']; ring
  have hUMΦ'_le : U * MΦ' ≤ 10 * MΦ := by
    have hUdiv : U * (10 / X) ≤ 10 := by
      calc U * (10 / X) ≤ X * (10 / X) := mul_le_mul_of_nonneg_right hU_hi (by positivity)
        _ = 10 := by field_simp [hXpos.ne']
    calc U * MΦ' = U * (Real.log (d / a) * MΦ) := by dsimp [MΦ, MΦ']; ring
      _ ≤ U * ((10 / X) * MΦ) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlog_da hMΦ_nn)
            (le_trans (Real.rpow_nonneg hXpos.le _) hU_lo)
      _ = (U * (10 / X)) * MΦ := by ring
      _ ≤ 10 * MΦ := mul_le_mul_of_nonneg_right hUdiv hMΦ_nn
  have hsum : MΦ + U * MΦ' ≤ 110 * Real.exp 8 := by linarith
  have hU_nn : 0 ≤ U := le_trans (Real.rpow_nonneg hXpos.le _) hU_lo
  calc ‖∫ t : ℝ in U..(2 * U),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (a : ℂ) ^ ((t : ℂ) * I) * phiFull δ a b c d t‖
      ≤ Real.sqrt (2 * Cblk * κ) * U * (MΦ + U * MΦ') := h1
    _ ≤ Real.sqrt (2 * Cblk * κ) * U * (110 * Real.exp 8) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (110 * Real.exp 8 * Real.sqrt (2 * Cblk * κ)) * U := by ring

/-- Dyadic block bound in Regime 2 (`X < U ≤ X / α`) for a single edge `mellinEdge p q`. -/
private lemma block_regime2_edge_le
    {Cblk A₀ ε Q₀ α X U p q : ℝ}
    (hCblk : 0 < Cblk) (hA₀ : 1 ≤ A₀) (hε : 0 < ε) (hQ₀ : Real.exp 10000 ≤ Q₀)
    (hα0 : 0 < α) (hX_exp : Real.exp 100000 ≤ X) (hX_A₀ : (16 * A₀) ^ 4 ≤ X)
    (hU_Q₀ : Q₀ ≤ U) (hU_lo : X ^ (1 / 2 : ℝ) ≤ U) (hU_α : U ≤ X / α) (hU_T : U ≤ X ^ (21 / 20 : ℝ))
    (hp_lo : X ^ 2 / 2 ≤ p) (hpq : p < q) (hq_hi : q ≤ 4 * X ^ 2) (hqp : q - p = α * X)
    (hblk : ∀ ⦃δ U' L c' MΦ₀ MΦ₀' : ℝ⦄ {Ψ Ψ' : ℝ → ℂ},
      Q₀ ≤ U' → 1 / Real.log U' ≤ δ → δ ≤ 8 / Real.log (2 * U') →
      1 ≤ L → L ≤ U' / 2 → L ≤ (2 * A₀) * Real.log U' →
      16 ≤ c' → 2 * L ≤ c' ^ (1 / 4 : ℝ) → 0 ≤ MΦ₀ → 0 ≤ MΦ₀' →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), HasDerivAt Ψ (Ψ' t) t) →
      ContinuousOn Ψ' (Set.Icc (U' / 2) (3 * U')) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ t‖ ≤ MΦ₀) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ' t‖ ≤ MΦ₀') →
      ‖∫ t : ℝ in U'..(2 * U'),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (c' : ℂ) ^ ((t : ℂ) * I) * Ψ t‖ ^ 2 ≤
        Cblk * U' ^ 2 *
          ((Real.log (2 * c') / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ₀ + L * MΦ₀') ^ 2 +
           (1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε) * (MΦ₀ ^ 2 + U' * MΦ₀ * MΦ₀'))) :
    let δ := 4 / Real.log X
    let κ := 6 / A₀ ^ (3 / 4 : ℝ) + ε
    ‖∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        mellinEdge p q (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      (40 * Real.exp 8 * Real.sqrt (2 * Cblk * κ)) * X := by
  intro δ κ
  have hlogX_ge : (100000 : ℝ) ≤ Real.log X := by
    calc (100000 : ℝ) = Real.log (Real.exp 100000) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hX_exp
  have hX100 : (100 : ℝ) ≤ X := by have := Real.add_one_le_exp (100000 : ℝ); linarith
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_iff₀ hlogX_pos]; linarith
  have hUpos : 0 < U := lt_of_lt_of_le (Real.rpow_pos_of_pos hXpos _) hU_lo
  have hp : 0 < p := by nlinarith
  have hq : 0 < q := hp.trans hpq
  have hX2d : X ^ (2 * δ) = Real.exp 8 := by
    rw [Real.rpow_def_of_pos hXpos]; dsimp [δ]; congr 1; field_simp [hlogX_pos.ne']; ring
  set MΦ : ℝ := 2 * q ^ (1 / 2 + δ) / U
  set MΦ' : ℝ := q ^ (1 / 2 + δ) * (4 / U ^ 2 + 2 * Real.log (q / p) / U)
  have hlog_nn : 0 ≤ Real.log (q / p) := Real.log_nonneg ((one_le_div hp).mpr hpq.le)
  have hMΦ_nn : 0 ≤ MΦ := by dsimp [MΦ]; positivity
  have hMΦ'_nn : 0 ≤ MΦ' := by dsimp [MΦ']; positivity
  have hcongr : (∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        mellinEdge p q (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        (p : ℂ) ^ ((t : ℂ) * I) * phiEdge δ p q t := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mellinEdge_eq_cpow_mul_phiEdge hδ0 hp hpq t, mul_assoc]
  rw [hcongr]
  have hΦ_bd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖phiEdge δ p q t‖ ≤ MΦ := by
    intro t ht; have htpos : 0 < t := by linarith [ht.1]
    calc ‖phiEdge δ p q t‖ ≤ q ^ (1 / 2 + δ) / |t| := norm_phiEdge_le hδ0 hp hpq htpos.ne'
      _ = q ^ (1 / 2 + δ) / t := by rw [abs_of_pos htpos]
      _ ≤ q ^ (1 / 2 + δ) / (U / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
      _ = MΦ := by dsimp [MΦ]; field_simp [hUpos.ne']
  have hΦ'_bd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖phiEdgeDeriv δ p q t‖ ≤ MΦ' := by
    intro t ht; have htpos : 0 < t := by linarith [ht.1]
    have h1 : 1 / t ^ 2 ≤ 4 / U ^ 2 := by
      have hsq : (U / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1 2
      calc 1 / t ^ 2 ≤ 1 / (U / 2) ^ 2 := one_div_le_one_div_of_le (by positivity) hsq
        _ = 4 / U ^ 2 := by field_simp [hUpos.ne']; ring
    have h2 : Real.log (q / p) / |t| ≤ 2 * Real.log (q / p) / U := by
      rw [abs_of_pos htpos]
      calc Real.log (q / p) / t ≤ Real.log (q / p) / (U / 2) :=
            div_le_div_of_nonneg_left hlog_nn (by positivity) ht.1
        _ = 2 * Real.log (q / p) / U := by field_simp [hUpos.ne']
    exact (norm_phiEdgeDeriv_le hδ0 hp hpq htpos.ne').trans
      (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity))
  have h1 := single_block_sqrt_le hCblk hA₀ hε hQ₀ hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
    hp_lo (hpq.le.trans hq_hi) hMΦ_nn hMΦ'_nn hblk
    (fun t _ ↦ hasDerivAt_phiEdge hδ0 hp hpq t)
    (continuous_phiEdgeDeriv hδ0 hp hpq).continuousOn hΦ_bd hΦ'_bd
  have hq_pow : q ^ (1 / 2 + δ) ≤ 4 * Real.exp 8 * X := by
    have h2 : q ^ (1 / 2 + δ) ≤ (4 * X ^ 2) ^ (1 / 2 + δ) := Real.rpow_le_rpow hq.le hq_hi (by positivity)
    have h3 : (4 * X ^ 2) ^ (1 / 2 + δ) = 4 ^ (1 / 2 + δ) * (X * X ^ (2 * δ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), show X ^ 2 = X ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hXpos.le, show (2 : ℝ) * (1 / 2 + δ) = 1 + 2 * δ by ring,
        Real.rpow_add hXpos, Real.rpow_one]
    have h4 : (4 : ℝ) ^ (1 / 2 + δ) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 / 2 + δ ≤ 1)).trans_eq (Real.rpow_one 4)
    calc q ^ (1 / 2 + δ) ≤ 4 ^ (1 / 2 + δ) * (X * Real.exp 8) := by rwa [h3, hX2d] at h2
      _ ≤ 4 * (X * Real.exp 8) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = 4 * Real.exp 8 * X := by ring
  have hlog_qp : Real.log (q / p) ≤ 2 * α / X := by
    calc Real.log (q / p) ≤ (q - p) / p := log_div_le_sub_div hp hpq.le
      _ = (α * X) / p := by rw [hqp]
      _ ≤ (α * X) / (X ^ 2 / 2) := div_le_div_of_nonneg_left (by positivity) (by positivity) hp_lo
      _ = 2 * α / X := by field_simp [hXpos.ne']
  have hU_comb : U * (MΦ + U * MΦ') ≤ 40 * Real.exp 8 * X := by
    have hUα : U * (2 * α / X) ≤ 2 := by
      calc U * (2 * α / X) ≤ (X / α) * (2 * α / X) := mul_le_mul_of_nonneg_right hU_α (by positivity)
        _ = 2 := by field_simp [hα0.ne', hXpos.ne']
    have h2 : U * (MΦ + U * MΦ') = q ^ (1 / 2 + δ) * (6 + 2 * (U * Real.log (q / p))) := by
      dsimp [MΦ, MΦ']; field_simp [hUpos.ne']; ring
    have h3 : U * Real.log (q / p) ≤ 2 :=
      (mul_le_mul_of_nonneg_left hlog_qp hUpos.le).trans hUα
    rw [h2]
    calc q ^ (1 / 2 + δ) * (6 + 2 * (U * Real.log (q / p)))
        ≤ (4 * Real.exp 8 * X) * (6 + 2 * 2) :=
          mul_le_mul hq_pow (by linarith) (by positivity) (by positivity)
      _ = 40 * Real.exp 8 * X := by ring
  calc ‖∫ t : ℝ in U..(2 * U),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (p : ℂ) ^ ((t : ℂ) * I) * phiEdge δ p q t‖
      ≤ Real.sqrt (2 * Cblk * κ) * U * (MΦ + U * MΦ') := h1
    _ = Real.sqrt (2 * Cblk * κ) * (U * (MΦ + U * MΦ')) := by ring
    _ ≤ Real.sqrt (2 * Cblk * κ) * (40 * Real.exp 8 * X) :=
        mul_le_mul_of_nonneg_left hU_comb (Real.sqrt_nonneg _)
    _ = (40 * Real.exp 8 * Real.sqrt (2 * Cblk * κ)) * X := by ring

/-- Dyadic block bound in Regime 3 (`X / α < U ≤ X^(21/20)`) for one endpoint `phiPoint δ e Δ`. -/
private lemma block_regime3_point_le
    {Cblk A₀ ε Q₀ α X U e : ℝ}
    (hCblk : 0 < Cblk) (hA₀ : 1 ≤ A₀) (hε : 0 < ε) (hQ₀ : Real.exp 10000 ≤ Q₀)
    (hα0 : 0 < α) (hX_exp : Real.exp 100000 ≤ X) (hX_A₀ : (16 * A₀) ^ 4 ≤ X)
    (hU_Q₀ : Q₀ ≤ U) (hU_lo : X ^ (1 / 2 : ℝ) ≤ U) (hU_T : U ≤ X ^ (21 / 20 : ℝ))
    (he_lo : X ^ 2 / 2 ≤ e) (he_hi : e ≤ 4 * X ^ 2)
    (hblk : ∀ ⦃δ U' L c' MΦ₀ MΦ₀' : ℝ⦄ {Ψ Ψ' : ℝ → ℂ},
      Q₀ ≤ U' → 1 / Real.log U' ≤ δ → δ ≤ 8 / Real.log (2 * U') →
      1 ≤ L → L ≤ U' / 2 → L ≤ (2 * A₀) * Real.log U' →
      16 ≤ c' → 2 * L ≤ c' ^ (1 / 4 : ℝ) → 0 ≤ MΦ₀ → 0 ≤ MΦ₀' →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), HasDerivAt Ψ (Ψ' t) t) →
      ContinuousOn Ψ' (Set.Icc (U' / 2) (3 * U')) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ t‖ ≤ MΦ₀) →
      (∀ t ∈ Set.Icc (U' / 2) (3 * U'), ‖Ψ' t‖ ≤ MΦ₀') →
      ‖∫ t : ℝ in U'..(2 * U'),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (c' : ℂ) ^ ((t : ℂ) * I) * Ψ t‖ ^ 2 ≤
        Cblk * U' ^ 2 *
          ((Real.log (2 * c') / L + 1 / (δ ^ 2 * L ^ 2)) * (MΦ₀ + L * MΦ₀') ^ 2 +
           (1 / (δ * L) + L ^ (-(3 / 4 : ℝ)) + ε) * (MΦ₀ ^ 2 + U' * MΦ₀ * MΦ₀'))) :
    let δ := 4 / Real.log X
    let κ := 6 / A₀ ^ (3 / 4 : ℝ) + ε
    ‖∫ t : ℝ in U..(2 * U),
        negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
        (e : ℂ) ^ ((t : ℂ) * I) * phiPoint δ e (α * X) t‖ ≤
      (576 * Real.exp 8 * Real.sqrt (2 * Cblk * κ)) * (X ^ 2 / (α * U)) := by
  intro δ κ
  have hlogX_ge : (100000 : ℝ) ≤ Real.log X := by
    calc (100000 : ℝ) = Real.log (Real.exp 100000) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hX_exp
  have hX100 : (100 : ℝ) ≤ X := by have := Real.add_one_le_exp (100000 : ℝ); linarith
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ2 : δ ≤ 1 / 2 := by dsimp [δ]; rw [div_le_iff₀ hlogX_pos]; linarith
  have hU4 : 4 ≤ U := by
    have h1 : (4 : ℝ) ≤ Real.exp 10000 := by have := Real.add_one_le_exp (10000 : ℝ); linarith
    linarith
  have hUpos : 0 < U := by linarith
  have he_pos : 0 < e := by nlinarith
  have hΔ_pos : 0 < α * X := by positivity
  have hX2d : X ^ (2 * δ) = Real.exp 8 := by
    rw [Real.rpow_def_of_pos hXpos]; dsimp [δ]; congr 1; field_simp [hlogX_pos.ne']; ring
  have he_pow : e ^ (3 / 2 + δ) ≤ 16 * Real.exp 8 * X ^ 3 := by
    have h1 : e ^ (3 / 2 + δ) ≤ (4 * X ^ 2) ^ (3 / 2 + δ) := Real.rpow_le_rpow he_pos.le he_hi (by positivity)
    have h2 : (4 * X ^ 2) ^ (3 / 2 + δ) = 4 ^ (3 / 2 + δ) * (X ^ 3 * X ^ (2 * δ)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), show X ^ 2 = X ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_mul hXpos.le, show (2 : ℝ) * (3 / 2 + δ) = (3 : ℝ) + 2 * δ by ring,
        Real.rpow_add hXpos, show X ^ (3 : ℝ) = X ^ 3 by norm_cast]
    have h3 : (4 : ℝ) ^ (3 / 2 + δ) ≤ 16 := by
      calc (4 : ℝ) ^ (3 / 2 + δ) ≤ (4 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 16 := by norm_num
    calc e ^ (3 / 2 + δ) ≤ 4 ^ (3 / 2 + δ) * (X ^ 3 * Real.exp 8) := by rwa [h2, hX2d] at h1
      _ ≤ 16 * (X ^ 3 * Real.exp 8) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = 16 * Real.exp 8 * X ^ 3 := by ring
  set MΦ : ℝ := 64 * Real.exp 8 * X ^ 2 / (α * U ^ 2)
  set MΦ' : ℝ := 512 * Real.exp 8 * X ^ 2 / (α * U ^ 3)
  have hΦ_bd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖phiPoint δ e (α * X) t‖ ≤ MΦ := by
    intro t ht; have htpos : 0 < t := by linarith [ht.1]
    have htsq : (U / 2) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1 2
    calc ‖phiPoint δ e (α * X) t‖ ≤ e ^ (3 / 2 + δ) / (α * X * t ^ 2) := norm_phiPoint_le he_pos hΔ_pos htpos.ne'
      _ ≤ (16 * Real.exp 8 * X ^ 3) / (α * X * (U / 2) ^ 2) :=
          div_le_div₀ (by positivity) he_pow (by positivity) (mul_le_mul_of_nonneg_left htsq hΔ_pos.le)
      _ = MΦ := by dsimp [MΦ]; field_simp [hα0.ne', hXpos.ne', hUpos.ne']; ring
  have hΦ'_bd : ∀ t ∈ Set.Icc (U / 2) (3 * U), ‖phiPointDeriv δ e (α * X) t‖ ≤ MΦ' := by
    intro t ht; have ht2 : 2 ≤ |t| := by rw [abs_of_pos (by linarith [ht.1])]; linarith [ht.1]
    have ht3 : (U / 2) ^ 3 ≤ |t| ^ 3 := pow_le_pow_left₀ (by positivity) (by rw [abs_of_pos (by linarith [ht.1])]; exact ht.1) 3
    calc ‖phiPointDeriv δ e (α * X) t‖
        ≤ 4 * e ^ (3 / 2 + δ) / (α * X * |t| ^ 3) := norm_phiPointDeriv_le hδ0 hδ2 he_pos hΔ_pos ht2
      _ ≤ 4 * (16 * Real.exp 8 * X ^ 3) / (α * X * (U / 2) ^ 3) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he_pow (by norm_num)) (by positivity)
            (mul_le_mul_of_nonneg_left ht3 hΔ_pos.le)
      _ = MΦ' := by dsimp [MΦ']; field_simp [hα0.ne', hXpos.ne', hUpos.ne']; ring
  have h1 := single_block_sqrt_le hCblk hA₀ hε hQ₀ hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
    he_lo he_hi (by dsimp [MΦ]; positivity) (by dsimp [MΦ']; positivity) hblk
    (fun t _ ↦ hasDerivAt_phiPoint hδ0 t)
    (continuous_phiPointDeriv hδ0).continuousOn hΦ_bd hΦ'_bd
  have hcomb : U * (MΦ + U * MΦ') = 576 * Real.exp 8 * (X ^ 2 / (α * U)) := by
    dsimp [MΦ, MΦ']; field_simp [hα0.ne', hUpos.ne']; ring
  calc ‖∫ t : ℝ in U..(2 * U),
          negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
          (e : ℂ) ^ ((t : ℂ) * I) * phiPoint δ e (α * X) t‖
      ≤ Real.sqrt (2 * Cblk * κ) * U * (MΦ + U * MΦ') := h1
    _ = Real.sqrt (2 * Cblk * κ) * (U * (MΦ + U * MΦ')) := by ring
    _ = (576 * Real.exp 8 * Real.sqrt (2 * Cblk * κ)) * (X ^ 2 / (α * U)) := by rw [hcomb]; ring

/-- Geometric sum of dyadic blocks in Regime 1 (`2^j * Qs ≤ X`). -/
private lemma sum_dyadic_regime1 {Qs X : ℝ} {M : ℕ} (hQs : 0 < Qs) (hX : 0 ≤ X) :
    (∑ j ∈ Finset.range M, if (2 : ℝ) ^ j * Qs ≤ X then (2 : ℝ) ^ j * Qs else 0) ≤ 2 * X := by
  let S : Finset ℕ := (Finset.range M).filter (fun j : ℕ ↦ (2 : ℝ) ^ j * Qs ≤ X)
  rw [← Finset.sum_filter]
  by_cases hne : S.Nonempty
  · set jmax : ℕ := S.max' hne
    have hjmax_le : (2 : ℝ) ^ jmax * Qs ≤ X := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hterm : ∀ j ∈ S, (2 : ℝ) ^ j * Qs ≤ X * (1 / 2 : ℝ) ^ (jmax - j) := by
      intro j hj
      have hj_le : j ≤ jmax := Finset.le_max' S j hj
      have heq : (2 : ℝ) ^ j * Qs = ((2 : ℝ) ^ jmax * Qs) * (1 / 2 : ℝ) ^ (jmax - j) := by
        rw [one_div, inv_pow]
        have hpow : (2 : ℝ) ^ jmax = (2 : ℝ) ^ j * (2 : ℝ) ^ (jmax - j) := by
          rw [← pow_add, Nat.add_sub_of_le hj_le]
        rw [hpow]; have h2ne : (2 : ℝ) ^ (jmax - j) ≠ 0 := by positivity
        field_simp [h2ne]
      rw [heq]; exact mul_le_mul_of_nonneg_right hjmax_le (by positivity)
    have hinj : Set.InjOn (fun j : ℕ ↦ jmax - j) (S : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      have h1 : a ≤ jmax := Finset.le_max' S a (Finset.mem_coe.mp ha)
      have h2 : b ≤ jmax := Finset.le_max' S b (Finset.mem_coe.mp hb)
      omega
    have hsub : S.image (fun j : ℕ ↦ jmax - j) ⊆ Finset.range (jmax + 1) := by
      intro k hk; obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk; exact Finset.mem_range.mpr (by omega)
    have hgeom : (∑ k ∈ Finset.range (jmax + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
      have h1 : (∑ k ∈ Finset.range (jmax + 1), (1 / 2 : ℝ) ^ k) = 2 * (1 - (1 / 2 : ℝ) ^ (jmax + 1)) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      rw [h1]
      have : 0 ≤ (1 / 2 : ℝ) ^ (jmax + 1) := by positivity
      linarith
    calc ∑ j ∈ S, (2 : ℝ) ^ j * Qs
        ≤ ∑ j ∈ S, X * (1 / 2 : ℝ) ^ (jmax - j) := Finset.sum_le_sum hterm
      _ = X * ∑ j ∈ S, (1 / 2 : ℝ) ^ (jmax - j) := (Finset.mul_sum _ _ _).symm
      _ = X * ∑ k ∈ S.image (fun j : ℕ ↦ jmax - j), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) hinj]
      _ ≤ X * ∑ k ∈ Finset.range (jmax + 1), (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) hX
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left hgeom hX
      _ = 2 * X := mul_comm _ _
  · change (∑ j ∈ S, (2 : ℝ) ^ j * Qs) ≤ 2 * X
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith

/-- Cardinality bound on dyadic blocks in Regime 2 (`X < 2^j * Qs ≤ X / α`). -/
private lemma card_dyadic_regime2 {Qs X α : ℝ} {M : ℕ} (_hQs : 0 < Qs) (hX : 0 < X) (hα : 0 < α) :
    (((Finset.range M).filter (fun j : ℕ ↦ X < (2 : ℝ) ^ j * Qs ∧ (2 : ℝ) ^ j * Qs ≤ X / α)).card : ℝ) ≤
      (⌈1 / α⌉₊ : ℝ) + 1 := by
  let S : Finset ℕ := (Finset.range M).filter (fun j : ℕ ↦ X < (2 : ℝ) ^ j * Qs ∧ (2 : ℝ) ^ j * Qs ≤ X / α)
  by_cases hne : S.Nonempty
  · set jmin : ℕ := S.min' hne
    set jmax : ℕ := S.max' hne
    have hmin_gt : X < (2 : ℝ) ^ jmin * Qs := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.1
    have hmax_le : (2 : ℝ) ^ jmax * Qs ≤ X / α := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.2
    have hle : jmin ≤ jmax := Finset.min'_le S jmax (Finset.max'_mem S hne)
    have hsub : S ⊆ Finset.Icc jmin jmax := fun j hj ↦
      Finset.mem_Icc.mpr ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩
    have hpow_lt : (2 : ℝ) ^ (jmax - jmin) < 1 / α := by
      have hpow_eq : (2 : ℝ) ^ jmax * Qs = (2 : ℝ) ^ (jmax - jmin) * ((2 : ℝ) ^ jmin * Qs) := by
        rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      have h1 : (2 : ℝ) ^ (jmax - jmin) * X < X / α := by
        calc (2 : ℝ) ^ (jmax - jmin) * X < (2 : ℝ) ^ (jmax - jmin) * ((2 : ℝ) ^ jmin * Qs) :=
              mul_lt_mul_of_pos_left hmin_gt (by positivity)
          _ = (2 : ℝ) ^ jmax * Qs := hpow_eq.symm
          _ ≤ X / α := hmax_le
      have h2 : X / α = (1 / α) * X := by ring
      rw [h2] at h1
      exact lt_of_mul_lt_mul_right h1 hX.le
    have hdiff_lt : ((jmax - jmin : ℕ) : ℝ) < (⌈1 / α⌉₊ : ℝ) := by
      have hnat : ((jmax - jmin : ℕ) : ℝ) < (2 : ℝ) ^ (jmax - jmin) := by exact_mod_cast Nat.lt_two_pow_self
      exact lt_of_lt_of_le (hnat.trans hpow_lt) (Nat.le_ceil (1 / α))
    have hcard : S.card ≤ jmax - jmin + 1 := by
      calc S.card ≤ (Finset.Icc jmin jmax).card := Finset.card_le_card hsub
        _ = jmax + 1 - jmin := Nat.card_Icc jmin jmax
        _ = jmax - jmin + 1 := by omega
    have hcardR : (S.card : ℝ) ≤ ((jmax - jmin : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
    linarith
  · change (S.card : ℝ) ≤ (⌈1 / α⌉₊ : ℝ) + 1
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity

/-- Geometric sum of dyadic blocks in Regime 3 (`X / α < 2^j * Qs`). -/
private lemma sum_dyadic_regime3 {Qs X α : ℝ} {M : ℕ} (hQs : 0 < Qs) (hX : 0 < X) (hα : 0 < α) :
    (∑ j ∈ Finset.range M, if X / α < (2 : ℝ) ^ j * Qs then X ^ 2 / (α * ((2 : ℝ) ^ j * Qs)) else 0) ≤ 2 * X := by
  let S : Finset ℕ := (Finset.range M).filter (fun j : ℕ ↦ X / α < (2 : ℝ) ^ j * Qs)
  rw [← Finset.sum_filter]
  by_cases hne : S.Nonempty
  · set jmin : ℕ := S.min' hne
    have hmin_gt : X / α < (2 : ℝ) ^ jmin * Qs := (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
    have hmin_bd : X ^ 2 / (α * ((2 : ℝ) ^ jmin * Qs)) ≤ X := by
      rw [div_le_iff₀ (by positivity)]
      have := (div_lt_iff₀ hα).mp hmin_gt
      nlinarith
    have hterm : ∀ j ∈ S, X ^ 2 / (α * ((2 : ℝ) ^ j * Qs)) ≤ X * (1 / 2 : ℝ) ^ (j - jmin) := by
      intro j hj
      have hj_ge : jmin ≤ j := Finset.min'_le S j hj
      have heq : X ^ 2 / (α * ((2 : ℝ) ^ j * Qs)) =
          (X ^ 2 / (α * ((2 : ℝ) ^ jmin * Qs))) * (1 / 2 : ℝ) ^ (j - jmin) := by
        have hpow : (2 : ℝ) ^ j = (2 : ℝ) ^ jmin * (2 : ℝ) ^ (j - jmin) := by
          rw [← pow_add, Nat.add_sub_of_le hj_ge]
        rw [hpow, one_div, inv_pow]
        have h2ne : (2 : ℝ) ^ (j - jmin) ≠ 0 := by positivity
        have h2mne : (2 : ℝ) ^ jmin ≠ 0 := by positivity
        field_simp [hα.ne', hQs.ne', h2ne, h2mne]
      rw [heq]; exact mul_le_mul_of_nonneg_right hmin_bd (by positivity)
    have hinj : Set.InjOn (fun j : ℕ ↦ j - jmin) (S : Set ℕ) := by
      intro a ha b hb hab; dsimp only at hab
      have h1 : jmin ≤ a := Finset.min'_le S a (Finset.mem_coe.mp ha)
      have h2 : jmin ≤ b := Finset.min'_le S b (Finset.mem_coe.mp hb)
      omega
    have hsub : S.image (fun j : ℕ ↦ j - jmin) ⊆ Finset.range (M + 1) := by
      intro k hk; obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
      have hjM : j < M := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      exact Finset.mem_range.mpr (by omega)
    have hgeom : (∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k) ≤ 2 := by
      have h1 : (∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k) = 2 * (1 - (1 / 2 : ℝ) ^ (M + 1)) := by
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]; ring
      rw [h1]
      have : 0 ≤ (1 / 2 : ℝ) ^ (M + 1) := by positivity
      linarith
    calc ∑ j ∈ S, X ^ 2 / (α * ((2 : ℝ) ^ j * Qs))
        ≤ ∑ j ∈ S, X * (1 / 2 : ℝ) ^ (j - jmin) := Finset.sum_le_sum hterm
      _ = X * ∑ j ∈ S, (1 / 2 : ℝ) ^ (j - jmin) := (Finset.mul_sum _ _ _).symm
      _ = X * ∑ k ∈ S.image (fun j : ℕ ↦ j - jmin), (1 / 2 : ℝ) ^ k := by
          rw [Finset.sum_image (f := fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) hinj]
      _ ≤ X * ∑ k ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) hX.le
      _ ≤ X * 2 := mul_le_mul_of_nonneg_left hgeom hX.le
      _ = 2 * X := mul_comm _ _
  · change (∑ j ∈ S, X ^ 2 / (α * ((2 : ℝ) ^ j * Qs))) ≤ 2 * X
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]; linarith

set_option maxHeartbeats 400000 in
/-- Master smoothed prime-sum error bound for trapezoid windows of width `≍ X` and ramp `Δ = α * X`. -/
theorem trapW_error_small_of_qual_ratios
    (hRat : QualRatiosHyp) (hRH : RiemannHypothesis)
    {α η : ℝ} (hα0 : 0 < α) (hα : α ≤ 1 / 10) (hη : 0 < η) :
    ∃ X₀ : ℝ, 100 ≤ X₀ ∧ ∀ ⦃X a b c d : ℝ⦄, X₀ ≤ X →
      X ^ 2 / 2 ≤ a → a < b → b ≤ c → c < d →
      b - a = d - c → d - c = α * X → d ≤ 4 * X ^ 2 → d - a ≤ 5 * X →
      |∑ k ∈ Finset.Icc 1 ⌊d⌋₊, ArithmeticFunction.vonMangoldt k * trapW a b c d (k : ℝ) -
        (c - b + (d - c))| ≤ η * X := by
  obtain ⟨Cblk, hCblk, hblk_all⟩ := dyadic_block_bound_qual hRat hRH
  obtain ⟨Cl, hCl, hlow⟩ := integral_low_range_uniform_RH hRH
  obtain ⟨Ctail, hCtail, hperron⟩ := trapW_error_le_half_line_uniform hRH
    (η := 1 / 100) (by norm_num) (by norm_num)
  set Ktot : ℝ := (220 + 80 * ((⌈1 / α⌉₊ : ℝ) + 1) + 4608) * Real.exp 8
  have hKtot : 0 < Ktot := by dsimp [Ktot]; positivity
  set κ_t : ℝ := (η / Ktot) ^ 2 / (2 * Cblk)
  have hκ_t : 0 < κ_t := by dsimp [κ_t]; positivity
  set ε_R : ℝ := κ_t / 2
  have hε_R : 0 < ε_R := by dsimp [ε_R]; positivity
  set A₀ : ℝ := max 1 ((12 / κ_t) ^ 2)
  have hA₀ : 1 ≤ A₀ := le_max_left _ _
  have hκ_le : 6 / A₀ ^ (3 / 4 : ℝ) + ε_R ≤ κ_t := by
    have hA_sq : (12 / κ_t) ^ 2 ≤ A₀ := le_max_right _ _
    have hA_half : 12 / κ_t ≤ A₀ ^ (1 / 2 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hA_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hA_34 : 12 / κ_t ≤ A₀ ^ (3 / 4 : ℝ) :=
      hA_half.trans (Real.rpow_le_rpow_of_exponent_le hA₀ (by norm_num))
    have h6 : 6 / A₀ ^ (3 / 4 : ℝ) ≤ κ_t / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have := (div_le_iff₀ hκ_t).mp hA_34; linarith
    dsimp [ε_R]; linarith
  obtain ⟨Q₀, hQ₀_ge, hblk⟩ := hblk_all (A := 2 * A₀) (ε := ε_R) (by positivity) hε_R
  set C_low_thr : ℝ := (195 * Cl / η) ^ 4
  set C_tail_thr : ℝ := ((48000 / 79 : ℝ) * Real.exp 8 * Ctail / (α * η)) ^ 51
  set X₀ : ℝ := max (Real.exp 100000) (max (Q₀ ^ 2) (max ((16 * A₀) ^ 4) (max C_low_thr C_tail_thr)))
  have hX₀_100 : 100 ≤ X₀ := by
    have h1 : (100 : ℝ) ≤ Real.exp 100000 := by have := Real.add_one_le_exp (100000 : ℝ); linarith
    exact h1.trans (le_max_left _ _)
  refine ⟨X₀, hX₀_100, ?_⟩
  intro X a b c d hX ha_lo hab hbc hcd heq hdc hd_hi hda_hi
  have hX_exp : Real.exp 100000 ≤ X := (le_max_left _ _).trans hX
  have hX_Q₀2 : Q₀ ^ 2 ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX_A₀ : (16 * A₀) ^ 4 ≤ X := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hX
  have hX_low : C_low_thr ≤ X := ((le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX
  have hX_tail : C_tail_thr ≤ X := ((le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hX
  have hlogX_ge : (100000 : ℝ) ≤ Real.log X := by
    calc (100000 : ℝ) = Real.log (Real.exp 100000) := (Real.log_exp _).symm
      _ ≤ Real.log X := Real.log_le_log (Real.exp_pos _) hX_exp
  have hX100 : (100 : ℝ) ≤ X := hX₀_100.trans hX
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := by linarith
  have ha : 0 < a := by nlinarith
  have hba : b - a = α * X := heq.trans hdc
  set δ : ℝ := 4 / Real.log X
  set T : ℝ := X ^ (21 / 20 : ℝ)
  set Q_lo : ℝ := X ^ (1 / 2 : ℝ)
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ4 : δ ≤ 1 / 4 := by dsimp [δ]; rw [div_le_iff₀ hlogX_pos]; linarith
  have hQ_lo_pos : 0 < Q_lo := Real.rpow_pos_of_pos hXpos _
  have hQ_lo_ge_Q₀ : Q₀ ≤ Q_lo := by
    have hQ₀_pos : 0 < Q₀ := lt_of_lt_of_le (Real.exp_pos _) hQ₀_ge
    have h := Real.rpow_le_rpow (by positivity) hX_Q₀2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ₀_pos.le] at h
    simpa [Q_lo] using h
  have hQ_lo_le_T : Q_lo ≤ T := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hT_ge2 : 2 ≤ T := by
    have h1 : (2 : ℝ) ≤ Q_lo := by
      have : (2 : ℝ) ≤ Real.exp 10000 := by have := Real.add_one_le_exp (10000 : ℝ); linarith
      linarith
    exact h1.trans hQ_lo_le_T
  -- Apply Perron shift at δ = 4 / log X, η = 1 / 100, T = X^(21/20)
  have hp := hperron hδ0 hδ4 ha hab hbc hcd heq hT_ge2
  set f : ℝ → ℂ := fun t ↦
    negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
    mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)
  have hf_cont : Continuous f := by
    have hZ_c : Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
      apply continuous_iff_continuousAt.mpr; intro t
      have hre : 1 / 2 < (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I).re := by simp; linarith
      have hne1 : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      exact ContinuousAt.comp (g := negLogDerivZeta) (f := fun u : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * I))
        (differentiableAt_negLogDerivZeta hRH hre hne1).continuousAt
        ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt (x := t))
    have hM_c : Continuous (fun t : ℝ ↦ mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
      have heq_m : (fun t : ℝ ↦ mellinTrap a b c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) =
          fun t : ℝ ↦ (a : ℂ) ^ ((t : ℂ) * I) * phiFull δ a b c d t := by
        ext t; exact mellinTrap_eq_cpow_mul_phiFull hδ0 ha hab hbc hcd heq t
      rw [heq_m]
      exact ((Complex.continuous_ofReal.mul continuous_const).const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))).mul
        (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiFull (by linarith) ha hab hbc hcd heq t).continuousAt)
    exact hZ_c.mul hM_c
  -- Dyadic tiling of [0, T] starting from Q_lo = X^(1/2)
  obtain ⟨M, Qs, hQs_ge, hQs_lt, h2M_Qs, _, htiling⟩ :=
    dyadic_tiling_norm_le hQ_lo_pos hQ_lo_le_T hf_cont.continuousOn
  have hQs_pos : 0 < Qs := lt_of_lt_of_le hQ_lo_pos hQs_ge
  -- Bound low piece [0, Qs] by (η / 3) * X
  have hlow_bd : (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..Qs, f t‖ ≤ (η / 3) * X := by
    have hX_exp100 : Real.exp 100 ≤ X := (Real.exp_le_exp.mpr (by norm_num)).trans hX_exp
    have hl := hlow hX_exp100 ha_lo hab hbc hcd heq hda_hi hQs_pos.le hQs_lt.le
    have hlog_pw : Real.log X ^ 2 + 1 ≤ 65 * X ^ (1 / 4 : ℝ) := by
      have h1 : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
        have := log_le_rpow_div (by linarith : (1 : ℝ) ≤ X) (by norm_num : (0 : ℝ) < 1 / 8)
        linarith
      have h2 := pow_le_pow_left₀ hlogX_pos.le h1 2
      have hsq : (X ^ (1 / 8 : ℝ)) ^ 2 = X ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]; congr 1; norm_num
      have hX14 : (1 : ℝ) ≤ X ^ (1 / 4 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
      nlinarith [hsq]
    have hX14_ge : 195 * Cl / η ≤ X ^ (1 / 4 : ℝ) := by
      have h := Real.rpow_le_rpow (by positivity) hX_low (by norm_num : (0 : ℝ) ≤ 1 / 4)
      dsimp [C_low_thr] at h
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hpow_comb : X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
      rw [← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
    have hpi_ge : (1 : ℝ) / Real.pi ≤ 1 := by
      rw [div_le_one Real.pi_pos]; linarith [Real.two_le_pi]
    calc (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..Qs, f t‖
        ≤ 1 * (Cl * (Real.log X ^ 2 + 1) * X ^ (1 / 2 : ℝ)) := mul_le_mul hpi_ge hl (norm_nonneg _) zero_le_one
      _ ≤ Cl * (65 * X ^ (1 / 4 : ℝ)) * X ^ (1 / 2 : ℝ) := by
          rw [one_mul]; exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_pw hCl.le) (by positivity)
      _ = (η / 3) * ((195 * Cl / η) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ))) := by field_simp [hη.ne']; ring
      _ ≤ (η / 3) * (X ^ (1 / 4 : ℝ) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX14_ge (by positivity)) (by positivity)
      _ = (η / 3) * X := by
          have : X ^ (1 / 4 : ℝ) * (X ^ (1 / 4 : ℝ) * X ^ (1 / 2 : ℝ)) = X := by
            rw [← mul_assoc, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]; norm_num
          rw [this]
  -- Bound dyadic sum ∑_{j < M} ‖∫_{U_j}^{2 U_j} f‖ by (η / 3) * X
  set κ : ℝ := 6 / A₀ ^ (3 / 4 : ℝ) + ε_R
  set S_rt : ℝ := Real.sqrt (2 * Cblk * κ)
  have hS_rt_le : Ktot * S_rt ≤ η := by
    have hsq : (Ktot * S_rt) ^ 2 ≤ η ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by dsimp [κ]; positivity)]
      calc Ktot ^ 2 * (2 * Cblk * κ) ≤ Ktot ^ 2 * (2 * Cblk * κ_t) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hκ_le (by positivity)) (sq_nonneg _)
        _ = η ^ 2 := by dsimp [κ_t]; field_simp [hKtot.ne', hCblk.ne']
    exact le_of_sq_le_sq hsq hη.le
  have hdyadic_bd : (1 / Real.pi) * (∑ j ∈ Finset.range M,
        ‖∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖) ≤ (η / 3) * X := by
    have hblock_j (j : ℕ) (hj : j ∈ Finset.range M) :
        ‖∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖ ≤
        (110 * Real.exp 8 * S_rt) * (if (2 : ℝ) ^ j * Qs ≤ X then (2 : ℝ) ^ j * Qs else 0) +
        (80 * Real.exp 8 * S_rt * X) *
          (if X < (2 : ℝ) ^ j * Qs ∧ (2 : ℝ) ^ j * Qs ≤ X / α then (1 : ℝ) else 0) +
        (2304 * Real.exp 8 * S_rt) *
          (if X / α < (2 : ℝ) ^ j * Qs then X ^ 2 / (α * ((2 : ℝ) ^ j * Qs)) else 0) := by
      set U : ℝ := (2 : ℝ) ^ j * Qs
      have hjM : j < M := Finset.mem_range.mp hj
      have hU_lo : X ^ (1 / 2 : ℝ) ≤ U := by
        calc X ^ (1 / 2 : ℝ) = 1 * Q_lo := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ j * Qs := mul_le_mul (one_le_pow₀ (by norm_num)) hQs_ge hQ_lo_pos.le (by positivity)
      have hU_Q₀ : Q₀ ≤ U := hQ_lo_ge_Q₀.trans hU_lo
      have hU_T : U ≤ X ^ (21 / 20 : ℝ) := by
        calc U = (2 : ℝ) ^ j * Qs := rfl
          _ ≤ (2 : ℝ) ^ M * Qs := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hjM.le) hQs_pos.le
          _ = X ^ (21 / 20 : ℝ) := h2M_Qs
      have hZ_c : Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
        apply continuous_iff_continuousAt.mpr; intro t
        have hre : 1 / 2 < (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I).re := by simp; linarith only [hδ0]
        have hne1 : (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp at this; linarith only [this, hδ4]
        exact ContinuousAt.comp (g := negLogDerivZeta) (f := fun u : ℝ ↦ (((1 / 2 + δ : ℝ) : ℂ) + (u : ℂ) * I))
          (differentiableAt_negLogDerivZeta hRH hre hne1).continuousAt
          ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt (x := t))
      by_cases h1 : U ≤ X
      · have hreg1 := block_regime1_le hCblk hA₀ hε_R hQ₀_ge hX_exp hX_A₀ hU_Q₀ hU_lo h1
          ha_lo hab hbc hcd heq hd_hi hda_hi hblk
        have hnot2 : ¬ (X < U ∧ U ≤ X / α) := fun h ↦ by linarith only [h.1, h1]
        have hnot3 : ¬ (X / α < U) := by
          have hXα : X ≤ X / α := by rw [le_div_iff₀ hα0]; nlinarith only [hα, hXpos]
          linarith only [h1, hXα]
        simp only [h1, hnot2, hnot3, ↓reduceIte, mul_zero, add_zero]
        exact hreg1
      · push Not at h1
        by_cases h2 : U ≤ X / α
        · have hcond2 : X < U ∧ U ≤ X / α := ⟨h1, h2⟩
          have hnot1 : ¬ U ≤ X := by linarith only [h1]
          have hnot3 : ¬ X / α < U := by linarith only [h2]
          simp only [hnot1, h1, h2, hnot3, and_self, ↓reduceIte, mul_zero, zero_add, add_zero, mul_one]
          have hsplit_e : (∫ t : ℝ in U..(2 * U), f t) =
              (∫ t : ℝ in U..(2 * U),
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                mellinEdge c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) -
              (∫ t : ℝ in U..(2 * U),
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                mellinEdge a b (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
            have hE_c (p q : ℝ) (hp : 0 < p) (hpq : p < q) :
                Continuous (fun t : ℝ ↦ mellinEdge p q (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) := by
              have he : (fun t : ℝ ↦ mellinEdge p q (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I)) =
                  fun t : ℝ ↦ (p : ℂ) ^ ((t : ℂ) * I) * phiEdge δ p q t := by
                ext t; exact mellinEdge_eq_cpow_mul_phiEdge hδ0 hp hpq t
              rw [he]
              exact ((Complex.continuous_ofReal.mul continuous_const).const_cpow
                (Or.inl (Complex.ofReal_ne_zero.mpr hp.ne'))).mul
                (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiEdge hδ0 hp hpq t).continuousAt)
            have hc_pos : 0 < c := (ha.trans hab).trans_le hbc
            have hpt_e : ∀ t : ℝ, f t =
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                  mellinEdge c d (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) -
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                  mellinEdge a b (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) := by
              intro t; dsimp [f]; unfold mellinTrap; ring
            simp_rw [hpt_e]
            exact intervalIntegral.integral_sub ((hZ_c.mul (hE_c c d hc_pos hcd)).intervalIntegrable U (2 * U))
              ((hZ_c.mul (hE_c a b ha hab)).intervalIntegrable U (2 * U))
          have hed1 := block_regime2_edge_le hCblk hA₀ hε_R hQ₀_ge hα0 hX_exp hX_A₀ hU_Q₀ hU_lo h2 hU_T
            (ha_lo.trans (hab.le.trans hbc)) hcd hd_hi hdc hblk
          have hed2 := block_regime2_edge_le hCblk hA₀ hε_R hQ₀_ge hα0 hX_exp hX_A₀ hU_Q₀ hU_lo h2 hU_T
            ha_lo hab (hbc.trans hcd.le |>.trans hd_hi) hba hblk
          rw [hsplit_e]
          calc ‖_ - _‖ ≤ _ + _ := norm_sub_le _ _
            _ ≤ _ := (add_le_add hed1 hed2).trans_eq (by dsimp only [S_rt, κ]; ring)
        · push Not at h2
          have hnot1 : ¬ U ≤ X := by linarith only [h1]
          have hnot2 : ¬ (X < U ∧ U ≤ X / α) := fun h ↦ by linarith only [h.2, h2]
          simp only [hnot1, hnot2, h2, ↓reduceIte, mul_zero, zero_add]
          have hP_c (e : ℝ) (he : 0 < e) :
              Continuous (fun t : ℝ ↦ negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                (e : ℂ) ^ ((t : ℂ) * I) * phiPoint δ e (α * X) t) :=
            (hZ_c.mul ((Complex.continuous_ofReal.mul continuous_const).const_cpow
              (Or.inl (Complex.ofReal_ne_zero.mpr he.ne')))).mul
              (continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_phiPoint hδ0 t).continuousAt)
          have hb_pos : 0 < b := ha.trans hab
          have hc_pos : 0 < c := hb_pos.trans_le hbc
          have hd_pos : 0 < d := hc_pos.trans hcd
          have hsplit_4 : (∫ t : ℝ in U..(2 * U), f t) =
              (∫ t : ℝ in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                (d : ℂ) ^ ((t : ℂ) * I) * phiPoint δ d (α * X) t) -
              (∫ t : ℝ in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                (c : ℂ) ^ ((t : ℂ) * I) * phiPoint δ c (α * X) t) -
              (∫ t : ℝ in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                (b : ℂ) ^ ((t : ℂ) * I) * phiPoint δ b (α * X) t) +
              (∫ t : ℝ in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) *
                (a : ℂ) ^ ((t : ℂ) * I) * phiPoint δ a (α * X) t) := by
            have hpt4 : ∀ t : ℝ, f t =
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((t : ℂ) * I) * phiPoint δ d (α * X) t -
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((t : ℂ) * I) * phiPoint δ c (α * X) t -
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (b : ℂ) ^ ((t : ℂ) * I) * phiPoint δ b (α * X) t +
                negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (a : ℂ) ^ ((t : ℂ) * I) * phiPoint δ a (α * X) t := by
              intro t; dsimp [f]
              rw [mellinTrap_eq_four_points ha hab hbc hcd heq t, hdc, hba]; ring
            simp_rw [hpt4]
            have id := (hP_c d hd_pos).intervalIntegrable (μ := volume) U (2 * U)
            have ic := (hP_c c hc_pos).intervalIntegrable (μ := volume) U (2 * U)
            have ib := (hP_c b hb_pos).intervalIntegrable (μ := volume) U (2 * U)
            have ia := (hP_c a ha).intervalIntegrable (μ := volume) U (2 * U)
            rw [intervalIntegral.integral_add ((id.sub ic).sub ib) ia,
              intervalIntegral.integral_sub (id.sub ic) ib, intervalIntegral.integral_sub id ic]
          have hp_d := block_regime3_point_le hCblk hA₀ hε_R hQ₀_ge hα0 hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
            (ha_lo.trans (hab.le.trans (hbc.trans hcd.le))) hd_hi hblk
          have hp_c := block_regime3_point_le hCblk hA₀ hε_R hQ₀_ge hα0 hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
            (ha_lo.trans (hab.le.trans hbc)) (hcd.le.trans hd_hi) hblk
          have hp_b := block_regime3_point_le hCblk hA₀ hε_R hQ₀_ge hα0 hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
            (ha_lo.trans hab.le) ((hbc.trans hcd.le).trans hd_hi) hblk
          have hp_a := block_regime3_point_le hCblk hA₀ hε_R hQ₀_ge hα0 hX_exp hX_A₀ hU_Q₀ hU_lo hU_T
            ha_lo ((hab.le.trans (hbc.trans hcd.le)).trans hd_hi) hblk
          rw [hsplit_4]
          have ht1 := norm_add_le
            ((∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((t : ℂ) * I) * phiPoint δ d (α * X) t) -
             (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((t : ℂ) * I) * phiPoint δ c (α * X) t) -
             (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (b : ℂ) ^ ((t : ℂ) * I) * phiPoint δ b (α * X) t))
            (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (a : ℂ) ^ ((t : ℂ) * I) * phiPoint δ a (α * X) t)
          have ht2 := norm_sub_le
            ((∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((t : ℂ) * I) * phiPoint δ d (α * X) t) -
             (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((t : ℂ) * I) * phiPoint δ c (α * X) t))
            (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (b : ℂ) ^ ((t : ℂ) * I) * phiPoint δ b (α * X) t)
          have ht3 := norm_sub_le
            (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (d : ℂ) ^ ((t : ℂ) * I) * phiPoint δ d (α * X) t)
            (∫ t in U..(2 * U), negLogDerivZeta (((1 / 2 + δ : ℝ) : ℂ) + (t : ℂ) * I) * (c : ℂ) ^ ((t : ℂ) * I) * phiPoint δ c (α * X) t)
          have hsum4 : 576 * Real.exp 8 * S_rt * (X ^ 2 / (α * U)) +
              576 * Real.exp 8 * S_rt * (X ^ 2 / (α * U)) +
              576 * Real.exp 8 * S_rt * (X ^ 2 / (α * U)) +
              576 * Real.exp 8 * S_rt * (X ^ 2 / (α * U)) =
              2304 * Real.exp 8 * S_rt * (X ^ 2 / (α * U)) := by ring
          linarith only [ht1, ht2, ht3, hp_d, hp_c, hp_b, hp_a, hsum4]
    have hsum_le : (∑ j ∈ Finset.range M,
          ‖∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖) ≤ Ktot * S_rt * X := by
      have h1 := Finset.sum_le_sum hblock_j
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have hs1 := sum_dyadic_regime1 (M := M) hQs_pos hXpos.le
      have hs2 : (∑ j ∈ Finset.range M, if X < (2 : ℝ) ^ j * Qs ∧ (2 : ℝ) ^ j * Qs ≤ X / α then (1 : ℝ) else 0) ≤
          (⌈1 / α⌉₊ : ℝ) + 1 := by
        rw [Finset.sum_boole]
        exact card_dyadic_regime2 hQs_pos hXpos hα0
      have hs3 := sum_dyadic_regime3 (M := M) hQs_pos hXpos hα0
      have hS_nn : 0 ≤ S_rt := Real.sqrt_nonneg _
      have hr1 := mul_le_mul_of_nonneg_left hs1 (by positivity : 0 ≤ 110 * Real.exp 8 * S_rt)
      have hr2 := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 80 * Real.exp 8 * S_rt * X)
      have hr3 := mul_le_mul_of_nonneg_left hs3 (by positivity : 0 ≤ 2304 * Real.exp 8 * S_rt)
      have hcomb : (110 * Real.exp 8 * S_rt) * (2 * X) + (80 * Real.exp 8 * S_rt * X) * ((⌈1 / α⌉₊ : ℝ) + 1) +
          (2304 * Real.exp 8 * S_rt) * (2 * X) = Ktot * S_rt * X := by dsimp [Ktot]; ring
      linarith only [h1, hr1, hr2, hr3, hcomb]
    have hpi3 : (1 : ℝ) / Real.pi ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_three])
    calc (1 / Real.pi) * (∑ j ∈ Finset.range M,
            ‖∫ t : ℝ in ((2 : ℝ) ^ j * Qs)..(2 * ((2 : ℝ) ^ j * Qs)), f t‖)
        ≤ (1 / 3) * (Ktot * S_rt * X) :=
          mul_le_mul hpi3 hsum_le (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by norm_num)
      _ ≤ (1 / 3) * (η * X) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hS_rt_le hXpos.le) (by norm_num)
      _ = (η / 3) * X := by ring
  -- Bound Perron tail by (η / 3) * X
  have htail_bd : (Ctail / δ) * (d ^ (3 / 2 + δ) / ((d - c) * T ^ (1 - (1 / 100 : ℝ)))) ≤ (η / 3) * X := by
    have hX2d : X ^ (2 * δ) = Real.exp 8 := by
      rw [Real.rpow_def_of_pos hXpos]; dsimp [δ]; congr 1; field_simp [hlogX_pos.ne']; ring
    have hd_pos : 0 < d := (ha.trans hab).trans_le hbc |>.trans hcd
    have hd_pow : d ^ (3 / 2 + δ) ≤ 16 * Real.exp 8 * X ^ 3 := by
      have h1 : d ^ (3 / 2 + δ) ≤ (4 * X ^ 2) ^ (3 / 2 + δ) := Real.rpow_le_rpow hd_pos.le hd_hi (by positivity)
      have h2 : (4 * X ^ 2) ^ (3 / 2 + δ) = 4 ^ (3 / 2 + δ) * (X ^ 3 * X ^ (2 * δ)) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), show X ^ 2 = X ^ (2 : ℝ) by norm_cast,
          ← Real.rpow_mul hXpos.le, show (2 : ℝ) * (3 / 2 + δ) = (3 : ℝ) + 2 * δ by ring,
          Real.rpow_add hXpos, show X ^ (3 : ℝ) = X ^ 3 by norm_cast]
      have h3 : (4 : ℝ) ^ (3 / 2 + δ) ≤ 16 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 3 / 2 + δ ≤ 2)).trans_eq (by norm_num)
      calc d ^ (3 / 2 + δ) ≤ 4 ^ (3 / 2 + δ) * (X ^ 3 * Real.exp 8) := by rwa [h2, hX2d] at h1
        _ ≤ 16 * (X ^ 3 * Real.exp 8) := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 16 * Real.exp 8 * X ^ 3 := by ring
    have hT_pow : T ^ (1 - (1 / 100 : ℝ)) = X ^ (2079 / 2000 : ℝ) := by
      dsimp [T]; rw [← Real.rpow_mul hXpos.le]; congr 1; norm_num
    have hlog_pw : Real.log X ≤ (4000 / 79 : ℝ) * X ^ (79 / 4000 : ℝ) := by
      have := log_le_rpow_div (by linarith : (1 : ℝ) ≤ X) (by norm_num : (0 : ℝ) < 79 / 4000)
      linarith
    have hX51 : (48000 / 79 : ℝ) * Real.exp 8 * Ctail / (α * η) ≤ X ^ (79 / 4000 : ℝ) := by
      have h1 : (48000 / 79 : ℝ) * Real.exp 8 * Ctail / (α * η) ≤ X ^ (1 / 51 : ℝ) := by
        have h := Real.rpow_le_rpow (by positivity) hX_tail (by norm_num : (0 : ℝ) ≤ 1 / 51)
        dsimp [C_tail_thr] at h
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
        simpa using h
      exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    have hpow_comb : X ^ (3 : ℝ) / (X * X ^ (2079 / 2000 : ℝ)) * X ^ (79 / 4000 : ℝ) * X ^ (79 / 4000 : ℝ) = X := by
      have h1 : X * X ^ (2079 / 2000 : ℝ) = X ^ (4079 / 2000 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one X]
        rw [← Real.rpow_add hXpos]; congr 1; norm_num
      rw [h1, ← Real.rpow_sub hXpos, ← Real.rpow_add hXpos, ← Real.rpow_add hXpos]
      have : (3 : ℝ) - 4079 / 2000 + 79 / 4000 + 79 / 4000 = 1 := by norm_num
      rw [this, Real.rpow_one]
    rw [hdc, hT_pow]
    calc (Ctail / δ) * (d ^ (3 / 2 + δ) / (α * X * X ^ (2079 / 2000 : ℝ)))
        ≤ (Ctail / (4 / Real.log X)) * ((16 * Real.exp 8 * X ^ 3) / (α * X * X ^ (2079 / 2000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hd_pow (by positivity)) (by positivity)
      _ = (4 * Real.exp 8 * Ctail / α) * Real.log X * (X ^ (3 : ℝ) / (X * X ^ (2079 / 2000 : ℝ))) := by
          rw [show X ^ (3 : ℝ) = X ^ 3 by norm_cast]; field_simp [hlogX_pos.ne', hα0.ne', hXpos.ne']; ring
      _ ≤ (4 * Real.exp 8 * Ctail / α) * ((4000 / 79 : ℝ) * X ^ (79 / 4000 : ℝ)) *
            (X ^ (3 : ℝ) / (X * X ^ (2079 / 2000 : ℝ))) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_pw (by positivity)) (by positivity)
      _ = (η / 3) * (((48000 / 79 : ℝ) * Real.exp 8 * Ctail / (α * η)) *
            (X ^ (3 : ℝ) / (X * X ^ (2079 / 2000 : ℝ)) * X ^ (79 / 4000 : ℝ))) := by
          field_simp [hη.ne', hα0.ne']; ring
      _ ≤ (η / 3) * (X ^ (79 / 4000 : ℝ) *
            (X ^ (3 : ℝ) / (X * X ^ (2079 / 2000 : ℝ)) * X ^ (79 / 4000 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hX51 (by positivity)) (by positivity)
      _ = (η / 3) * X := by
          have : X ^ (79 / 4000 : ℝ) * (X ^ (3 : ℝ) / (X * X ^ (2079 / 2000 : ℝ)) * X ^ (79 / 4000 : ℝ)) = X := by
            linarith [hpow_comb]
          rw [this]
  have hint_total : (1 / Real.pi) * ‖∫ t : ℝ in (0 : ℝ)..T, f t‖ ≤ (2 * η / 3) * X := by
    have hmul := mul_le_mul_of_nonneg_left htiling (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    rw [mul_add] at hmul
    linarith
  linarith

/-- Asymptotic for `∑_{n^2 < k ≤ (n+1)^2} Λ(k) = (2 + o(1)) n` from qualitative Ratios + RH. -/
theorem vonMangoldt_square_interval_asymp
    (hRat : QualRatiosHyp) (hRH : RiemannHypothesis) {η : ℝ} (hη : 0 < η) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      |∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k - 2 * (n : ℝ)| ≤ η * (n : ℝ) := by
  set α : ℝ := min (1 / 10) (η / 4)
  have hα0 : 0 < α := lt_min (by norm_num) (by positivity)
  have hα10 : α ≤ 1 / 10 := min_le_left _ _
  have hαη : α ≤ η / 4 := min_le_right _ _
  obtain ⟨X₀, hX₀100, htrap⟩ := trapW_error_small_of_qual_ratios hRat hRH hα0 hα10 (by positivity : 0 < η / 4)
  refine ⟨max (⌈X₀⌉₊) (⌈4 / η⌉₊ + 1), fun n hn ↦ ?_⟩
  set X : ℝ := (n : ℝ)
  have hX_ge : X₀ ≤ X := (Nat.le_ceil X₀).trans (by dsimp [X]; exact_mod_cast (le_max_left _ _).trans hn)
  have hX100 : 100 ≤ X := hX₀100.trans hX_ge
  have hXpos : 0 < X := by linarith
  have h1_le : (1 : ℝ) ≤ (η / 4) * X := by
    have h1 : 4 / η ≤ X := by
      have h2 : ⌈4 / η⌉₊ ≤ n := le_trans (Nat.le_succ _) ((le_max_right _ _).trans hn)
      exact (Nat.le_ceil (4 / η)).trans (by dsimp [X]; exact_mod_cast h2)
    have := (div_le_iff₀ hη).mp h1
    linarith
  -- Upper trapezoid: a = X^2 - αX, b = X^2, c = (X+1)^2, d = (X+1)^2 + αX
  set a₁ : ℝ := X ^ 2 - α * X
  set b₁ : ℝ := X ^ 2
  set c₁ : ℝ := (X + 1) ^ 2
  set d₁ : ℝ := (X + 1) ^ 2 + α * X
  have hub_err := htrap (a := a₁) (b := b₁) (c := c₁) (d := d₁) hX_ge
    (by dsimp [a₁]; nlinarith) (by dsimp [a₁, b₁]; nlinarith) (by dsimp [b₁, c₁]; nlinarith)
    (by dsimp [c₁, d₁]; nlinarith) (by dsimp [a₁, b₁, c₁, d₁]; ring) (by dsimp [c₁, d₁]; ring)
    (by dsimp [d₁]; nlinarith) (by dsimp [a₁, d₁]; nlinarith)
  have hsum_le_up : (∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k) ≤
      ∑ k ∈ Finset.Icc 1 ⌊d₁⌋₊, ArithmeticFunction.vonMangoldt k * trapW a₁ b₁ c₁ d₁ (k : ℝ) := by
    have hsub : Finset.Ioc (n ^ 2) ((n + 1) ^ 2) ⊆ Finset.Icc 1 ⌊d₁⌋₊ := by
      intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]
      refine ⟨by omega, Nat.le_floor ?_⟩
      have hkR : (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hk.2
      dsimp [d₁, X]; push_cast at hkR; linarith [mul_pos hα0 hXpos]
    calc (∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k)
        = ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k * trapW a₁ b₁ c₁ d₁ (k : ℝ) := by
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Ioc] at hk
          have hlo : b₁ ≤ (k : ℝ) := by dsimp [b₁, X]; exact_mod_cast hk.1.le
          have hhi : (k : ℝ) ≤ c₁ := by dsimp [c₁, X]; exact_mod_cast hk.2
          rw [trapW_eq_one_of_mem (by dsimp [a₁, b₁]; nlinarith) (by dsimp [c₁, d₁]; nlinarith) hlo hhi, mul_one]
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊d₁⌋₊, ArithmeticFunction.vonMangoldt k * trapW a₁ b₁ c₁ d₁ (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
            mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
              (trapW_nonneg (by dsimp [a₁, b₁]; nlinarith) (by dsimp [b₁, c₁]; nlinarith)
                (by dsimp [c₁, d₁]; nlinarith) (by dsimp [a₁, b₁, c₁, d₁]; ring) _)
  -- Lower trapezoid: a = X^2, b = X^2 + αX, c = (X+1)^2 - αX, d = (X+1)^2
  set a₂ : ℝ := X ^ 2
  set b₂ : ℝ := X ^ 2 + α * X
  set c₂ : ℝ := (X + 1) ^ 2 - α * X
  set d₂ : ℝ := (X + 1) ^ 2
  have hlb_err := htrap (a := a₂) (b := b₂) (c := c₂) (d := d₂) hX_ge
    (by dsimp [a₂]; nlinarith) (by dsimp [a₂, b₂]; nlinarith) (by dsimp [b₂, c₂]; nlinarith)
    (by dsimp [c₂, d₂]; nlinarith) (by dsimp [a₂, b₂, c₂, d₂]; ring) (by dsimp [c₂, d₂]; ring)
    (by dsimp [d₂]; nlinarith) (by dsimp [a₂, d₂]; nlinarith)
  have hlo_le_sum : (∑ k ∈ Finset.Icc 1 ⌊d₂⌋₊, ArithmeticFunction.vonMangoldt k * trapW a₂ b₂ c₂ d₂ (k : ℝ)) ≤
      ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k := by
    have hd₂_fl : ⌊d₂⌋₊ = (n + 1) ^ 2 := by
      have : d₂ = (((n + 1) ^ 2 : ℕ) : ℝ) := by dsimp [d₂, X]; push_cast; ring
      rw [this, Nat.floor_natCast]
    rw [hd₂_fl]
    have hsub : Finset.Ioc (n ^ 2) ((n + 1) ^ 2) ⊆ Finset.Icc 1 ((n + 1) ^ 2) := fun k hk ↦ by
      rw [Finset.mem_Ioc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, hk.2⟩
    have ha₂b₂ : a₂ < b₂ := by dsimp [a₂, b₂]; nlinarith
    have hb₂c₂ : b₂ ≤ c₂ := by dsimp [b₂, c₂]; nlinarith
    have hc₂d₂ : c₂ < d₂ := by dsimp [c₂, d₂]; nlinarith
    have heq₂ : b₂ - a₂ = d₂ - c₂ := by dsimp [a₂, b₂, c₂, d₂]; ring
    have hzero : ∀ k ∈ Finset.Icc 1 ((n + 1) ^ 2), k ∉ Finset.Ioc (n ^ 2) ((n + 1) ^ 2) →
        ArithmeticFunction.vonMangoldt k * trapW a₂ b₂ c₂ d₂ (k : ℝ) = 0 := by
      intro k hk hnot
      rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc] at hnot
      have hkle : k ≤ n ^ 2 := by omega
      have hle_a : (k : ℝ) ≤ a₂ := by dsimp [a₂, X]; exact_mod_cast hkle
      rw [trapW_eq_zero_of_le ha₂b₂ hb₂c₂ hc₂d₂ heq₂ hle_a, mul_zero]
    rw [← Finset.sum_subset hsub hzero]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hle1 := trapW_le_one ha₂b₂ hb₂c₂ hc₂d₂ heq₂ (k : ℝ)
    calc ArithmeticFunction.vonMangoldt k * trapW a₂ b₂ c₂ d₂ (k : ℝ)
        ≤ ArithmeticFunction.vonMangoldt k * 1 := mul_le_mul_of_nonneg_left hle1 ArithmeticFunction.vonMangoldt_nonneg
      _ = ArithmeticFunction.vonMangoldt k := mul_one _
  have hm1 : c₁ - b₁ + (d₁ - c₁) = 2 * X + 1 + α * X := by dsimp [b₁, c₁, d₁]; ring
  have hm2 : c₂ - b₂ + (d₂ - c₂) = 2 * X + 1 - α * X := by dsimp [b₂, c₂, d₂]; ring
  rw [hm1] at hub_err; rw [hm2] at hlb_err
  rw [abs_le] at hub_err hlb_err ⊢
  constructor <;> nlinarith

/-- Direct prime-power stripping on `(n^2, (n+1)^2]`: `m = 2` contributes at most `(n+1)^2` and `m ≥ 3` has `p ≤ (n+1)^(2/3)`. -/
private lemma vonMangoldt_sub_prime_log_square_interval_le {n : ℕ} (hn : 4 ≤ n) :
    0 ≤ (∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k) -
        (∑ p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, Real.log (p : ℝ)) ∧
    (∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k) -
        (∑ p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, Real.log (p : ℝ)) ≤
      14 * ((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * (Real.log ((n + 1 : ℝ))) ^ 2 := by
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)) Nat.Prime
    (fun k : ℕ ↦ (ArithmeticFunction.vonMangoldt k : ℝ))
  have hprime_eq : (∑ k ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime,
      (ArithmeticFunction.vonMangoldt k : ℝ)) =
      ∑ p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl fun p hp ↦ ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2
  have hdiff_eq : (∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k) -
      (∑ p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, Real.log (p : ℝ)) =
      ∑ k ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter (fun k : ℕ ↦ ¬ k.Prime),
        ArithmeticFunction.vonMangoldt k := by linarith
  rw [hdiff_eq]
  refine ⟨Finset.sum_nonneg fun _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg, ?_⟩
  have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log ((n + 1 : ℝ)) := by
    have hexp : Real.exp 1 ≤ (n + 1 : ℝ) := by
      have h1 := Real.exp_one_lt_d9
      have h4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hexp
  set Pmax : ℕ := ⌊((n + 1 : ℝ) ^ (2 / 3 : ℝ))⌋₊
  set Mmax : ℕ := ⌊4 * Real.log ((n + 1 : ℝ))⌋₊ + 1
  let B3 : Finset ℕ := ((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 3 Mmax)).image (fun q : ℕ × ℕ ↦ q.1 ^ q.2)
  let B : Finset ℕ := insert ((n + 1) ^ 2) B3
  have hsupp : ∀ k ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter (fun k : ℕ ↦ ¬ k.Prime),
      k ∉ B → ArithmeticFunction.vonMangoldt k = 0 := by
    intro k hk hnot
    by_contra hne0
    apply hnot
    have hpp := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hne0
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, m, hp, hm, rfl⟩ := hpp
    have hk_mem := Finset.mem_filter.mp hk
    have hm2 : 2 ≤ m := by
      by_contra hlt; have hm1 : m = 1 := by omega
      subst hm1; rw [pow_one] at hk_mem; exact hk_mem.2 hp
    have hIoc := Finset.mem_Ioc.mp hk_mem.1
    by_cases hm_eq : m = 2
    · subst hm_eq
      have hp_gt : n < p := by nlinarith
      have hp_le : p ≤ n + 1 := by nlinarith
      have hp_eq : p = n + 1 := by omega
      subst hp_eq
      exact Finset.mem_insert_self _ _
    · have hm3 : 3 ≤ m := by omega
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(p, m), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩)
      · refine Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_floor ?_⟩
        have hp3 : ((p : ℝ)) ^ 3 ≤ ((n + 1 : ℝ)) ^ 2 := by
          have h1 : p ^ 3 ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm3
          have h2 : p ^ 3 ≤ (n + 1) ^ 2 := h1.trans hIoc.2
          exact_mod_cast h2
        have h := Real.rpow_le_rpow (by positivity) hp3 (by norm_num : (0 : ℝ) ≤ 1 / 3)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
          ← Real.rpow_natCast, ← Real.rpow_mul hn1_pos.le,
          show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one,
          show ((2 : ℕ) : ℝ) * (1 / 3) = 2 / 3 by norm_num] at h
        exact h
      · refine Finset.mem_Icc.mpr ⟨hm3, ?_⟩
        have h2m : (2 : ℝ) ^ m ≤ ((n + 1 : ℝ)) ^ 2 := by
          have h1 : 2 ^ m ≤ p ^ m := Nat.pow_le_pow_left hp.two_le m
          exact_mod_cast (h1.trans hIoc.2)
        have hlg := Real.log_le_log (by positivity) h2m
        rw [Real.log_pow, Real.log_pow] at hlg
        push_cast at hlg
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
        have hm_le : (m : ℝ) ≤ 4 * Real.log ((n + 1 : ℝ)) := by nlinarith
        have hfl : m ≤ ⌊4 * Real.log ((n + 1 : ℝ))⌋₊ := Nat.le_floor hm_le
        dsimp [Mmax]; omega
  let S_bad : Finset ℕ := (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter (fun k : ℕ ↦ ¬ k.Prime)
  have hterm_le : ∀ k ∈ S_bad, ArithmeticFunction.vonMangoldt k ≤ 2 * Real.log ((n + 1 : ℝ)) := by
    intro k hk
    have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hk_le : (k : ℝ) ≤ ((n + 1 : ℝ)) ^ 2 := by exact_mod_cast hIoc.2
    calc ArithmeticFunction.vonMangoldt k ≤ Real.log (k : ℝ) := ArithmeticFunction.vonMangoldt_le_log
      _ ≤ Real.log (((n + 1 : ℝ)) ^ 2) := Real.log_le_log hk_pos hk_le
      _ = 2 * Real.log ((n + 1 : ℝ)) := by rw [Real.log_pow]; norm_num
  have hsum_inter : (∑ k ∈ S_bad, ArithmeticFunction.vonMangoldt k) =
      ∑ k ∈ S_bad ∩ B, ArithmeticFunction.vonMangoldt k := by
    symm
    refine Finset.sum_subset Finset.inter_subset_left fun k hk hnot ↦ ?_
    exact hsupp k hk fun hB ↦ hnot (Finset.mem_inter.mpr ⟨hk, hB⟩)
  have hcard_B : (B.card : ℝ) ≤ 7 * ((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * Real.log ((n + 1 : ℝ)) := by
    have hB_le : B.card ≤ 1 + Pmax * Mmax := by
      have h1 : B.card ≤ B3.card + 1 := Finset.card_insert_le _ _
      have h2 : B3.card ≤ ((Finset.Icc 2 Pmax) ×ˢ (Finset.Icc 3 Mmax)).card := Finset.card_image_le
      have h3 : (Finset.Icc 2 Pmax).card ≤ Pmax := by rw [Nat.card_Icc]; omega
      have h4 : (Finset.Icc 3 Mmax).card ≤ Mmax := by rw [Nat.card_Icc]; omega
      rw [Finset.card_product] at h2
      have h5 := Nat.mul_le_mul h3 h4
      omega
    have hP_le : (Pmax : ℝ) ≤ (n + 1 : ℝ) ^ (2 / 3 : ℝ) := Nat.floor_le (by positivity)
    have hM_le : (Mmax : ℝ) ≤ 4 * Real.log ((n + 1 : ℝ)) + 1 := by
      dsimp [Mmax]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ 4 * Real.log ((n + 1 : ℝ)))]
    have h1_le : (1 : ℝ) ≤ (n + 1 : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hBR : (B.card : ℝ) ≤ 1 + (Pmax : ℝ) * (Mmax : ℝ) := by exact_mod_cast hB_le
    nlinarith [mul_le_mul hP_le hM_le (Nat.cast_nonneg Mmax) (by positivity)]
  rw [hsum_inter]
  calc ∑ k ∈ S_bad ∩ B, ArithmeticFunction.vonMangoldt k
      ≤ ∑ _k ∈ S_bad ∩ B, 2 * Real.log ((n + 1 : ℝ)) :=
        Finset.sum_le_sum fun k hk ↦ hterm_le k (Finset.mem_inter.mp hk).1
    _ = ((S_bad ∩ B).card : ℝ) * (2 * Real.log ((n + 1 : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (B.card : ℝ) * (2 * Real.log ((n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card Finset.inter_subset_right) (by positivity)
    _ ≤ (7 * ((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * Real.log ((n + 1 : ℝ))) * (2 * Real.log ((n + 1 : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard_B (by positivity)
    _ = 14 * ((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * (Real.log ((n + 1 : ℝ))) ^ 2 := by ring

/-- Main theorem: Qualitative Ratios Conjecture + RH implies the prime number theorem in intervals `(n², (n+1)²]`. -/
theorem gou_qualitative_ratios_square_intervals_main
    (hRat : QualRatiosHyp) (hRH : RiemannHypothesis) :
    Filter.Tendsto (fun n : ℕ ↦
      ((Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set η : ℝ := min (1 / 2) (ε / 4)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ ε / 4 := min_le_right _ _
  obtain ⟨N₁, hN₁⟩ := vonMangoldt_square_interval_asymp hRat hRH (η := η) hη
  set N₂ : ℕ := max 100 (max (⌈(20000 / η) ^ 6⌉₊) (⌈4 / η⌉₊ + 1))
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := (le_max_right _ _).trans hn
  have hn100 : 100 ≤ n := (le_max_left _ _).trans hn2
  have hnR : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn100
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlogn_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  set S_Λ : ℝ := ∑ k ∈ Finset.Ioc (n ^ 2) ((n + 1) ^ 2), ArithmeticFunction.vonMangoldt k
  set S_θ : ℝ := ∑ p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, Real.log (p : ℝ)
  set P : ℝ := (((Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime).card : ℝ)
  have hP_nn : 0 ≤ P := Nat.cast_nonneg _
  -- Step 1: |S_Λ - 2n| ≤ η * n
  have hSΛ : |S_Λ - 2 * (n : ℝ)| ≤ η * (n : ℝ) := hN₁ n hn1
  -- Step 2: 0 ≤ S_Λ - S_θ ≤ η * n
  have hstrip := vonMangoldt_sub_prime_log_square_interval_le (by omega : 4 ≤ n)
  have hdiff_le : S_Λ - S_θ ≤ η * (n : ℝ) := by
    have hn1_le : (n + 1 : ℝ) ≤ 2 * (n : ℝ) := by linarith
    have hpow23 : (n + 1 : ℝ) ^ (2 / 3 : ℝ) ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) := by
      calc (n + 1 : ℝ) ^ (2 / 3 : ℝ) ≤ (2 * (n : ℝ)) ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (by positivity) hn1_le (by norm_num)
        _ = 2 ^ (2 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := Real.mul_rpow two_pos.le hnpos.le
        _ ≤ 2 * (n : ℝ) ^ (2 / 3 : ℝ) :=
            mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (2 / 3 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)
    have hlog_pw : (Real.log ((n + 1 : ℝ))) ^ 2 ≤ 256 * (n : ℝ) ^ (1 / 6 : ℝ) := by
      have h1 : Real.log ((n + 1 : ℝ)) ≤ 12 * (n + 1 : ℝ) ^ (1 / 12 : ℝ) := by
        have := log_le_rpow_div (by linarith : (1 : ℝ) ≤ n + 1) (by norm_num : (0 : ℝ) < 1 / 12)
        linarith
      have h2 : (n + 1 : ℝ) ^ (1 / 12 : ℝ) ≤ (2 * (n : ℝ)) ^ (1 / 12 : ℝ) :=
        Real.rpow_le_rpow (by positivity) hn1_le (by norm_num)
      have h3 : (2 * (n : ℝ)) ^ (1 / 12 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 12 : ℝ) := by
        rw [Real.mul_rpow two_pos.le hnpos.le]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : (1 / 12 : ℝ) ≤ 1)).trans_eq (Real.rpow_one 2)) (by positivity)
      have h4 : Real.log ((n + 1 : ℝ)) ≤ 16 * (n : ℝ) ^ (1 / 12 : ℝ) := by
        have h2a : (2 : ℝ) ^ (1 / 12 : ℝ) ≤ 4 / 3 := by
          have hpow : ((2 : ℝ) ^ (1 / 12 : ℝ)) ^ 12 ≤ (4 / 3 : ℝ) ^ 12 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; norm_num
          exact le_of_pow_le_pow_left₀ (by norm_num : 12 ≠ 0) (by norm_num) hpow
        have h3' : (2 * (n : ℝ)) ^ (1 / 12 : ℝ) ≤ (4 / 3) * (n : ℝ) ^ (1 / 12 : ℝ) := by
          rw [Real.mul_rpow two_pos.le hnpos.le]
          exact mul_le_mul_of_nonneg_right h2a (by positivity)
        linarith [h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3') (by norm_num))]
      have h5 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) h4 2
      have h5' : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 2 = (n : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
        congr 1; norm_num
      rw [mul_pow, h5'] at h5
      linarith
    have hn16 : 20000 / η ≤ (n : ℝ) ^ (1 / 6 : ℝ) := by
      have hceil : (20000 / η) ^ 6 ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn2)
      have h := Real.rpow_le_rpow (by positivity) hceil (by norm_num : (0 : ℝ) ≤ 1 / 6)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h
      simpa using h
    have hpow_tot : (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) = (n : ℝ) := by
      rw [← Real.rpow_add hnpos, ← Real.rpow_add hnpos]; norm_num
    calc S_Λ - S_θ ≤ 14 * ((n + 1 : ℝ) ^ (2 / 3 : ℝ)) * (Real.log ((n + 1 : ℝ))) ^ 2 := hstrip.2
      _ ≤ 14 * (2 * (n : ℝ) ^ (2 / 3 : ℝ)) * (256 * (n : ℝ) ^ (1 / 6 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow23 (by norm_num)) hlog_pw (by positivity) (by positivity)
      _ = 7168 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by ring
      _ ≤ 20000 * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) := by
          have hnn : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ) := (by positivity)
          linarith
      _ = η * ((20000 / η) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))) := by field_simp [hη.ne']
      _ ≤ η * ((n : ℝ) ^ (1 / 6 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn16 (by positivity)) hη.le
      _ = η * (n : ℝ) := by
          have : (n : ℝ) ^ (1 / 6 : ℝ) * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 6 : ℝ)) = (n : ℝ) := by
            linarith [hpow_tot]
          rw [this]
  -- Step 3: Compare S_θ with P * 2 log n and P * 2 log(n+1)
  have hSθ_lo : P * (2 * Real.log (n : ℝ)) ≤ S_θ := by
    have h1 : (∑ _p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, 2 * Real.log (n : ℝ)) ≤ S_θ := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hle : ((n : ℝ)) ^ 2 ≤ (p : ℝ) := by exact_mod_cast hIoc.1.le
      calc 2 * Real.log (n : ℝ) = Real.log (((n : ℝ)) ^ 2) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log (p : ℝ) := Real.log_le_log (by positivity) hle
    simpa [P, Finset.sum_const, nsmul_eq_mul] using h1
  have hSθ_hi : S_θ ≤ P * (2 * Real.log ((n + 1 : ℝ))) := by
    have h1 : S_θ ≤ ∑ _p ∈ (Finset.Ioc (n ^ 2) ((n + 1) ^ 2)).filter Nat.Prime, 2 * Real.log ((n + 1 : ℝ)) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have hIoc := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
      have hle : (p : ℝ) ≤ ((n + 1 : ℝ)) ^ 2 := by exact_mod_cast hIoc.2
      calc Real.log (p : ℝ) ≤ Real.log (((n + 1 : ℝ)) ^ 2) := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hle
        _ = 2 * Real.log ((n + 1 : ℝ)) := by rw [Real.log_pow]; norm_num
    simpa [P, Finset.sum_const, nsmul_eq_mul] using h1
  -- Step 4: Conclude |P * log n / n - 1| < ε
  have hlog_step : Real.log ((n + 1 : ℝ)) ≤ Real.log (n : ℝ) * (1 + 1 / (n : ℝ)) := by
    have hsub : Real.log ((n + 1 : ℝ)) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
      rw [← Real.log_div (by positivity) hnpos.ne']
      have h := log_div_le_sub_div hnpos (by linarith : (n : ℝ) ≤ n + 1)
      simpa using h
    have hinv_nn : 0 ≤ 1 / (n : ℝ) := by positivity
    nlinarith
  have hinv_le : 1 / (n : ℝ) ≤ η / 4 := by
    have h4 : 4 / η ≤ (n : ℝ) := by
      have h2 : ⌈4 / η⌉₊ ≤ n := le_trans (Nat.le_succ _) (((le_max_right _ _).trans (le_max_right _ _)).trans hn2)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h2)
    rw [div_le_div_iff₀ hnpos (by norm_num)]
    have := (div_le_iff₀ hη).mp h4; linarith
  have hSθ_abs := abs_le.mp hSΛ
  have hub_P : P * Real.log (n : ℝ) / (n : ℝ) ≤ 1 + η / 2 := by
    rw [div_le_iff₀ hnpos]
    have h1 : P * (2 * Real.log (n : ℝ)) ≤ S_Λ := hSθ_lo.trans (by linarith [hstrip.1])
    linarith
  have hlb_P : 1 - 2 * η ≤ P * Real.log (n : ℝ) / (n : ℝ) := by
    have h1 : (2 - 2 * η) * (n : ℝ) ≤ P * (2 * Real.log ((n + 1 : ℝ))) := by linarith [hSθ_hi]
    have h2 : P * (2 * Real.log ((n + 1 : ℝ))) ≤ (P * (2 * Real.log (n : ℝ))) * (1 + 1 / (n : ℝ)) := by
      calc P * (2 * Real.log ((n + 1 : ℝ)))
          ≤ P * (2 * (Real.log (n : ℝ) * (1 + 1 / (n : ℝ)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_step two_pos.le) hP_nn
        _ = (P * (2 * Real.log (n : ℝ))) * (1 + 1 / (n : ℝ)) := by ring
    have h3 : (1 - η) ≤ (P * Real.log (n : ℝ) / (n : ℝ)) * (1 + 1 / (n : ℝ)) := by
      have hdiv := div_le_div_of_nonneg_right (h1.trans h2) (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
      have hl : (2 - 2 * η) * (n : ℝ) / (2 * (n : ℝ)) = 1 - η := by field_simp [hnpos.ne']
      have hr : (P * (2 * Real.log (n : ℝ))) * (1 + 1 / (n : ℝ)) / (2 * (n : ℝ)) =
          (P * Real.log (n : ℝ) / (n : ℝ)) * (1 + 1 / (n : ℝ)) := by field_simp [hnpos.ne']
      rw [hl, hr] at hdiv; exact hdiv
    have h4 : (P * Real.log (n : ℝ) / (n : ℝ)) * (1 / (n : ℝ)) ≤ (1 + η / 2) * (η / 4) :=
      mul_le_mul hub_P hinv_le (by positivity) (by positivity)
    have hη2 : η ≤ 1 / 2 := min_le_left _ _
    nlinarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end GouQualitativeRatiosSquareIntervals
