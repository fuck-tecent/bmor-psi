import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.SingularSeries
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.GRHLogDeriv
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MinorArcs
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MajorArcs

namespace Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators

noncomputable section

private lemma log_plus_one_le_rpow {P : ℕ} (hP : 1 ≤ P) :
    Real.log (P : ℝ) + 1 ≤ 100001 * (P : ℝ) ^ ((1 : ℝ) / 100000) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP
  have hε : (0 : ℝ) < (1 : ℝ) / 100000 := by norm_num
  have h1 : ((1 : ℝ) / 100000) * Real.log (P : ℝ) =
      Real.log ((P : ℝ) ^ ((1 : ℝ) / 100000)) := (Real.log_rpow hP_pos _).symm
  have h2 : Real.log ((P : ℝ) ^ ((1 : ℝ) / 100000)) ≤ (P : ℝ) ^ ((1 : ℝ) / 100000) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hP_pos _)
  have hlog : Real.log (P : ℝ) ≤ 100000 * (P : ℝ) ^ ((1 : ℝ) / 100000) := by linarith
  have h1le : (1 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 100000) := Real.one_le_rpow hP_ge1 hε.le
  linarith

theorem proof_from_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    letI := Classical.propDecidable;
    (∀ (p₁ p₂ p₃ p₄ p₅ : ℕ),
      5 ≤ p₁ → 5 ≤ p₂ → 5 ≤ p₃ → 5 ≤ p₄ → 5 ≤ p₅ →
      p₁.Prime → p₂.Prime → p₃.Prime → p₄.Prime → p₅.Prime →
      (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2) % 24 = 5) ∧
    (∃ N₀ : ℕ, 29 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → N % 24 = 5 →
        ∃ p₁ ∈ Finset.Icc 5 N, ∃ p₂ ∈ Finset.Icc 5 N,
          ∃ p₃ ∈ Finset.Icc 5 N, ∃ p₄ ∈ Finset.Icc 5 N, ∃ p₅ ∈ Finset.Icc 5 N,
            p₁.Prime ∧ p₂.Prime ∧ p₃.Prime ∧ p₄.Prime ∧ p₅.Prime ∧
            p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N) := by
  refine ⟨five_prime_squares_mod24, ?_⟩
  obtain ⟨C_m, P₀, hCm_pos, hP0_100, hminor⟩ := minorArc_integral_bound
  obtain ⟨c₁, C₁, P₁, hc1_pos, hC1_pos, hP1_100, hmajor⟩ := majorArc_integral_asymptotic hGRH
  let K9 : ℝ := (100001 : ℝ) ^ 9
  have hK9_pos : 0 < K9 := by dsimp only [K9]; positivity
  let C_tot : ℝ := (C₁ + C_m + 960) * K9
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  let B : ℝ := max 1 (C_tot / c₁ + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let P_thresh : ℕ := Nat.ceil (B ^ (10000 : ℝ)) + 1
  let P_star : ℕ := max (max P₀ P₁) (max (16 ^ 80) P_thresh)
  have h16_80_ge : 100 ≤ 16 ^ 80 :=
    le_trans (by norm_num : 100 ≤ 16 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hPstar_100 : 100 ≤ P_star :=
    h16_80_ge.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨P_star ^ 2, le_trans (by norm_num : 29 ≤ 100 ^ 2) (Nat.pow_le_pow_left hPstar_100 2),
    fun N hN hN24 => ?_⟩
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  have hP_ge : P_star ≤ P := Nat.le_sqrt.mpr (by simpa [P, sq] using hN)
  have hP_ge_P0 : P₀ ≤ P := ((le_max_left _ _).trans (le_max_left _ _)).trans hP_ge
  have hP_ge_P1 : P₁ ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP_ge
  have hP_ge_thresh : P_thresh ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hP_ge
  have hP100 : 100 ≤ P := hPstar_100.trans hP_ge
  have hP5 : 5 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
  have hP2_le_N : P ^ 2 ≤ N := by simpa [P, sq] using Nat.sqrt_le N
  have hN_ge_P0 : P₀ ^ 2 ≤ N := (Nat.pow_le_pow_left hP_ge_P0 2).trans hP2_le_N
  have hN_ge_P1 : P₁ ^ 2 ≤ N := (Nat.pow_le_pow_left hP_ge_P1 2).trans hP2_le_N
  have hP32 : (4 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := by
    have hge : (16 : ℝ) ^ (80 : ℕ) ≤ (P : ℝ) := by
      have : 16 ^ 80 ≤ P := ((le_max_left _ _).trans (le_max_right _ _)).trans hP_ge
      exact_mod_cast this
    have h1 : (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := by
      rw [← Real.rpow_natCast (16 : ℝ) 80, ← Real.rpow_mul (by norm_num)]
      have hexp : ((80 : ℕ) : ℝ) * ((1 : ℝ) / 160) = (1 : ℝ) / 2 := by norm_num
      rw [hexp, ← Real.sqrt_eq_rpow]
      norm_num
    calc (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := h1
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have hQ_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 32))]
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) :=
    Nat.floor_le (Real.rpow_nonneg hP_pos.le _)
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have h2Q3_lt_N : 2 * Q ^ 3 < N := by
    have hQ3 : (Q : ℝ) ^ 3 ≤ (P : ℝ) ^ ((3 : ℝ) / 32) := by
      calc (Q : ℝ) ^ 3 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
        _ = (P : ℝ) ^ ((3 : ℝ) / 32) := by
            rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hP_pos.le]; norm_num
    have hP32_le : (P : ℝ) ^ ((3 : ℝ) / 32) ≤ (P : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hlt : (2 * Q ^ 3 : ℝ) < (P ^ 2 : ℝ) := by nlinarith
    have hnat : 2 * Q ^ 3 < P ^ 2 := by exact_mod_cast hlt
    exact lt_of_lt_of_le hnat hP2_le_N
  -- Split the full integral over [a, a + 1] into major arcs + minor arcs
  let a : ℝ := -(Q : ℝ) / (N : ℝ)
  have ha1 : a + 1 = 1 - (Q : ℝ) / (N : ℝ) := by dsimp only [a]; ring
  let F : ℝ → ℂ := fun α => T_sum P α ^ 5 * ePhase (-(N : ℝ) * α)
  have hF_cont : Continuous F :=
    ((continuous_T_sum P).pow 5).mul (continuous_ePhase.comp (by fun_prop))
  have hsplit_int : (∫ α in a..(a + 1), F α) =
      (∫ α in majorUnion Q N, F α) + (∫ α in minorSet Q N, F α) := by
    rw [intervalIntegral.integral_of_le (by linarith : a ≤ a + 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hunion : majorUnion Q N ∪ minorSet Q N = Set.Icc a (a + 1) := by
      unfold minorSet
      rw [← ha1]
      exact Set.union_sdiff_cancel (by rw [ha1]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N)
    have hdisj : Disjoint (majorUnion Q N) (minorSet Q N) := by
      rw [Set.disjoint_left]
      intro α h1 h2
      exact h2.2 h1
    have hmeas_min : MeasurableSet (minorSet Q N) :=
      measurableSet_Icc.diff
        (Finset.measurableSet_biUnion (majorIndex Q) (fun _ _ => measurableSet_Icc))
    have hint_Icc : IntegrableOn F (Set.Icc a (a + 1)) volume := hF_cont.integrableOn_Icc
    have hint_maj : IntegrableOn F (majorUnion Q N) volume :=
      hint_Icc.mono_set (by rw [ha1]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N)
    have hint_min : IntegrableOn F (minorSet Q N) volume :=
      hint_Icc.mono_set (by intro α hα; rw [ha1]; exact hα.1)
    rw [← hunion, MeasureTheory.setIntegral_union hdisj hmeas_min hint_maj hint_min]
  -- Collect the three analytic estimates
  have hmaj := hmajor N hN_ge_P1 hN24
  have hmin := hminor N hN_ge_P0
  have htrans := integral_S_prime_sub_T_sum_le P N hP5 a
  dsimp only at hmaj hmin
  -- Absorb all log factors into P^(9/100000)
  have hlog_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (P : ℝ) + 1 := by linarith
  have hlog9 : (Real.log (P : ℝ) + 1) ^ 9 ≤ K9 * (P : ℝ) ^ ((9 : ℝ) / 100000) := by
    have h1 := log_plus_one_le_rpow hP1
    calc (Real.log (P : ℝ) + 1) ^ 9
        ≤ (100001 * (P : ℝ) ^ ((1 : ℝ) / 100000)) ^ 9 :=
          pow_le_pow_left₀ (by linarith) h1 9
      _ = K9 * ((P : ℝ) ^ ((1 : ℝ) / 100000)) ^ 9 := by dsimp only [K9]; ring
      _ = K9 * (P : ℝ) ^ ((9 : ℝ) / 100000) := by
          rw [← Real.rpow_natCast _ 9, ← Real.rpow_mul hP_pos.le]; norm_num
  have hlog5_le9 : (Real.log (P : ℝ) + 1) ^ 5 ≤ (Real.log (P : ℝ) + 1) ^ 9 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have hlog7_le9 : (Real.log (P : ℝ) + 1) ^ 7 ≤ (Real.log (P : ℝ) + 1) ^ 9 :=
    pow_le_pow_right₀ hlog_ge1 (by norm_num)
  have hP_comb : (P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000) ≤
      (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    rw [← Real.rpow_add hP_pos]
    exact Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have herr_maj : C₁ * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5 ≤
      C₁ * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    have hexp : (P : ℝ) ^ ((190 : ℝ) / 64) ≤ (P : ℝ) ^ ((5999 : ℝ) / 2000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    calc C₁ * (P : ℝ) ^ ((190 : ℝ) / 64) * (Real.log (P : ℝ) + 1) ^ 5
        ≤ C₁ * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (K9 * (P : ℝ) ^ ((9 : ℝ) / 100000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hC1_pos.le) (hlog5_le9.trans hlog9)
            (by positivity) (by positivity)
      _ = C₁ * K9 * ((P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000)) := by ring
      _ ≤ C₁ * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_left hP_comb (by positivity)
  have herr_min : C_m * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (Real.log (P : ℝ) + 1) ^ 7 ≤
      C_m * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    calc C_m * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (Real.log (P : ℝ) + 1) ^ 7
        ≤ C_m * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (K9 * (P : ℝ) ^ ((9 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left (hlog7_le9.trans hlog9) (by positivity)
      _ = C_m * K9 * ((P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000)) := by ring
      _ ≤ C_m * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_left hP_comb (by positivity)
  have herr_trans : 960 * (P : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (P : ℝ) + 1) ^ 9 ≤
      960 * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    have hexp : (P : ℝ) ^ ((5 : ℝ) / 2) ≤ (P : ℝ) ^ ((5999 : ℝ) / 2000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    calc 960 * (P : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (P : ℝ) + 1) ^ 9
        ≤ 960 * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (K9 * (P : ℝ) ^ ((9 : ℝ) / 100000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hlog9
            (by positivity) (by positivity)
      _ = 960 * K9 * ((P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000)) := by ring
      _ ≤ 960 * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_left hP_comb (by positivity)
  -- Show C_tot * P^(29999/10000) < c₁ * P^3
  have hdom : C_tot * (P : ℝ) ^ ((29999 : ℝ) / 10000) < c₁ * (P : ℝ) ^ 3 := by
    have hP_gt : B ^ (10000 : ℝ) < (P : ℝ) := by
      have h1 : B ^ (10000 : ℝ) ≤ (Nat.ceil (B ^ (10000 : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (B ^ (10000 : ℝ)) : ℝ) + 1 ≤ (P : ℝ) := by
        have hle : ((Nat.ceil (B ^ (10000 : ℝ)) + 1 : ℕ) : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hP_ge_thresh
        rwa [Nat.cast_add, Nat.cast_one] at hle
      linarith only [h1, h2]
    have hB_le_P : B ≤ (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      calc B = (B ^ (10000 : ℝ)) ^ ((1 : ℝ) / 10000) := by
            rw [← Real.rpow_mul hB_pos.le]; norm_num
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 10000) := Real.rpow_le_rpow (by positivity) hP_gt.le (by norm_num)
    have hlt_ratio : C_tot / c₁ < (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      have hB_r : C_tot / c₁ + 1 ≤ B := le_max_right _ _
      linarith only [hB_r, hB_le_P]
    have hlt_mul : C_tot < c₁ * (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      have h := (div_lt_iff₀ hc1_pos).mp hlt_ratio
      linarith only [h, show (P : ℝ) ^ ((1 : ℝ) / 10000) * c₁ = c₁ * (P : ℝ) ^ ((1 : ℝ) / 10000) by ring]
    have hP3_eq : (P : ℝ) ^ ((1 : ℝ) / 10000) * (P : ℝ) ^ ((29999 : ℝ) / 10000) = (P : ℝ) ^ 3 := by
      rw [← Real.rpow_add hP_pos]; norm_num
    calc C_tot * (P : ℝ) ^ ((29999 : ℝ) / 10000)
        < (c₁ * (P : ℝ) ^ ((1 : ℝ) / 10000)) * (P : ℝ) ^ ((29999 : ℝ) / 10000) :=
          mul_lt_mul_of_pos_right hlt_mul (Real.rpow_pos_of_pos hP_pos _)
      _ = c₁ * ((P : ℝ) ^ ((1 : ℝ) / 10000) * (P : ℝ) ^ ((29999 : ℝ) / 10000)) := by ring
      _ = c₁ * (P : ℝ) ^ 3 := by rw [hP3_eq]
  -- Conclude Re(∫ S_prime^5 e(-N α)) > 0
  have hre_pos : 0 < (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re := by
    have hre_min : -(∫ α in minorSet Q N, F α).re ≤ ‖∫ α in minorSet Q N, F α‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hre_trans :
        (∫ α in a..(a + 1), F α).re - (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re ≤
        ‖(∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)) - (∫ α in a..(a + 1), F α)‖ := by
      have heq : (∫ α in a..(a + 1), F α).re -
          (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re =
          -((∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)) -
            (∫ α in a..(a + 1), F α)).re := by
        rw [Complex.sub_re]; ring
      rw [heq]
      exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hre_split : (∫ α in a..(a + 1), F α).re =
        (∫ α in majorUnion Q N, F α).re + (∫ α in minorSet Q N, F α).re := by
      rw [hsplit_int, Complex.add_re]
    have hCtot_sum :
        C₁ * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) +
        C_m * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) +
        960 * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) =
        C_tot * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
      dsimp only [C_tot]; ring
    linarith only [hmaj, hmin, htrans, herr_maj, herr_min, herr_trans, hdom,
      hre_min, hre_trans, hre_split, hCtot_sum]
  exact exists_five_prime_squares_of_integral_re_pos P N (Nat.sqrt_le_self N) a hre_pos

end

end Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
