import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MajorArcs
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MinorArcs
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.Basic
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.MajorantRestriction
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.VaughanTypeI
import Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares.DiscrepancySup

open Finset MeasureTheory Filter
open scoped BigOperators

namespace Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares

open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Quantitative Lower Bound for Hua's Weighted Five-Prime-Squares Count -/

/-- Under GRH, Hua's weighted five-prime-squares representation count satisfies
`R_Hua(N) ≥ c₀ * (Nat.sqrt N)^3` for all sufficiently large `N ≡ 5 (mod 24)`. -/
lemma hua_rep_lower_bound
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → N % 24 = 5 →
      let P : ℕ := Nat.sqrt N
      c₀ * (P : ℝ) ^ 3 ≤
        ∑ p₁ ∈ Icc 1 P, ∑ p₂ ∈ Icc 1 P, ∑ p₃ ∈ Icc 1 P, ∑ p₄ ∈ Icc 1 P, ∑ p₅ ∈ Icc 1 P,
          if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
            wPrime p₁ * wPrime p₂ * wPrime p₃ * wPrime p₄ * wPrime p₅
          else 0 := by
  obtain ⟨C_m, P₀, hCm_pos, hP0_100, hminor⟩ := minorArc_integral_bound
  obtain ⟨c₁, C₁, P₁, hc1_pos, hC1_pos, hP1_100, hmajor⟩ := majorArc_integral_asymptotic hGRH
  let K9 : ℝ := (100001 : ℝ) ^ 9
  have hK9_pos : 0 < K9 := by dsimp only [K9]; positivity
  let C_tot : ℝ := (C₁ + C_m + 960) * K9
  have hCtot_pos : 0 < C_tot := by dsimp only [C_tot]; positivity
  let B : ℝ := max 1 (2 * C_tot / c₁ + 1)
  have hB_ge1 : 1 ≤ B := le_max_left _ _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  let P_thresh : ℕ := Nat.ceil (B ^ (10000 : ℝ)) + 1
  let P_star : ℕ := max (max P₀ P₁) (max (16 ^ 80) P_thresh)
  have h16_80_ge : 100 ≤ 16 ^ 80 :=
    le_trans (by norm_num : 100 ≤ 16 ^ 2) (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hPstar_100 : 100 ≤ P_star :=
    h16_80_ge.trans ((le_max_left _ _).trans (le_max_right _ _))
  refine ⟨c₁ / 2, half_pos hc1_pos, P_star ^ 2, fun N hN hN24 => ?_⟩
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  have hP_ge : P_star ≤ P := Nat.le_sqrt.mpr (by simpa [P, sq] using hN)
  have hP_ge_P0 : P₀ ≤ P := ((le_max_left _ _).trans (le_max_left _ _)).trans hP_ge
  have hP_ge_P1 : P₁ ≤ P := ((le_max_right _ _).trans (le_max_left _ _)).trans hP_ge
  have hP_ge_thresh : P_thresh ≤ P := ((le_max_right _ _).trans (le_max_right _ _)).trans hP_ge
  have hP100 : 100 ≤ P := hPstar_100.trans hP_ge
  have hP5 : 5 ≤ P := by omega
  have hP1 : 1 ≤ P := by omega
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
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
      rw [hexp, ← Real.sqrt_eq_rpow]; norm_num
    calc (4 : ℝ) = ((16 : ℝ) ^ (80 : ℕ)) ^ ((1 : ℝ) / 160) := h1
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 160) := Real.rpow_le_rpow (by positivity) hge (by norm_num)
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have hQ_ge_half : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 32))]
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Nat.floor_le (by positivity)
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have h2Q3_lt_N : 2 * Q ^ 3 < N := by
    have hQ3 : (Q : ℝ) ^ 3 ≤ (P : ℝ) ^ ((3 : ℝ) / 32) := by
      calc (Q : ℝ) ^ 3 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
        _ = (P : ℝ) ^ ((3 : ℝ) / 32) := by
            rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 32)) 3, ← Real.rpow_mul hP_pos.le]; norm_num
    have hP32_le : (P : ℝ) ^ ((3 : ℝ) / 32) ≤ (P : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hP_ge4 : (4 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 4 ≤ P by omega)
    have hlt : (2 * Q ^ 3 : ℝ) < (P ^ 2 : ℝ) := by nlinarith
    have hnat : 2 * Q ^ 3 < P ^ 2 := by exact_mod_cast hlt
    exact lt_of_lt_of_le hnat hP2_le_N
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
      unfold minorSet; rw [← ha1]
      exact Set.union_sdiff_cancel (by rw [ha1]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N)
    have hdisj : Disjoint (majorUnion Q N) (minorSet Q N) := by
      rw [Set.disjoint_left]; intro α h1 h2; exact h2.2 h1
    have hmeas_min : MeasurableSet (minorSet Q N) :=
      measurableSet_Icc.diff
        (Finset.measurableSet_biUnion (majorIndex Q) (fun _ _ => measurableSet_Icc))
    have hint_Icc : IntegrableOn F (Set.Icc a (a + 1)) volume := hF_cont.integrableOn_Icc
    have hint_maj : IntegrableOn F (majorUnion Q N) volume :=
      hint_Icc.mono_set (by rw [ha1]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N)
    have hint_min : IntegrableOn F (minorSet Q N) volume :=
      hint_Icc.mono_set (by intro α hα; rw [ha1]; exact hα.1)
    rw [← hunion, MeasureTheory.setIntegral_union hdisj hmeas_min hint_maj hint_min]
  have hmaj := hmajor N hN_ge_P1 hN24
  have hmin := hminor N hN_ge_P0
  have htrans := integral_S_prime_sub_T_sum_le P N hP5 a
  dsimp only at hmaj hmin
  have hlog_nn : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (P : ℝ) + 1 := by linarith
  have hlog9 : (Real.log (P : ℝ) + 1) ^ 9 ≤ K9 * (P : ℝ) ^ ((9 : ℝ) / 100000) := by
    have h1 := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 100000) (by norm_num) hP1
    have h100001 : (1 : ℝ) / ((1 : ℝ) / 100000) + 1 = 100001 := by norm_num
    rw [h100001] at h1
    calc (Real.log (P : ℝ) + 1) ^ 9 ≤ (100001 * (P : ℝ) ^ ((1 : ℝ) / 100000)) ^ 9 :=
          pow_le_pow_left₀ (by linarith) h1 9
      _ = K9 * ((P : ℝ) ^ ((1 : ℝ) / 100000)) ^ 9 := by dsimp only [K9]; ring
      _ = K9 * (P : ℝ) ^ ((9 : ℝ) / 100000) := by
          rw [← Real.rpow_natCast ((P : ℝ) ^ ((1 : ℝ) / 100000)) 9, ← Real.rpow_mul hP_pos.le]; norm_num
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
    calc _ ≤ C₁ * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (K9 * (P : ℝ) ^ ((9 : ℝ) / 100000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp hC1_pos.le) (hlog5_le9.trans hlog9)
            (by positivity) (by positivity)
      _ = C₁ * K9 * ((P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000)) := by ring
      _ ≤ C₁ * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := mul_le_mul_of_nonneg_left hP_comb (by positivity)
  have herr_min : C_m * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (Real.log (P : ℝ) + 1) ^ 7 ≤
      C_m * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    calc _ ≤ C_m * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (K9 * (P : ℝ) ^ ((9 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left (hlog7_le9.trans hlog9) (by positivity)
      _ = C_m * K9 * ((P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000)) := by ring
      _ ≤ C_m * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := mul_le_mul_of_nonneg_left hP_comb (by positivity)
  have herr_trans : 960 * (P : ℝ) ^ ((5 : ℝ) / 2) * (Real.log (P : ℝ) + 1) ^ 9 ≤
      960 * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    have hexp : (P : ℝ) ^ ((5 : ℝ) / 2) ≤ (P : ℝ) ^ ((5999 : ℝ) / 2000) :=
      Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
    calc _ ≤ 960 * (P : ℝ) ^ ((5999 : ℝ) / 2000) * (K9 * (P : ℝ) ^ ((9 : ℝ) / 100000)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp (by norm_num)) hlog9
            (by positivity) (by positivity)
      _ = 960 * K9 * ((P : ℝ) ^ ((5999 : ℝ) / 2000) * (P : ℝ) ^ ((9 : ℝ) / 100000)) := by ring
      _ ≤ 960 * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) := mul_le_mul_of_nonneg_left hP_comb (by positivity)
  have hdom : C_tot * (P : ℝ) ^ ((29999 : ℝ) / 10000) ≤ (c₁ / 2) * (P : ℝ) ^ 3 := by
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
    have hlt_ratio : 2 * C_tot / c₁ ≤ (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      have hB_r : 2 * C_tot / c₁ + 1 ≤ B := le_max_right _ _
      linarith only [hB_r, hB_le_P]
    have hle_mul : C_tot ≤ (c₁ / 2) * (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      have h := (div_le_iff₀ hc1_pos).mp hlt_ratio
      linarith
    have hP3_eq : (P : ℝ) ^ ((1 : ℝ) / 10000) * (P : ℝ) ^ ((29999 : ℝ) / 10000) = (P : ℝ) ^ 3 := by
      rw [← Real.rpow_add hP_pos]; norm_num
    calc C_tot * (P : ℝ) ^ ((29999 : ℝ) / 10000)
        ≤ ((c₁ / 2) * (P : ℝ) ^ ((1 : ℝ) / 10000)) * (P : ℝ) ^ ((29999 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right hle_mul (by positivity)
      _ = (c₁ / 2) * ((P : ℝ) ^ ((1 : ℝ) / 10000) * (P : ℝ) ^ ((29999 : ℝ) / 10000)) := by ring
      _ = (c₁ / 2) * (P : ℝ) ^ 3 := by rw [hP3_eq]
  have hre_lb : (c₁ / 2) * (P : ℝ) ^ 3 ≤
      (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re := by
    have hre_min : -(∫ α in minorSet Q N, F α).re ≤ ‖∫ α in minorSet Q N, F α‖ :=
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hre_trans :
        (∫ α in a..(a + 1), F α).re - (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re ≤
        ‖(∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)) - (∫ α in a..(a + 1), F α)‖ := by
      have heq : (∫ α in a..(a + 1), F α).re -
          (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re =
          -((∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)) -
            (∫ α in a..(a + 1), F α)).re := by rw [Complex.sub_re]; ring
      rw [heq]; exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)
    have hre_split : (∫ α in a..(a + 1), F α).re =
        (∫ α in majorUnion Q N, F α).re + (∫ α in minorSet Q N, F α).re := by
      rw [hsplit_int, Complex.add_re]
    have hCtot_sum :
        C₁ * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) +
        C_m * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) +
        960 * K9 * (P : ℝ) ^ ((29999 : ℝ) / 10000) =
        C_tot * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by dsimp only [C_tot]; ring
    linarith only [hmaj, hmin, htrans, herr_maj, herr_min, herr_trans, hdom,
      hre_min, hre_trans, hre_split, hCtot_sum]
  -- Identify `Re(∫ S_prime^5 e(-N α))` with the `wPrime` representation sum over `Icc 1 P`
  have hrep_eq : (∫ α in a..(a + 1), S_prime P α ^ 5 * ePhase (-(N : ℝ) * α)).re =
      ∑ p₁ ∈ Icc 1 P, ∑ p₂ ∈ Icc 1 P, ∑ p₃ ∈ Icc 1 P, ∑ p₄ ∈ Icc 1 P, ∑ p₅ ∈ Icc 1 P,
        if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
          wPrime p₁ * wPrime p₂ * wPrime p₃ * wPrime p₄ * wPrime p₅
        else 0 := by
    rw [integral_S_prime_five_eq_rep P N a]
    simp only [Complex.re_sum]
    have hfilt : (Icc 5 P).filter Nat.Prime = (Icc 1 P).filter (fun p => 5 ≤ p ∧ p.Prime) := by
      ext p; simp only [mem_filter, mem_Icc]
      exact ⟨fun ⟨⟨h5, hle⟩, hp⟩ => ⟨⟨by omega, hle⟩, h5, hp⟩,
        fun ⟨⟨_, hle⟩, h5, hp⟩ => ⟨⟨h5, hle⟩, hp⟩⟩
    rw [hfilt]
    have hstep : ∀ (g : ℕ → ℝ),
        (∑ p ∈ (Icc 1 P).filter (fun p => 5 ≤ p ∧ p.Prime), Real.log (p : ℝ) * g p) =
        ∑ p ∈ Icc 1 P, wPrime p * g p := by
      intro g
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold wPrime; split_ifs <;> ring
    have hrew5 : ∀ p₁ p₂ p₃ p₄ p₅ : ℕ,
        (if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
          ((Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ : ℝ) : ℂ) else 0).re =
        if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
          Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ else 0 := by
      intro p₁ p₂ p₃ p₄ p₅; split_ifs <;> simp only [Complex.ofReal_re, Complex.zero_re]
    simp_rw [hrew5]
    -- Peel all 5 filters using `wPrime`
    let Fset := (Icc 1 P).filter (fun p => 5 ≤ p ∧ p.Prime)
    have hpeel : ∀ (S : Finset ℕ) (f : ℕ → ℝ),
        (∀ p ∈ S, ¬ (5 ≤ p ∧ p.Prime) → f p = 0) →
        ∑ p ∈ S.filter (fun p => 5 ≤ p ∧ p.Prime), f p = ∑ p ∈ S, f p := by
      intro S f hf
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases h : 5 ≤ p ∧ p.Prime
      · rw [ite_eq_left h]
      · rw [ite_eq_right h, hf p hp h]
    calc ∑ p₁ ∈ Fset, ∑ p₂ ∈ Fset, ∑ p₃ ∈ Fset, ∑ p₄ ∈ Fset, ∑ p₅ ∈ Fset,
          (if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
            Real.log p₁ * Real.log p₂ * Real.log p₃ * Real.log p₄ * Real.log p₅ else 0)
        = ∑ p₁ ∈ Fset, ∑ p₂ ∈ Fset, ∑ p₃ ∈ Fset, ∑ p₄ ∈ Fset, ∑ p₅ ∈ Fset,
          (if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
            wPrime p₁ * wPrime p₂ * wPrime p₃ * wPrime p₄ * wPrime p₅ else 0) := by
          refine Finset.sum_congr rfl fun p₁ h1 => Finset.sum_congr rfl fun p₂ h2 =>
            Finset.sum_congr rfl fun p₃ h3 => Finset.sum_congr rfl fun p₄ h4 =>
              Finset.sum_congr rfl fun p₅ h5 => ?_
          unfold wPrime
          rw [ite_eq_left (mem_filter.mp h1).2, ite_eq_left (mem_filter.mp h2).2,
            ite_eq_left (mem_filter.mp h3).2, ite_eq_left (mem_filter.mp h4).2,
            ite_eq_left (mem_filter.mp h5).2]
      _ = ∑ p₁ ∈ Icc 1 P, ∑ p₂ ∈ Icc 1 P, ∑ p₃ ∈ Icc 1 P, ∑ p₄ ∈ Icc 1 P, ∑ p₅ ∈ Icc 1 P,
          (if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = N then
            wPrime p₁ * wPrime p₂ * wPrime p₃ * wPrime p₄ * wPrime p₅ else 0) := by
          rw [hpeel _ _ fun p₁ _ h => by
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
            unfold wPrime; rw [ite_eq_right h]; simp]
          refine Finset.sum_congr rfl fun p₁ _ => ?_
          rw [hpeel _ _ fun p₂ _ h => by
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
              Finset.sum_eq_zero fun _ _ => ?_
            unfold wPrime; rw [ite_eq_right h]; simp]
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [hpeel _ _ fun p₃ _ h => by
            refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
            unfold wPrime; rw [ite_eq_right h]; simp]
          refine Finset.sum_congr rfl fun p₃ _ => ?_
          rw [hpeel _ _ fun p₄ _ h => by
            refine Finset.sum_eq_zero fun _ _ => ?_
            unfold wPrime; rw [ite_eq_right h]; simp]
          refine Finset.sum_congr rfl fun p₄ _ => ?_
          rw [hpeel _ _ fun p₅ _ h => by unfold wPrime; rw [ite_eq_right h]; simp]
  exact hre_lb.trans_eq hrep_eq

/-! ## Elementary 5-Factor Hölder Inequality at `p = 19/4` -/

/-- Weighted 5-factor AM-GM with weights `(3/19, 4/19, 4/19, 4/19, 4/19)`. -/
private lemma weighted_amgm_five {x₀ x₁ x₂ x₃ x₄ : ℝ}
    (h0 : 0 ≤ x₀) (h1 : 0 ≤ x₁) (h2 : 0 ≤ x₂) (h3 : 0 ≤ x₃) (h4 : 0 ≤ x₄) :
    x₀ ^ ((3 : ℝ) / 19) * x₁ ^ ((4 : ℝ) / 19) * x₂ ^ ((4 : ℝ) / 19) *
      x₃ ^ ((4 : ℝ) / 19) * x₄ ^ ((4 : ℝ) / 19) ≤
    (3 / 19 : ℝ) * x₀ + (4 / 19 : ℝ) * x₁ + (4 / 19 : ℝ) * x₂ +
      (4 / 19 : ℝ) * x₃ + (4 / 19 : ℝ) * x₄ := by
  by_cases hz : x₀ = 0 ∨ x₁ = 0 ∨ x₂ = 0 ∨ x₃ = 0 ∨ x₄ = 0
  · rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    · simp only [Real.zero_rpow (by norm_num : ((3 : ℝ) / 19) ≠ 0),
        Real.zero_rpow (by norm_num : ((4 : ℝ) / 19) ≠ 0), zero_mul, mul_zero]
      positivity
  · push_neg at hz
    obtain ⟨h0ne, h1ne, h2ne, h3ne, h4ne⟩ := hz
    have h0p : 0 < x₀ := lt_of_le_of_ne h0 (Ne.symm h0ne)
    have h1p : 0 < x₁ := lt_of_le_of_ne h1 (Ne.symm h1ne)
    have h2p : 0 < x₂ := lt_of_le_of_ne h2 (Ne.symm h2ne)
    have h3p : 0 < x₃ := lt_of_le_of_ne h3 (Ne.symm h3ne)
    have h4p : 0 < x₄ := lt_of_le_of_ne h4 (Ne.symm h4ne)
    set S : ℝ := (3 / 19 : ℝ) * x₀ + (4 / 19 : ℝ) * x₁ + (4 / 19 : ℝ) * x₂ +
      (4 / 19 : ℝ) * x₃ + (4 / 19 : ℝ) * x₄
    have hS : 0 < S := by dsimp only [S]; positivity
    have hl0 := Real.log_le_sub_one_of_pos (div_pos h0p hS)
    have hl1 := Real.log_le_sub_one_of_pos (div_pos h1p hS)
    have hl2 := Real.log_le_sub_one_of_pos (div_pos h2p hS)
    have hl3 := Real.log_le_sub_one_of_pos (div_pos h3p hS)
    have hl4 := Real.log_le_sub_one_of_pos (div_pos h4p hS)
    have hsum_log : (3 / 19 : ℝ) * Real.log (x₀ / S) + (4 / 19 : ℝ) * Real.log (x₁ / S) +
        (4 / 19 : ℝ) * Real.log (x₂ / S) + (4 / 19 : ℝ) * Real.log (x₃ / S) +
        (4 / 19 : ℝ) * Real.log (x₄ / S) ≤ 0 := by
      have hS_div : (3 / 19 : ℝ) * (x₀ / S) + (4 / 19 : ℝ) * (x₁ / S) +
          (4 / 19 : ℝ) * (x₂ / S) + (4 / 19 : ℝ) * (x₃ / S) + (4 / 19 : ℝ) * (x₄ / S) = 1 := by
        have : (3 / 19 : ℝ) * (x₀ / S) + (4 / 19 : ℝ) * (x₁ / S) +
            (4 / 19 : ℝ) * (x₂ / S) + (4 / 19 : ℝ) * (x₃ / S) + (4 / 19 : ℝ) * (x₄ / S) = S / S := by
          dsimp only [S]; ring
        rw [this, div_self hS.ne']
      linarith
    have hexp := Real.exp_le_exp.mpr hsum_log
    rw [Real.exp_zero, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add] at hexp
    have heq : ∀ x w : ℝ, 0 < x → Real.exp (w * Real.log (x / S)) = (x / S) ^ w := by
      intro x w hx; rw [Real.rpow_def_of_pos (div_pos hx hS), mul_comm]
    rw [heq x₀ _ h0p, heq x₁ _ h1p, heq x₂ _ h2p, heq x₃ _ h3p, heq x₄ _ h4p] at hexp
    have hdiv : (x₀ / S) ^ ((3 : ℝ) / 19) * (x₁ / S) ^ ((4 : ℝ) / 19) * (x₂ / S) ^ ((4 : ℝ) / 19) *
        (x₃ / S) ^ ((4 : ℝ) / 19) * (x₄ / S) ^ ((4 : ℝ) / 19) =
        (x₀ ^ ((3 : ℝ) / 19) * x₁ ^ ((4 : ℝ) / 19) * x₂ ^ ((4 : ℝ) / 19) *
          x₃ ^ ((4 : ℝ) / 19) * x₄ ^ ((4 : ℝ) / 19)) / S := by
      have hS_prod : S ^ ((3 : ℝ) / 19) * S ^ ((4 : ℝ) / 19) * S ^ ((4 : ℝ) / 19) *
          S ^ ((4 : ℝ) / 19) * S ^ ((4 : ℝ) / 19) = S := by
        rw [← Real.rpow_add hS, ← Real.rpow_add hS, ← Real.rpow_add hS, ← Real.rpow_add hS]
        norm_num
      calc (x₀ / S) ^ ((3 : ℝ) / 19) * (x₁ / S) ^ ((4 : ℝ) / 19) * (x₂ / S) ^ ((4 : ℝ) / 19) *
            (x₃ / S) ^ ((4 : ℝ) / 19) * (x₄ / S) ^ ((4 : ℝ) / 19)
          = (x₀ ^ ((3 : ℝ) / 19) * x₁ ^ ((4 : ℝ) / 19) * x₂ ^ ((4 : ℝ) / 19) *
              x₃ ^ ((4 : ℝ) / 19) * x₄ ^ ((4 : ℝ) / 19)) /
            (S ^ ((3 : ℝ) / 19) * S ^ ((4 : ℝ) / 19) * S ^ ((4 : ℝ) / 19) *
              S ^ ((4 : ℝ) / 19) * S ^ ((4 : ℝ) / 19)) := by
            rw [Real.div_rpow h0 hS.le, Real.div_rpow h1 hS.le, Real.div_rpow h2 hS.le,
              Real.div_rpow h3 hS.le, Real.div_rpow h4 hS.le]; ring
        _ = _ := by rw [hS_prod]
    rw [hdiv, div_le_one hS] at hexp
    exact hexp

/-- Five-factor discrete Hölder inequality on `range M` separating `L^∞^{1/4}` and five `L^{19/4}` norms. -/
private lemma five_factor_holder_19_4 {M : ℕ} (hM : 1 ≤ M)
    (g₀ g₁ g₂ g₃ g₄ : ℕ → ℂ) {Linf A₀ A₁ A₂ A₃ A₄ : ℝ}
    (hLinf_nn : 0 ≤ Linf) (hA0 : 0 ≤ A₀) (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hA3 : 0 ≤ A₃) (hA4 : 0 ≤ A₄)
    (hsup : ∀ r ∈ range M, ‖g₀ r‖ ≤ Linf)
    (h0 : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ ^ ((19 : ℝ) / 4) ≤ A₀)
    (h1 : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₁ r‖ ^ ((19 : ℝ) / 4) ≤ A₁)
    (h2 : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₂ r‖ ^ ((19 : ℝ) / 4) ≤ A₂)
    (h3 : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₃ r‖ ^ ((19 : ℝ) / 4) ≤ A₃)
    (h4 : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₄ r‖ ^ ((19 : ℝ) / 4) ≤ A₄) :
    (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ ≤
      Linf ^ ((1 : ℝ) / 4) * A₀ ^ ((3 : ℝ) / 19) * A₁ ^ ((4 : ℝ) / 19) *
        A₂ ^ ((4 : ℝ) / 19) * A₃ ^ ((4 : ℝ) / 19) * A₄ ^ ((4 : ℝ) / 19) := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  let B₀ : ℝ := (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ ^ ((19 : ℝ) / 4)
  let B₁ : ℝ := (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₁ r‖ ^ ((19 : ℝ) / 4)
  let B₂ : ℝ := (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₂ r‖ ^ ((19 : ℝ) / 4)
  let B₃ : ℝ := (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₃ r‖ ^ ((19 : ℝ) / 4)
  let B₄ : ℝ := (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₄ r‖ ^ ((19 : ℝ) / 4)
  have hB_nn : 0 ≤ B₀ ∧ 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧ 0 ≤ B₄ :=
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
  have hB_le : B₀ ^ ((3 : ℝ) / 19) * B₁ ^ ((4 : ℝ) / 19) * B₂ ^ ((4 : ℝ) / 19) *
      B₃ ^ ((4 : ℝ) / 19) * B₄ ^ ((4 : ℝ) / 19) ≤
      A₀ ^ ((3 : ℝ) / 19) * A₁ ^ ((4 : ℝ) / 19) * A₂ ^ ((4 : ℝ) / 19) *
        A₃ ^ ((4 : ℝ) / 19) * A₄ ^ ((4 : ℝ) / 19) := by
    gcongr
  have hmain : (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ ≤
      Linf ^ ((1 : ℝ) / 4) *
        (B₀ ^ ((3 : ℝ) / 19) * B₁ ^ ((4 : ℝ) / 19) * B₂ ^ ((4 : ℝ) / 19) *
          B₃ ^ ((4 : ℝ) / 19) * B₄ ^ ((4 : ℝ) / 19)) := by
    by_cases hz : B₀ = 0 ∨ B₁ = 0 ∨ B₂ = 0 ∨ B₃ = 0 ∨ B₄ = 0
    · have hall0 : ∀ g : ℕ → ℂ, (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g r‖ ^ ((19 : ℝ) / 4) = 0 →
          ∀ r ∈ range M, ‖g r‖ = 0 := by
        intro g hg r hr
        have hsum0 : ∑ k ∈ range M, ‖g k‖ ^ ((19 : ℝ) / 4) = 0 := by
          have := (mul_eq_zero.mp hg).resolve_left (by positivity : (1 / (M : ℝ)) ≠ 0)
          exact this
        have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).mp hsum0 r hr
        by_contra hne
        have hpos : 0 < ‖g r‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        exact (Real.rpow_pos_of_pos hpos _).ne' hterm0
      have hzero : ∑ r ∈ range M, ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        rcases hz with h | h | h | h | h
        · rw [hall0 g₀ h r hr]; ring
        · rw [hall0 g₁ h r hr]; ring
        · rw [hall0 g₂ h r hr]; ring
        · rw [hall0 g₃ h r hr]; ring
        · rw [hall0 g₄ h r hr]; ring
      rw [hzero, mul_zero]; positivity
    · push_neg at hz
      obtain ⟨h0ne, h1ne, h2ne, h3ne, h4ne⟩ := hz
      have hB0p : 0 < B₀ := lt_of_le_of_ne hB_nn.1 (Ne.symm h0ne)
      have hB1p : 0 < B₁ := lt_of_le_of_ne hB_nn.2.1 (Ne.symm h1ne)
      have hB2p : 0 < B₂ := lt_of_le_of_ne hB_nn.2.2.1 (Ne.symm h2ne)
      have hB3p : 0 < B₃ := lt_of_le_of_ne hB_nn.2.2.2.1 (Ne.symm h3ne)
      have hB4p : 0 < B₄ := lt_of_le_of_ne hB_nn.2.2.2.2 (Ne.symm h4ne)
      set P_B : ℝ := B₀ ^ ((3 : ℝ) / 19) * B₁ ^ ((4 : ℝ) / 19) * B₂ ^ ((4 : ℝ) / 19) *
        B₃ ^ ((4 : ℝ) / 19) * B₄ ^ ((4 : ℝ) / 19)
      have hPB_pos : 0 < P_B := by dsimp only [P_B]; positivity
      have hpt : ∀ r ∈ range M,
          ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ ≤
          Linf ^ ((1 : ℝ) / 4) * P_B *
            ((3 / 19 : ℝ) * (‖g₀ r‖ ^ ((19 : ℝ) / 4) / B₀) +
             (4 / 19 : ℝ) * (‖g₁ r‖ ^ ((19 : ℝ) / 4) / B₁) +
             (4 / 19 : ℝ) * (‖g₂ r‖ ^ ((19 : ℝ) / 4) / B₂) +
             (4 / 19 : ℝ) * (‖g₃ r‖ ^ ((19 : ℝ) / 4) / B₃) +
             (4 / 19 : ℝ) * (‖g₄ r‖ ^ ((19 : ℝ) / 4) / B₄)) := by
        intro r hr
        have h0_split : ‖g₀ r‖ ≤ Linf ^ ((1 : ℝ) / 4) * ‖g₀ r‖ ^ ((3 : ℝ) / 4) := by
          have h1 : ‖g₀ r‖ = ‖g₀ r‖ ^ ((1 : ℝ) / 4) * ‖g₀ r‖ ^ ((3 : ℝ) / 4) := by
            by_cases h0 : ‖g₀ r‖ = 0
            · rw [h0, Real.zero_rpow (by norm_num), zero_mul]
            · rw [← Real.rpow_add (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))]; norm_num
          conv_lhs => rw [h1]
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow (norm_nonneg _) (hsup r hr) (by norm_num)) (by positivity)
        have hpow_34 : ‖g₀ r‖ ^ ((3 : ℝ) / 4) = (‖g₀ r‖ ^ ((19 : ℝ) / 4)) ^ ((3 : ℝ) / 19) := by
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
        have hpow_1 : ∀ z : ℂ, ‖z‖ = (‖z‖ ^ ((19 : ℝ) / 4)) ^ ((4 : ℝ) / 19) := fun z => by
          rw [← Real.rpow_mul (norm_nonneg _)]; norm_num
        have hamgm := weighted_amgm_five
          (div_nonneg (Real.rpow_nonneg (norm_nonneg (g₀ r)) ((19 : ℝ) / 4)) hB0p.le)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg (g₁ r)) ((19 : ℝ) / 4)) hB1p.le)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg (g₂ r)) ((19 : ℝ) / 4)) hB2p.le)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg (g₃ r)) ((19 : ℝ) / 4)) hB3p.le)
          (div_nonneg (Real.rpow_nonneg (norm_nonneg (g₄ r)) ((19 : ℝ) / 4)) hB4p.le)
        have hprod_eq :
            ‖g₀ r‖ ^ ((3 : ℝ) / 4) * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ =
            P_B * ((‖g₀ r‖ ^ ((19 : ℝ) / 4) / B₀) ^ ((3 : ℝ) / 19) *
              (‖g₁ r‖ ^ ((19 : ℝ) / 4) / B₁) ^ ((4 : ℝ) / 19) *
              (‖g₂ r‖ ^ ((19 : ℝ) / 4) / B₂) ^ ((4 : ℝ) / 19) *
              (‖g₃ r‖ ^ ((19 : ℝ) / 4) / B₃) ^ ((4 : ℝ) / 19) *
              (‖g₄ r‖ ^ ((19 : ℝ) / 4) / B₄) ^ ((4 : ℝ) / 19)) := by
          rw [Real.div_rpow (by positivity) hB0p.le, Real.div_rpow (by positivity) hB1p.le,
            Real.div_rpow (by positivity) hB2p.le, Real.div_rpow (by positivity) hB3p.le,
            Real.div_rpow (by positivity) hB4p.le, ← hpow_34, ← hpow_1 (g₁ r),
            ← hpow_1 (g₂ r), ← hpow_1 (g₃ r), ← hpow_1 (g₄ r)]
          dsimp only [P_B]
          field_simp [(Real.rpow_pos_of_pos hB0p _).ne', (Real.rpow_pos_of_pos hB1p _).ne',
            (Real.rpow_pos_of_pos hB2p _).ne', (Real.rpow_pos_of_pos hB3p _).ne',
            (Real.rpow_pos_of_pos hB4p _).ne']
        calc ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖
            ≤ (Linf ^ ((1 : ℝ) / 4) * ‖g₀ r‖ ^ ((3 : ℝ) / 4)) * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ := by
              have hrest : 0 ≤ ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ := by positivity
              have := mul_le_mul_of_nonneg_right h0_split hrest
              linarith
          _ = Linf ^ ((1 : ℝ) / 4) * (‖g₀ r‖ ^ ((3 : ℝ) / 4) * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖) := by ring
          _ = Linf ^ ((1 : ℝ) / 4) * P_B * ((‖g₀ r‖ ^ ((19 : ℝ) / 4) / B₀) ^ ((3 : ℝ) / 19) *
                (‖g₁ r‖ ^ ((19 : ℝ) / 4) / B₁) ^ ((4 : ℝ) / 19) *
                (‖g₂ r‖ ^ ((19 : ℝ) / 4) / B₂) ^ ((4 : ℝ) / 19) *
                (‖g₃ r‖ ^ ((19 : ℝ) / 4) / B₃) ^ ((4 : ℝ) / 19) *
                (‖g₄ r‖ ^ ((19 : ℝ) / 4) / B₄) ^ ((4 : ℝ) / 19)) := by rw [hprod_eq]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hamgm (by positivity)
      have hsum_eq : (1 / (M : ℝ)) * ∑ r ∈ range M,
          ((3 / 19 : ℝ) * (‖g₀ r‖ ^ ((19 : ℝ) / 4) / B₀) +
           (4 / 19 : ℝ) * (‖g₁ r‖ ^ ((19 : ℝ) / 4) / B₁) +
           (4 / 19 : ℝ) * (‖g₂ r‖ ^ ((19 : ℝ) / 4) / B₂) +
           (4 / 19 : ℝ) * (‖g₃ r‖ ^ ((19 : ℝ) / 4) / B₃) +
           (4 / 19 : ℝ) * (‖g₄ r‖ ^ ((19 : ℝ) / 4) / B₄)) = 1 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        have h0' : (1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₀ r‖ ^ ((19 : ℝ) / 4)) / B₀) = 1 := by
          rw [mul_div_assoc']; exact div_self hB0p.ne'
        have h1' : (1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₁ r‖ ^ ((19 : ℝ) / 4)) / B₁) = 1 := by
          rw [mul_div_assoc']; exact div_self hB1p.ne'
        have h2' : (1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₂ r‖ ^ ((19 : ℝ) / 4)) / B₂) = 1 := by
          rw [mul_div_assoc']; exact div_self hB2p.ne'
        have h3' : (1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₃ r‖ ^ ((19 : ℝ) / 4)) / B₃) = 1 := by
          rw [mul_div_assoc']; exact div_self hB3p.ne'
        have h4' : (1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₄ r‖ ^ ((19 : ℝ) / 4)) / B₄) = 1 := by
          rw [mul_div_assoc']; exact div_self hB4p.ne'
        have hdist : (1 / (M : ℝ)) *
            ((3 / 19 : ℝ) * ((∑ r ∈ range M, ‖g₀ r‖ ^ ((19 : ℝ) / 4)) / B₀) +
             (4 / 19 : ℝ) * ((∑ r ∈ range M, ‖g₁ r‖ ^ ((19 : ℝ) / 4)) / B₁) +
             (4 / 19 : ℝ) * ((∑ r ∈ range M, ‖g₂ r‖ ^ ((19 : ℝ) / 4)) / B₂) +
             (4 / 19 : ℝ) * ((∑ r ∈ range M, ‖g₃ r‖ ^ ((19 : ℝ) / 4)) / B₃) +
             (4 / 19 : ℝ) * ((∑ r ∈ range M, ‖g₄ r‖ ^ ((19 : ℝ) / 4)) / B₄)) =
            (3 / 19 : ℝ) * ((1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₀ r‖ ^ ((19 : ℝ) / 4)) / B₀)) +
            (4 / 19 : ℝ) * ((1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₁ r‖ ^ ((19 : ℝ) / 4)) / B₁)) +
            (4 / 19 : ℝ) * ((1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₂ r‖ ^ ((19 : ℝ) / 4)) / B₂)) +
            (4 / 19 : ℝ) * ((1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₃ r‖ ^ ((19 : ℝ) / 4)) / B₃)) +
            (4 / 19 : ℝ) * ((1 / (M : ℝ)) * ((∑ r ∈ range M, ‖g₄ r‖ ^ ((19 : ℝ) / 4)) / B₄)) := by ring
        rw [hdist, h0', h1', h2', h3', h4']; norm_num
      let term : ℕ → ℝ := fun r =>
        (3 / 19 : ℝ) * (‖g₀ r‖ ^ ((19 : ℝ) / 4) / B₀) +
        (4 / 19 : ℝ) * (‖g₁ r‖ ^ ((19 : ℝ) / 4) / B₁) +
        (4 / 19 : ℝ) * (‖g₂ r‖ ^ ((19 : ℝ) / 4) / B₂) +
        (4 / 19 : ℝ) * (‖g₃ r‖ ^ ((19 : ℝ) / 4) / B₃) +
        (4 / 19 : ℝ) * (‖g₄ r‖ ^ ((19 : ℝ) / 4) / B₄)
      calc (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖
          ≤ (1 / (M : ℝ)) * ∑ r ∈ range M, Linf ^ ((1 : ℝ) / 4) * P_B * term r :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
        _ = (Linf ^ ((1 : ℝ) / 4) * P_B) * ((1 / (M : ℝ)) * ∑ r ∈ range M, term r) := by
            rw [← Finset.mul_sum]; ring
        _ = Linf ^ ((1 : ℝ) / 4) * P_B := by rw [hsum_eq, mul_one]
  exact hmain.trans ((mul_le_mul_of_nonneg_left hB_le (by positivity)).trans_eq (by ring))

/-! ## `L^{19/4}` Restriction for `D_ps` and Log Absorption -/

private lemma D_ps_restriction_19_4 {γ : ℝ} (hγ_lo : (28 : ℝ) / 29 < γ) (hγ_hi : γ < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P M : ℕ), 1 ≤ P → 2 * P ^ 2 < M →
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖D_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) ≤
        C * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + ε) := by
  obtain ⟨C₁, hC1, hF⟩ := F_ps_restriction_19_4 hγ_lo hγ_hi hε
  obtain ⟨C₂, hC2, hS⟩ := S_hua_restriction_19_4 hε
  refine ⟨32 * (C₁ + C₂), by positivity, fun P M hP hM => ?_⟩
  have hpt : ∀ r ∈ range M,
      ‖D_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) ≤
      32 * (‖F_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) +
            ‖S_hua P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4)) := by
    intro r _
    set a : ℝ := ‖F_ps γ P ((r : ℝ) / (M : ℝ))‖
    set b : ℝ := ‖S_hua P ((r : ℝ) / (M : ℝ))‖
    have htri : ‖D_ps γ P ((r : ℝ) / (M : ℝ))‖ ≤ 2 * max a b := by
      have h1 : ‖D_ps γ P ((r : ℝ) / (M : ℝ))‖ ≤ a + b := norm_sub_le _ _
      linarith [le_max_left a b, le_max_right a b]
    have h2p : (2 : ℝ) ^ ((19 : ℝ) / 4) ≤ 32 := by
      calc (2 : ℝ) ^ ((19 : ℝ) / 4) ≤ (2 : ℝ) ^ (5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 32 := by norm_num
    have hmax_le : (max a b) ^ ((19 : ℝ) / 4) ≤ a ^ ((19 : ℝ) / 4) + b ^ ((19 : ℝ) / 4) := by
      rcases le_total a b with hab | hba
      · rw [max_eq_right hab]; linarith [Real.rpow_nonneg (norm_nonneg (F_ps γ P ((r : ℝ) / (M : ℝ)))) ((19 : ℝ) / 4)]
      · rw [max_eq_left hba]; linarith [Real.rpow_nonneg (norm_nonneg (S_hua P ((r : ℝ) / (M : ℝ)))) ((19 : ℝ) / 4)]
    calc ‖D_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4)
        ≤ (2 * max a b) ^ ((19 : ℝ) / 4) := Real.rpow_le_rpow (norm_nonneg _) htri (by norm_num)
      _ = (2 : ℝ) ^ ((19 : ℝ) / 4) * (max a b) ^ ((19 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (le_trans (norm_nonneg _) (le_max_left a b))
      _ ≤ 32 * (a ^ ((19 : ℝ) / 4) + b ^ ((19 : ℝ) / 4)) :=
          mul_le_mul h2p hmax_le (by positivity) (by norm_num)
  have hF_bd := hF P M hP hM
  have hS_bd := hS P M hP hM
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  calc (1 / (M : ℝ)) * ∑ r ∈ range M, ‖D_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4)
      ≤ (1 / (M : ℝ)) * ∑ r ∈ range M, 32 * (‖F_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) +
          ‖S_hua P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpt) (by positivity)
    _ = 32 * ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖F_ps γ P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4) +
          (1 / (M : ℝ)) * ∑ r ∈ range M, ‖S_hua P ((r : ℝ) / (M : ℝ))‖ ^ ((19 : ℝ) / 4)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]; ring
    _ ≤ 32 * (C₁ * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + ε) +
          C₂ * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + ε)) :=
        mul_le_mul_of_nonneg_left (add_le_add hF_bd hS_bd) (by norm_num)
    _ = _ := by ring

private lemma absorb_log_19_4 {P : ℕ} (hP : 1 ≤ P) :
    (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + (1 : ℝ) / 10000) ≤
      (100001 : ℝ) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((275015 : ℝ) / 100000) := by
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hl := log_plus_one_le_rpow_eps (ε := (1 : ℝ) / 100000) (by norm_num) hP
  have h100001 : (1 : ℝ) / ((1 : ℝ) / 100000) + 1 = 100001 := by norm_num
  rw [h100001] at hl
  have hlpow : (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) ≤
      (100001 : ℝ) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((19 : ℝ) / 400000) := by
    calc (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4)
        ≤ (100001 * (P : ℝ) ^ ((1 : ℝ) / 100000)) ^ ((19 : ℝ) / 4) :=
          Real.rpow_le_rpow (by linarith [Real.log_nonneg hP_ge1]) hl (by norm_num)
      _ = (100001 : ℝ) ^ ((19 : ℝ) / 4) * ((P : ℝ) ^ ((1 : ℝ) / 100000)) ^ ((19 : ℝ) / 4) :=
          Real.mul_rpow (by norm_num) (by positivity)
      _ = (100001 : ℝ) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((19 : ℝ) / 400000) := by
          rw [← Real.rpow_mul hP_pos.le]; norm_num
  calc _ ≤ ((100001 : ℝ) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((19 : ℝ) / 400000)) *
            (P : ℝ) ^ ((11 : ℝ) / 4 + (1 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right hlpow (by positivity)
    _ = (100001 : ℝ) ^ ((19 : ℝ) / 4) *
          ((P : ℝ) ^ ((19 : ℝ) / 400000) * (P : ℝ) ^ ((11 : ℝ) / 4 + (1 : ℝ) / 10000)) := by ring
    _ ≤ (100001 : ℝ) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((275015 : ℝ) / 100000) := by
          rw [← Real.rpow_add hP_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)

/-! ## Main Theorem Assembly -/

theorem proof_from_grh
    (hGRH : ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2) :
    ∀ γ₁ γ₂ γ₃ γ₄ γ₅ : ℝ,
      (28 : ℝ) / 29 < γ₁ → γ₁ < 1 →
      (28 : ℝ) / 29 < γ₂ → γ₂ < 1 →
      (28 : ℝ) / 29 < γ₃ → γ₃ < 1 →
      (28 : ℝ) / 29 < γ₄ → γ₄ < 1 →
      (28 : ℝ) / 29 < γ₅ → γ₅ < 1 →
        ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → n % 24 = 5 →
          ∃ m₁ m₂ m₃ m₄ m₅ : ℕ,
            1 ≤ m₁ ∧ 1 ≤ m₂ ∧ 1 ≤ m₃ ∧ 1 ≤ m₄ ∧ 1 ≤ m₅ ∧
            (⌊(m₁ : ℝ) ^ (1 / γ₁)⌋₊).Prime ∧
            (⌊(m₂ : ℝ) ^ (1 / γ₂)⌋₊).Prime ∧
            (⌊(m₃ : ℝ) ^ (1 / γ₃)⌋₊).Prime ∧
            (⌊(m₄ : ℝ) ^ (1 / γ₄)⌋₊).Prime ∧
            (⌊(m₅ : ℝ) ^ (1 / γ₅)⌋₊).Prime ∧
            n = (⌊(m₁ : ℝ) ^ (1 / γ₁)⌋₊) ^ 2 + (⌊(m₂ : ℝ) ^ (1 / γ₂)⌋₊) ^ 2 +
                (⌊(m₃ : ℝ) ^ (1 / γ₃)⌋₊) ^ 2 + (⌊(m₄ : ℝ) ^ (1 / γ₄)⌋₊) ^ 2 +
                (⌊(m₅ : ℝ) ^ (1 / γ₅)⌋₊) ^ 2 := by
  intro γ₁ γ₂ γ₃ γ₄ γ₅ h1lo h1hi h2lo h2hi h3lo h3hi h4lo h4hi h5lo h5hi
  obtain ⟨c₀, hc0_pos, N₁, hhua⟩ := hua_rep_lower_bound hGRH
  -- Supremum discrepancy bounds
  obtain ⟨I₁, hI1, hsup1⟩ := D_ps_sup_bound h1lo h1hi
  obtain ⟨I₂, hI2, hsup2⟩ := D_ps_sup_bound h2lo h2hi
  obtain ⟨I₃, hI3, hsup3⟩ := D_ps_sup_bound h3lo h3hi
  obtain ⟨I₄, hI4, hsup4⟩ := D_ps_sup_bound h4lo h4hi
  obtain ⟨I₅, hI5, hsup5⟩ := D_ps_sup_bound h5lo h5hi
  -- `L^{19/4}` restriction bounds at `ε = 1 / 10000`
  obtain ⟨RF₁, hRF1, hresF1⟩ := F_ps_restriction_19_4 h1lo h1hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RF₂, hRF2, hresF2⟩ := F_ps_restriction_19_4 h2lo h2hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RF₃, hRF3, hresF3⟩ := F_ps_restriction_19_4 h3lo h3hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RF₄, hRF4, hresF4⟩ := F_ps_restriction_19_4 h4lo h4hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RD₁, hRD1, hresD1⟩ := D_ps_restriction_19_4 h1lo h1hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RD₂, hRD2, hresD2⟩ := D_ps_restriction_19_4 h2lo h2hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RD₃, hRD3, hresD3⟩ := D_ps_restriction_19_4 h3lo h3hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RD₄, hRD4, hresD4⟩ := D_ps_restriction_19_4 h4lo h4hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RD₅, hRD5, hresD5⟩ := D_ps_restriction_19_4 h5lo h5hi (ε := (1 : ℝ) / 10000) (by norm_num)
  obtain ⟨RS, hRS, hresS⟩ := S_hua_restriction_19_4 (ε := (1 : ℝ) / 10000) (by norm_num)
  -- Uniform envelope constants
  let I_max : ℝ := max (max (max I₁ I₂) (max I₃ I₄)) I₅
  let K_log : ℝ := (100001 : ℝ) ^ ((19 : ℝ) / 4)
  let R_max : ℝ := max (max (max (max RF₁ RF₂) (max RF₃ RF₄)) RS)
    (max (max (max RD₁ RD₂) (max RD₃ RD₄)) RD₅) * K_log
  have hImax_pos : 0 < I_max := lt_of_lt_of_le hI5 (le_max_right _ _)
  have hRmax_pos : 0 < R_max := by
    have : 0 < RS := hRS
    have h1 : RS ≤ max (max (max (max RF₁ RF₂) (max RF₃ RF₄)) RS)
        (max (max (max RD₁ RD₂) (max RD₃ RD₄)) RD₅) :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have h2 : 0 < K_log := by dsimp only [K_log]; positivity
    exact mul_pos (lt_of_lt_of_le hRS h1) h2
  let C_err : ℝ := 5 * I_max ^ ((1 : ℝ) / 4) * R_max
  have hCerr_pos : 0 < C_err := by dsimp only [C_err]; positivity
  let B : ℝ := max 1 (C_err / c₀ + 1)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let P_star : ℕ := max 10 (Nat.ceil (B ^ (10000 : ℝ)) + 1)
  refine ⟨max N₁ (P_star ^ 2), fun n hn hn24 => ?_⟩
  set P : ℕ := Nat.sqrt n
  set M : ℕ := 5 * P ^ 2 + 1
  have hP_ge_star : P_star ≤ P :=
    Nat.le_sqrt.mpr (by simpa [P, sq] using (le_max_right N₁ (P_star ^ 2)).trans hn)
  have hP1 : 1 ≤ P := le_trans (by norm_num : 1 ≤ 10) ((le_max_left _ _).trans hP_ge_star)
  have hP_pos : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
  have hP_ge1 : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hM_2P2 : 2 * P ^ 2 < M := by dsimp only [M]; nlinarith [show 1 ≤ P ^ 2 by nlinarith]
  have hM_5P2 : 5 * P ^ 2 < M := by dsimp only [M]; omega
  have hn_lt_M : n < M := by
    have h1 : n < (P + 1) ^ 2 := by simpa [P, sq] using Nat.lt_succ_sqrt n
    have h2 : (P + 1) ^ 2 ≤ 5 * P ^ 2 := by nlinarith
    dsimp only [M]; omega
  -- Helper: every `F_ps γ_i`, `S_hua`, `D_ps γ_i` has `L^{19/4}` average ≤ `R_max * P^(275015/100000)`
  have hL19 : ∀ (G : ℕ → ℂ) (C_g : ℝ),
      C_g * K_log ≤ R_max →
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖G r‖ ^ ((19 : ℝ) / 4) ≤
        C_g * (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + (1 : ℝ) / 10000) →
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖G r‖ ^ ((19 : ℝ) / 4) ≤
        R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000) := by
    intro G C_g hCg hG
    have habs := absorb_log_19_4 hP1
    have hC_nn : 0 ≤ C_g := by
      have : 0 ≤ (1 / (M : ℝ)) * ∑ r ∈ range M, ‖G r‖ ^ ((19 : ℝ) / 4) := by positivity
      have hpos : 0 < (Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + (1 : ℝ) / 10000) := by
        have : 0 ≤ Real.log (P : ℝ) := Real.log_nonneg hP_ge1
        positivity
      nlinarith
    calc _ ≤ C_g * ((Real.log (P : ℝ) + 1) ^ ((19 : ℝ) / 4) * (P : ℝ) ^ ((11 : ℝ) / 4 + (1 : ℝ) / 10000)) :=
          hG.trans_eq (by ring)
      _ ≤ C_g * (K_log * (P : ℝ) ^ ((275015 : ℝ) / 100000)) :=
          mul_le_mul_of_nonneg_left habs hC_nn
      _ = (C_g * K_log) * (P : ℝ) ^ ((275015 : ℝ) / 100000) := by ring
      _ ≤ R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000) :=
          mul_le_mul_of_nonneg_right hCg (by positivity)
  have hKlog_nn : 0 ≤ K_log := by dsimp only [K_log]; positivity
  -- Collect the 10 `L^{19/4}` bounds and 5 `L^∞` bounds on `range M`
  let f1 : ℕ → ℂ := fun r => F_ps γ₁ P ((r : ℝ) / (M : ℝ))
  let f2 : ℕ → ℂ := fun r => F_ps γ₂ P ((r : ℝ) / (M : ℝ))
  let f3 : ℕ → ℂ := fun r => F_ps γ₃ P ((r : ℝ) / (M : ℝ))
  let f4 : ℕ → ℂ := fun r => F_ps γ₄ P ((r : ℝ) / (M : ℝ))
  let f5 : ℕ → ℂ := fun r => F_ps γ₅ P ((r : ℝ) / (M : ℝ))
  let s : ℕ → ℂ := fun r => S_hua P ((r : ℝ) / (M : ℝ))
  let d1 : ℕ → ℂ := fun r => D_ps γ₁ P ((r : ℝ) / (M : ℝ))
  let d2 : ℕ → ℂ := fun r => D_ps γ₂ P ((r : ℝ) / (M : ℝ))
  let d3 : ℕ → ℂ := fun r => D_ps γ₃ P ((r : ℝ) / (M : ℝ))
  let d4 : ℕ → ℂ := fun r => D_ps γ₄ P ((r : ℝ) / (M : ℝ))
  let d5 : ℕ → ℂ := fun r => D_ps γ₅ P ((r : ℝ) / (M : ℝ))
  have hf1_19 := hL19 f1 RF₁ (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) hKlog_nn) (hresF1 P M hP1 hM_2P2)
  have hf2_19 := hL19 f2 RF₂ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_left _ _)) hKlog_nn) (hresF2 P M hP1 hM_2P2)
  have hf3_19 := hL19 f3 RF₃ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) hKlog_nn) (hresF3 P M hP1 hM_2P2)
  have hf4_19 := hL19 f4 RF₄ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_left _ _)) hKlog_nn) (hresF4 P M hP1 hM_2P2)
  have hs_19 := hL19 s RS (mul_le_mul_of_nonneg_right (by exact le_trans (le_max_right _ _) (le_max_left _ _)) hKlog_nn) (hresS P M hP1 hM_2P2)
  have hd1_19 := hL19 d1 RD₁ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) hKlog_nn) (hresD1 P M hP1 hM_2P2)
  have hd2_19 := hL19 d2 RD₂ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (le_max_right _ _)) hKlog_nn) (hresD2 P M hP1 hM_2P2)
  have hd3_19 := hL19 d3 RD₃ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)) hKlog_nn) (hresD3 P M hP1 hM_2P2)
  have hd4_19 := hL19 d4 RD₄ (mul_le_mul_of_nonneg_right (by exact le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (le_max_right _ _)) hKlog_nn) (hresD4 P M hP1 hM_2P2)
  have hd5_19 := hL19 d5 RD₅ (mul_le_mul_of_nonneg_right (by exact le_trans (le_max_right _ _) (le_max_right _ _)) hKlog_nn) (hresD5 P M hP1 hM_2P2)
  have hd1_sup : ∀ r ∈ range M, ‖d1 r‖ ≤ I_max * (P : ℝ) ^ ((999 : ℝ) / 1000) := fun r _ =>
    (hsup1 P hP1 _).trans (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) (by positivity))
  have hd2_sup : ∀ r ∈ range M, ‖d2 r‖ ≤ I_max * (P : ℝ) ^ ((999 : ℝ) / 1000) := fun r _ =>
    (hsup2 P hP1 _).trans (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) (by positivity))
  have hd3_sup : ∀ r ∈ range M, ‖d3 r‖ ≤ I_max * (P : ℝ) ^ ((999 : ℝ) / 1000) := fun r _ =>
    (hsup3 P hP1 _).trans (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) (by positivity))
  have hd4_sup : ∀ r ∈ range M, ‖d4 r‖ ≤ I_max * (P : ℝ) ^ ((999 : ℝ) / 1000) := fun r _ =>
    (hsup4 P hP1 _).trans (mul_le_mul_of_nonneg_right (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) (by positivity))
  have hd5_sup : ∀ r ∈ range M, ‖d5 r‖ ≤ I_max * (P : ℝ) ^ ((999 : ℝ) / 1000) := fun r _ =>
    (hsup5 P hP1 _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  -- Common bound on each of the 5 telescoping terms via `five_factor_holder_19_4`
  have hterm_bd : ∀ g₀ g₁ g₂ g₃ g₄ : ℕ → ℂ,
      (∀ r ∈ range M, ‖g₀ r‖ ≤ I_max * (P : ℝ) ^ ((999 : ℝ) / 1000)) →
      ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ ^ ((19 : ℝ) / 4) ≤ R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000)) →
      ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₁ r‖ ^ ((19 : ℝ) / 4) ≤ R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000)) →
      ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₂ r‖ ^ ((19 : ℝ) / 4) ≤ R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000)) →
      ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₃ r‖ ^ ((19 : ℝ) / 4) ≤ R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000)) →
      ((1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₄ r‖ ^ ((19 : ℝ) / 4) ≤ R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000)) →
      (1 / (M : ℝ)) * ∑ r ∈ range M, ‖g₀ r‖ * ‖g₁ r‖ * ‖g₂ r‖ * ‖g₃ r‖ * ‖g₄ r‖ ≤
        I_max ^ ((1 : ℝ) / 4) * R_max * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    intro g₀ g₁ g₂ g₃ g₄ hsup h0 h1 h2 h3 h4
    set A : ℝ := R_max * (P : ℝ) ^ ((275015 : ℝ) / 100000)
    have hA_pos : 0 < A := by dsimp only [A]; positivity
    have hh := five_factor_holder_19_4 hM1 g₀ g₁ g₂ g₃ g₄ (by positivity) hA_pos.le hA_pos.le
      hA_pos.le hA_pos.le hA_pos.le hsup h0 h1 h2 h3 h4
    have hA_prod : A ^ ((3 : ℝ) / 19) * A ^ ((4 : ℝ) / 19) * A ^ ((4 : ℝ) / 19) *
        A ^ ((4 : ℝ) / 19) * A ^ ((4 : ℝ) / 19) = A := by
      rw [← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos, ← Real.rpow_add hA_pos]
      norm_num
    have hI_pow : (I_max * (P : ℝ) ^ ((999 : ℝ) / 1000)) ^ ((1 : ℝ) / 4) =
        I_max ^ ((1 : ℝ) / 4) * (P : ℝ) ^ ((999 : ℝ) / 4000) := by
      rw [Real.mul_rpow hImax_pos.le (by positivity), ← Real.rpow_mul hP_pos.le]; norm_num
    calc _ ≤ (I_max * (P : ℝ) ^ ((999 : ℝ) / 1000)) ^ ((1 : ℝ) / 4) *
              (A ^ ((3 : ℝ) / 19) * A ^ ((4 : ℝ) / 19) * A ^ ((4 : ℝ) / 19) *
                A ^ ((4 : ℝ) / 19) * A ^ ((4 : ℝ) / 19)) := hh.trans_eq (by ring)
      _ = I_max ^ ((1 : ℝ) / 4) * R_max *
            ((P : ℝ) ^ ((999 : ℝ) / 4000) * (P : ℝ) ^ ((275015 : ℝ) / 100000)) := by
          rw [hA_prod, hI_pow]; dsimp only [A]; ring
      _ ≤ I_max ^ ((1 : ℝ) / 4) * R_max * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
          rw [← Real.rpow_add hP_pos]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)) (by positivity)
  -- Compare `R_PS(n)` and `R_Hua(n)` via `discrete_rep_five` and telescoping
  let R_PS : ℝ := ∑ p₁ ∈ Icc 1 P, ∑ p₂ ∈ Icc 1 P, ∑ p₃ ∈ Icc 1 P, ∑ p₄ ∈ Icc 1 P, ∑ p₅ ∈ Icc 1 P,
    if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = n then
      wPS γ₁ p₁ * wPS γ₂ p₂ * wPS γ₃ p₃ * wPS γ₄ p₄ * wPS γ₅ p₅ else 0
  let R_Hua : ℝ := ∑ p₁ ∈ Icc 1 P, ∑ p₂ ∈ Icc 1 P, ∑ p₃ ∈ Icc 1 P, ∑ p₄ ∈ Icc 1 P, ∑ p₅ ∈ Icc 1 P,
    if p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = n then
      wPrime p₁ * wPrime p₂ * wPrime p₃ * wPrime p₄ * wPrime p₅ else 0
  have hrep_PS : (R_PS : ℂ) = ((M : ℂ)⁻¹) * ∑ r ∈ range M,
      f1 r * f2 r * f3 r * f4 r * f5 r * ePhase (-(n : ℝ) * ((r : ℝ) / (M : ℝ))) := by
    have h := discrete_rep_five (wPS γ₁) (wPS γ₂) (wPS γ₃) (wPS γ₄) (wPS γ₅) P M n hM_5P2 hn_lt_M
    dsimp only [f1, f2, f3, f4, f5, F_ps]
    rw [h]; dsimp only [R_PS]
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₄ _ =>
        Finset.sum_congr rfl fun p₅ _ => by split_ifs <;> simp only [Complex.ofReal_zero]
  have hrep_Hua : (R_Hua : ℂ) = ((M : ℂ)⁻¹) * ∑ r ∈ range M,
      s r * s r * s r * s r * s r * ePhase (-(n : ℝ) * ((r : ℝ) / (M : ℝ))) := by
    have h := discrete_rep_five wPrime wPrime wPrime wPrime wPrime P M n hM_5P2 hn_lt_M
    dsimp only [s, S_hua]
    rw [h]; dsimp only [R_Hua]
    simp only [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ =>
      Finset.sum_congr rfl fun p₃ _ => Finset.sum_congr rfl fun p₄ _ =>
        Finset.sum_congr rfl fun p₅ _ => by split_ifs <;> simp only [Complex.ofReal_zero]
  have hdiff_le : |R_PS - R_Hua| ≤ C_err * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by
    have hC_diff : ((R_PS - R_Hua : ℝ) : ℂ) = ((M : ℂ)⁻¹) * ∑ r ∈ range M,
        (f1 r * f2 r * f3 r * f4 r * f5 r - s r * s r * s r * s r * s r) *
          ePhase (-(n : ℝ) * ((r : ℝ) / (M : ℝ))) := by
      rw [Complex.ofReal_sub, hrep_PS, hrep_Hua, ← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg ((M : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun r _ => by ring)
    have hnorm := congrArg norm hC_diff
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_inv, Complex.norm_natCast, ← one_div] at hnorm
    rw [hnorm]
    have htele : ∀ r : ℕ,
        ‖(f1 r * f2 r * f3 r * f4 r * f5 r - s r * s r * s r * s r * s r) *
          ePhase (-(n : ℝ) * ((r : ℝ) / (M : ℝ)))‖ ≤
        ‖d1 r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ +
        ‖d2 r‖ * ‖f1 r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ +
        ‖d3 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖s r‖ * ‖s r‖ +
        ‖d4 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖f3 r‖ * ‖s r‖ +
        ‖d5 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖f3 r‖ * ‖f4 r‖ := by
      intro r
      rw [norm_mul, norm_ePhase, mul_one]
      have halg : f1 r * f2 r * f3 r * f4 r * f5 r - s r * s r * s r * s r * s r =
          d1 r * s r * s r * s r * s r +
          d2 r * f1 r * s r * s r * s r +
          d3 r * f1 r * f2 r * s r * s r +
          d4 r * f1 r * f2 r * f3 r * s r +
          d5 r * f1 r * f2 r * f3 r * f4 r := by
        dsimp only [d1, d2, d3, d4, d5, f1, f2, f3, f4, f5, s, D_ps]; ring
      rw [halg]
      have htri5 : ∀ a b c d e : ℂ, ‖a + b + c + d + e‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ + ‖e‖ := by
        intro a b c d e
        linarith only [norm_add_le (a + b + c + d) e, norm_add_le (a + b + c) d,
          norm_add_le (a + b) c, norm_add_le a b]
      refine (htri5 _ _ _ _ _).trans_eq ?_
      simp only [norm_mul]
    have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have h1 := hterm_bd d1 s s s s hd1_sup hd1_19 hs_19 hs_19 hs_19 hs_19
    have h2 := hterm_bd d2 f1 s s s hd2_sup hd2_19 hf1_19 hs_19 hs_19 hs_19
    have h3 := hterm_bd d3 f1 f2 s s hd3_sup hd3_19 hf1_19 hf2_19 hs_19 hs_19
    have h4 := hterm_bd d4 f1 f2 f3 s hd4_sup hd4_19 hf1_19 hf2_19 hf3_19 hs_19
    have h5 := hterm_bd d5 f1 f2 f3 f4 hd5_sup hd5_19 hf1_19 hf2_19 hf3_19 hf4_19
    calc (1 / (M : ℝ)) * ‖∑ r ∈ range M, _‖
        ≤ (1 / (M : ℝ)) * ∑ r ∈ range M,
            (‖d1 r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ +
             ‖d2 r‖ * ‖f1 r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ +
             ‖d3 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖s r‖ * ‖s r‖ +
             ‖d4 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖f3 r‖ * ‖s r‖ +
             ‖d5 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖f3 r‖ * ‖f4 r‖) :=
          mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => htele r))
            (by positivity)
      _ = (1 / (M : ℝ)) * ∑ r ∈ range M, ‖d1 r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ +
          (1 / (M : ℝ)) * ∑ r ∈ range M, ‖d2 r‖ * ‖f1 r‖ * ‖s r‖ * ‖s r‖ * ‖s r‖ +
          (1 / (M : ℝ)) * ∑ r ∈ range M, ‖d3 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖s r‖ * ‖s r‖ +
          (1 / (M : ℝ)) * ∑ r ∈ range M, ‖d4 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖f3 r‖ * ‖s r‖ +
          (1 / (M : ℝ)) * ∑ r ∈ range M, ‖d5 r‖ * ‖f1 r‖ * ‖f2 r‖ * ‖f3 r‖ * ‖f4 r‖ := by
          simp only [Finset.sum_add_distrib, mul_add]
      _ ≤ 5 * (I_max ^ ((1 : ℝ) / 4) * R_max * (P : ℝ) ^ ((29999 : ℝ) / 10000)) := by
          linarith only [h1, h2, h3, h4, h5]
      _ = C_err * (P : ℝ) ^ ((29999 : ℝ) / 10000) := by dsimp only [C_err]; ring
  -- Conclude `R_PS > 0`
  have hhua_lb : c₀ * (P : ℝ) ^ 3 ≤ R_Hua := hhua n ((le_max_left _ _).trans hn) hn24
  have hdom : C_err * (P : ℝ) ^ ((29999 : ℝ) / 10000) < c₀ * (P : ℝ) ^ 3 := by
    have hP_ge_th : Nat.ceil (B ^ (10000 : ℝ)) + 1 ≤ P := (le_max_right _ _).trans hP_ge_star
    have hP_gt : B ^ (10000 : ℝ) < (P : ℝ) := by
      have h1 : B ^ (10000 : ℝ) ≤ (Nat.ceil (B ^ (10000 : ℝ)) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil (B ^ (10000 : ℝ)) : ℝ) + 1 ≤ (P : ℝ) := by
        have hle : ((Nat.ceil (B ^ (10000 : ℝ)) + 1 : ℕ) : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hP_ge_th
        rwa [Nat.cast_add, Nat.cast_one] at hle
      linarith only [h1, h2]
    have hB_le_P : B ≤ (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      calc B = (B ^ (10000 : ℝ)) ^ ((1 : ℝ) / 10000) := by
            rw [← Real.rpow_mul hB_pos.le]; norm_num
        _ ≤ (P : ℝ) ^ ((1 : ℝ) / 10000) := Real.rpow_le_rpow (by positivity) hP_gt.le (by norm_num)
    have hlt_ratio : C_err / c₀ < (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      have hB_r : C_err / c₀ + 1 ≤ B := le_max_right _ _
      linarith only [hB_r, hB_le_P]
    have hlt_mul : C_err < c₀ * (P : ℝ) ^ ((1 : ℝ) / 10000) := by
      have h := (div_lt_iff₀ hc0_pos).mp hlt_ratio
      linarith only [h, show (P : ℝ) ^ ((1 : ℝ) / 10000) * c₀ = c₀ * (P : ℝ) ^ ((1 : ℝ) / 10000) by ring]
    have hP3_eq : (P : ℝ) ^ ((1 : ℝ) / 10000) * (P : ℝ) ^ ((29999 : ℝ) / 10000) = (P : ℝ) ^ 3 := by
      rw [← Real.rpow_add hP_pos]; norm_num
    calc C_err * (P : ℝ) ^ ((29999 : ℝ) / 10000)
        < (c₀ * (P : ℝ) ^ ((1 : ℝ) / 10000)) * (P : ℝ) ^ ((29999 : ℝ) / 10000) :=
          mul_lt_mul_of_pos_right hlt_mul (by positivity)
      _ = c₀ * ((P : ℝ) ^ ((1 : ℝ) / 10000) * (P : ℝ) ^ ((29999 : ℝ) / 10000)) := by ring
      _ = c₀ * (P : ℝ) ^ 3 := by rw [hP3_eq]
  have hRPS_pos : 0 < R_PS := by
    have habs := (abs_le.mp hdiff_le).1
    linarith only [habs, hhua_lb, hdom]
  -- Extract witnesses `p₁, p₂, p₃, p₄, p₅` from `R_PS > 0`, then `m₁, m₂, m₃, m₄, m₅` from `isPS`!
  have hex_p : ∃ p₁ ∈ Icc 1 P, ∃ p₂ ∈ Icc 1 P, ∃ p₃ ∈ Icc 1 P, ∃ p₄ ∈ Icc 1 P, ∃ p₅ ∈ Icc 1 P,
      p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 + p₄ ^ 2 + p₅ ^ 2 = n ∧
      wPS γ₁ p₁ * wPS γ₂ p₂ * wPS γ₃ p₃ * wPS γ₄ p₄ * wPS γ₅ p₅ ≠ 0 := by
    by_contra hnone
    push_neg at hnone
    have h0 : R_PS = 0 := by
      dsimp only [R_PS]
      refine Finset.sum_eq_zero fun p₁ h1 => Finset.sum_eq_zero fun p₂ h2 =>
        Finset.sum_eq_zero fun p₃ h3 => Finset.sum_eq_zero fun p₄ h4 =>
          Finset.sum_eq_zero fun p₅ h5 => ?_
      split_ifs with heq
      · exact hnone p₁ h1 p₂ h2 p₃ h3 p₄ h4 p₅ h5 heq
      · rfl
    linarith only [h0, hRPS_pos]
  obtain ⟨p₁, _, p₂, _, p₃, _, p₄, _, p₅, _, hsum_n, hprod_ne⟩ := hex_p
  have hw_extract : ∀ (γ : ℝ) (p : ℕ), wPS γ p ≠ 0 → p.Prime ∧ isPS γ p := by
    intro γ p hne
    classical
    unfold wPS at hne
    by_cases h : 5 ≤ p ∧ p.Prime ∧ isPS γ p
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd (ite_eq_right h) hne
  have hne1 : wPS γ₁ p₁ ≠ 0 := fun h => hprod_ne (by rw [h]; ring)
  have hne2 : wPS γ₂ p₂ ≠ 0 := fun h => hprod_ne (by rw [h]; ring)
  have hne3 : wPS γ₃ p₃ ≠ 0 := fun h => hprod_ne (by rw [h]; ring)
  have hne4 : wPS γ₄ p₄ ≠ 0 := fun h => hprod_ne (by rw [h]; ring)
  have hne5 : wPS γ₅ p₅ ≠ 0 := fun h => hprod_ne (by rw [h]; ring)
  obtain ⟨hp1, ⟨m₁, hm1_ge, hm1_eq⟩⟩ := hw_extract γ₁ p₁ hne1
  obtain ⟨hp2, ⟨m₂, hm2_ge, hm2_eq⟩⟩ := hw_extract γ₂ p₂ hne2
  obtain ⟨hp3, ⟨m₃, hm3_ge, hm3_eq⟩⟩ := hw_extract γ₃ p₃ hne3
  obtain ⟨hp4, ⟨m₄, hm4_ge, hm4_eq⟩⟩ := hw_extract γ₄ p₄ hne4
  obtain ⟨hp5, ⟨m₅, hm5_ge, hm5_eq⟩⟩ := hw_extract γ₅ p₅ hne5
  refine ⟨m₁, m₂, m₃, m₄, m₅, hm1_ge, hm2_ge, hm3_ge, hm4_ge, hm5_ge, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [hm1_eq]
  · rwa [hm2_eq]
  · rwa [hm3_eq]
  · rwa [hm4_eq]
  · rwa [hm5_eq]
  · rw [hm1_eq, hm2_eq, hm3_eq, hm4_eq, hm5_eq, hsum_n]

end

end Conjectures.Goldbach.AnfSparseGaoFivePsPrimeSquares
