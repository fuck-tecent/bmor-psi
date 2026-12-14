import Mathlib
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.Basic
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MajorArcs
import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MinorArcs
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.Digits
import Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares.KernelAndGauss

namespace Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares

open Finset MeasureTheory Filter
open scoped BigOperators ComplexConjugate Classical
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares

noncomputable section

/-! ## Weighted Prime-Square Representation Count and Circle Identity -/

def repLambda (P : ℕ) (S : Finset ℕ) : ℝ :=
  ∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
    if m₁ ^ 2 + m₂ ^ 2 ∈ S then
      ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂
    else 0

lemma repLambda_nonneg (P : ℕ) (S : Finset ℕ) : 0 ≤ repLambda P S := by
  unfold repLambda
  refine Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ?_))
  split_ifs
  · exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma repLambda_eq_integral (P : ℕ) (S : Finset ℕ) (a : ℝ) :
    ((repLambda P S : ℝ) : ℂ) =
      ∫ α in a..(a + 1), F_set S (-α) * T_sum P α ^ 2 := by
  have hrew : ∀ α : ℝ,
      F_set S (-α) * T_sum P α ^ 2 =
        ∑ n ∈ S, ∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          ((ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ : ℝ) : ℂ) *
            ePhase ((((m₁ ^ 2 + m₂ ^ 2 : ℕ) : ℝ) - (n : ℝ)) * α) := by
    intro α
    unfold F_set T_sum
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    have hph : ePhase (-α * (n : ℝ)) *
        (ePhase (α * (m₁ : ℝ) ^ 2) * ePhase (α * (m₂ : ℝ) ^ 2)) =
        ePhase ((((m₁ ^ 2 + m₂ ^ 2 : ℕ) : ℝ) - (n : ℝ)) * α) := by
      rw [← ePhase_add, ← ePhase_add]
      congr 1; push_cast; ring
    rw [Complex.ofReal_mul, ← hph]
    ring
  rw [intervalIntegral.integral_congr (fun α _ => hrew α)]
  rw [intervalIntegral_sum_finset_aux]
  · have hswap : (∑ n ∈ S,
        ∫ α in a..(a + 1), ∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          ((ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ : ℝ) : ℂ) *
            ePhase ((((m₁ ^ 2 + m₂ ^ 2 : ℕ) : ℝ) - (n : ℝ)) * α)) =
        ∑ n ∈ S, ∑ m₁ ∈ Finset.Icc 1 P, ∑ m₂ ∈ Finset.Icc 1 P,
          ((ArithmeticFunction.vonMangoldt m₁ * ArithmeticFunction.vonMangoldt m₂ : ℝ) : ℂ) *
            if m₁ ^ 2 + m₂ ^ 2 = n then 1 else 0 := by
      refine Finset.sum_congr rfl (fun n _ => ?_)
      rw [intervalIntegral_sum_finset_aux]
      · refine Finset.sum_congr rfl (fun m₁ _ => ?_)
        rw [intervalIntegral_sum_finset_aux]
        · refine Finset.sum_congr rfl (fun m₂ _ => ?_)
          rw [intervalIntegral.integral_const_mul, intervalIntegral_ePhase_sub_nat]
        · intro m₂ _; exact continuous_const.mul (continuous_ePhase.comp (by fun_prop))
      · intro m₁ _
        exact continuous_sum_finset_aux _ _ (fun m₂ _ =>
          continuous_const.mul (continuous_ePhase.comp (by fun_prop)))
    rw [hswap, Finset.sum_comm]
    unfold repLambda
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₁ _ => ?_)
    rw [Finset.sum_comm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl (fun m₂ _ => ?_)
    by_cases hmem : m₁ ^ 2 + m₂ ^ 2 ∈ S
    · rw [if_pos hmem, Finset.sum_eq_single (m₁ ^ 2 + m₂ ^ 2)]
      · simp
      · intro n _ hne; simp [Ne.symm hne]
      · intro hnot; exact (hnot hmem).elim
    · rw [if_neg hmem, Complex.ofReal_zero]
      exact (Finset.sum_eq_zero (fun n hn => by
        have hne : m₁ ^ 2 + m₂ ^ 2 ≠ n := fun h => hmem (h ▸ hn)
        simp [hne])).symm
  · intro n _
    exact continuous_sum_finset_aux _ _ (fun m₁ _ =>
      continuous_sum_finset_aux _ _ (fun m₂ _ =>
        continuous_const.mul (continuous_ePhase.comp (by fun_prop))))

/-! ## Circle-Method Decomposition on topBoxDiv -/

private lemma norm_T_sum_trivial (P : ℕ) (hP : 1 ≤ P) (α : ℝ) :
    ‖T_sum P α‖ ≤ (P : ℝ) * (Real.log (P : ℝ) + 1) := by
  unfold T_sum
  calc ‖∑ n ∈ Finset.Icc 1 P, (ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖
      ≤ ∑ n ∈ Finset.Icc 1 P, ‖(ArithmeticFunction.vonMangoldt n : ℂ) * ePhase (α * (n : ℝ) ^ 2)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 P, ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    _ ≤ ∑ _n ∈ Finset.Icc 1 P, (Real.log (P : ℝ) + 1) := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        obtain ⟨hn1, hnP⟩ := Finset.mem_Icc.mp hn
        have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) :=
          ArithmeticFunction.vonMangoldt_le_log
        have h2 : Real.log (n : ℝ) ≤ Real.log (P : ℝ) :=
          Real.log_le_log (by exact_mod_cast hn1) (by exact_mod_cast hnP)
        linarith
    _ = (P : ℝ) * (Real.log (P : ℝ) + 1) := by
        simp [Nat.card_Icc]; ring

private lemma log_plus_one_le_rpow_aux {x : ℝ} (hx : 1 ≤ x) :
    Real.log x + 1 ≤ 10001 * x ^ ((1 : ℝ) / 10000) := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have h1 : ((1 : ℝ) / 10000) * Real.log x = Real.log (x ^ ((1 : ℝ) / 10000)) :=
    (Real.log_rpow hxpos _).symm
  have h2 : Real.log (x ^ ((1 : ℝ) / 10000)) ≤ x ^ ((1 : ℝ) / 10000) - 1 :=
    Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos _)
  have h3 : (1 : ℝ) ≤ x ^ ((1 : ℝ) / 10000) := Real.one_le_rpow hx (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
theorem circle_decomp_topBoxDiv (hGRH : GRH) :
    ∃ C_err : ℝ, ∃ N₀ : ℕ, 0 < C_err ∧ 10000 ≤ N₀ ∧
      ∀ (g b k d : ℕ), 10 ≤ g → b < g → 1 ≤ k → 1 ≤ d → N₀ ≤ g ^ k →
        let N := g ^ k
        let P := Nat.sqrt N
        let Q₀ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
        ‖((repLambda P (topBoxDiv g b k d) : ℝ) : ℂ) -
          ∑ q ∈ (Finset.Icc 1 Q₀).filter IsAdm, ∑ a ∈ redRes q,
            (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
              ∑ n ∈ topBoxDiv g b k d,
                ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ)))‖ ≤
          C_err * (N : ℝ) ^ ((1999 : ℝ) / 2000) * (8 + Real.log (g : ℝ)) ^ k := by
  obtain ⟨C_min, P₀, hCmin_pos, hP0_100, hminor⟩ := minorArc_T_sum_bound
  obtain ⟨C_maj, hCmaj_pos, hmajor⟩ := T_sum_majorArc_approx hGRH
  obtain ⟨C_G, hCG_pos, hCG⟩ := norm_G_gauss_div_totient_sq_le
  let N₀ : ℕ := max (P₀ ^ 2) (2 ^ 1024)
  have hN0_ge : 10000 ≤ N₀ := by
    have h1 : 10000 ≤ P₀ ^ 2 := by nlinarith
    exact h1.trans (le_max_left _ _)
  let K_log : ℝ := (10001 : ℝ) ^ 2
  let C_err : ℝ := C_min ^ 2 + (3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) + 2 * C_G + 36
  refine ⟨C_err, N₀, by positivity, hN0_ge, fun g b k d hg hb hk hd hN_ge => ?_⟩
  dsimp only
  set N : ℕ := g ^ k
  set P : ℕ := Nat.sqrt N
  set Q : ℕ := Nat.floor ((P : ℝ) ^ ((1 : ℝ) / 32))
  set Q₀ : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 256))
  have hN_ge_P0 : P₀ ^ 2 ≤ N := (le_max_left _ _).trans hN_ge
  have hN_ge_2_1024 : 2 ^ 1024 ≤ N := (le_max_right _ _).trans hN_ge
  have hP_ge_P0 : P₀ ≤ P := Nat.le_sqrt.mpr (by simpa [P, sq] using hN_ge_P0)
  have hP100 : 100 ≤ P := hP0_100.trans hP_ge_P0
  have hP_ge_2_512 : 2 ^ 512 ≤ P := Nat.le_sqrt.mpr (by
    have : 2 ^ 512 * 2 ^ 512 = 2 ^ 1024 := by rw [← pow_add]
    omega)
  have hP1 : 1 ≤ P := by omega
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hP1
  have hP_ge1 : (1 : ℝ) ≤ (P : ℝ) := by exact_mod_cast hP1
  have hP2_le_N : P ^ 2 ≤ N := by simpa [P, sq] using Nat.sqrt_le N
  have hP_le_sqrtN : (P : ℝ) ≤ Real.sqrt (N : ℝ) := by
    rw [Real.le_sqrt hP_pos.le hN_pos.le]
    exact_mod_cast hP2_le_N
  have hP_rpow_le : (P : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := by
    rwa [← Real.sqrt_eq_rpow]
  have hsqrtN_le_2P : Real.sqrt (N : ℝ) ≤ 2 * (P : ℝ) := by
    have hlt := Nat.lt_succ_sqrt N
    have hR : (N : ℝ) < ((P : ℝ) + 1) ^ 2 := by
      have : N < (P + 1) ^ 2 := by simpa [sq] using hlt
      exact_mod_cast this
    have hsq : Real.sqrt (N : ℝ) ≤ (P : ℝ) + 1 := by
      rw [Real.sqrt_le_left (by positivity)]
      exact hR.le
    linarith
  -- Quantitative bounds on Q and Q₀
  have hP32_ge : (16 : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := by
    have h1 : (2 : ℝ) ^ (512 : ℕ) ≤ (P : ℝ) := by exact_mod_cast hP_ge_2_512
    have h16 : (16 : ℝ) = ((2 : ℝ) ^ (512 : ℕ)) ^ ((1 : ℝ) / 128) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    calc (16 : ℝ) = ((2 : ℝ) ^ (512 : ℕ)) ^ ((1 : ℝ) / 128) := h16
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 128) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
      _ ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
  have hN256_ge : (16 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 256) := by
    have h1 : (2 : ℝ) ^ (1024 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN_ge_2_1024
    have h16 : (16 : ℝ) = ((2 : ℝ) ^ (1024 : ℕ)) ^ ((1 : ℝ) / 256) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h16]
    exact Real.rpow_le_rpow (by positivity) h1 (by norm_num)
  have hQ_le : (Q : ℝ) ≤ (P : ℝ) ^ ((1 : ℝ) / 32) := Nat.floor_le (by positivity)
  have hQ_ge : (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) ≤ (Q : ℝ) := by
    linarith [Nat.lt_floor_add_one ((P : ℝ) ^ ((1 : ℝ) / 32))]
  have hQ₀_le : (Q₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 256) := Nat.floor_le (by positivity)
  have hQ₀_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 256) ≤ (Q₀ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((N : ℝ) ^ ((1 : ℝ) / 256))]
  have hQ1 : 1 ≤ Q := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by linarith
    exact_mod_cast this
  have hQ₀1 : 1 ≤ Q₀ := by
    have : (1 : ℝ) ≤ (Q₀ : ℝ) := by linarith
    exact_mod_cast this
  have hQ₀_le_Q : Q₀ ≤ Q := by
    have h1 : (N : ℝ) ^ ((1 : ℝ) / 256) ≤ (1 / 2 : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 32) := by
      have hN_le_4P2 : (N : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtN_le_2P 2
        rw [Real.sq_sqrt hN_pos.le] at hsq; linarith
      have hP128 : (N : ℝ) ^ ((1 : ℝ) / 256) ≤ (4 : ℝ) ^ ((1 : ℝ) / 256) * (P : ℝ) ^ ((1 : ℝ) / 128) := by
        calc (N : ℝ) ^ ((1 : ℝ) / 256)
            ≤ (4 * (P : ℝ) ^ 2) ^ ((1 : ℝ) / 256) :=
              Real.rpow_le_rpow hN_pos.le hN_le_4P2 (by norm_num)
          _ = (4 : ℝ) ^ ((1 : ℝ) / 256) * ((P : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 256) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (4 : ℝ) ^ ((1 : ℝ) / 256) * (P : ℝ) ^ ((1 : ℝ) / 128) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]; norm_num
      have h4le : (4 : ℝ) ^ ((1 : ℝ) / 256) ≤ 2 := by
        have h2 : (4 : ℝ) ^ ((1 : ℝ) / 256) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have hsq4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
        linarith
      have hP_gap : (4 : ℝ) ≤ (P : ℝ) ^ ((3 : ℝ) / 128) := by
        have h1 : (2 : ℝ) ^ (512 : ℕ) ≤ (P : ℝ) := by exact_mod_cast hP_ge_2_512
        have h4 : (4 : ℝ) = ((2 : ℝ) ^ (512 : ℕ)) ^ ((1 : ℝ) / 256) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        calc (4 : ℝ) = ((2 : ℝ) ^ (512 : ℕ)) ^ ((1 : ℝ) / 256) := h4
          _ ≤ (P : ℝ) ^ ((1 : ℝ) / 256) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
          _ ≤ (P : ℝ) ^ ((3 : ℝ) / 128) := Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
      have hprod : (P : ℝ) ^ ((1 : ℝ) / 128) * (P : ℝ) ^ ((3 : ℝ) / 128) = (P : ℝ) ^ ((1 : ℝ) / 32) := by
        rw [← Real.rpow_add hP_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hP_pos ((1 : ℝ) / 128)]
    have hR : (Q₀ : ℝ) ≤ (Q : ℝ) := hQ₀_le.trans (h1.trans hQ_ge)
    exact_mod_cast hR
  have hQ_le_P : Q ≤ P := by
    have h1 : (Q : ℝ) ≤ (P : ℝ) := hQ_le.trans
      ((Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _))
    exact_mod_cast h1
  have h2Q3_lt_N : 2 * Q ^ 3 < N := by
    have hQ3 : (Q : ℝ) ^ 3 ≤ (P : ℝ) ^ ((3 : ℝ) / 32) := by
      calc (Q : ℝ) ^ 3 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 3
        _ = (P : ℝ) ^ ((3 : ℝ) / 32) := by rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hP_pos.le]; norm_num
    have hP32_le : (P : ℝ) ^ ((3 : ℝ) / 32) ≤ (P : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)).trans_eq (Real.rpow_one _)
    have hP_ge10 : (10 : ℝ) ≤ (P : ℝ) := by exact_mod_cast (show 10 ≤ P by omega)
    have hlt : (2 * Q ^ 3 : ℝ) < (P ^ 2 : ℝ) := by nlinarith
    have hnat : 2 * Q ^ 3 < P ^ 2 := by exact_mod_cast hlt
    exact lt_of_lt_of_le hnat hP2_le_N
  have hQ_div_N_le_half : (Q : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hN_pos (by norm_num)]
    have hQ_le_Q3 : Q ≤ Q ^ 3 := by
      calc Q = Q * 1 := (mul_one Q).symm
        _ ≤ Q * Q ^ 2 := Nat.mul_le_mul_left Q (Nat.one_le_pow 2 Q hQ1)
        _ = Q ^ 3 := by ring
    have h2Q : 2 * Q ≤ 2 * Q ^ 3 := Nat.mul_le_mul_left 2 hQ_le_Q3
    have : 2 * Q < N := lt_of_le_of_lt h2Q h2Q3_lt_N
    have hR : (2 * Q : ℝ) < (N : ℝ) := by exact_mod_cast this
    linarith
  -- Shorthand for our L1 norm bound on F_set (topBoxDiv g b k d)
  set S_box : Finset ℕ := topBoxDiv g b k d
  set L1_bound : ℝ := (8 + Real.log (g : ℝ)) ^ k
  have hL1_nn : 0 ≤ L1_bound := by
    have : 0 ≤ Real.log (g : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ g by omega))
    positivity
  let a0 : ℝ := -(Q : ℝ) / (N : ℝ)
  have ha01 : a0 + 1 = 1 - (Q : ℝ) / (N : ℝ) := by dsimp only [a0]; ring
  have hL1_int : (∫ α in Set.Icc a0 (a0 + 1), ‖F_set S_box (-α)‖) ≤ L1_bound := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    exact integral_norm_F_set_topBoxDiv_le hg hb hk hd a0
  -- Split full circle integral into majorUnion Q N + minorSet Q N
  let F_int : ℝ → ℂ := fun α => F_set S_box (-α) * T_sum P α ^ 2
  have hF_cont : Continuous F_int :=
    ((continuous_F_set S_box).comp continuous_neg).mul ((continuous_T_sum P).pow 2)
  have hrep_eq : ((repLambda P S_box : ℝ) : ℂ) =
      (∫ α in majorUnion Q N, F_int α) + (∫ α in minorSet Q N, F_int α) := by
    rw [repLambda_eq_integral P S_box a0, intervalIntegral.integral_of_le (by linarith),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hunion : majorUnion Q N ∪ minorSet Q N = Set.Icc a0 (a0 + 1) := by
      unfold minorSet
      rw [← ha01]
      exact Set.union_sdiff_cancel (by rw [ha01]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N)
    have hdisj : Disjoint (majorUnion Q N) (minorSet Q N) := by
      rw [Set.disjoint_left]; intro α h1 h2; exact h2.2 h1
    have hmeas_min : MeasurableSet (minorSet Q N) :=
      measurableSet_Icc.diff (Finset.measurableSet_biUnion (majorIndex Q) (fun _ _ => measurableSet_Icc))
    have hint_Icc : IntegrableOn F_int (Set.Icc a0 (a0 + 1)) volume := hF_cont.integrableOn_Icc
    rw [← hunion, MeasureTheory.setIntegral_union hdisj hmeas_min
      (hint_Icc.mono_set (by rw [ha01]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N))
      (hint_Icc.mono_set (fun α hα => by rw [ha01]; exact hα.1))]
  -- Bound 1: Minor arc integral
  have hmin_bound : ‖∫ α in minorSet Q N, F_int α‖ ≤
      C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound := by
    have hpt : ∀ α ∈ minorSet Q N,
        ‖F_int α‖ ≤ (C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000)) * ‖F_set S_box (-α)‖ := by
      intro α hα
      have hT := hminor N hN_ge_P0 α hα
      have hT2 : ‖T_sum P α‖ ^ 2 ≤ C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
        calc ‖T_sum P α‖ ^ 2 ≤ (C_min * (P : ℝ) ^ ((1999 : ℝ) / 2000)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hT 2
          _ = C_min ^ 2 * ((P : ℝ) ^ ((1999 : ℝ) / 2000)) ^ 2 := by ring
          _ = C_min ^ 2 * (P : ℝ) ^ ((1999 : ℝ) / 1000) := by
              rw [← Real.rpow_natCast ((P : ℝ) ^ ((1999 : ℝ) / 2000)) 2, ← Real.rpow_mul hP_pos.le]; norm_num
          _ ≤ C_min ^ 2 * ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1999 : ℝ) / 1000) := by
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact Real.rpow_le_rpow hP_pos.le hP_rpow_le (by norm_num)
          _ = C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
              rw [← Real.rpow_mul hN_pos.le]; norm_num
      dsimp only [F_int]
      rw [norm_mul, norm_pow]
      nlinarith [norm_nonneg (F_set S_box (-α))]
    have hnorm_cont : Continuous (fun α : ℝ => ‖F_set S_box (-α)‖) :=
      ((continuous_F_set S_box).comp continuous_neg).norm
    have hint_min_Icc : IntegrableOn (fun α : ℝ => ‖F_set S_box (-α)‖) (Set.Icc a0 (a0 + 1)) volume :=
      hnorm_cont.integrableOn_Icc
    have hmin_sub : minorSet Q N ⊆ Set.Icc a0 (a0 + 1) := fun α hα => by rw [ha01]; exact hα.1
    calc ‖∫ α in minorSet Q N, F_int α‖
        ≤ ∫ α in minorSet Q N, ‖F_int α‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ α in minorSet Q N, (C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000)) * ‖F_set S_box (-α)‖ := by
          refine MeasureTheory.setIntegral_mono_on
            (hF_cont.norm.integrableOn_Icc.mono_set hmin_sub)
            ((hint_min_Icc.mono_set hmin_sub).const_mul _)
            (measurableSet_Icc.diff (Finset.measurableSet_biUnion (majorIndex Q) (fun _ _ => measurableSet_Icc)))
            hpt
      _ = (C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000)) * ∫ α in minorSet Q N, ‖F_set S_box (-α)‖ :=
          MeasureTheory.integral_const_mul _ _
      _ ≤ (C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000)) * ∫ α in Set.Icc a0 (a0 + 1), ‖F_set S_box (-α)‖ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact MeasureTheory.setIntegral_mono_set hint_min_Icc
            (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
            (Filter.Eventually.of_forall hmin_sub)
      _ ≤ C_min ^ 2 * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound :=
          mul_le_mul_of_nonneg_left hL1_int (by positivity)
  -- Split majorUnion integral into sum over majorIndex Q
  have hmaj_split : (∫ α in majorUnion Q N, F_int α) =
      ∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α := by
    unfold majorUnion
    exact MeasureTheory.integral_biUnion_finset (majorIndex Q)
      (fun _ _ => measurableSet_Icc) (majorArc_disjoint Q N hQ1 h2Q3_lt_N)
      (fun _ _ => hF_cont.integrableOn_Icc)
  -- Define major-arc model M_arc x α = F_set S_box (-α) * ((G_gauss x.1 x.2 / φ(x.1)) * W_kernel N (α - x.2/x.1))^2
  let M_arc : ℕ × ℕ → ℝ → ℂ := fun x α =>
    F_set S_box (-α) * ((G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) *
      W_kernel N (α - (x.2 : ℝ) / (x.1 : ℝ))) ^ 2
  have hM_cont : ∀ x : ℕ × ℕ, Continuous (M_arc x) := fun x =>
    ((continuous_F_set S_box).comp continuous_neg).mul
      ((continuous_const.mul ((continuous_W_kernel N).comp (by fun_prop))).pow 2)
  -- Bound 2: Major-arc replacement error ∑_{x ∈ majorIndex Q} ∫_{majorArc x} (F_int - M_arc x)
  have hrep_err : ‖(∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
      (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α)‖ ≤
      (3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound := by
    rw [← Finset.sum_sub_distrib]
    have hlogP : Real.log (P : ℝ) + 1 ≤ 10001 * (P : ℝ) ^ ((1 : ℝ) / 10000) :=
      log_plus_one_le_rpow_aux hP_ge1
    have hpt_err : ∀ x ∈ majorIndex Q, ∀ α ∈ majorArc Q N x.1 x.2,
        ‖F_int α - M_arc x α‖ ≤
          ((3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
            ‖F_set S_box (-α)‖ := by
      intro x hx α hα
      set β : ℝ := α - (x.2 : ℝ) / (x.1 : ℝ)
      have hβ : |β| ≤ (Q : ℝ) / (N : ℝ) := by
        rw [abs_le]; constructor <;> linarith [hα.1, hα.2]
      have hα_eq : α = (x.2 : ℝ) / (x.1 : ℝ) + β := by dsimp only [β]; ring
      have happrox := hmajor N Q x.1 x.2 hQ1 hN1 hQ_le_P hx β hβ
      rw [← hα_eq] at happrox
      set A_c : ℂ := T_sum P α
      set B_c : ℂ := (G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) * W_kernel N β
      have hB_le : ‖B_c‖ ≤ 2 * (P : ℝ) := by
        dsimp only [B_c]
        rw [norm_mul, norm_div, Complex.norm_natCast]
        have hq1 : 1 ≤ x.1 := (mem_majorIndex_iff Q x).mp hx |>.1
        have hG_le : ‖G_gauss x.1 x.2‖ ≤ (Nat.totient x.1 : ℝ) := by
          rw [G_gauss_eq_sum_redRes]
          calc ‖∑ r ∈ redRes x.1, ePhase _‖ ≤ ∑ r ∈ redRes x.1, ‖ePhase _‖ := norm_sum_le _ _
            _ = (Nat.totient x.1 : ℝ) := by simp [norm_ePhase, card_redRes]
        have hphi_pos : (0 : ℝ) < (Nat.totient x.1 : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega)
        have h1 : ‖G_gauss x.1 x.2‖ / (Nat.totient x.1 : ℝ) ≤ 1 := (div_le_one hphi_pos).mpr hG_le
        have h2 : ‖W_kernel N β‖ ≤ 2 * (P : ℝ) := (W_kernel_trivial_bound N β).trans hsqrtN_le_2P
        nlinarith [norm_nonneg (W_kernel N β)]
      have hA_le : ‖A_c‖ ≤ (P : ℝ) * (Real.log (P : ℝ) + 1) := norm_T_sum_trivial P hP1 α
      have hE_le : ‖A_c - B_c‖ ≤ C_maj * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((27 : ℝ) / 32) := by
        have hQ2 : (Q : ℝ) ^ 2 ≤ (P : ℝ) ^ ((2 : ℝ) / 32) := by
          calc (Q : ℝ) ^ 2 ≤ ((P : ℝ) ^ ((1 : ℝ) / 32)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_le 2
            _ = (P : ℝ) ^ ((2 : ℝ) / 32) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
        have hmul : (P : ℝ) ^ ((2 : ℝ) / 32) * (P : ℝ) ^ ((25 : ℝ) / 32) = (P : ℝ) ^ ((27 : ℝ) / 32) := by
          rw [← Real.rpow_add hP_pos]; norm_num
        have hlog_nn : 0 ≤ Real.log (P : ℝ) + 1 := by
          have := Real.log_nonneg hP_ge1; linarith
        calc ‖A_c - B_c‖ ≤ C_maj * (Q : ℝ) ^ 2 * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := happrox
          _ ≤ C_maj * (P : ℝ) ^ ((2 : ℝ) / 32) * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((25 : ℝ) / 32) := by
              have h1 := mul_le_mul_of_nonneg_left hQ2 hCmaj_pos.le
              have h2 := mul_le_mul_of_nonneg_right h1 hlog_nn
              exact mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = C_maj * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((27 : ℝ) / 32) := by rw [← hmul]; ring
      have hsq_diff : ‖A_c ^ 2 - B_c ^ 2‖ ≤ ‖A_c - B_c‖ * (‖A_c‖ + ‖B_c‖) := by
        have : A_c ^ 2 - B_c ^ 2 = (A_c - B_c) * (A_c + B_c) := by ring
        rw [this, norm_mul]
        exact mul_le_mul_of_nonneg_left (norm_add_le A_c B_c) (norm_nonneg _)
      have hAB_le : ‖A_c‖ + ‖B_c‖ ≤ 3 * (P : ℝ) * (Real.log (P : ℝ) + 1) := by
        have h1 : (1 : ℝ) ≤ Real.log (P : ℝ) + 1 := by linarith [Real.log_nonneg hP_ge1]
        nlinarith
      have hsq_le : ‖A_c ^ 2 - B_c ^ 2‖ ≤
          (3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
        have hlog2 : (Real.log (P : ℝ) + 1) ^ 2 ≤ K_log * (P : ℝ) ^ ((2 : ℝ) / 10000) := by
          calc (Real.log (P : ℝ) + 1) ^ 2
              ≤ (10001 * (P : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 :=
                pow_le_pow_left₀ (by linarith [Real.log_nonneg hP_ge1]) hlogP 2
            _ = K_log * ((P : ℝ) ^ ((1 : ℝ) / 10000)) ^ 2 := by dsimp only [K_log]; ring
            _ = K_log * (P : ℝ) ^ ((2 : ℝ) / 10000) := by
                rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hP_pos.le]; norm_num
        have hP_exp : (P : ℝ) ^ ((59 : ℝ) / 32) * (P : ℝ) ^ ((2 : ℝ) / 10000) ≤
            (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
          rw [← Real.rpow_add hP_pos]
          calc (P : ℝ) ^ ((59 : ℝ) / 32 + (2 : ℝ) / 10000)
              ≤ (P : ℝ) ^ ((1999 : ℝ) / 1000) :=
                Real.rpow_le_rpow_of_exponent_le hP_ge1 (by norm_num)
            _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ ((1999 : ℝ) / 1000) :=
                Real.rpow_le_rpow hP_pos.le hP_rpow_le (by norm_num)
            _ = (N : ℝ) ^ ((1999 : ℝ) / 2000) := by rw [← Real.rpow_mul hN_pos.le]; norm_num
        have h59 : (P : ℝ) ^ ((27 : ℝ) / 32) * (P : ℝ) = (P : ℝ) ^ ((59 : ℝ) / 32) := by
          conv_lhs => rhs; rw [← Real.rpow_one (P : ℝ)]
          rw [← Real.rpow_add hP_pos]; norm_num
        calc ‖A_c ^ 2 - B_c ^ 2‖
            ≤ (C_maj * (Real.log (P : ℝ) + 1) * (P : ℝ) ^ ((27 : ℝ) / 32)) *
                (3 * (P : ℝ) * (Real.log (P : ℝ) + 1)) :=
              hsq_diff.trans (mul_le_mul hE_le hAB_le (by positivity) (by positivity))
          _ = 3 * C_maj * (Real.log (P : ℝ) + 1) ^ 2 * (P : ℝ) ^ ((59 : ℝ) / 32) := by
              rw [← h59]; ring
          _ ≤ 3 * C_maj * (K_log * (P : ℝ) ^ ((2 : ℝ) / 10000)) * (P : ℝ) ^ ((59 : ℝ) / 32) := by
              have h1 := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ 3 * C_maj)
              exact mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 3 * C_maj * K_log * ((P : ℝ) ^ ((59 : ℝ) / 32) * (P : ℝ) ^ ((2 : ℝ) / 10000)) := by ring
          _ ≤ 3 * C_maj * K_log * (N : ℝ) ^ ((1999 : ℝ) / 2000) :=
              mul_le_mul_of_nonneg_left hP_exp (by positivity)
          _ ≤ (3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
              have : (0 : ℝ) ≤ 2 * C_maj ^ 2 * K_log * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by positivity
              linarith
      dsimp only [F_int, M_arc]
      rw [← mul_sub, norm_mul]
      exact (mul_le_mul_of_nonneg_left hsq_le (norm_nonneg _)).trans_eq (mul_comm _ _)
    have hnorm_sum : ‖∑ x ∈ majorIndex Q,
        ((∫ α in majorArc Q N x.1 x.2, F_int α) - (∫ α in majorArc Q N x.1 x.2, M_arc x α))‖ ≤
        ∑ x ∈ majorIndex Q,
          ((3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
            ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x hx => ?_))
      have hFi : IntegrableOn F_int (majorArc Q N x.1 x.2) volume := hF_cont.integrableOn_Icc
      have hMi : IntegrableOn (M_arc x) (majorArc Q N x.1 x.2) volume := (hM_cont x).integrableOn_Icc
      rw [← MeasureTheory.integral_sub hFi hMi]
      calc ‖∫ α in majorArc Q N x.1 x.2, (F_int α - M_arc x α)‖
          ≤ ∫ α in majorArc Q N x.1 x.2, ‖F_int α - M_arc x α‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ α in majorArc Q N x.1 x.2,
              ((3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
                ‖F_set S_box (-α)‖ :=
            MeasureTheory.setIntegral_mono_on
              (hF_cont.sub (hM_cont x)).norm.integrableOn_Icc
              ((((continuous_F_set S_box).comp continuous_neg).norm.const_mul _).integrableOn_Icc)
              measurableSet_Icc (hpt_err x hx)
        _ = ((3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
              ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ :=
            MeasureTheory.integral_const_mul _ _
    have hsum_L1 : (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖) ≤ L1_bound := by
      have hFnorm_int : ∀ x ∈ majorIndex Q,
          IntegrableOn (fun α : ℝ => ‖F_set S_box (-α)‖) (majorArc Q N x.1 x.2) volume :=
        fun _ _ => (((continuous_F_set S_box).comp continuous_neg).norm).integrableOn_Icc
      have hbi : (∫ α in majorUnion Q N, ‖F_set S_box (-α)‖) =
          ∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ :=
        MeasureTheory.integral_biUnion_finset (majorIndex Q)
          (fun _ _ => measurableSet_Icc) (majorArc_disjoint Q N hQ1 h2Q3_lt_N) hFnorm_int
      rw [← hbi]
      refine (MeasureTheory.setIntegral_mono_set
        (((continuous_F_set S_box).comp continuous_neg).norm.integrableOn_Icc)
        (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
        (Filter.Eventually.of_forall (by
          intro α hα; rw [ha01]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N hα))).trans hL1_int
    calc ‖∑ x ∈ majorIndex Q,
            ((∫ α in majorArc Q N x.1 x.2, F_int α) - (∫ α in majorArc Q N x.1 x.2, M_arc x α))‖
        ≤ ((3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
            ∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ := by
          rw [Finset.mul_sum]; exact hnorm_sum
      _ ≤ (3 * C_maj * K_log + 2 * C_maj ^ 2 * K_log) * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound :=
          mul_le_mul_of_nonneg_left hsum_L1 (by positivity)
  -- Split majorIndex Q into q ≤ Q₀ vs Q₀ < q ≤ Q
  have hmaj_part : (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α) =
      (∑ x ∈ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) +
        (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) := by
    have hsub : majorIndex Q₀ ⊆ majorIndex Q := by
      intro x hx
      rw [mem_majorIndex_iff] at hx ⊢
      exact ⟨hx.1, hx.2.1.trans hQ₀_le_Q, hx.2.2.1, hx.2.2.2⟩
    rw [add_comm, Finset.sum_sdiff hsub]
  -- Bound 3: Medium major arcs Q₀ < q ≤ Q
  have hmed_err : ‖∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α‖ ≤
      2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound := by
    have hpt_med : ∀ x ∈ majorIndex Q \ majorIndex Q₀, ∀ α ∈ majorArc Q N x.1 x.2,
        ‖M_arc x α‖ ≤ (2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000)) * ‖F_set S_box (-α)‖ := by
      intro x hx α _
      obtain ⟨hxQ, hxnQ0⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨hq1, _, _, hcop⟩ := (mem_majorIndex_iff Q x).mp hxQ
      have hq_gt : Q₀ < x.1 := by
        by_contra hle
        exact hxnQ0 ((mem_majorIndex_iff Q₀ x).mpr ⟨hq1, by omega,
          ((mem_majorIndex_iff Q x).mp hxQ).2.2.1, hcop⟩)
      dsimp only [M_arc]
      rw [norm_mul, norm_pow, norm_mul, mul_pow]
      have hW2 : ‖W_kernel N (α - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2 ≤ (N : ℝ) := by
        calc ‖W_kernel N (α - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2
            ≤ (Real.sqrt (N : ℝ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (W_kernel_trivial_bound N _) 2
          _ = (N : ℝ) := Real.sq_sqrt hN_pos.le
      by_cases hadm : IsAdm x.1
      · have hG := hCG x.1 x.2 hq1 hcop hadm
        have hq_ge : (1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 256) ≤ (x.1 : ℝ) :=
          hQ₀_ge.trans (by exact_mod_cast hq_gt.le)
        have hq_rpow : (x.1 : ℝ) ^ (-(3 : ℝ) / 4) ≤ 2 * (N : ℝ) ^ (-(3 : ℝ) / 1024) := by
          have h1 : (x.1 : ℝ) ^ (-(3 : ℝ) / 4) ≤
              ((1 / 2 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 256)) ^ (-(3 : ℝ) / 4) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hq_ge (by norm_num)
          rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hN_pos.le] at h1
          have hhalf : ((1 / 2 : ℝ)) ^ (-(3 : ℝ) / 4) ≤ 2 := by
            rw [one_div, Real.inv_rpow (by norm_num), show -(3 : ℝ) / 4 = -((3 : ℝ) / 4) by ring,
              Real.rpow_neg (by norm_num), inv_inv]
            calc (2 : ℝ) ^ ((3 : ℝ) / 4) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one _
          have hexp : ((1 : ℝ) / 256) * (-(3 : ℝ) / 4) = -(3 : ℝ) / 1024 := by norm_num
          rw [hexp] at h1
          nlinarith [Real.rpow_pos_of_pos hN_pos (-(3 : ℝ) / 1024)]
        have hN_exp : (N : ℝ) ^ (-(3 : ℝ) / 1024) * (N : ℝ) ≤ (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
          conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hN_pos]
          exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
        have hprod : ‖G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)‖ ^ 2 *
            ‖W_kernel N (α - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2 ≤
            2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
          calc ‖G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)‖ ^ 2 *
                ‖W_kernel N (α - (x.2 : ℝ) / (x.1 : ℝ))‖ ^ 2
              ≤ (C_G * (x.1 : ℝ) ^ (-(3 : ℝ) / 4)) * (N : ℝ) :=
                mul_le_mul hG hW2 (sq_nonneg _) (by positivity)
            _ ≤ (C_G * (2 * (N : ℝ) ^ (-(3 : ℝ) / 1024))) * (N : ℝ) := by
                have h1 := mul_le_mul_of_nonneg_left hq_rpow hCG_pos.le
                exact mul_le_mul_of_nonneg_right h1 hN_pos.le
            _ = 2 * C_G * ((N : ℝ) ^ (-(3 : ℝ) / 1024) * (N : ℝ)) := by ring
            _ ≤ 2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000) :=
                mul_le_mul_of_nonneg_left hN_exp (by positivity)
        nlinarith [norm_nonneg (F_set S_box (-α))]
      · rw [G_gauss_eq_zero_of_not_isAdm hq1 hcop hadm, zero_div, norm_zero, zero_pow (by norm_num),
          zero_mul, mul_zero]
        positivity
    have hnorm_sum : ‖∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α‖ ≤
        (2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
          ∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x hx => ?_))
      calc ‖∫ α in majorArc Q N x.1 x.2, M_arc x α‖
          ≤ ∫ α in majorArc Q N x.1 x.2, ‖M_arc x α‖ := MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ α in majorArc Q N x.1 x.2,
              (2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000)) * ‖F_set S_box (-α)‖ :=
            MeasureTheory.setIntegral_mono_on (hM_cont x).norm.integrableOn_Icc
              ((((continuous_F_set S_box).comp continuous_neg).norm.const_mul _).integrableOn_Icc)
              measurableSet_Icc (hpt_med x hx)
        _ = (2 * C_G * (N : ℝ) ^ ((1999 : ℝ) / 2000)) *
              ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ :=
            MeasureTheory.integral_const_mul _ _
    have hsum_L1 : (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖) ≤
        L1_bound := by
      calc (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖)
          ≤ ∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, ‖F_set S_box (-α)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _))
        _ = ∫ α in majorUnion Q N, ‖F_set S_box (-α)‖ := by
            unfold majorUnion
            exact (MeasureTheory.integral_biUnion_finset (majorIndex Q)
              (fun _ _ => measurableSet_Icc) (majorArc_disjoint Q N hQ1 h2Q3_lt_N)
              (fun _ _ => ((continuous_F_set S_box).comp continuous_neg).norm.integrableOn_Icc)).symm
        _ ≤ L1_bound :=
            (MeasureTheory.setIntegral_mono_set
              (((continuous_F_set S_box).comp continuous_neg).norm.integrableOn_Icc)
              (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
              (Filter.Eventually.of_forall (fun α hα => by
                rw [ha01]; exact majorUnion_subset_Icc Q N hQ1 h2Q3_lt_N hα))).trans hL1_int
    exact hnorm_sum.trans (mul_le_mul_of_nonneg_left hsum_L1 (by positivity))
  -- Bound 4: Extending each small arc (q ≤ Q₀) from [-Q/N, Q/N] to [-1/2, 1/2]
  let Full_arc : ℕ × ℕ → ℂ := fun x =>
    (G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 2 *
      ∑ n ∈ S_box, ((cKernel N n : ℝ) : ℂ) * ePhase (-((x.2 : ℝ) * (n : ℝ) / (x.1 : ℝ)))
  have htail_err : ‖(∑ x ∈ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) -
      (∑ x ∈ majorIndex Q₀, Full_arc x)‖ ≤ 36 * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound := by
    rw [← Finset.sum_sub_distrib]
    set δ : ℝ := (Q : ℝ) / (N : ℝ)
    have hδ_pos : 0 < δ := div_pos (by exact_mod_cast hQ1) hN_pos
    have hδ_le : δ ≤ 1 / 2 := hQ_div_N_le_half
    have hterm_tail : ∀ x ∈ majorIndex Q₀,
        ‖(∫ α in majorArc Q N x.1 x.2, M_arc x α) - Full_arc x‖ ≤
          (9 * (N : ℝ) / (Q : ℝ)) * L1_bound := by
      intro x hx
      have hq1 : 1 ≤ x.1 := (mem_majorIndex_iff Q₀ x).mp hx |>.1
      have hG_div1 : ‖(G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 2‖ ≤ 1 := by
        rw [norm_pow, norm_div, Complex.norm_natCast]
        have hG_le : ‖G_gauss x.1 x.2‖ ≤ (Nat.totient x.1 : ℝ) := by
          rw [G_gauss_eq_sum_redRes]
          calc ‖∑ r ∈ redRes x.1, ePhase _‖ ≤ ∑ r ∈ redRes x.1, ‖ePhase _‖ := norm_sum_le _ _
            _ = (Nat.totient x.1 : ℝ) := by simp [norm_ePhase, card_redRes]
        have hphi : (0 : ℝ) < (Nat.totient x.1 : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
        have h1 : ‖G_gauss x.1 x.2‖ / (Nat.totient x.1 : ℝ) ≤ 1 := (div_le_one hphi).mpr hG_le
        nlinarith [div_nonneg (norm_nonneg (G_gauss x.1 x.2)) hphi.le]
      -- Shift majorArc integral to [-δ, δ]
      have hshift_arc : (∫ α in majorArc Q N x.1 x.2, M_arc x α) =
          (G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 2 *
            ∫ β in (-δ)..δ, F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β) * W_kernel N β ^ 2 := by
        unfold majorArc
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : (x.2 : ℝ) / (x.1 : ℝ) - δ ≤ (x.2 : ℝ) / (x.1 : ℝ) + δ)]
        have hcomp := intervalIntegral.integral_comp_add_left (f := M_arc x) ((x.2 : ℝ) / (x.1 : ℝ))
          (a := -δ) (b := δ)
        have ha_eq : (x.2 : ℝ) / (x.1 : ℝ) + -δ = (x.2 : ℝ) / (x.1 : ℝ) - δ := by ring
        rw [ha_eq] at hcomp
        rw [← hcomp]
        have harg : (fun β : ℝ => M_arc x ((x.2 : ℝ) / (x.1 : ℝ) + β)) =
            fun β : ℝ => (G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 2 *
              (F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β) * W_kernel N β ^ 2) := by
          ext β; dsimp only [M_arc]
          have h1 : -((x.2 : ℝ) / (x.1 : ℝ) + β) = -((x.2 : ℝ) / (x.1 : ℝ)) - β := by ring
          have h2 : (x.2 : ℝ) / (x.1 : ℝ) + β - (x.2 : ℝ) / (x.1 : ℝ) = β := by ring
          rw [h1, h2, mul_pow]; ring
        rw [harg, intervalIntegral.integral_const_mul]
      have hfull_eq : Full_arc x =
          (G_gauss x.1 x.2 / (Nat.totient x.1 : ℂ)) ^ 2 *
            ∫ β in (-(1 / 2) : ℝ)..(1 / 2),
              F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β) * W_kernel N β ^ 2 := by
        dsimp only [Full_arc]
        rw [integral_F_set_mul_W_kernel_sq S_box N x.1 x.2]
      let g_β : ℝ → ℂ := fun β => F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β) * W_kernel N β ^ 2
      have hg_cont : Continuous g_β :=
        ((continuous_F_set S_box).comp (by fun_prop)).mul ((continuous_W_kernel N).pow 2)
      have hdiff_split : (∫ β in (-(1 / 2) : ℝ)..(1 / 2), g_β β) - (∫ β in (-δ)..δ, g_β β) =
          (∫ β in (-(1 / 2) : ℝ)..(-δ), g_β β) + (∫ β in δ..(1 / 2), g_β β) := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1 / 2 : ℝ)) (b := -δ)
          (c := δ) (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
        have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := -(1 / 2 : ℝ)) (b := δ)
          (c := 1 / 2) (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
        rw [← h2, ← h1]; ring
      have hW_tail : ∀ β : ℝ, δ ≤ |β| → |β| ≤ 1 / 2 → ‖W_kernel N β ^ 2‖ ≤ 9 * (N : ℝ) / (Q : ℝ) := by
        intro β hlo hhi
        have hβ0 : β ≠ 0 := by intro rfl; simp at hlo; linarith
        have hW := W_kernel_decay N β hβ0 hhi
        rw [norm_pow]
        calc ‖W_kernel N β‖ ^ 2 ≤ (3 * |β| ^ (-(1 : ℝ) / 2)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hW 2
          _ = 9 * |β| ^ (-(1 : ℝ)) := by
              rw [mul_pow, ← Real.rpow_natCast (|β| ^ (-(1 : ℝ) / 2)) 2, ← Real.rpow_mul (abs_nonneg β)]; norm_num
          _ = 9 / |β| := by rw [Real.rpow_neg_one, div_eq_mul_inv]
          _ ≤ 9 / δ := div_le_div_of_nonneg_left (by norm_num) hδ_pos hlo
          _ = 9 * (N : ℝ) / (Q : ℝ) := by dsimp only [δ]; field_simp [hN_pos.ne', (show (Q : ℝ) ≠ 0 by positivity)]
      have hleft_le : ‖∫ β in (-(1 / 2) : ℝ)..(-δ), g_β β‖ ≤
          (9 * (N : ℝ) / (Q : ℝ)) * ∫ β in (-(1 / 2) : ℝ)..(-δ), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        calc ‖∫ β in (-(1 / 2) : ℝ)..(-δ), g_β β‖
            ≤ ∫ β in (-(1 / 2) : ℝ)..(-δ), ‖g_β β‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ β in (-(1 / 2) : ℝ)..(-δ),
                (9 * (N : ℝ) / (Q : ℝ)) * ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hg_cont.norm.intervalIntegrable _ _)
                ((continuous_const.mul (((continuous_F_set S_box).comp (by fun_prop)).norm)).intervalIntegrable _ _)
                (fun β hβ => ?_)
              dsimp only [g_β]; rw [norm_mul]
              have habs_lo : δ ≤ |β| := by rw [abs_of_nonpos (by linarith [hβ.2])]; linarith [hβ.2]
              have habs_hi : |β| ≤ 1 / 2 := by rw [abs_of_nonpos (by linarith [hβ.2])]; linarith [hβ.1]
              nlinarith [hW_tail β habs_lo habs_hi, norm_nonneg (F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β))]
      have hright_le : ‖∫ β in δ..(1 / 2), g_β β‖ ≤
          (9 * (N : ℝ) / (Q : ℝ)) * ∫ β in δ..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ := by
        rw [← intervalIntegral.integral_const_mul]
        calc ‖∫ β in δ..(1 / 2), g_β β‖
            ≤ ∫ β in δ..(1 / 2), ‖g_β β‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by linarith)
          _ ≤ ∫ β in δ..(1 / 2),
                (9 * (N : ℝ) / (Q : ℝ)) * ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ := by
              refine intervalIntegral.integral_mono_on (by linarith)
                (hg_cont.norm.intervalIntegrable _ _)
                ((continuous_const.mul (((continuous_F_set S_box).comp (by fun_prop)).norm)).intervalIntegrable _ _)
                (fun β hβ => ?_)
              dsimp only [g_β]; rw [norm_mul]
              have habs_lo : δ ≤ |β| := by rw [abs_of_nonneg (by linarith [hβ.1])]; linarith [hβ.1]
              have habs_hi : |β| ≤ 1 / 2 := by rw [abs_of_nonneg (by linarith [hβ.1])]; linarith [hβ.2]
              nlinarith [hW_tail β habs_lo habs_hi, norm_nonneg (F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β))]
      have hF_sum_le : (∫ β in (-(1 / 2) : ℝ)..(-δ), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) +
          (∫ β in δ..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) ≤ L1_bound := by
        have hF_cont_n : Continuous (fun β : ℝ => ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) :=
          ((continuous_F_set S_box).comp (by fun_prop)).norm
        have hmid_nn : 0 ≤ ∫ β in (-δ)..δ, ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ :=
          intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
        have htot : (∫ β in (-(1 / 2) : ℝ)..(-δ), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) +
            (∫ β in (-δ)..δ, ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) +
            (∫ β in δ..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) =
            ∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ := by
          rw [intervalIntegral.integral_add_adjacent_intervals (hF_cont_n.intervalIntegrable _ _)
            (hF_cont_n.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals (hF_cont_n.intervalIntegrable _ _)
            (hF_cont_n.intervalIntegrable _ _)]
        have hshift_L1 : (∫ β in (-(1 / 2) : ℝ)..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) =
            ∫ u in ((x.2 : ℝ) / (x.1 : ℝ) - 1 / 2)..((x.2 : ℝ) / (x.1 : ℝ) - 1 / 2 + 1),
              ‖F_set S_box (-u)‖ := by
          have h := intervalIntegral.integral_comp_add_left (fun u : ℝ => ‖F_set S_box (-u)‖)
            ((x.2 : ℝ) / (x.1 : ℝ)) (a := -(1 / 2 : ℝ)) (b := 1 / 2)
          have harg : (fun β : ℝ => ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ) + β))‖) =
              fun β : ℝ => ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖ := by
            ext β; congr 2; ring
          rw [harg] at h
          rw [h]
          have h1 : (x.2 : ℝ) / (x.1 : ℝ) + -(1 / 2 : ℝ) = (x.2 : ℝ) / (x.1 : ℝ) - 1 / 2 := by ring
          have h2 : (x.2 : ℝ) / (x.1 : ℝ) + 1 / 2 = (x.2 : ℝ) / (x.1 : ℝ) - 1 / 2 + 1 := by ring
          rw [h1, h2]
        have hle := integral_norm_F_set_topBoxDiv_le hg hb hk hd ((x.2 : ℝ) / (x.1 : ℝ) - 1 / 2)
        linarith
      rw [hshift_arc, hfull_eq, ← mul_sub, norm_mul]
      have hneg_diff : ‖(∫ β in (-δ)..δ, g_β β) - (∫ β in (-(1 / 2) : ℝ)..(1 / 2), g_β β)‖ =
          ‖(∫ β in (-(1 / 2) : ℝ)..(1 / 2), g_β β) - (∫ β in (-δ)..δ, g_β β)‖ := norm_sub_rev _ _
      rw [hneg_diff, hdiff_split]
      have htri := (norm_add_le _ _).trans (add_le_add hleft_le hright_le)
      have hbound : ‖(∫ β in (-(1 / 2) : ℝ)..(-δ), g_β β) + (∫ β in δ..(1 / 2), g_β β)‖ ≤
          (9 * (N : ℝ) / (Q : ℝ)) * L1_bound := by
        have : (9 * (N : ℝ) / (Q : ℝ)) * (∫ β in (-(1 / 2) : ℝ)..(-δ), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) +
            (9 * (N : ℝ) / (Q : ℝ)) * (∫ β in δ..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) =
            (9 * (N : ℝ) / (Q : ℝ)) * ((∫ β in (-(1 / 2) : ℝ)..(-δ), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖) +
              (∫ β in δ..(1 / 2), ‖F_set S_box (-((x.2 : ℝ) / (x.1 : ℝ)) - β)‖)) := by ring
        have hmul := mul_le_mul_of_nonneg_left hF_sum_le (by positivity : 0 ≤ 9 * (N : ℝ) / (Q : ℝ))
        linarith
      exact (mul_le_mul hG_div1 hbound (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
    -- Sum hterm_tail over x ∈ majorIndex Q₀ (card ≤ Q₀^2)
    have hQ02_div_Q : (Q₀ : ℝ) ^ 2 * (9 * (N : ℝ) / (Q : ℝ)) ≤ 36 * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
      have hQ_low : (1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64) ≤ (Q : ℝ) := by
        have hN_le_4P2 : (N : ℝ) ≤ 4 * (P : ℝ) ^ 2 := by
          have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtN_le_2P 2
          rw [Real.sq_sqrt hN_pos.le] at hsq; linarith
        have hN64 : (N : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 32) := by
          calc (N : ℝ) ^ ((1 : ℝ) / 64)
              ≤ (4 * (P : ℝ) ^ 2) ^ ((1 : ℝ) / 64) :=
                Real.rpow_le_rpow hN_pos.le hN_le_4P2 (by norm_num)
            _ = (4 : ℝ) ^ ((1 : ℝ) / 64) * ((P : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 64) :=
                Real.mul_rpow (by norm_num) (by positivity)
            _ ≤ 2 * (P : ℝ) ^ ((1 : ℝ) / 32) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le]
                have h4le : (4 : ℝ) ^ ((1 : ℝ) / 64) ≤ 2 := by
                  have h1 : (4 : ℝ) ^ ((1 : ℝ) / 64) ≤ (4 : ℝ) ^ ((1 : ℝ) / 2) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                  have h2 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by rw [← Real.sqrt_eq_rpow]; norm_num
                  linarith
                have hexp : ((2 : ℕ) : ℝ) * ((1 : ℝ) / 64) = (1 : ℝ) / 32 := by norm_num
                rw [hexp]
                exact mul_le_mul_of_nonneg_right h4le (by positivity)
        linarith
      have hQ02 : (Q₀ : ℝ) ^ 2 ≤ (N : ℝ) ^ ((1 : ℝ) / 128) := by
        calc (Q₀ : ℝ) ^ 2 ≤ ((N : ℝ) ^ ((1 : ℝ) / 256)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg Q₀) hQ₀_le 2
          _ = (N : ℝ) ^ ((1 : ℝ) / 128) := by rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hN_pos.le]; norm_num
      have hN_ratio : (N : ℝ) ^ ((1 : ℝ) / 128) * (9 * (N : ℝ) / ((1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64))) ≤
          36 * (N : ℝ) ^ ((1999 : ℝ) / 2000) := by
        have heq : (N : ℝ) ^ ((1 : ℝ) / 128) * (9 * (N : ℝ) / ((1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64))) =
            36 * (N : ℝ) ^ ((127 : ℝ) / 128) := by
          have h1 : (N : ℝ) ^ ((1 : ℝ) / 128) * (N : ℝ) = (N : ℝ) ^ ((129 : ℝ) / 128) := by
            conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; norm_num
          have h2 : (N : ℝ) ^ ((129 : ℝ) / 128) / (N : ℝ) ^ ((1 : ℝ) / 64) = (N : ℝ) ^ ((127 : ℝ) / 128) := by
            rw [← Real.rpow_sub hN_pos]; norm_num
          calc (N : ℝ) ^ ((1 : ℝ) / 128) * (9 * (N : ℝ) / ((1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64)))
              = 36 * (((N : ℝ) ^ ((1 : ℝ) / 128) * (N : ℝ)) / (N : ℝ) ^ ((1 : ℝ) / 64)) := by ring
            _ = 36 * (N : ℝ) ^ ((127 : ℝ) / 128) := by rw [h1, h2]
        rw [heq]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)) (by norm_num)
      have hdiv : 9 * (N : ℝ) / (Q : ℝ) ≤ 9 * (N : ℝ) / ((1 / 4 : ℝ) * (N : ℝ) ^ ((1 : ℝ) / 64)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_low
      exact (mul_le_mul hQ02 hdiv (by positivity) (by positivity)).trans hN_ratio
    calc ‖∑ x ∈ majorIndex Q₀, ((∫ α in majorArc Q N x.1 x.2, M_arc x α) - Full_arc x)‖
        ≤ ∑ x ∈ majorIndex Q₀, ‖(∫ α in majorArc Q N x.1 x.2, M_arc x α) - Full_arc x‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x ∈ majorIndex Q₀, (9 * (N : ℝ) / (Q : ℝ)) * L1_bound := Finset.sum_le_sum hterm_tail
      _ = ((majorIndex Q₀).card : ℝ) * ((9 * (N : ℝ) / (Q : ℝ)) * L1_bound) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q₀ : ℝ) ^ 2 * ((9 * (N : ℝ) / (Q : ℝ)) * L1_bound) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_majorIndex_le Q₀
      _ = ((Q₀ : ℝ) ^ 2 * (9 * (N : ℝ) / (Q : ℝ))) * L1_bound := by ring
      _ ≤ 36 * (N : ℝ) ^ ((1999 : ℝ) / 2000) * L1_bound :=
          mul_le_mul_of_nonneg_right hQ02_div_Q hL1_nn
  -- Rewrite ∑ x ∈ majorIndex Q₀, Full_arc x to the admissible sum over q ∈ (Icc 1 Q₀).filter IsAdm
  have hfull_rew : (∑ x ∈ majorIndex Q₀, Full_arc x) =
      ∑ q ∈ (Finset.Icc 1 Q₀).filter IsAdm, ∑ a ∈ redRes q,
        (G_gauss q a / (Nat.totient q : ℂ)) ^ 2 *
          ∑ n ∈ S_box, ((cKernel N n : ℝ) : ℂ) * ePhase (-((a : ℝ) * (n : ℝ) / (q : ℝ))) := by
    unfold majorIndex
    rw [Finset.sum_biUnion]
    · have h1 : (∑ q ∈ Finset.Icc 1 Q₀, ∑ x ∈ ((Finset.range q).filter (fun a => Nat.Coprime a q)).image (fun a => (q, a)), Full_arc x) =
          ∑ q ∈ Finset.Icc 1 Q₀, ∑ a ∈ redRes q, Full_arc (q, a) := by
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [Finset.sum_image (fun a _ a' _ h => (Prod.mk.inj h).2)]
        rfl
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun q hq => ?_)
      by_cases hadm : IsAdm q
      · simp only [hadm, ite_true]; rfl
      · simp only [hadm, ite_false]
        refine Finset.sum_eq_zero (fun a ha => ?_)
        have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
        have hcop : Nat.Coprime a q := (Finset.mem_filter.mp ha).2
        dsimp only [Full_arc]
        rw [G_gauss_eq_zero_of_not_isAdm hq1 hcop hadm, zero_div, zero_pow (by norm_num), zero_mul]
    · intro q₁ _ q₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨a₂, _, h2⟩ := Finset.mem_image.mp hx2
      exact hne (Prod.mk.inj h2).1.symm
  -- Combine all four bounds via triangle inequality
  have hdiff_id : ((repLambda P S_box : ℝ) : ℂ) - (∑ x ∈ majorIndex Q₀, Full_arc x) =
      (∫ α in minorSet Q N, F_int α) +
      ((∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
        (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α)) +
      (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) +
      ((∑ x ∈ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) -
        (∑ x ∈ majorIndex Q₀, Full_arc x)) := by
    rw [hrep_eq, hmaj_split, hmaj_part]
    ring
  rw [← hfull_rew, hdiff_id]
  have htri : ‖(∫ α in minorSet Q N, F_int α) +
        ((∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
          (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α)) +
        (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) +
        ((∑ x ∈ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) -
          (∑ x ∈ majorIndex Q₀, Full_arc x))‖ ≤
      ‖∫ α in minorSet Q N, F_int α‖ +
      ‖(∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
        (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α)‖ +
      ‖∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α‖ +
      ‖(∑ x ∈ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) -
        (∑ x ∈ majorIndex Q₀, Full_arc x)‖ := by
    have t1 := norm_add_le
      ((∫ α in minorSet Q N, F_int α) +
        ((∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
          (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α)) +
        (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α))
      ((∑ x ∈ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α) -
        (∑ x ∈ majorIndex Q₀, Full_arc x))
    have t2 := norm_add_le
      ((∫ α in minorSet Q N, F_int α) +
        ((∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
          (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α)))
      (∑ x ∈ majorIndex Q \ majorIndex Q₀, ∫ α in majorArc Q N x.1 x.2, M_arc x α)
    have t3 := norm_add_le
      (∫ α in minorSet Q N, F_int α)
      ((∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, F_int α) -
        (∑ x ∈ majorIndex Q, ∫ α in majorArc Q N x.1 x.2, M_arc x α))
    linarith
  dsimp only [C_err]
  linarith

/-! ## Dyadic Farey Bound and First-Moment Two-Sided Asymptotic -/

lemma dyadic_farey_F_low_bound {g b q_min M r : ℕ} (hg : 10 ≤ g) (hb : b < g)
    (hlog_g : 10 + 2 * Real.log (g : ℝ) ≤ (g : ℝ) ^ ((1 : ℝ) / 100))
    (hqmin : 2 ≤ q_min) (hr_ge : Nat.log g ((2 * M) ^ 2) + 1 ≤ r)
    {W : ℝ} (hW : 0 ≤ W) (w : ℕ → ℝ)
    (hw : ∀ q ∈ Finset.Icc q_min M, 0 ≤ w q ∧ w q ≤ W * (q : ℝ) ^ (-(1 : ℝ) / 2)) :
    (∑ q ∈ Finset.Icc q_min M, w q * ∑ a ∈ redRes q,
        ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) ≤
      20 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (q_min : ℝ) ^ (-(2 : ℝ) / 5) := by
  by_cases hlt : M < q_min
  · have hemp : Finset.Icc q_min M = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    have hg1 : (0 : ℝ) ≤ (g : ℝ) - 1 := by
      have h10 : (10 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
      linarith
    positivity
  push_neg at hlt
  have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (show 0 < g by omega)
  have hg1_nn : (0 : ℝ) ≤ (g : ℝ) - 1 := by
    have h10 : (10 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
    linarith
  -- Partition [q_min, M] into dyadic shells [2^j, 2^(j+1)) for j ∈ [j0, j1]
  set j0 : ℕ := Nat.log 2 q_min
  set j1 : ℕ := Nat.log 2 M
  have hj0_ge : 1 ≤ j0 := Nat.le_log_of_pow_le (by norm_num) (by simpa using hqmin)
  have hj0_le_j1 : j0 ≤ j1 := Nat.log_mono_right hlt
  have hsub_dyadic : Finset.Icc q_min M ⊆
      (Finset.Icc j0 j1).biUnion (fun j => Finset.Ico (max 2 (2 ^ j)) (2 ^ (j + 1))) := by
    intro q hq
    obtain ⟨hqlo, hqhi⟩ := Finset.mem_Icc.mp hq
    set j := Nat.log 2 q
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_Icc.mpr ⟨Nat.log_mono_right hqlo, Nat.log_mono_right hqhi⟩, ?_⟩
    refine Finset.mem_Ico.mpr ⟨max_le (by omega) (Nat.pow_log_le_self 2 (by omega)),
      Nat.lt_pow_succ_log_self (by norm_num) q⟩
  -- Bound each dyadic shell j
  have hshell : ∀ j ∈ Finset.Icc j0 j1,
      (∑ q ∈ (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) (2 ^ (j + 1)),
        w q * ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) ≤
      2 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ j := by
    intro j hj
    obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.mp hj
    set R : ℕ := 2 ^ (j + 1)
    have hR_le_2M : R ≤ 2 * M := by
      have : 2 ^ j ≤ M := (Nat.pow_le_pow_right (by norm_num) hjhi).trans (Nat.pow_log_le_self 2 (by omega))
      dsimp only [R]; rw [pow_succ']; omega
    have hR2 : 2 ≤ R := by
      dsimp only [R]
      have : 2 ^ 1 ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using this
    have hR_div2 : R / 2 = 2 ^ j := by
      dsimp only [R]; rw [pow_succ', Nat.mul_div_right _ (by norm_num)]
    have hLr : Nat.log g (R ^ 2) + 1 ≤ r :=
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.pow_le_pow_left hR_le_2M 2)) 1).trans hr_ge
    have hF_shell := sum_farey_norm_F_set_digitBox_le hg hb hR2 hLr
    rw [hR_div2] at hF_shell
    -- Bound (10 + 2 log g)^L ≤ g^(1/50) * R^(1/50)
    set L : ℕ := Nat.log g (R ^ 2) + 1
    have hlog_pow : (10 + 2 * Real.log (g : ℝ)) ^ L ≤ (g : ℝ) ^ ((1 : ℝ) / 50) * (R : ℝ) ^ ((1 : ℝ) / 50) := by
      have h10_nn : 0 ≤ 10 + 2 * Real.log (g : ℝ) := by
        have h1 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
        linarith [Real.log_nonneg h1]
      have hgL_le : ((g ^ (L - 1) : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
        have hnat : g ^ (L - 1) ≤ R ^ 2 := by
          have : L - 1 = Nat.log g (R ^ 2) := by omega
          rw [this]; exact Nat.pow_log_le_self g (by positivity)
        exact_mod_cast hnat
      have hgL_rpow : (g : ℝ) ^ ((L : ℝ) / 100) ≤ (g : ℝ) ^ ((1 : ℝ) / 100) * (R : ℝ) ^ ((1 : ℝ) / 50) := by
        have hL_eq : (L : ℝ) / 100 = (1 : ℝ) / 100 + ((L - 1 : ℕ) : ℝ) / 100 := by
          have hL1 : 1 ≤ L := by omega
          rw [Nat.cast_sub hL1, Nat.cast_one]; ring
        rw [hL_eq, Real.rpow_add hg_pos]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hpow_eq : (g : ℝ) ^ (((L - 1 : ℕ) : ℝ) / 100) = (((g ^ (L - 1) : ℕ) : ℝ)) ^ ((1 : ℝ) / 100) := by
          rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]; congr 1; ring
        rw [hpow_eq]
        calc (((g ^ (L - 1) : ℕ) : ℝ)) ^ ((1 : ℝ) / 100)
            ≤ ((R : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 100) :=
              Real.rpow_le_rpow (by positivity) hgL_le (by norm_num)
          _ = (R : ℝ) ^ ((1 : ℝ) / 50) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg R)]; norm_num
      have hg100 : (g : ℝ) ^ ((1 : ℝ) / 100) ≤ (g : ℝ) ^ ((1 : ℝ) / 50) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ g by omega)) (by norm_num)
      calc (10 + 2 * Real.log (g : ℝ)) ^ L
          ≤ ((g : ℝ) ^ ((1 : ℝ) / 100)) ^ L := pow_le_pow_left₀ h10_nn hlog_g L
        _ = (g : ℝ) ^ ((L : ℝ) / 100) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hg_pos.le]; congr 1; ring
        _ ≤ (g : ℝ) ^ ((1 : ℝ) / 100) * (R : ℝ) ^ ((1 : ℝ) / 50) := hgL_rpow
        _ ≤ (g : ℝ) ^ ((1 : ℝ) / 50) * (R : ℝ) ^ ((1 : ℝ) / 50) :=
            mul_le_mul_of_nonneg_right hg100 (by positivity)
    -- Weight bound on the shell: w q ≤ W * (2^j)^(-1/2)
    have hw_shell : ∀ q ∈ (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) R,
        w q ≤ W * ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) := by
      intro q hq
      obtain ⟨hqI, hqS⟩ := Finset.mem_inter.mp hq
      have hq_ge : 2 ^ j ≤ q := (le_max_right 2 (2 ^ j)).trans (Finset.mem_Ico.mp hqS).1
      refine (hw q hqI).2.trans (mul_le_mul_of_nonneg_left ?_ hW)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast hq_ge) (by norm_num)
    have hR_2j : ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 50) ≤
        2 * ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ j := by
      have h2j_eq : ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) = (2 : ℝ) ^ (-(j : ℝ) / 2) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      have hR_eq : (R : ℝ) ^ ((1 : ℝ) / 50) = (2 : ℝ) ^ ((1 : ℝ) / 50) * (2 : ℝ) ^ ((j : ℝ) / 50) := by
        dsimp only [R]
        rw [Nat.cast_pow, pow_succ', Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity),
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        congr 2; ring
      rw [h2j_eq, hR_eq]
      have h250 : (2 : ℝ) ^ ((1 : ℝ) / 50) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
      have hexp : (2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 50) ≤ ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ j := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
        linarith
      calc (2 : ℝ) ^ (-(j : ℝ) / 2) * ((2 : ℝ) ^ ((1 : ℝ) / 50) * (2 : ℝ) ^ ((j : ℝ) / 50))
          = (2 : ℝ) ^ ((1 : ℝ) / 50) * ((2 : ℝ) ^ (-(j : ℝ) / 2) * (2 : ℝ) ^ ((j : ℝ) / 50)) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ j := mul_le_mul h250 hexp (by positivity) (by norm_num)
    calc (∑ q ∈ (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) R,
            w q * ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)
        ≤ ∑ q ∈ (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) R,
            (W * ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
              ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ := by
          refine Finset.sum_le_sum (fun q hq => mul_le_mul_of_nonneg_right (hw_shell q hq)
            (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
      _ = (W * ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ∑ q ∈ (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) R,
              ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (W * ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
            ∑ q ∈ Finset.Ico (max 2 (2 ^ j)) R,
              ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
              (fun _ _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _)))
            (by positivity)
      _ ≤ (W * ((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2)) *
            (((g - 1 : ℝ) ^ r) * ((g : ℝ) ^ ((1 : ℝ) / 50) * (R : ℝ) ^ ((1 : ℝ) / 50))) :=
          mul_le_mul_of_nonneg_left
            (hF_shell.trans (mul_le_mul_of_nonneg_left hlog_pow (pow_nonneg hg1_nn r))) (by positivity)
      _ = W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) *
            (((2 ^ j : ℕ) : ℝ) ^ (-(1 : ℝ) / 2) * (R : ℝ) ^ ((1 : ℝ) / 50)) := by ring
      _ ≤ W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (2 * ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ j) :=
          mul_le_mul_of_nonneg_left hR_2j (by positivity)
      _ = 2 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ j := by ring
  -- Sum over j ∈ Icc j0 j1 using geometric series!
  let ρ : ℝ := (2 : ℝ) ^ (-(2 : ℝ) / 5)
  have hρ_pos : 0 < ρ := by dsimp only [ρ]; positivity
  have hρ_lt1 : ρ < 1 := by
    dsimp only [ρ]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hρ_le : ρ ≤ 4 / 5 := by
    dsimp only [ρ]
    -- 2^(-2/5) ≤ 4/5 ↔ 1 ≤ (4/5)^5 * 2^2 = 1024/3125 * 4 = 4096/3125 > 1!
    have hpow5 : ((2 : ℝ) ^ (-(2 : ℝ) / 5)) ^ (5 : ℕ) ≤ (4 / 5 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      have hexp : (-(2 : ℝ) / 5) * (5 : ℕ) = -(2 : ℝ) := by norm_num
      rw [hexp, Real.rpow_neg (by norm_num)]
      norm_num
    by_contra hgt
    push_neg at hgt
    have := pow_lt_pow_left₀ hgt (by norm_num : (0 : ℝ) ≤ 4 / 5) (by norm_num : 5 ≠ 0)
    linarith
  have hgeom : (∑ j ∈ Finset.Icc j0 j1, ρ ^ j) ≤ 5 * ρ ^ j0 := by
    have hrew : (∑ j ∈ Finset.Icc j0 j1, ρ ^ j) = ρ ^ j0 * ∑ t ∈ Finset.range (j1 - j0 + 1), ρ ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun j => j - j0) (fun t => t + j0)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun t ht => Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega))
        (fun j hj => by have := Finset.mem_Icc.mp hj; omega)
        (fun t _ => by omega)
        (fun j hj => by
          have hjlo : j0 ≤ j := (Finset.mem_Icc.mp hj).1
          rw [← pow_add, Nat.add_sub_of_le hjlo])
    rw [hrew, geom_sum_eq hρ_lt1.ne]
    have hle : (ρ ^ (j1 - j0 + 1) - 1) / (ρ - 1) ≤ 5 := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub, div_le_iff₀ (by linarith)]
      have hnn : 0 ≤ ρ ^ (j1 - j0 + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hle (pow_nonneg hρ_pos.le j0)
    linarith
  have hρj0_le : ρ ^ j0 ≤ 2 * (q_min : ℝ) ^ (-(2 : ℝ) / 5) := by
    have hq_lt : (q_min : ℝ) < 2 * ((2 ^ j0 : ℕ) : ℝ) := by
      have hnat : q_min < 2 ^ (j0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) q_min
      rw [pow_succ'] at hnat
      exact_mod_cast hnat
    have h1 : (q_min : ℝ) ^ ((2 : ℝ) / 5) ≤ 2 * ((2 ^ j0 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) := by
      calc (q_min : ℝ) ^ ((2 : ℝ) / 5)
          ≤ (2 * ((2 ^ j0 : ℕ) : ℝ)) ^ ((2 : ℝ) / 5) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hq_lt.le (by norm_num)
        _ = (2 : ℝ) ^ ((2 : ℝ) / 5) * ((2 ^ j0 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ 2 * ((2 ^ j0 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)).trans_eq (Real.rpow_one _)
    have hρ_inv : ρ ^ j0 = (((2 ^ j0 : ℕ) : ℝ) ^ ((2 : ℝ) / 5))⁻¹ := by
      dsimp only [ρ]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_neg (by norm_num)]
      congr 1; ring
    have hq_inv : (q_min : ℝ) ^ (-(2 : ℝ) / 5) = ((q_min : ℝ) ^ ((2 : ℝ) / 5))⁻¹ := by
      rw [show -(2 : ℝ) / 5 = -((2 : ℝ) / 5) by ring, Real.rpow_neg (Nat.cast_nonneg _)]
    rw [hρ_inv, hq_inv]
    have hpos1 : 0 < (q_min : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    have hpos2 : 0 < ((2 ^ j0 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) := by positivity
    rw [inv_le_iff_one_le_mul₀ hpos2]
    have hmul : (q_min : ℝ) ^ ((2 : ℝ) / 5) * ((q_min : ℝ) ^ ((2 : ℝ) / 5))⁻¹ = 1 :=
      mul_inv_cancel₀ hpos1.ne'
    have h2 : 2 * ((q_min : ℝ) ^ ((2 : ℝ) / 5))⁻¹ * ((2 ^ j0 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) ≥ 1 := by
      have := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos1.le)
      linarith
    linarith
  have hcover : (∑ q ∈ Finset.Icc q_min M, w q * ∑ a ∈ redRes q,
        ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖) ≤
      ∑ j ∈ Finset.Icc j0 j1,
        ∑ q ∈ (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) (2 ^ (j + 1)),
          w q * ∑ a ∈ redRes q, ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖ := by
    have hdisj_union : Finset.Icc q_min M =
        (Finset.Icc j0 j1).biUnion (fun j => (Finset.Icc q_min M) ∩ Finset.Ico (max 2 (2 ^ j)) (2 ^ (j + 1))) := by
      ext q
      simp only [Finset.mem_biUnion, Finset.mem_inter]
      constructor
      · intro hq
        have hm := hsub_dyadic hq
        obtain ⟨j, hj, hqS⟩ := Finset.mem_biUnion.mp hm
        exact ⟨j, hj, hq, hqS⟩
      · rintro ⟨_, _, hq, _⟩; exact hq
    conv_lhs => rw [hdisj_union]
    refine le_of_eq (Finset.sum_biUnion ?_)
    intro j_a _ j_b _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hqa hqb
    obtain ⟨_, hqa2⟩ := Finset.mem_inter.mp hqa
    obtain ⟨_, hqb2⟩ := Finset.mem_inter.mp hqb
    obtain ⟨hlo_a, hhi_a⟩ := Finset.mem_Ico.mp hqa2
    obtain ⟨hlo_b, hhi_b⟩ := Finset.mem_Ico.mp hqb2
    have h1a : 2 ^ j_a ≤ q := (le_max_right _ _).trans hlo_a
    have h1b : 2 ^ j_b ≤ q := (le_max_right _ _).trans hlo_b
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (j_a + 1) ≤ 2 ^ j_b := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have hpow : 2 ^ (j_b + 1) ≤ 2 ^ j_a := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  calc (∑ q ∈ Finset.Icc q_min M, w q * ∑ a ∈ redRes q,
          ‖F_set (digitBox g (digitSet g b) r) (-((a : ℝ) / (q : ℝ)))‖)
      ≤ ∑ j ∈ Finset.Icc j0 j1,
          2 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * ρ ^ j :=
        hcover.trans (Finset.sum_le_sum hshell)
    _ = 2 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * ∑ j ∈ Finset.Icc j0 j1, ρ ^ j :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (5 * ρ ^ j0) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ ≤ 2 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (5 * (2 * (q_min : ℝ) ^ (-(2 : ℝ) / 5))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρj0_le (by norm_num)) (by positivity)
    _ = 20 * W * ((g - 1 : ℝ) ^ r) * (g : ℝ) ^ ((1 : ℝ) / 50) * (q_min : ℝ) ^ (-(2 : ℝ) / 5) := by ring

/-! ## Split Approximation for ∑_{n ∈ topBox} cKernel(N, n) e(-n α) -/

lemma sum_cKernel_topBox_split_le {g b k r : ℕ} (hg : 10 ≤ g) (hb : b < g)
    (hr1 : 1 ≤ r) (hrk : r + 1 ≤ k) (α : ℝ) :
    ‖(∑ n ∈ topBox g b k, ((cKernel (g ^ k) n : ℝ) : ℂ) * ePhase (-(α * (n : ℝ))))‖ ≤
      2 * ((topBox g b (k - r)).card : ℝ) * ‖F_set (digitBox g (digitSet g b) r) (-α)‖ +
        4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ) := by
  have hg0 : 0 < g := by omega
  set N : ℕ := g ^ k
  rw [topBox_split_sum (by omega) hr1 (by omega)]
  have hdiff : (∑ u ∈ digitBox g (digitSet g b) r, ∑ v ∈ topBox g b (k - r),
        ((cKernel N (u + g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))) =
      (F_set (digitBox g (digitSet g b) r) (-α) *
        ∑ v ∈ topBox g b (k - r), ((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ)))) +
      (∑ u ∈ digitBox g (digitSet g b) r, ∑ v ∈ topBox g b (k - r),
        (((cKernel N (u + g ^ r * v) - cKernel N (g ^ r * v) : ℝ) : ℂ)) *
          ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))) := by
    have hfac : F_set (digitBox g (digitSet g b) r) (-α) *
        (∑ v ∈ topBox g b (k - r), ((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ)))) =
        ∑ u ∈ digitBox g (digitSet g b) r, ∑ v ∈ topBox g b (k - r),
          ((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ))) := by
      unfold F_set
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      have hph : ePhase (-α * (u : ℝ)) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ))) =
          ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ))) := by
        rw [← ePhase_add]; congr 1; push_cast; ring
      linear_combination ((cKernel N (g ^ r * v) : ℝ) : ℂ) * hph
    rw [hfac, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    push_cast; ring
  rw [hdiff]
  have h1 : ‖F_set (digitBox g (digitSet g b) r) (-α) *
      ∑ v ∈ topBox g b (k - r), ((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ)))‖ ≤
      2 * ((topBox g b (k - r)).card : ℝ) * ‖F_set (digitBox g (digitSet g b) r) (-α)‖ := by
    rw [norm_mul]
    have hsum_v : ‖∑ v ∈ topBox g b (k - r),
        ((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ)))‖ ≤
        2 * ((topBox g b (k - r)).card : ℝ) := by
      calc ‖∑ v ∈ topBox g b (k - r),
              ((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ)))‖
          ≤ ∑ v ∈ topBox g b (k - r),
              ‖((cKernel N (g ^ r * v) : ℝ) : ℂ) * ePhase (-(α * ((g ^ r * v : ℕ) : ℝ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _v ∈ topBox g b (k - r), (2 : ℝ) := by
            refine Finset.sum_le_sum (fun v hv => ?_)
            obtain ⟨hvlo, hvhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hv
            have hgv_ge : 1 ≤ g ^ r * v :=
              Nat.mul_pos (pow_pos hg0 r) (lt_of_lt_of_le (pow_pos hg0 _) hvlo)
            have hgv_le : g ^ r * v ≤ N := by
              have : g ^ r * g ^ (k - r) = N := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
              exact (Nat.mul_le_mul_left (g ^ r) hvhi.le).trans this.le
            rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (cKernel_nonneg N _)]
            exact cKernel_upper hgv_ge hgv_le
        _ = 2 * ((topBox g b (k - r)).card : ℝ) := by
            simp only [Finset.sum_const, nsmul_eq_mul]; ring
    nlinarith [norm_nonneg (F_set (digitBox g (digitSet g b) r) (-α))]
  have h2 : ‖∑ u ∈ digitBox g (digitSet g b) r, ∑ v ∈ topBox g b (k - r),
      (((cKernel N (u + g ^ r * v) - cKernel N (g ^ r * v) : ℝ) : ℂ)) *
        ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))‖ ≤
      4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ) := by
    have hcard_prod : ((digitBox g (digitSet g b) r).card : ℝ) * ((topBox g b (k - r)).card : ℝ) =
        ((topBox g b k).card : ℝ) := by
      have hnat : (digitBox g (digitSet g b) r).card * (topBox g b (k - r)).card = (topBox g b k).card := by
        rw [card_digitBox _ hg0 (digitSet_subset_range g b), card_digitSet hb,
          card_topBox (by omega) hb (by omega), card_topBox (by omega) hb (by omega)]
        have : r + (k - r - 1) = k - 1 := by omega
        calc (g - 1) ^ r * ((topDigitSet g b).card * (g - 1) ^ (k - r - 1))
            = (topDigitSet g b).card * ((g - 1) ^ r * (g - 1) ^ (k - r - 1)) := by ring
          _ = (topDigitSet g b).card * (g - 1) ^ (k - 1) := by rw [← pow_add, this]
      exact_mod_cast hnat
    have hterm : ∀ u ∈ digitBox g (digitSet g b) r, ∀ v ∈ topBox g b (k - r),
        ‖(((cKernel N (u + g ^ r * v) - cKernel N (g ^ r * v) : ℝ) : ℂ)) *
          ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))‖ ≤
          4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) := by
      intro u hu v hv
      have hu_lt : u < g ^ r := Finset.mem_range.mp (Finset.mem_filter.mp hu).1
      obtain ⟨hvlo, hvhi, _⟩ := (mem_topBox_iff (by omega) (by omega)).mp hv
      have hgv_ge : g ^ (k - 1) ≤ g ^ r * v := by
        have : g ^ r * g ^ (k - r - 1) = g ^ (k - 1) := by rw [← pow_add]; congr 1; omega
        exact this ▸ Nat.mul_le_mul_left (g ^ r) hvlo
      have hgv2 : 2 ≤ g ^ r * v := by
        have hgk1 : 2 ≤ g ^ (k - 1) := by
          have : g ^ 1 ≤ g ^ (k - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          simpa using (show 2 ≤ g by omega).trans (by simpa using this)
        exact hgk1.trans hgv_ge
      have hsum_le : g ^ r * v + u ≤ N := by
        have h1 : g ^ r * (v + 1) ≤ g ^ r * g ^ (k - r) := Nat.mul_le_mul_left _ hvhi
        have h2 : g ^ r * g ^ (k - r) = N := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        nlinarith
      rw [norm_mul, norm_ePhase, mul_one, Complex.norm_real, Real.norm_eq_abs, add_comm u (g ^ r * v)]
      have hsub := cKernel_sub_le (N := N) (n₀ := g ^ r * v) (u := u) hgv2 hsum_le
      have hsqrt_le : Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) ≤ Real.sqrt ((g ^ r * v : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast hgv_ge)
      have hsqrt_pos : 0 < Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast pow_pos hg0 (k - 1))
      calc |cKernel N (g ^ r * v + u) - cKernel N (g ^ r * v)|
          ≤ 4 * (u : ℝ) / Real.sqrt ((g ^ r * v : ℕ) : ℝ) := hsub
        _ ≤ 4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) :=
            div_le_div₀ (by positivity) (by exact_mod_cast (show 4 * u ≤ 4 * g ^ r by omega))
              hsqrt_pos hsqrt_le
    calc ‖∑ u ∈ digitBox g (digitSet g b) r, ∑ v ∈ topBox g b (k - r),
            (((cKernel N (u + g ^ r * v) - cKernel N (g ^ r * v) : ℝ) : ℂ)) *
              ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))‖
        ≤ ∑ u ∈ digitBox g (digitSet g b) r,
            ‖∑ v ∈ topBox g b (k - r),
              (((cKernel N (u + g ^ r * v) - cKernel N (g ^ r * v) : ℝ) : ℂ)) *
                ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))‖ := norm_sum_le _ _
      _ ≤ ∑ u ∈ digitBox g (digitSet g b) r,
            ∑ v ∈ topBox g b (k - r),
              ‖(((cKernel N (u + g ^ r * v) - cKernel N (g ^ r * v) : ℝ) : ℂ)) *
                ePhase (-(α * ((u + g ^ r * v : ℕ) : ℝ)))‖ :=
          Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ ≤ ∑ _u ∈ digitBox g (digitSet g b) r, ∑ _v ∈ topBox g b (k - r),
            (4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ)) :=
          Finset.sum_le_sum (fun u hu => Finset.sum_le_sum (fun v hv => hterm u hu v hv))
      _ = 4 * ((g ^ r : ℕ) : ℝ) / Real.sqrt ((g ^ (k - 1) : ℕ) : ℝ) * ((topBox g b k).card : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          rw [← hcard_prod]; ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)


end

end Conjectures.Goldbach.AnfSparseSabuncuMissingDigitPrimeSquares
