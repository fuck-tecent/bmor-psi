import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart017
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart024
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart026
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart027
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart028
import Conjectures.Goldbach.Harper2020RandomMultiplicativeHelsonConjecture.HarperPart031

/- Copyright (c) 2026 Christopher Atherfold, Maxim Gerspach, Jad Hamdan.
Released under the Apache License, Version 2.0 (repository LICENSE).
Source: https://github.com/MaximGerspach/low-moments-extended-rademacher
Revision cc21674259519107483483117f4e7fc042c5ad7b. Adapted to the 4.36 library. -/

/- Source: RMF.Probability.RademacherRestrictedSecondMoment.Drift -/
section HarperUnit124
open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace RMF

variable {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ArithmeticFunction ℂ} {μ : Measure Ω}

lemma blockStatsAdd₂_shift_cutoff_eq {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℂ}
    {μ : Measure Ω} (hX : IsRademacherPrimeValues X μ) {θ σ : ℝ} {k n N : ℕ}
    {s₁ s₂ u₁ u₂ : ℂ} (hkn : k ≤ n) (hnN : n ≤ N) (hkθ : (3 : ℝ) ≤ (k : ℝ) + θ)
    (hre₁ : s₁.re = 1 / 2 + σ) (hre₂ : s₂.re = 1 / 2 + σ)
    (hu₁ : u₁.re = 1 / 2 + σ) (hu₂ : u₂.re = 1 / 2 + σ)
    (hσ : |σ| * Real.log (blockScale θ (k + 1)) ≤ 1) :
    blockMeanAdd₂ X μ (blockCutoff θ N) s₁ s₂ (fun p => ((p : ℕ) : ℂ) ^ (-u₁))
          (primeBlockSub θ k)
        = blockMeanAdd₂ X μ (blockCutoff θ n) s₁ s₂ (fun p => ((p : ℕ) : ℂ) ^ (-u₁))
          (primeBlockSub θ k)
      ∧ ((blockMatchedVarAdd₂ X μ (blockCutoff θ N) s₁ s₂ (fun p => ((p : ℕ) : ℂ) ^ (-u₁))
            (primeBlockSub θ k) : ℝ≥0) : ℝ)
        = ((blockMatchedVarAdd₂ X μ (blockCutoff θ n) s₁ s₂ (fun p => ((p : ℕ) : ℂ) ^ (-u₁))
            (primeBlockSub θ k) : ℝ≥0) : ℝ)
      ∧ blockMatchedCovAdd X μ (blockCutoff θ N) s₁ s₂ (fun p => ((p : ℕ) : ℂ) ^ (-u₁))
            (fun p => ((p : ℕ) : ℂ) ^ (-u₂)) (primeBlockSub θ k)
        = blockMatchedCovAdd X μ (blockCutoff θ n) s₁ s₂ (fun p => ((p : ℕ) : ℂ) ^ (-u₁))
            (fun p => ((p : ℕ) : ℂ) ^ (-u₂)) (primeBlockSub θ k) := by
  have hs₁ : 0 < s₁.re := re_pos_of_block hkθ hre₁ hσ
  have hs₂ : 0 < s₂.re := re_pos_of_block hkθ hre₂ hσ
  have h1 : primeBlockSub θ k ⊆ primesBelowSub (blockCutoff θ N) :=
    primeBlockSub_subset_primesBelowSub θ (hkn.trans hnN)
  have h2 : primeBlockSub θ k ⊆ primesBelowSub (blockCutoff θ n) :=
    primeBlockSub_subset_primesBelowSub θ hkn
  have hw₁ : ∀ p ∈ primeBlockSub θ k, ‖((p : ℕ) : ℂ) ^ (-u₁)‖ ≤ 1 / 5 := fun p hp =>
    norm_prime_cpow_neg_le_fifth_of_mem_primeBlockSub hkθ hu₁ hσ hp
  have hw₂ : ∀ p ∈ primeBlockSub θ k, ‖((p : ℕ) : ℂ) ^ (-u₂)‖ ≤ 1 / 5 := fun p hp =>
    norm_prime_cpow_neg_le_fifth_of_mem_primeBlockSub hkθ hu₂ hσ hp
  refine ⟨blockMeanAdd₂_congr_cutoff hX hs₁ hs₂ h1 h2 hw₁, ?_,
    blockMatchedCovAdd_congr_cutoff hX hs₁ hs₂ h1 h2 hw₁ hw₂⟩
  rw [blockMatchedVarAdd₂_congr_cutoff hX hs₁ hs₂ h1 h2 hw₁]

set_option maxHeartbeats 1000000 in

theorem exists_proposition7_upper_rademacher_of_ratio (Kd Bs : ℝ) (hKd : 0 ≤ Kd)
    (hBs : blockSlope 125 ≤ Bs) :
    ∃ Cst Tsh : ℝ, 0 < Cst ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsRademacherPrimeValues X μ →
        ∀ (θ σ η a : ℝ) (N r n : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → r + n ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          0 ≤ η → η ≤ 1 / 10 → |σ| * Real.log (blockScale θ (r + n + 1)) ≤ η →
          0 < s₁.im → 0 < s₂.im → s₁.im + s₂.im ≤ 1 →
          |s₁.im - s₂.im| ≤ 2 * s₁.im → |s₁.im - s₂.im| ≤ 2 * s₂.im → s₁.im ≠ s₂.im →
          Tsh ≤ |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < r + n →
            |∑ p ∈ primeBlockSub θ m,
                Real.cos (2 * s₁.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
              ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
          (∀ m, m < r + n →
            |∑ p ∈ primeBlockSub θ m,
                Real.cos (2 * s₂.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
              ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
          (∀ m, m < n →
            boxEnvelope (Bs) m + boxEnvelope (Bs) (m + 1)
                + blockWindow m + blockWindow m + 36
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ a → 4 ≤ n →
          4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ (m + r),
                  (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) n
                (fun j => -a - Bs * j) (fun j => a + j + hf j)
                (fun j => -a - Bs * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (a / Real.sqrt n) ^ 2 := by
  classical
  obtain ⟨C₁, hC₁, hdrift₁⟩ := exists_abs_sum_blockMeanAdd₂_shift_sub_le
  obtain ⟨C₂, hC₂, hdrift₂⟩ := exists_abs_sum_blockMeanAdd₂_regression_shift_sub_le
  obtain ⟨C₃, hC₃, hshear⟩ := exists_sum_abs_pairSlopeAdd_shift_le
  obtain ⟨Tc, hTc, hcovb⟩ := exists_abs_blockMatchedCovAdd_shift_le
  obtain ⟨Tv, hTv, hvarb⟩ := exists_blockMatchedVarAdd₂_concrete_top
  have hB : (0 : ℝ) < Bs := lt_of_lt_of_le (blockSlope_pos 125) hBs
  have hRC : (1 : ℝ) ≤ result1Const (1 / 18) (9 / 2) := one_le_result1Const _ _
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have he1 : Real.exp (-(1 / 2 : ℝ)) < 1 := by
    rw [Real.exp_lt_one_iff]
    norm_num
  have hinvpos : (0 : ℝ) < (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ := inv_pos.2 (by linarith)
  
  set DA : ℝ := 4 * Real.exp 2 + 120 * Real.exp 2 + 4 * blockDriftConst
    + 76 * Real.exp 2 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) + 2 * Kd with hDAdef
  have hDA0 : (0 : ℝ) ≤ DA := by
    rw [hDAdef]
    have hbdc : (0 : ℝ) ≤ blockDriftConst := blockDriftConst_nonneg
    have hY : (0 : ℝ) ≤ Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹ :=
      mul_nonneg (Real.exp_pos 1).le hinvpos.le
    have hT : (0 : ℝ) ≤ 76 * Real.exp 2 * (Real.exp 1 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹) :=
      mul_nonneg (by positivity) hY
    linarith [Real.exp_pos (2 : ℝ)]
  have hD0 : (0 : ℝ) < 2 * DA + max C₁ C₂ := by
    have : (0 : ℝ) < max C₁ C₂ := lt_of_lt_of_le hC₁ (le_max_left _ _)
    linarith
  have hbase : (0 : ℝ) < result1Const (1 / 18) (9 / 2) * (1 + 2 * (2 * DA + max C₁ C₂))
      * (15 + Bs + (52 + 4 * Bs) * C₃ + 10 * Real.log 2) := by
    have h2 : (0 : ℝ)
        < 15 + Bs + (52 + 4 * Bs) * C₃ + 10 * Real.log 2 := by
      nlinarith [hB, hC₃, hlog2]
    exact mul_pos (mul_pos (by linarith) (by linarith)) h2
  refine ⟨3 * (result1Const (1 / 18) (9 / 2) * (1 + 2 * (2 * DA + max C₁ C₂))
      * (15 + Bs + (52 + 4 * Bs) * C₃ + 10 * Real.log 2)) ^ 2,
    max (max Tc Tv) 1, by positivity, by positivity, ?_⟩
  intro Ω' _ X μ hX θ σ η a N r n s₁ s₂ hf hθ hrn hre₁ hre₂ hη0 hη1 hσtop
    him₁0 him₂0 hν1 hdif₁ hdif₂ himne hTsh hosc₁ hosc₂ henvc ha hn4 hbig hbig2 hhf
  have hθ0 : (0 : ℝ) ≤ θ := by linarith
  have hσm : ∀ m, m ≤ r + n → |σ| * Real.log (blockScale θ (m + 1)) ≤ η :=
    hsigma_of_top_of_le hσtop
  have hσm1 : ∀ m, m ≤ r + n → |σ| * Real.log (blockScale θ (m + 1)) ≤ 1 :=
    fun m hm => le_trans (hσm m hm) (by linarith)
  
  have hτ0 : 0 < |s₁.im - s₂.im| := abs_pos.2 (sub_ne_zero.2 himne)
  have hτν' : |s₁.im - s₂.im| ≤ s₁.im + s₂.im := by
    rw [abs_le]
    constructor <;> linarith
  have hτ1 : |s₁.im - s₂.im| ≤ 1 := by linarith
  have hνeq : |s₁.im + s₂.im| = s₁.im + s₂.im := abs_of_pos (by linarith)
  have hν0 : 0 < s₁.im + s₂.im := by linarith
  have hexp : (0 : ℝ) < Real.exp ((r : ℝ) + θ) := Real.exp_pos _
  have hτν : |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ)
      ≤ (s₁.im + s₂.im) * Real.exp ((r : ℝ) + θ) :=
    mul_le_mul_of_nonneg_right hτν' hexp.le
  have hTsh1 : (1 : ℝ) ≤ |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ) :=
    le_trans (le_max_right _ _) hTsh
  have hTshν : (1 : ℝ) ≤ (s₁.im + s₂.im) * Real.exp ((r : ℝ) + θ) := by linarith
  have hTc' : Tc ≤ |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hTsh
  have hTcν : Tc ≤ (s₁.im + s₂.im) * Real.exp ((r : ℝ) + θ) := by linarith
  have hTv' : Tv ≤ |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hTsh
  have hm3₀ : (3 : ℝ) ≤ ((0 : ℕ) : ℝ) + θ := by
    push_cast
    linarith
  have hsre₁ : 0 < s₁.re := re_pos_of_block hm3₀ hre₁ (hσm1 0 (by omega))
  have hsre₂ : 0 < s₂.re := re_pos_of_block hm3₀ hre₂ (hσm1 0 (by omega))
  have hrcast : ∀ m : ℕ, (9 : ℝ) ≤ ((m + r : ℕ) : ℝ) + θ := by
    intro m
    push_cast
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  
  have hcovsmall : ∀ M : ℕ, ∀ m, m ≤ n → m + r ≤ M →
      |blockMatchedCovAdd X μ (blockCutoff θ M) s₁ s₂
        (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
        (primeBlockSub θ (m + r))| ≤ 1 / 100 := fun M m hm hmM =>
    hcovb Ω' X μ hX θ σ (|s₁.im - s₂.im|) (s₁.im + s₂.im) M r m s₁ s₂ hθ hmM
      hre₁ hre₂ (hσm1 (m + r) (by omega)) hτ0 hτ1 rfl hTc' hν0 hν1 hνeq hTcν
  
  have hvargen : ∀ u : ℂ, u.re = 1 / 2 + σ → 0 < u.im → u.im ≤ 1 →
      |s₁.im - s₂.im| ≤ 2 * u.im →
      ∀ M : ℕ, ∀ m, m ≤ n → m + r ≤ M →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ M) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-u)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff θ M) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-u)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ) ≤ 9 := by
    intro u hu hul huu hud M m hm hmr
    have hexpm : Real.exp ((r : ℝ) + θ) ≤ Real.exp (((m + r : ℕ) : ℝ) + θ) := by
      refine Real.exp_le_exp.2 ?_
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hsq : (2 * u.im) ^ 2 ≤ Real.exp (((m + r : ℕ) : ℝ) + θ) := by
      have h1 : (2 * u.im) ^ 2 ≤ 4 := by nlinarith only [hul, huu]
      have h2 : (4 : ℝ) ≤ Real.exp (((m + r : ℕ) : ℝ) + θ) := by
        linarith [hrcast m, Real.add_one_le_exp (((m + r : ℕ) : ℝ) + θ)]
      linarith
    have hTvm : Tv ≤ 2 * u.im * Real.exp (((m + r : ℕ) : ℝ) + θ) := by
      have hstep : |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ)
          ≤ 2 * u.im * Real.exp (((m + r : ℕ) : ℝ) + θ) := by
        have ha : |s₁.im - s₂.im| ≤ 2 * u.im := hud
        calc |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ)
            ≤ 2 * u.im * Real.exp ((r : ℝ) + θ) :=
              mul_le_mul_of_nonneg_right ha hexp.le
          _ ≤ 2 * u.im * Real.exp (((m + r : ℕ) : ℝ) + θ) :=
              mul_le_mul_of_nonneg_left hexpm (by linarith)
      linarith
    exact hvarb Ω' X μ hX θ σ η (m + r) (blockCutoff θ M) s₁ s₂ u
      (fun p => ((p : ℕ) : ℂ) ^ (-u)) hsre₁ hsre₂ hre₁ hre₂ hu (hrcast m) hθ0 hη0 hη1
      (hσm (m + r) (by omega)) (by linarith) hsq hTvm (fun _ _ => rfl)
      (primeBlockSub_subset_primesBelowSub θ hmr)
  have hvar₁ := hvargen s₁ hre₁ him₁0 (by linarith) hdif₁
  have hvar₂ := hvargen s₂ hre₂ him₂0 (by linarith) hdif₂
  
  have hθ' : (125 : ℝ) ≤ θ + r := by
    have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    linarith
  have hσtop' : |σ| * Real.log (blockScale (θ + r) (n + 1)) ≤ 1 := by
    rw [blockScale_add_nat, show n + 1 + r = n + r + 1 from by omega]
    exact hσm1 (n + r) (by omega)
  have hV₁' : ∀ m, m < n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff (θ + r) (N - r)) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub (θ + r) m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff (θ + r) (N - r)) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub (θ + r) m) : ℝ≥0) : ℝ) ≤ 9 := by
    intro m hm
    rw [blockCutoff_add_nat, primeBlockSub_add_nat, show N - r + r = N from by omega]
    exact hvar₁ N m (by omega) (by omega)
  have hV₂' : ∀ m, m < n →
      1 / 8 ≤ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff (θ + r) (N - r)) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub (θ + r) m) : ℝ≥0) : ℝ)
        ∧ 2 * ((blockMatchedVarAdd₂ X μ (blockCutoff (θ + r) (N - r)) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub (θ + r) m) : ℝ≥0) : ℝ) ≤ 9 := by
    intro m hm
    rw [blockCutoff_add_nat, primeBlockSub_add_nat, show N - r + r = N from by omega]
    exact hvar₂ N m (by omega) (by omega)
  have hcov' : ∀ m, m < n → |blockMatchedCovAdd X μ (blockCutoff (θ + r) (N - r)) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
      (primeBlockSub (θ + r) m)| ≤ 1 / 100 := by
    intro m hm
    rw [blockCutoff_add_nat, primeBlockSub_add_nat, show N - r + r = N from by omega]
    exact hcovsmall N m (by omega) (by omega)
  have henvc' : ∀ m, m < n →
      (boxEnvelope (Bs) m + boxEnvelope (Bs) (m + 1) + blockWindow m)
          + blockWindow m + 36
        ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1))) := by
    intro m hm
    linarith [henvc m hm]
  obtain ⟨Ω₂, mΩ₂, Q, Nb, hQ, hNbm, hNbi, hNblaw, hcmpAll⟩ :=
    exists_isBoxComparison_rademacher_of_range
      (M := fun m => boxEnvelope (Bs) m + boxEnvelope (Bs) (m + 1)
        + blockWindow m)
      hX hθ' (by omega : n ≤ N - r) hre₁ hre₂ hσtop' hV₁' hV₂' hcov' henvc'
  have hcut : blockCutoff (θ + r) (N - r) = blockCutoff θ N := by
    rw [blockCutoff_add_nat, show N - r + r = N from by omega]
  simp only [hcut, primeBlockSub_add_nat] at hNblaw hcmpAll
  
  have hVn₁ : ∀ m, m < n → 1 / 16 ≤ ((blockMatchedVarAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
      (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ) := by
    intro m hm
    linarith [(hvar₁ (r + n) m (by omega) (by omega)).1]
  set m₁ : ℕ → ℝ := fun i => if i < n then blockMeanAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
    (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (i + r)) else 0 with hm₁def
  set m₂ : ℕ → ℝ := fun i => if i < n then blockMeanAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
    (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (i + r)) else 0 with hm₂def
  set V₁ : ℕ → ℝ := fun i => if i < n then ((blockMatchedVarAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
    (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (i + r)) : ℝ≥0) : ℝ) else 1 with hV₁def
  set V₂ : ℕ → ℝ := fun i => if i < n then ((blockMatchedVarAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
    (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (i + r)) : ℝ≥0) : ℝ) else 1 with hV₂def
  set cvv : ℕ → ℝ := fun i => if i < n then blockMatchedCovAdd X μ (blockCutoff θ (r + n)) s₁ s₂
    (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
    (primeBlockSub θ (i + r)) else 0 with hcvvdef
  have hbr : ∀ i, i < n → (1 / 16 ≤ V₁ i ∧ V₁ i ≤ 9 / 2) ∧ (1 / 16 ≤ V₂ i ∧ V₂ i ≤ 9 / 2) := by
    intro i hi
    rw [hV₁def, hV₂def]
    simp only [if_pos hi]
    obtain ⟨a₁, b₁⟩ := hvar₁ (r + n) i (by omega) (by omega)
    obtain ⟨a₂, b₂⟩ := hvar₂ (r + n) i (by omega) (by omega)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hlo₁ : ∀ i, (1 : ℝ) / 18 ≤ V₁ i := by
    intro i
    by_cases hi : i < n
    · linarith [(hbr i hi).1.1]
    · rw [hV₁def]
      simp only [if_neg hi]
      norm_num
  have hhi₁ : ∀ i, V₁ i ≤ 9 / 2 := by
    intro i
    by_cases hi : i < n
    · linarith [(hbr i hi).1.2]
    · rw [hV₁def]
      simp only [if_neg hi]
      norm_num
  have hres₁ : ∀ i, (1 : ℝ) / 18 ≤ pairResidVar (V₁ i) (V₂ i) (cvv i)
      ∧ pairResidVar (V₁ i) (V₂ i) (cvv i) ≤ 9 / 2 := by
    intro i
    by_cases hi : i < n
    · obtain ⟨⟨h₁l, h₁u⟩, ⟨h₂l, h₂u⟩⟩ := hbr i hi
      have hcv : |cvv i| ≤ 1 / 100 := by
        rw [hcvvdef]
        simp only [if_pos hi]
        exact hcovsmall (r + n) i (by omega) (by omega)
      have hcs := (abs_pairSlope_le_and_cs_of_abs_le h₁l h₂l hcv).2
      have hb := pairResidVar_bracket (by linarith : (0 : ℝ) < V₁ i) (by linarith)
        (by linarith) hcs
      constructor <;> linarith [hb.1, hb.2]
    · rw [hV₁def, hV₂def, hcvvdef]
      simp only [if_neg hi, pairResidVar]
      norm_num
  
  have hDAle : driftConstAdd Kd θ ≤ DA := by
    rw [hDAdef]
    exact driftConstAdd_le hθ0
  have hd₁ : ∀ j, j ≤ n → |(∑ i ∈ Finset.range j, m₁ i) - (j : ℝ)|
      ≤ 2 * DA + max C₁ C₂ := by
    intro j hj
    have hcongr : (∑ i ∈ Finset.range j, m₁ i)
        = ∑ i ∈ Finset.range j, blockMeanAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
            (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (i + r)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < n := by
        have := Finset.mem_range.1 hi
        omega
      rw [hm₁def]
      simp only [if_pos hin]
    rw [hcongr]
    have h := hdrift₁ Ω' X μ hX θ σ (|s₁.im - s₂.im|) (s₁.im + s₂.im) Kd (r + n) r j s₁ s₂
      hθ (by omega) hre₁ hre₂ (hσm1 (r + n) le_rfl) hKd (fun m hm => hosc₁ m (by omega))
      hτ0 hτ1 rfl hTsh1 hν0 hν1 hνeq hTshν
    linarith [le_max_left C₁ C₂]
  have hd₂ : ∀ j, j ≤ n →
      |(∑ i ∈ Finset.range j, (m₂ i - pairSlope (V₁ i) (cvv i) * m₁ i)) - (j : ℝ)|
        ≤ 2 * DA + max C₁ C₂ := by
    intro j hj
    have hcongr : (∑ i ∈ Finset.range j, (m₂ i - pairSlope (V₁ i) (cvv i) * m₁ i))
        = ∑ i ∈ Finset.range j,
            (blockMeanAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₂)) (primeBlockSub θ (i + r))
              - pairSlope ((blockMatchedVarAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (i + r)) : ℝ≥0) : ℝ)
                (blockMatchedCovAdd X μ (blockCutoff θ (r + n)) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                  (primeBlockSub θ (i + r)))
                * blockMeanAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
                  (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (i + r))) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hin : i < n := by
        have := Finset.mem_range.1 hi
        omega
      rw [hm₁def, hm₂def, hV₁def, hcvvdef]
      simp only [if_pos hin]
    rw [hcongr]
    have h := hdrift₂ Ω' X μ hX θ σ (|s₁.im - s₂.im|) (s₁.im + s₂.im) Kd (r + n) r j s₁ s₂
      hθ (by omega) hre₁ hre₂ (hσm1 (r + n) le_rfl) hKd (fun m hm => hosc₂ m (by omega))
      hτ0 hτ1 rfl hTsh1 hν0 hν1 hνeq hTshν (fun m hm => hVn₁ m (by omega))
    linarith [le_max_right C₁ C₂]
  
  obtain ⟨hM0, hMup, hMlin⟩ := boxEnvelope_spec hB a
  have hKb : (∑ m ∈ Finset.range n, |pairSlope (V₁ m) (cvv m)|
        * (boxEnvelope (Bs) m + boxEnvelope (Bs) (m + 1)))
      ≤ (52 + 4 * Bs) * C₃ := by
    have hstep : ∀ m ∈ Finset.range n,
        |pairSlope (V₁ m) (cvv m)|
            * (boxEnvelope (Bs) m + boxEnvelope (Bs) (m + 1))
          ≤ (52 + 4 * Bs) * (((m : ℝ) + 1) * |pairSlope
              ((blockMatchedVarAdd₂ X μ (blockCutoff θ (r + n)) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (primeBlockSub θ (m + r)) : ℝ≥0) : ℝ)
              (blockMatchedCovAdd X μ (blockCutoff θ (r + n)) s₁ s₂
                (fun p => ((p : ℕ) : ℂ) ^ (-s₁)) (fun p => ((p : ℕ) : ℂ) ^ (-s₂))
                (primeBlockSub θ (m + r)))|) := by
      intro m hm
      have hmn : m < n := Finset.mem_range.1 hm
      have hgen : ∀ (x : ℝ) (i : ℕ), 0 ≤ x →
          x * (boxEnvelope (Bs) i + boxEnvelope (Bs) (i + 1))
            ≤ (52 + 4 * Bs) * (((i : ℝ) + 1) * x) := by
        intro x i hx
        nlinarith only [hMlin i, hx]
      rw [hV₁def, hcvvdef]
      simp only [if_pos hmn]
      exact hgen _ m (abs_nonneg _)
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact hshear Ω' X μ hX θ σ (|s₁.im - s₂.im|) (s₁.im + s₂.im) (r + n) r n s₁ s₂
      hθ (by omega) hre₁ hre₂ (hσm1 (r + n) le_rfl) hτ0 hτ1 rfl hTsh1 hν0 hν1 hνeq hTshν hVn₁
  
  haveI hP : IsProbabilityMeasure (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
      (blockCutoff θ N) s₁ s₂ μ) :=
    isProbabilityMeasure_tiltedMeasure₂_rademacher hX (blockCutoff θ N) hsre₁ hsre₂
  have hcmp : IsBoxComparison (tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
      (blockCutoff θ N) s₁ s₂ μ) Q
      (fun m => (fun m' ω => ∑ p ∈ primeBlockSub θ (m' + r),
        (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
          localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) (m + ⌊a⌋₊))
      (fun m => Nb (m + ⌊a⌋₊)) (fun m => blockWindow (m + ⌊a⌋₊))
      (fun m => (fun i => boxEnvelope (Bs) i
        + boxEnvelope (Bs) (i + 1) + blockWindow i) (m + ⌊a⌋₊)) (n - ⌊a⌋₊) (1 / 2) := by
    by_cases hk : ⌊a⌋₊ ≤ n
    · have h := hcmpAll ⌊a⌋₊ hk
      rwa [show (2 : ℝ) * (1 / 4) = 1 / 2 from by norm_num] at h
    · rw [show n - ⌊a⌋₊ = 0 from by omega]
      exact isBoxComparison_zero _ _ _ _ (by norm_num)
  have hlawcap : ∀ i, i < n →
      Q.map (Nb i) = gaussianPairLaw (m₁ i) (m₂ i) (V₁ i) (V₂ i) (cvv i) := by
    intro i hi
    have hkθ : (3 : ℝ) ≤ ((i + r : ℕ) : ℝ) + θ := by linarith [hrcast i]
    obtain ⟨e₁, ev₁, _⟩ := blockStatsAdd₂_shift_cutoff_eq (u₁ := s₁) (u₂ := s₁) hX
      (by omega : i + r ≤ r + n) (by omega : r + n ≤ N) hkθ hre₁ hre₂ hre₁ hre₁
      (hσm1 (i + r) (by omega))
    obtain ⟨e₂, ev₂, _⟩ := blockStatsAdd₂_shift_cutoff_eq (u₁ := s₂) (u₂ := s₂) hX
      (by omega : i + r ≤ r + n) (by omega : r + n ≤ N) hkθ hre₁ hre₂ hre₂ hre₂
      (hσm1 (i + r) (by omega))
    obtain ⟨_, _, ecov⟩ := blockStatsAdd₂_shift_cutoff_eq (u₁ := s₁) (u₂ := s₂) hX
      (by omega : i + r ≤ r + n) (by omega : r + n ≤ N) hkθ hre₁ hre₂ hre₁ hre₂
      (hσm1 (i + r) (by omega))
    rw [hm₁def, hm₂def, hV₁def, hV₂def, hcvvdef]
    simp only [if_pos hi]
    rw [← e₁, ← e₂, ← ev₁, ← ev₂, ← ecov]
    exact hNblaw i (by omega)
  
  refine proposition7_upper_of_law (nlaw := n) (m₁ := m₁) (m₂ := m₂) (V₁ := V₁) (V₂ := V₂)
    (cv := cvv) hNbm hNbi hlawcap
    (by norm_num : (0 : ℝ) < 1 / 18) hlo₁ hhi₁ (fun i => (hres₁ i).1) (fun i => (hres₁ i).2)
    hD0.le (by positivity) hB _ hP _ blockWindow (boxEnvelope (Bs))
    (fun i => boxEnvelope (Bs) i + boxEnvelope (Bs) (i + 1)
      + blockWindow i) n (1 / 2) a hf le_rfl
    (fun m => Finset.measurable_sum _ fun p _ =>
      ((measurable_localLogAdd _).comp (hX.measurable (p : ℕ) p.2)).prodMk
        ((measurable_localLogAdd _).comp (hX.measurable (p : ℕ) p.2)))
    hd₁ hd₂ (fun m => blockWindow_pos m) (fun j _ => sum_inv_sq_range_le_two j)
    (fun j => hM0 j) (fun j hj _ => hMup j hj) (fun m _ => le_refl _) hKb (by norm_num) le_rfl
    hcmp ha hn4 hbig hbig2 hhf

theorem exists_proposition7_upper_rademacher (Kd Bs : ℝ) (hKd : 0 ≤ Kd)
    (hBs : blockSlope 125 ≤ Bs) :
    ∃ Cst Tsh : ℝ, 0 < Cst ∧ 0 < Tsh ∧
      ∀ (Ω' : Type*) [MeasurableSpace Ω'] (X : ℕ → Ω' → ℂ) (μ : Measure Ω'),
        IsRademacherPrimeValues X μ →
        ∀ (θ σ η a : ℝ) (N r n : ℕ) (s₁ s₂ : ℂ) (hf : ℕ → ℝ),
          (125 : ℝ) ≤ θ → r + n ≤ N →
          s₁.re = 1 / 2 + σ → s₂.re = 1 / 2 + σ →
          0 ≤ η → η ≤ 1 / 10 → |σ| * Real.log (blockScale θ (r + n + 1)) ≤ η →
          1 / 3 ≤ s₁.im → s₁.im ≤ 1 / 2 → 1 / 3 ≤ s₂.im → s₂.im ≤ 1 / 2 → s₁.im ≠ s₂.im →
          Tsh ≤ |s₁.im - s₂.im| * Real.exp ((r : ℝ) + θ) →
          (∀ m, m < r + n →
            |∑ p ∈ primeBlockSub θ m,
                Real.cos (2 * s₁.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
              ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
          (∀ m, m < r + n →
            |∑ p ∈ primeBlockSub θ m,
                Real.cos (2 * s₂.im * Real.log ((p : ℕ) : ℝ)) * ((p : ℕ) : ℝ) ^ (-1 - 2 * σ)|
              ≤ 2 / 3 * (Kd * Real.exp (-(m : ℝ)))) →
          (∀ m, m < n →
            boxEnvelope (Bs) m + boxEnvelope (Bs) (m + 1)
                + blockWindow m + blockWindow m + 36
              ≤ 1 / 40 * Real.sqrt (Real.log (blockScale (θ + r) (m + 1)))) →
          max 1 (result1Threshold (1 / 18) (9 / 2)) ≤ a → 4 ≤ n →
          4 * Real.log n ^ 20 ≤ (n : ℝ) → 4 * Real.log n ^ 8 ≤ (n : ℝ) * (1 / 18) →
          (∀ j, 1 ≤ j → j ≤ n → |hf j| ≤ 10 * Real.log j) →
            ((tiltedMeasure₂ (fun ω => squarefreeExtension fun p => X p ω)
                (blockCutoff θ N) s₁ s₂ μ)
              (barrierEventPair
                (fun m ω => ∑ p ∈ primeBlockSub θ (m + r),
                  (localLogAdd (((p : ℕ) : ℂ) ^ (-s₁)) (X (p : ℕ) ω),
                    localLogAdd (((p : ℕ) : ℂ) ^ (-s₂)) (X (p : ℕ) ω))) n
                (fun j => -a - Bs * j) (fun j => a + j + hf j)
                (fun j => -a - Bs * j) (fun j => a + j + hf j))).toReal
              ≤ Cst * min 1 (a / Real.sqrt n) ^ 2 := by
  obtain ⟨Cst, Tsh, hCst, hTsh, H⟩ := exists_proposition7_upper_rademacher_of_ratio Kd Bs hKd hBs
  refine ⟨Cst, Tsh, hCst, hTsh, ?_⟩
  intro Ω' _ X μ hX θ σ η a N r n s₁ s₂ hf hθ hrn hre₁ hre₂ hη0 hη1 hσtop
    him₁l him₁u him₂l him₂u himne hTsh' hosc₁ hosc₂ henvc ha hn4 hbig hbig2 hhf
  have hd : |s₁.im - s₂.im| ≤ 1 / 6 := by
    rw [abs_le]
    constructor <;> linarith
  exact H Ω' X μ hX θ σ η a N r n s₁ s₂ hf hθ hrn hre₁ hre₂ hη0 hη1 hσtop (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) himne hTsh' hosc₁ hosc₂ henvc ha
    hn4 hbig hbig2 hhf

end RMF
end HarperUnit124
