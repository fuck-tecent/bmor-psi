import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.ShiftedMomentA

namespace KcTwoCoeff

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private lemma sq_norm_sub_le (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
  nlinarith [sq_nonneg (‖u‖ - ‖v‖), norm_nonneg (u - v)]

private lemma L2_sub_bound {F J : AddCircle (1 : ℝ) → ℂ} {A B : ℝ}
    (hF : MemLp F 2 haarAddCircle) (hJ : MemLp J 2 haarAddCircle)
    (hFA : ∫ x, ‖F x‖ ^ 2 ∂haarAddCircle ≤ A)
    (hJB : ∫ x, ‖J x‖ ^ 2 ∂haarAddCircle ≤ B) :
    ∫ x, ‖F x - J x‖ ^ 2 ∂haarAddCircle ≤ 2 * A + 2 * B := by
  have hD : MemLp (fun x => F x - J x) 2 haarAddCircle := hF.sub hJ
  have hD2 : Integrable (fun x => ‖F x - J x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm hD.aestronglyMeasurable).mp hD
  have hintF : Integrable (fun x => ‖F x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hF
  have hintJ : Integrable (fun x => ‖J x‖ ^ 2) haarAddCircle :=
    (memLp_two_iff_integrable_sq_norm hJ.aestronglyMeasurable).mp hJ
  have h1 : ∫ x, ‖F x - J x‖ ^ 2 ∂haarAddCircle ≤
      ∫ x, (2 * ‖F x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle :=
    MeasureTheory.integral_mono hD2 ((hintF.const_mul 2).add (hintJ.const_mul 2))
      (fun x => sq_norm_sub_le (F x) (J x))
  have h2 : ∫ x, (2 * ‖F x‖ ^ 2 + 2 * ‖J x‖ ^ 2) ∂haarAddCircle =
      2 * (∫ x, ‖F x‖ ^ 2 ∂haarAddCircle) + 2 * (∫ x, ‖J x‖ ^ 2 ∂haarAddCircle) := by
    rw [MeasureTheory.integral_add (hintF.const_mul 2) (hintJ.const_mul 2),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
  exact h1.trans (h2.le.trans (add_le_add (mul_le_mul_of_nonneg_left hFA (by norm_num))
    (mul_le_mul_of_nonneg_left hJB (by norm_num))))

private lemma circleDiscrepancy_L2_le {N CJ : ℝ} (hN : 3 ≤ N)
    (hJ_en : ∫ x : AddCircle (1 : ℝ), ‖arcModel N (arcQ N) (arcQ N) (majorProfile N) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * N * Real.log (3 * N)) :
    ∫ x : AddCircle (1 : ℝ), ‖circleDiscrepancy N x‖ ^ 2 ∂haarAddCircle ≤
      (800 + 2 * CJ) * N * Real.log (3 * N) := by
  have hN0 : 0 < N := by linarith
  have hS_cont : Continuous (positiveFrequencySeries (mangoldtWeight N)) :=
    series_continuous (mangoldtWeight_summable (by linarith))
  have hS2 : MemLp (positiveFrequencySeries (mangoldtWeight N)) 2 haarAddCircle := by
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
      (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
  have hJ2 : MemLp (arcModel N (arcQ N) (arcQ N) (majorProfile N)) 2 haarAddCircle :=
    arcModel_memLp N (arcQ N) (arcQ N) (majorProfile N) (majorProfile_continuous hN0) 2
  have h := L2_sub_bound hS2 hJ2 (mangoldt_series_energy_sharp hN) hJ_en
  have heq : 2 * (400 * N * Real.log (3 * N)) + 2 * (CJ * N * Real.log (3 * N)) =
      (800 + 2 * CJ) * N * Real.log (3 * N) := by ring
  rwa [heq] at h

private lemma integral_nsmul_norm_pow_haarAddCircle {A k : ℕ} (hA : 0 < A)
    {g : AddCircle (1 : ℝ) → ℂ} (hg : AEStronglyMeasurable g haarAddCircle) :
    ∫ x, ‖g (A • x)‖ ^ k ∂haarAddCircle = ∫ z, ‖g z‖ ^ k ∂haarAddCircle := by
  have hf : AEStronglyMeasurable (fun z => ‖g z‖ ^ k) haarAddCircle := hg.norm.pow k
  exact integral_nsmul_haarAddCircle (f := fun z => ‖g z‖ ^ k) hA hf

private lemma integral_shift_nsmul_norm_pow_haarAddCircle {A k : ℕ} (hA : 0 < A)
    {g : AddCircle (1 : ℝ) → ℂ} (y : ℝ) (hg : AEStronglyMeasurable g haarAddCircle) :
    ∫ x, ‖g (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ k ∂haarAddCircle =
      ∫ z, ‖g z‖ ^ k ∂haarAddCircle := by
  have h0 : ∫ x, ‖g (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ k ∂haarAddCircle =
      ∫ x, ‖g (A • x)‖ ^ k ∂haarAddCircle :=
    MeasureTheory.integral_add_right_eq_self (μ := haarAddCircle) (fun x => ‖g (A • x)‖ ^ k) (y : AddCircle (1 : ℝ))
  rw [h0]
  exact integral_nsmul_norm_pow_haarAddCircle hA hg

private lemma arcMid_scaled_L4_le {N y : ℝ} {A B Q0 Q_A Qmax m : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hQ0_2A : 2 * A ≤ Q0) (hQ0A : Q0 ≤ Q_A)
    (h3QA : 3 * (Q_A : ℝ) ^ 2 ≤ N / (A : ℝ)) (hQmax_pos : (0 : ℝ) < (Qmax : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hwA_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ)) ≤ arcWidth (N / (A : ℝ)) (Q_A : ℝ) q)
    (hQ0_ratio : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ))
    (hann_L4 : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ)) :
    let wIn : ℕ → ℝ := fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    ∫ x : AddCircle (1 : ℝ),
      ‖arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ 4 ∂haarAddCircle ≤
      256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
  intro wIn wA
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hN0 : 0 < N := by nlinarith [(le_div_iff₀ hA').mp hNA]
  have hL_nn : 0 ≤ Real.log (3 * (N / (A : ℝ))) := Real.log_nonneg (by linarith)
  have hLA_le : Real.log (3 * (N / (A : ℝ))) ≤ Real.log (3 * N) :=
    Real.log_le_log (by positivity) (by have := div_le_self hN0.le hA1; linarith)
  have hL3 : (Real.log (3 * (N / (A : ℝ)))) ^ 3 ≤ (Real.log (3 * N)) ^ 3 := pow_le_pow_left₀ hL_nn hLA_le 3
  have hshift : ∫ x, ‖arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ 4 ∂haarAddCircle =
      ∫ z, ‖arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA z‖ ^ 4 ∂haarAddCircle :=
    integral_shift_nsmul_norm_pow_haarAddCircle hA y (arcMid_memLp hNA0 (Q0 / A) Q0 wIn wA 4).aestronglyMeasurable
  rw [hshift]
  have hQlo_ge1 : 1 ≤ Q0 / A := Nat.le_div_iff_mul_le hA |>.mpr (by omega)
  have hwIn_eq : wIn = fun q : ℕ => 1 / ((64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) * (q : ℝ)) := by
    ext q; dsimp only [wIn]; ring
  rw [hwIn_eq]
  have hbd := arcMid_L4_le hNA hQlo_ge1 (Nat.div_le_self Q0 A) hQ0A h3QA (by positivity : 0 < 64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ))
    (fun q hq1 hq2 => ⟨by
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
      have h16 : (16 : ℝ) ≤ 64 * (A : ℝ) := by linarith
      have hm := mul_le_mul_of_nonneg_right h16 (by positivity : (0 : ℝ) ≤ (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
      exact one_div_le_one_div_of_le (by positivity) (by linarith),
      hwA_le q hq1 hq2⟩)
  have hT1 : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * ((Q0 / A : ℕ) : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by
    have hdiv : ((Q0 / A : ℕ) : ℝ) ≤ (Q0 : ℝ) := by exact_mod_cast Nat.div_le_self Q0 A
    exact (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans hann_L4
  have hT2 : 32 * (N / (A : ℝ)) ^ 3 / ((Q0 / A : ℕ) : ℝ) ^ 2 ≤
      128 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by
    have hQ0_le_2AQlo : (Q0 : ℝ) ≤ 2 * (A : ℝ) * ((Q0 / A : ℕ) : ℝ) := by
      have hnat : Q0 ≤ 2 * A * (Q0 / A) := by
        have h1 := Nat.div_add_mod Q0 A
        have h2 := Nat.mod_lt Q0 hA
        have h3 : A ≤ A * (Q0 / A) := Nat.le_mul_of_pos_right A hQlo_ge1
        have h4 : 2 * A * (Q0 / A) = A * (Q0 / A) + A * (Q0 / A) := by ring
        omega
      exact_mod_cast hnat
    have hQlo_lb : (A : ℝ) * (B : ℝ) ^ 2 * Real.sqrt N / (2 * (m : ℝ) ^ (1 / 4 : ℝ)) ≤ ((Q0 / A : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ 2 * (A : ℝ) * ((Q0 / A : ℕ) : ℝ) :=
        hQ0_ratio.trans hQ0_le_2AQlo
      have h2 := (div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ (1 / 4 : ℝ))).mp h1
      have h3 : (A : ℝ) * ((A : ℝ) * (B : ℝ) ^ 2 * Real.sqrt N) ≤
          (A : ℝ) * (((Q0 / A : ℕ) : ℝ) * (2 * (m : ℝ) ^ (1 / 4 : ℝ))) := by linarith
      exact le_of_mul_le_mul_left h3 hA'
    have hQlo_sq : (A : ℝ) ^ 2 * (B : ℝ) ^ 4 * N / (4 * Real.sqrt (m : ℝ)) ≤ ((Q0 / A : ℕ) : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hQlo_lb 2
      have heq : ((A : ℝ) * (B : ℝ) ^ 2 * Real.sqrt N / (2 * (m : ℝ) ^ (1 / 4 : ℝ))) ^ 2 =
          (A : ℝ) ^ 2 * (B : ℝ) ^ 4 * N / (4 * Real.sqrt (m : ℝ)) := by
        rw [div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hN0.le, ← pow_mul,
          ← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hm_pos.le,
          show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
        ring
      rwa [heq] at hsq
    have hAB_ge : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 ≤ (A : ℝ) ^ 5 * (B : ℝ) ^ 4 := by
      have ha : (A : ℝ) ^ 2 ≤ (A : ℝ) ^ 5 := pow_le_pow_right₀ hA1 (by omega)
      have hb : (B : ℝ) ^ 2 ≤ (B : ℝ) ^ 4 := pow_le_pow_right₀ hB1 (by omega)
      exact mul_le_mul ha hb (by positivity) (by positivity)
    calc 32 * (N / (A : ℝ)) ^ 3 / ((Q0 / A : ℕ) : ℝ) ^ 2
        ≤ 32 * (N / (A : ℝ)) ^ 3 / ((A : ℝ) ^ 2 * (B : ℝ) ^ 4 * N / (4 * Real.sqrt (m : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQlo_sq
      _ = 128 * N ^ 2 * Real.sqrt (m : ℝ) / ((A : ℝ) ^ 5 * (B : ℝ) ^ 4) := by
          field_simp [hA'.ne', hB'.ne', hN0.ne', (Real.sqrt_pos.mpr hm_pos).ne']; ring
      _ ≤ 128 * N ^ 2 * Real.sqrt (m : ℝ) / ((A : ℝ) ^ 2 * (B : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hAB_ge
      _ = 128 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by field_simp [hA'.ne', hB'.ne']
  have hcomb : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * ((Q0 / A : ℕ) : ℝ) * (Real.log (3 * (N / (A : ℝ)))) ^ 3 +
        32 * (N / (A : ℝ)) ^ 3 * (Real.log (3 * (N / (A : ℝ)))) ^ 3 / ((Q0 / A : ℕ) : ℝ) ^ 2 ≤
      256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    rw [show 32 * (N / (A : ℝ)) ^ 3 * (Real.log (3 * (N / (A : ℝ)))) ^ 3 / ((Q0 / A : ℕ) : ℝ) ^ 2 =
        (32 * (N / (A : ℝ)) ^ 3 / ((Q0 / A : ℕ) : ℝ) ^ 2) * (Real.log (3 * (N / (A : ℝ)))) ^ 3 by ring]
    have h1 := mul_le_mul hT1 hL3 (by positivity) (by positivity)
    have h2 := mul_le_mul hT2 hL3 (by positivity) (by positivity)
    have hLN_nn : 0 ≤ Real.log (3 * N) := hL_nn.trans hLA_le
    have hnn : 0 ≤ (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by positivity
    linarith only [h1, h2, hnn]
  exact hbd.trans hcomb

private lemma pair_term_bound_AB {F G : AddCircle (1 : ℝ) → ℂ} {B' : Finset ℕ} {N CJ' C7' CE L : ℝ} {A B m j : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hN0 : 0 < N) (hL_ge1 : 1 ≤ L) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hj : 1 ≤ j) (hCJ'1 : 1 ≤ CJ') (hC7'1 : 1 ≤ C7') (hCE_ge : 800 + 2 * CJ' ≤ CE)
    (hF_top : MemLp F ⊤ haarAddCircle) (hG_top : MemLp G ⊤ haarAddCircle)
    (hF_L2 : ∫ x, ‖F x‖ ^ 2 ∂haarAddCircle ≤ CJ' * (N / (A : ℝ)) * L)
    (hG_L2 : ∫ x, ‖G x‖ ^ 2 ∂haarAddCircle ≤ CJ' * (N / (B : ℝ)) * L)
    (hF_L4 : ∫ x, ‖F x‖ ^ 4 ∂haarAddCircle ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3)
    (hG_L4 : ∫ x, ‖G x‖ ^ 4 ∂haarAddCircle ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3) :
    ‖∫ x, F x * G x * (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      (64 * C7' * CE ^ 2) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * L ^ (2 * j + 1) *
        Real.sqrt (m : ℝ) * energyNat j B' := by
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
    have ha : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    nlinarith only [ha, hb]
  have hE_nn : 0 ≤ energyNat j B' := by
    rw [← trig_poly_L2j_eq_energyNat]; exact MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hbase := pair_holder_2j (B' := B') hj hF_top hG_top
  have hF2_p := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hF_L2 (j - 1)
  have hG2_p := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hG_L2 (j - 1)
  have hF4_s : Real.sqrt (∫ x, ‖F x‖ ^ 4 ∂haarAddCircle) ≤
      Real.sqrt (256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3) := Real.sqrt_le_sqrt hF_L4
  have hG4_s : Real.sqrt (∫ x, ‖G x‖ ^ 4 ∂haarAddCircle) ≤
      Real.sqrt (256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3) := Real.sqrt_le_sqrt hG_L4
  have hmul_F := mul_le_mul hF2_p hF4_s (Real.sqrt_nonneg _) (by positivity)
  have hmul_G := mul_le_mul hG2_p hG4_s (Real.sqrt_nonneg _) (by positivity)
  have hstep1 : ‖∫ x, F x * G x * (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      ((CJ' * (N / (A : ℝ)) * L) ^ (j - 1) * (CJ' * (N / (B : ℝ)) * L) ^ (j - 1)) *
      (256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3) * energyNat j B' := by
    have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3)
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul hmul_F hmul_G (by positivity) (by positivity)) hE_nn
    refine hbase.trans (h1.trans_eq ?_)
    have hrearr : ∀ a b s e : ℝ, (a * s) * (b * s) * e = (a * b) * (s * s) * e := fun _ _ _ _ => by ring
    rw [hrearr, hsq]
  have hnab_le : (N / ((A : ℝ) * (B : ℝ))) ^ 2 ≤ N ^ 2 / ((A : ℝ) * (B : ℝ)) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have hsq : (A : ℝ) * (B : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 2 := by nlinarith only [hAB1]
    nlinarith only [hsq, sq_nonneg N]
  have hK0_ge : 256 * (CJ' ^ 2) ^ (j - 1) ≤ (64 * C7' * CE ^ 2) ^ j := by
    have hK0_256 : 256 ≤ 64 * C7' * CE ^ 2 := by nlinarith only [hCJ'1, hC7'1, hCE_ge]
    have hK0_CJ2 : CJ' ^ 2 ≤ 64 * C7' * CE ^ 2 := by nlinarith only [hCJ'1, hC7'1, hCE_ge]
    have hp := pow_le_pow_left₀ (by positivity) hK0_CJ2 (j - 1)
    have hm := mul_le_mul hK0_256 hp (by positivity) (by positivity)
    have hpow_eq : (64 * C7' * CE ^ 2) * (64 * C7' * CE ^ 2) ^ (j - 1) = (64 * C7' * CE ^ 2) ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel hj]
    exact hm.trans_eq hpow_eq
  refine hstep1.trans ?_
  have hprod_eq : ((CJ' * (N / (A : ℝ)) * L) ^ (j - 1) * (CJ' * (N / (B : ℝ)) * L) ^ (j - 1)) *
      (256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3) =
      (256 * (CJ' ^ 2) ^ (j - 1)) * ((N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ (j - 1) * (N / ((A : ℝ) * (B : ℝ))) ^ 2) *
        L ^ (2 * j + 1) * Real.sqrt (m : ℝ) := by
    have h1 : (CJ' * (N / (A : ℝ)) * L) * (CJ' * (N / (B : ℝ)) * L) = CJ' ^ 2 * (N ^ 2 / ((A : ℝ) * (B : ℝ))) * L ^ 2 := by
      field_simp [hA'.ne', hB'.ne']
    rw [← mul_pow, h1, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hexp : 2 * (j - 1) + 3 = 2 * j + 1 := by omega
    calc CJ' ^ (2 * (j - 1)) * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ (j - 1) * L ^ (2 * (j - 1)) *
          (256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3)
        = 256 * CJ' ^ (2 * (j - 1)) * ((N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ (j - 1) * (N / ((A : ℝ) * (B : ℝ))) ^ 2) *
            (L ^ (2 * (j - 1)) * L ^ 3) * Real.sqrt (m : ℝ) := by ring
      _ = _ := by rw [← pow_add, hexp]
  rw [hprod_eq]
  have hN_pow : (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ (j - 1) * (N / ((A : ℝ) * (B : ℝ))) ^ 2 ≤
      (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j := by
    calc _ ≤ (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ (j - 1) * (N ^ 2 / ((A : ℝ) * (B : ℝ))) :=
          mul_le_mul_of_nonneg_left hnab_le (by positivity)
      _ = (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j := by rw [← pow_succ, Nat.sub_add_cancel hj]
  have hfac := mul_le_mul hK0_ge hN_pow (by positivity) (by positivity)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac (by positivity))
    (Real.sqrt_nonneg _)) hE_nn

private lemma cross_term_bound_AB {F D : AddCircle (1 : ℝ) → ℂ} {B' : Finset ℕ}
    {N C7' CE L X Y : ℝ} {m j : ℕ}
    (hX : 0 < X) (hY : 0 < Y) (hN0 : 0 < N) (hL_ge1 : 1 ≤ L) (hm_pos : (0 : ℝ) < (m : ℝ))
    (hj : 1 ≤ j) (hC7'1 : 1 ≤ C7') (hCE1 : 1 ≤ CE)
    (hF_2 : MemLp F 2 haarAddCircle) (hD_2 : MemLp D 2 haarAddCircle)
    (hF_L2 : ∫ x, ‖F x‖ ^ 2 ∂haarAddCircle ≤ CE * (N / X) * L)
    (hD_L2 : ∫ x, ‖D x‖ ^ 2 ∂haarAddCircle ≤ CE * (N / Y) * L)
    (hD_sob : ∫ x, ‖D x‖ ^ 2 * ‖∑ n ∈ B', fourier (-(n : ℤ)) x‖ ^ (2 * j) ∂haarAddCircle ≤
      20 * (j : ℝ) * C7' * (N / Y) * L ^ 2 * Real.sqrt (m : ℝ) * energyNat j B') :
    ‖∫ x, F x * D x * (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      (64 * C7' * CE ^ 2) ^ j * (N ^ 2 / (X * Y)) ^ j * L ^ (2 * j + 1) *
        Real.sqrt (m : ℝ) * energyNat j B' := by
  have hE_nn : 0 ≤ energyNat j B' := by
    rw [← trig_poly_L2j_eq_energyNat]; exact MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hbase := product_holder_2j (B' := B') hj hF_2 hD_2
  have hFp := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hF_L2 j
  have hDp := pow_le_pow_left₀ (MeasureTheory.integral_nonneg fun _ => sq_nonneg _) hD_L2 (j - 1)
  have hstep1 : ‖∫ x, F x * D x * (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
      (CE * (N / X) * L) ^ j *
      ((20 * (j : ℝ) * C7' * (N / Y) * L ^ 2 * Real.sqrt (m : ℝ) * energyNat j B') *
        (CE * (N / Y) * L) ^ (j - 1)) :=
    hbase.trans (mul_le_mul hFp (mul_le_mul hD_sob hDp (by positivity) (by positivity))
      (mul_nonneg (MeasureTheory.integral_nonneg fun _ => by positivity) (by positivity)) (by positivity))
  have hconst : 20 * (j : ℝ) * C7' * CE ^ (2 * j - 1) ≤ (64 * C7' * CE ^ 2) ^ j := by
    have hj64 : 20 * (j : ℝ) ≤ (64 : ℝ) ^ j := by
      clear * - hj
      induction j with
      | zero => omega
      | succ k ih =>
        by_cases hk : k = 0
        · subst hk; norm_num
        · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk
          have hih := ih hk1
          have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          rw [pow_succ]; push_cast; nlinarith only [hih, hk_ge1]
    have hC7p : C7' ≤ C7' ^ j := le_self_pow₀ hC7'1 (by omega)
    have hCEp : CE ^ (2 * j - 1) ≤ (CE ^ 2) ^ j := by
      rw [← pow_mul]; exact pow_le_pow_right₀ hCE1 (by omega)
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul hj64 hC7p (by positivity) (by positivity)) hCEp (by positivity) (by positivity)
  have hrearr : (CE * (N / X) * L) ^ j *
      ((20 * (j : ℝ) * C7' * (N / Y) * L ^ 2 * Real.sqrt (m : ℝ) * energyNat j B') *
        (CE * (N / Y) * L) ^ (j - 1)) =
      (20 * (j : ℝ) * C7' * CE ^ (2 * j - 1)) * (N ^ 2 / (X * Y)) ^ j * L ^ (2 * j + 1) *
        Real.sqrt (m : ℝ) * energyNat j B' := by
    have hNX_NY : (N / X) ^ j * ((N / Y) * (N / Y) ^ (j - 1)) = (N ^ 2 / (X * Y)) ^ j := by
      rw [← pow_succ', Nat.sub_add_cancel hj, ← mul_pow]
      congr 1; field_simp [hX.ne', hY.ne']
    have hCE_pow : CE ^ j * CE ^ (j - 1) = CE ^ (2 * j - 1) := by
      rw [← pow_add]; congr 1; omega
    have hL_pow : L ^ j * (L ^ 2 * L ^ (j - 1)) = L ^ (2 * j + 1) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [mul_pow, mul_pow, mul_pow, mul_pow]
    calc CE ^ j * (N / X) ^ j * L ^ j *
          (20 * (j : ℝ) * C7' * (N / Y) * L ^ 2 * Real.sqrt (m : ℝ) * energyNat j B' *
            (CE ^ (j - 1) * (N / Y) ^ (j - 1) * L ^ (j - 1)))
        = (20 * (j : ℝ) * C7' * (CE ^ j * CE ^ (j - 1))) *
          ((N / X) ^ j * ((N / Y) * (N / Y) ^ (j - 1))) *
          (L ^ j * (L ^ 2 * L ^ (j - 1))) * Real.sqrt (m : ℝ) * energyNat j B' := by ring
      _ = _ := by rw [hCE_pow, hNX_NY, hL_pow]
  rw [hrearr] at hstep1
  refine hstep1.trans ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hconst (by positivity)) (by positivity)) (Real.sqrt_nonneg _)) hE_nn

private lemma arcRem_scaled_L4_le {N y : ℝ} {A B Q0 Q_A Qmax m : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ Q_A)
    (h3QA : 3 * (Q_A : ℝ) ^ 2 ≤ N / (A : ℝ)) (hQmax_pos : (0 : ℝ) < (Qmax : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ))
    (hwA_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ)) ≤ arcWidth (N / (A : ℝ)) (Q_A : ℝ) q)
    (hQ0_ratio : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ))
    (hann_L4 : 8 * (64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ)) :
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    ∫ x : AddCircle (1 : ℝ),
      ‖arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ 4 ∂haarAddCircle ≤
      256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
  intro wA
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hN0 : 0 < N := by nlinarith [(le_div_iff₀ hA').mp hNA]
  have hL_nn : 0 ≤ Real.log (3 * (N / (A : ℝ))) := Real.log_nonneg (by linarith)
  have hLA_le : Real.log (3 * (N / (A : ℝ))) ≤ Real.log (3 * N) :=
    Real.log_le_log (by positivity) (by have := div_le_self hN0.le hA1; linarith)
  have hL3 : (Real.log (3 * (N / (A : ℝ)))) ^ 3 ≤ (Real.log (3 * N)) ^ 3 := pow_le_pow_left₀ hL_nn hLA_le 3
  have hshift : ∫ x, ‖arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ 4 ∂haarAddCircle =
      ∫ z, ‖arcRem (N / (A : ℝ)) Q0 Q_A wA z‖ ^ 4 ∂haarAddCircle :=
    integral_shift_nsmul_norm_pow_haarAddCircle hA y (arcRem_memLp hNA0 Q0 Q_A wA 4).aestronglyMeasurable
  rw [hshift]
  have hwA_eq : wA = fun q : ℕ => 1 / ((16 * (B : ℝ) * (Qmax : ℝ)) * (q : ℝ)) := by
    ext q; dsimp only [wA]; ring
  rw [hwA_eq]
  have hbd := arcRem_L4_le hNA hQ0 hQ0A h3QA (by positivity : 0 < 16 * (B : ℝ) * (Qmax : ℝ))
    (fun q hq1 hq2 => by
      rw [show (16 : ℝ) * (B : ℝ) * (Qmax : ℝ) * (q : ℝ) = 16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ) by ring]
      exact hwA_le q hq1 hq2)
  have hT1 : 8 * (16 * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by
    have hcw : 16 * (B : ℝ) * (Qmax : ℝ) ≤ 64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) := by
      have : (16 : ℝ) ≤ 64 * (A : ℝ) := by linarith
      nlinarith [mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (B : ℝ) * (Qmax : ℝ))]
    have hpow := pow_le_pow_left₀ (by positivity) hcw 3
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by norm_num)) (Nat.cast_nonneg Q0)).trans hann_L4
  have hT2 : 32 * (N / (A : ℝ)) ^ 3 / (Q0 : ℝ) ^ 2 ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by
    have hQ0_sq : (A : ℝ) ^ 4 * (B : ℝ) ^ 4 * N / Real.sqrt (m : ℝ) ≤ (Q0 : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hQ0_ratio 2
      have heq : ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)) ^ 2 =
          (A : ℝ) ^ 4 * (B : ℝ) ^ 4 * N / Real.sqrt (m : ℝ) := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hN0.le, ← pow_mul, ← pow_mul,
          ← Real.rpow_natCast ((m : ℝ) ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hm_pos.le,
          show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
      rwa [heq] at hsq
    have hAB_ge : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 ≤ (A : ℝ) ^ 7 * (B : ℝ) ^ 4 := by
      exact mul_le_mul (pow_le_pow_right₀ hA1 (by omega)) (pow_le_pow_right₀ hB1 (by omega)) (by positivity) (by positivity)
    calc 32 * (N / (A : ℝ)) ^ 3 / (Q0 : ℝ) ^ 2
        ≤ 32 * (N / (A : ℝ)) ^ 3 / ((A : ℝ) ^ 4 * (B : ℝ) ^ 4 * N / Real.sqrt (m : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hQ0_sq
      _ = 32 * N ^ 2 * Real.sqrt (m : ℝ) / ((A : ℝ) ^ 7 * (B : ℝ) ^ 4) := by
          field_simp [hA'.ne', hB'.ne', hN0.ne', (Real.sqrt_pos.mpr hm_pos).ne']
      _ ≤ 32 * N ^ 2 * Real.sqrt (m : ℝ) / ((A : ℝ) ^ 2 * (B : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hAB_ge
      _ = 32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by field_simp [hA'.ne', hB'.ne']
  have hcomb : 8 * (16 * (B : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) * (Real.log (3 * (N / (A : ℝ)))) ^ 3 +
        32 * (N / (A : ℝ)) ^ 3 * (Real.log (3 * (N / (A : ℝ)))) ^ 3 / (Q0 : ℝ) ^ 2 ≤
      256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by
    rw [show 32 * (N / (A : ℝ)) ^ 3 * (Real.log (3 * (N / (A : ℝ)))) ^ 3 / (Q0 : ℝ) ^ 2 =
        (32 * (N / (A : ℝ)) ^ 3 / (Q0 : ℝ) ^ 2) * (Real.log (3 * (N / (A : ℝ)))) ^ 3 by ring]
    have h1 := mul_le_mul hT1 hL3 (by positivity) (by positivity)
    have h2 := mul_le_mul hT2 hL3 (by positivity) (by positivity)
    have hLN_nn : 0 ≤ Real.log (3 * N) := hL_nn.trans hLA_le
    have hnn : 0 ≤ (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * (Real.log (3 * N)) ^ 3 := by positivity
    linarith only [h1, h2, hnn]
  exact hbd.trans hcomb

private lemma shifted_circle_split_AB
    {N y : ℝ} {B' : Finset ℕ} {A B Q0 : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hQ0 : 1 ≤ Q0) (hQ0A : Q0 ≤ arcQ (N / (A : ℝ))) (hQ0B : Q0 ≤ arcQ (N / (B : ℝ)))
    (h3A : 3 * (A : ℝ) * (arcQ (N / (A : ℝ)) : ℝ) ^ 2 ≤ N)
    (h3B : 3 * (B : ℝ) * (arcQ (N / (B : ℝ)) : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (arcQ (N / (B : ℝ)) : ℝ))
    (h4B : 4 * (B : ℝ) * (Q0 : ℝ) ≤ (arcQ (N / (A : ℝ)) : ℝ))
    (hwA_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (B : ℝ) * (q : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)) ≤ arcWidth (N / (A : ℝ)) (arcQ (N / (A : ℝ)) : ℝ) q)
    (hwB_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (A : ℝ) * (q : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)) ≤ arcWidth (N / (B : ℝ)) (arcQ (N / (B : ℝ)) : ℝ) q)
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ))) :
    let Q_A := arcQ (N / (A : ℝ))
    let Q_B := arcQ (N / (B : ℝ))
    let Qmax := max Q_A Q_B
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wIn : ℕ → ℝ := fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
    ∫ x : AddCircle (1 : ℝ),
      (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) * TB x ∂haarAddCircle =
      (∫ x, arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcRem (N / (B : ℝ)) Q0 Q_B wB (B • x) * TB x ∂haarAddCircle) +
      (∫ x, arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcMid (N / (B : ℝ)) (Q0 / B) Q0 wIn wB (B • x) * TB x ∂haarAddCircle) +
      (∫ x, arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcRem (N / (B : ℝ)) Q0 Q_B wB (B • x) * TB x ∂haarAddCircle) +
      (∫ x, arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) (B • x) *
          circleDiscrepancy (N / (A : ℝ)) (A • (x + (y : AddCircle (1 : ℝ)))) * TB x ∂haarAddCircle) +
      (∫ x, arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          circleDiscrepancy (N / (B : ℝ)) (B • x) * TB x ∂haarAddCircle) +
      (∫ x, circleDiscrepancy (N / (A : ℝ)) (A • (x + (y : AddCircle (1 : ℝ)))) *
          circleDiscrepancy (N / (B : ℝ)) (B • x) * TB x ∂haarAddCircle) := by
  dsimp only
  set Q_A := arcQ (N / (A : ℝ))
  set Q_B := arcQ (N / (B : ℝ))
  set Qmax := max Q_A Q_B
  let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wIn : ℕ → ℝ := fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hNB0 : 0 < N / (B : ℝ) := by linarith
  have hN0 : 0 < N := by nlinarith [(le_div_iff₀ hA').mp hNA]
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    have : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    linarith
  have hwIn_le_wA : ∀ q, 1 ≤ q → q ≤ Q0 → wIn q ≤ wA q := fun q hq _ => by
    dsimp only [wIn, wA]; have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h16 : (16 : ℝ) ≤ 64 * (A : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right h16 (by positivity : (0 : ℝ) ≤ (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hwIn_le_wB : ∀ q, 1 ≤ q → q ≤ Q0 → wIn q ≤ wB q := fun q hq _ => by
    dsimp only [wIn, wB]; have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have h16 : (16 : ℝ) ≤ 64 * (B : ℝ) := by linarith
    have hm := mul_le_mul_of_nonneg_right h16 (by positivity : (0 : ℝ) ≤ (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  let SA : AddCircle (1 : ℝ) → ℂ := fun x => positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))
  let SB : AddCircle (1 : ℝ) → ℂ := fun x => positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x)
  let JA : AddCircle (1 : ℝ) → ℂ := fun x => arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))
  let JB : AddCircle (1 : ℝ) → ℂ := fun x => arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) (B • x)
  let EA : AddCircle (1 : ℝ) → ℂ := fun x => circleDiscrepancy (N / (A : ℝ)) (A • (x + (y : AddCircle (1 : ℝ))))
  let EB : AddCircle (1 : ℝ) → ℂ := fun x => circleDiscrepancy (N / (B : ℝ)) (B • x)
  let JcoreA : AddCircle (1 : ℝ) → ℂ := fun x => arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ))))
  let JcoreB : AddCircle (1 : ℝ) → ℂ := fun x => arcCore (N / (B : ℝ)) Q0 wB (B • x)
  let JremA : AddCircle (1 : ℝ) → ℂ := fun x => arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ))))
  let JremB : AddCircle (1 : ℝ) → ℂ := fun x => arcRem (N / (B : ℝ)) Q0 Q_B wB (B • x)
  let JmidA : AddCircle (1 : ℝ) → ℂ := fun x => arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA (A • (x + (y : AddCircle (1 : ℝ))))
  let JmidB : AddCircle (1 : ℝ) → ℂ := fun x => arcMid (N / (B : ℝ)) (Q0 / B) Q0 wIn wB (B • x)
  have hmpA := (measurePreserving_nsmul_haarAddCircle hA).comp (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
  have hmpB := measurePreserving_nsmul_haarAddCircle hB
  have hTB_cont : Continuous TB := by
    have hcsum : ∀ (s : Finset ℕ) (f : ℕ → AddCircle (1 : ℝ) → ℂ), (∀ i ∈ s, Continuous (f i)) →
        Continuous (fun x => ∑ i ∈ s, f i x) := fun s f hf => by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact (hf i (Finset.mem_insert_self ..)).add (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))
    exact hcsum B' _ fun n _ => (fourier (-(n : ℤ))).continuous
  have hTB_mem : MemLp TB ⊤ haarAddCircle := by
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hTB_cont.continuousOn
    exact MemLp.of_bound hTB_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))
  have hJA_2 : MemLp JA 2 haarAddCircle := (arcModel_memLp (N / (A : ℝ)) (Q_A : ℝ) Q_A _ (majorProfile_continuous hNA0) 2).comp_measurePreserving hmpA
  have hJB_2 : MemLp JB 2 haarAddCircle := (arcModel_memLp (N / (B : ℝ)) (Q_B : ℝ) Q_B _ (majorProfile_continuous hNB0) 2).comp_measurePreserving hmpB
  have hSA_2 : MemLp SA 2 haarAddCircle := by
    have hc := series_continuous (mangoldtWeight_summable (by linarith : 1 ≤ N / (A : ℝ)))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ((MemLp.of_bound hc.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).mono_exponent le_top).comp_measurePreserving hmpA
  have hSB_2 : MemLp SB 2 haarAddCircle := by
    have hc := series_continuous (mangoldtWeight_summable (by linarith : 1 ≤ N / (B : ℝ)))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ((MemLp.of_bound hc.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).mono_exponent le_top).comp_measurePreserving hmpB
  have hEA_2 : MemLp EA 2 haarAddCircle := hSA_2.sub hJA_2
  have hEB_2 : MemLp EB 2 haarAddCircle := hSB_2.sub hJB_2
  have hJremA_2 : MemLp JremA 2 haarAddCircle := (arcRem_memLp hNA0 Q0 Q_A wA 2).comp_measurePreserving hmpA
  have hJremB_2 : MemLp JremB 2 haarAddCircle := (arcRem_memLp hNB0 Q0 Q_B wB 2).comp_measurePreserving hmpB
  have hJmidA_2 : MemLp JmidA 2 haarAddCircle := (arcMid_memLp hNA0 (Q0 / A) Q0 wIn wA 2).comp_measurePreserving hmpA
  have hJmidB_2 : MemLp JmidB 2 haarAddCircle := (arcMid_memLp hNB0 (Q0 / B) Q0 wIn wB 2).comp_measurePreserving hmpB
  have hpt_split : ∀ x : AddCircle (1 : ℝ),
      (SA x * SB x - JcoreA x * JcoreB x) * TB x =
        JmidA x * JremB x * TB x + JremA x * JmidB x * TB x + JremA x * JremB x * TB x +
        JB x * EA x * TB x + JA x * EB x * TB x + EA x * EB x * TB x := fun x => by
    have hSA_eq : SA x = JA x + EA x := by dsimp [SA, JA, EA, circleDiscrepancy]; ring
    have hSB_eq : SB x = JB x + EB x := by dsimp [SB, JB, EB, circleDiscrepancy]; ring
    have hJA_eq : JA x = JcoreA x + JremA x := arcModel_eq_core_add_rem hQ0A hwA_le _
    have hJB_eq : JB x = JcoreB x + JremB x := arcModel_eq_core_add_rem hQ0B hwB_le _
    have hJcA_eq : JcoreA x = arcIn (N / (A : ℝ)) (Q0 / A) wIn (A • (x + (y : AddCircle (1 : ℝ)))) + JmidA x :=
      arcCore_eq_in_add_mid (Nat.div_le_self Q0 A) (fun q h1 h2 => hwIn_le_wA q h1 (h2.trans (Nat.div_le_self Q0 A))) _
    have hJcB_eq : JcoreB x = arcIn (N / (B : ℝ)) (Q0 / B) wIn (B • x) + JmidB x :=
      arcCore_eq_in_add_mid (Nat.div_le_self Q0 B) (fun q h1 h2 => hwIn_le_wB q h1 (h2.trans (Nat.div_le_self Q0 B))) _
    have hvan1 : arcIn (N / (A : ℝ)) (Q0 / A) wIn (A • (x + (y : AddCircle (1 : ℝ)))) * JremB x = 0 :=
      arcIn_mul_arcRem_shifted_AB hA hB hN0 hQ0 hQ0A hQ0B h3A h3B h4A hy x
    have hvan2 : JremA x * arcIn (N / (B : ℝ)) (Q0 / B) wIn (B • x) = 0 := by
      have hy' : |-y| ≤ 1 / (128 * (B : ℝ) ^ 2 * (A : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_B Q_A : ℕ) : ℝ)) := by
        rw [abs_neg, max_comm Q_B Q_A]
        convert hy using 1; ring
      have hwIn_sym : (fun q : ℕ => 1 / (64 * (B : ℝ) * (A : ℝ) * (q : ℝ) * ((max Q_B Q_A : ℕ) : ℝ))) = wIn := by
        ext q; dsimp [wIn]; rw [max_comm Q_B Q_A]; ring
      have hwA_sym : (fun q : ℕ => 1 / (16 * (B : ℝ) * (q : ℝ) * ((max Q_B Q_A : ℕ) : ℝ))) = wA := by
        ext q; dsimp [wA]; rw [max_comm Q_B Q_A]
      have h0 := arcIn_mul_arcRem_shifted_AB hB hA hN0 hQ0 hQ0B hQ0A h3B h3A h4B hy' (x + (y : AddCircle (1 : ℝ)))
      rw [hwIn_sym, hwA_sym] at h0
      have hsub : x + (y : AddCircle (1 : ℝ)) + ((-y : ℝ) : AddCircle (1 : ℝ)) = x := by
        rw [add_assoc, ← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero, add_zero]
      rw [hsub] at h0
      rw [mul_comm]; exact h0
    rw [hSA_eq, hSB_eq]
    have h1 : (JA x + EA x) * (JB x + EB x) - JcoreA x * JcoreB x =
        (JA x * JB x - JcoreA x * JcoreB x) + JB x * EA x + JA x * EB x + EA x * EB x := by ring
    have h2 : JA x * JB x - JcoreA x * JcoreB x = JmidA x * JremB x + JremA x * JmidB x + JremA x * JremB x := by
      rw [hJA_eq, hJB_eq, hJcA_eq, hJcB_eq]
      linear_combination hvan1 + hvan2
    rw [h1, h2]; ring
  obtain ⟨M_TB, hM_TB⟩ := isCompact_univ.exists_bound_of_continuousOn hTB_cont.continuousOn
  have hhint : ∀ {F G : AddCircle (1 : ℝ) → ℂ}, MemLp F 2 haarAddCircle → MemLp G 2 haarAddCircle →
      Integrable (fun x => F x * G x * TB x) haarAddCircle := fun hF hG =>
    ((hF.integrable_mul hG).norm.const_mul (max 0 M_TB)).mono'
      (((hF.aestronglyMeasurable.mul hG.aestronglyMeasurable).mul hTB_cont.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM_TB x (Set.mem_univ x)).trans (le_max_right 0 M_TB)) (norm_nonneg _))
  let f1 : AddCircle (1 : ℝ) → ℂ := fun x => JmidA x * JremB x * TB x
  let f2 : AddCircle (1 : ℝ) → ℂ := fun x => JremA x * JmidB x * TB x
  let f3 : AddCircle (1 : ℝ) → ℂ := fun x => JremA x * JremB x * TB x
  let f4 : AddCircle (1 : ℝ) → ℂ := fun x => JB x * EA x * TB x
  let f5 : AddCircle (1 : ℝ) → ℂ := fun x => JA x * EB x * TB x
  let f6 : AddCircle (1 : ℝ) → ℂ := fun x => EA x * EB x * TB x
  have h1 : Integrable f1 haarAddCircle := hhint hJmidA_2 hJremB_2
  have h2 : Integrable f2 haarAddCircle := hhint hJremA_2 hJmidB_2
  have h3 : Integrable f3 haarAddCircle := hhint hJremA_2 hJremB_2
  have h4 : Integrable f4 haarAddCircle := hhint hJB_2 hEA_2
  have h5 : Integrable f5 haarAddCircle := hhint hJA_2 hEB_2
  have h6 : Integrable f6 haarAddCircle := hhint hEA_2 hEB_2
  change ∫ x, (SA x * SB x - JcoreA x * JcoreB x) * TB x ∂haarAddCircle =
    (∫ x, f1 x ∂haarAddCircle) + (∫ x, f2 x ∂haarAddCircle) + (∫ x, f3 x ∂haarAddCircle) +
    (∫ x, f4 x ∂haarAddCircle) + (∫ x, f5 x ∂haarAddCircle) + (∫ x, f6 x ∂haarAddCircle)
  simp_rw [hpt_split]
  rw [MeasureTheory.integral_add (f := fun x => f1 x + f2 x + f3 x + f4 x + f5 x) (g := f6) ((((h1.add h2).add h3).add h4).add h5) h6,
    MeasureTheory.integral_add (f := fun x => f1 x + f2 x + f3 x + f4 x) (g := f5) (((h1.add h2).add h3).add h4) h5,
    MeasureTheory.integral_add (f := fun x => f1 x + f2 x + f3 x) (g := f4) ((h1.add h2).add h3) h4,
    MeasureTheory.integral_add (f := fun x => f1 x + f2 x) (g := f3) (h1.add h2) h3,
    MeasureTheory.integral_add (f := f1) (g := f2) h1 h2]

private lemma norm_sum_six_pow_2j {z1 z2 z3 z4 z5 z6 : ℂ} {M_rhs : ℝ} {j : ℕ}
    (h1 : ‖z1‖ ^ (2 * j) ≤ M_rhs) (h2 : ‖z2‖ ^ (2 * j) ≤ M_rhs)
    (h3 : ‖z3‖ ^ (2 * j) ≤ M_rhs) (h4 : ‖z4‖ ^ (2 * j) ≤ M_rhs)
    (h5 : ‖z5‖ ^ (2 * j) ≤ M_rhs) (h6 : ‖z6‖ ^ (2 * j) ≤ M_rhs) :
    ‖z1 + z2 + z3 + z4 + z5 + z6‖ ^ (2 * j) ≤ 36 ^ j * M_rhs := by
  let M6 := max (max (max ‖z1‖ ‖z2‖) (max ‖z3‖ ‖z4‖)) (max ‖z5‖ ‖z6‖)
  have htri : ‖z1 + z2 + z3 + z4 + z5 + z6‖ ≤ 6 * M6 := by
    have ha := norm_add_le (z1 + z2 + z3 + z4 + z5) z6
    have hb := norm_add_le (z1 + z2 + z3 + z4) z5
    have hc := norm_add_le (z1 + z2 + z3) z4
    have hd := norm_add_le (z1 + z2) z3
    have he := norm_add_le z1 z2
    have hm1 : ‖z1‖ ≤ M6 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)
    have hm2 : ‖z2‖ ≤ M6 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)
    have hm3 : ‖z3‖ ≤ M6 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
    have hm4 : ‖z4‖ ≤ M6 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)
    have hm5 : ‖z5‖ ≤ M6 := le_trans (le_max_left _ _) (le_max_right _ _)
    have hm6 : ‖z6‖ ≤ M6 := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith only [ha, hb, hc, hd, he, hm1, hm2, hm3, hm4, hm5, hm6]
  have hM6_pow : M6 ^ (2 * j) ≤ M_rhs := by
    have hmax_pow : ∀ a b : ℝ, a ^ (2 * j) ≤ M_rhs → b ^ (2 * j) ≤ M_rhs → (max a b) ^ (2 * j) ≤ M_rhs :=
      fun a b ha hb => by rcases max_choice a b with h | h <;> rw [h] <;> assumption
    exact hmax_pow _ _ (hmax_pow _ _ (hmax_pow _ _ h1 h2) (hmax_pow _ _ h3 h4)) (hmax_pow _ _ h5 h6)
  calc ‖z1 + z2 + z3 + z4 + z5 + z6‖ ^ (2 * j)
      ≤ (6 * M6) ^ (2 * j) := pow_le_pow_left₀ (norm_nonneg _) htri (2 * j)
    _ = 36 ^ j * M6 ^ (2 * j) := by rw [mul_pow, pow_mul]; norm_num
    _ ≤ 36 ^ j * M_rhs := mul_le_mul_of_nonneg_left hM6_pow (by positivity)

private lemma shifted_circle_pair_three_AB
    {N CJ' C7' CE y : ℝ} {B' : Finset ℕ} {A B Q0 m j : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hj : 1 ≤ j) (hQ0 : 1 ≤ Q0) (hQ0_2A : 2 * A ≤ Q0) (hQ0_2B : 2 * B ≤ Q0)
    (hQ0A : Q0 ≤ arcQ (N / (A : ℝ))) (hQ0B : Q0 ≤ arcQ (N / (B : ℝ)))
    (h3QA : 3 * (arcQ (N / (A : ℝ)) : ℝ) ^ 2 ≤ N / (A : ℝ))
    (h3QB : 3 * (arcQ (N / (B : ℝ)) : ℝ) ^ 2 ≤ N / (B : ℝ))
    (hm_pos : (0 : ℝ) < (m : ℝ)) (hCJ'1 : 1 ≤ CJ') (hC7'1 : 1 ≤ C7') (hCE_ge : 800 + 2 * CJ' ≤ CE)
    (hwA_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (B : ℝ) * (q : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)) ≤ arcWidth (N / (A : ℝ)) (arcQ (N / (A : ℝ)) : ℝ) q)
    (hwB_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (A : ℝ) * (q : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)) ≤ arcWidth (N / (B : ℝ)) (arcQ (N / (B : ℝ)) : ℝ) q)
    (hQ0_ratio : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ))
    (hann_L4 : 8 * (64 * (A : ℝ) * (B : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ))
    (hJA_L2 : ∫ x, ‖arcModel (N / (A : ℝ)) (arcQ (N / (A : ℝ)) : ℝ) (arcQ (N / (A : ℝ))) (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ 2 ∂haarAddCircle ≤
      CJ' * (N / (A : ℝ)) * Real.log (3 * N))
    (hJB_L2 : ∫ x, ‖arcModel (N / (B : ℝ)) (arcQ (N / (B : ℝ)) : ℝ) (arcQ (N / (B : ℝ))) (majorProfile (N / (B : ℝ))) (B • x)‖ ^ 2 ∂haarAddCircle ≤
      CJ' * (N / (B : ℝ)) * Real.log (3 * N)) :
    let Q_A := arcQ (N / (A : ℝ))
    let Q_B := arcQ (N / (B : ℝ))
    let Qmax := max Q_A Q_B
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wIn : ℕ → ℝ := fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
    let M_rhs : ℝ := (64 * C7' * CE ^ 2) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B'
    ‖∫ x, arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcRem (N / (B : ℝ)) Q0 Q_B wB (B • x) * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs ∧
    ‖∫ x, arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcMid (N / (B : ℝ)) (Q0 / B) Q0 wIn wB (B • x) * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs ∧
    ‖∫ x, arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcRem (N / (B : ℝ)) Q0 Q_B wB (B • x) * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs := by
  dsimp only
  set Q_A := arcQ (N / (A : ℝ))
  set Q_B := arcQ (N / (B : ℝ))
  set Qmax := max Q_A Q_B
  let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wIn : ℕ → ℝ := fun q => 1 / (64 * (A : ℝ) * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  set L := Real.log (3 * N)
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hNB0 : 0 < N / (B : ℝ) := by linarith
  have hN0 : 0 < N := by nlinarith [(le_div_iff₀ hA').mp hNA]
  have hN3 : 3 ≤ N := hNA.trans (div_le_self hN0.le hA1)
  have hL_ge1 : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    have : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    linarith
  have hmpA := (measurePreserving_nsmul_haarAddCircle hA).comp (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
  have hmpB := measurePreserving_nsmul_haarAddCircle hB
  let JremA : AddCircle (1 : ℝ) → ℂ := fun x => arcRem (N / (A : ℝ)) Q0 Q_A wA (A • (x + (y : AddCircle (1 : ℝ))))
  let JremB : AddCircle (1 : ℝ) → ℂ := fun x => arcRem (N / (B : ℝ)) Q0 Q_B wB (B • x)
  let JmidA : AddCircle (1 : ℝ) → ℂ := fun x => arcMid (N / (A : ℝ)) (Q0 / A) Q0 wIn wA (A • (x + (y : AddCircle (1 : ℝ))))
  let JmidB : AddCircle (1 : ℝ) → ℂ := fun x => arcMid (N / (B : ℝ)) (Q0 / B) Q0 wIn wB (B • x)
  have hJA_2 : MemLp (fun x => arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))) 2 haarAddCircle :=
    (arcModel_memLp (N / (A : ℝ)) (Q_A : ℝ) Q_A _ (majorProfile_continuous hNA0) 2).comp_measurePreserving hmpA
  have hJB_2 : MemLp (fun x => arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) (B • x)) 2 haarAddCircle :=
    (arcModel_memLp (N / (B : ℝ)) (Q_B : ℝ) Q_B _ (majorProfile_continuous hNB0) 2).comp_measurePreserving hmpB
  have hJremA_top : MemLp JremA ⊤ haarAddCircle := (arcRem_memLp hNA0 Q0 Q_A wA ⊤).comp_measurePreserving hmpA
  have hJremB_top : MemLp JremB ⊤ haarAddCircle := (arcRem_memLp hNB0 Q0 Q_B wB ⊤).comp_measurePreserving hmpB
  have hJmidA_top : MemLp JmidA ⊤ haarAddCircle := (arcMid_memLp hNA0 (Q0 / A) Q0 wIn wA ⊤).comp_measurePreserving hmpA
  have hJmidB_top : MemLp JmidB ⊤ haarAddCircle := (arcMid_memLp hNB0 (Q0 / B) Q0 wIn wB ⊤).comp_measurePreserving hmpB
  have hJmidA_L2 : ∫ x, ‖JmidA x‖ ^ 2 ∂haarAddCircle ≤ CJ' * (N / (A : ℝ)) * L :=
    (MeasureTheory.integral_mono ((hJmidA_top.mono_exponent le_top).norm.integrable_sq)
      hJA_2.norm.integrable_sq fun x => pow_le_pow_left₀ (norm_nonneg _)
        (norm_arcMid_le_arcModel hNA0 (Nat.div_le_self Q0 A) hQ0A h3QA hwA_le _) 2).trans hJA_L2
  have hJmidB_L2 : ∫ x, ‖JmidB x‖ ^ 2 ∂haarAddCircle ≤ CJ' * (N / (B : ℝ)) * L :=
    (MeasureTheory.integral_mono ((hJmidB_top.mono_exponent le_top).norm.integrable_sq)
      hJB_2.norm.integrable_sq fun x => pow_le_pow_left₀ (norm_nonneg _)
        (norm_arcMid_le_arcModel hNB0 (Nat.div_le_self Q0 B) hQ0B h3QB hwB_le _) 2).trans hJB_L2
  have hJremA_L2 : ∫ x, ‖JremA x‖ ^ 2 ∂haarAddCircle ≤ CJ' * (N / (A : ℝ)) * L :=
    (MeasureTheory.integral_mono ((hJremA_top.mono_exponent le_top).norm.integrable_sq)
      hJA_2.norm.integrable_sq fun x => pow_le_pow_left₀ (norm_nonneg _)
        (norm_arcRem_le_arcModel hNA0 hQ0A h3QA hwA_le _) 2).trans hJA_L2
  have hJremB_L2 : ∫ x, ‖JremB x‖ ^ 2 ∂haarAddCircle ≤ CJ' * (N / (B : ℝ)) * L :=
    (MeasureTheory.integral_mono ((hJremB_top.mono_exponent le_top).norm.integrable_sq)
      hJB_2.norm.integrable_sq fun x => pow_le_pow_left₀ (norm_nonneg _)
        (norm_arcRem_le_arcModel hNB0 hQ0B h3QB hwB_le _) 2).trans hJB_L2
  have hQ0_ratio_sym : (B : ℝ) ^ 2 * (A : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ) := by
    rwa [show (B : ℝ) ^ 2 * (A : ℝ) ^ 2 = (A : ℝ) ^ 2 * (B : ℝ) ^ 2 by ring]
  have hann_L4_sym : 8 * (64 * (B : ℝ) * (A : ℝ) * (Qmax : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((B : ℝ) * (A : ℝ))) ^ 2 * Real.sqrt (m : ℝ) := by
    rwa [show 64 * (B : ℝ) * (A : ℝ) * (Qmax : ℝ) = 64 * (A : ℝ) * (B : ℝ) * (Qmax : ℝ) by ring,
      show (B : ℝ) * (A : ℝ) = (A : ℝ) * (B : ℝ) by ring]
  have hJmidA_L4 : ∫ x, ‖JmidA x‖ ^ 4 ∂haarAddCircle ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3 :=
    arcMid_scaled_L4_le hA hB hNA hQ0_2A hQ0A h3QA hQmax_pos hm_pos hwA_le hQ0_ratio hann_L4
  have hJmidB_L4 : ∫ x, ‖JmidB x‖ ^ 4 ∂haarAddCircle ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3 := by
    have h0 := arcMid_scaled_L4_le (y := 0) hB hA hNB hQ0_2B hQ0B h3QB hQmax_pos hm_pos hwB_le hQ0_ratio_sym hann_L4_sym
    have heq : (fun q : ℕ => 1 / (64 * (B : ℝ) * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))) = wIn := by ext q; dsimp [wIn]; ring
    simp only [QuotientAddGroup.mk_zero, add_zero, heq] at h0
    exact h0.trans_eq (by ring)
  have hJremA_L4 : ∫ x, ‖JremA x‖ ^ 4 ∂haarAddCircle ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3 :=
    arcRem_scaled_L4_le hA hB hNA hQ0 hQ0A h3QA hQmax_pos hm_pos hwA_le hQ0_ratio hann_L4
  have hJremB_L4 : ∫ x, ‖JremB x‖ ^ 4 ∂haarAddCircle ≤ 256 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ) * L ^ 3 := by
    have h0 := arcRem_scaled_L4_le (y := 0) hB hA hNB hQ0 hQ0B h3QB hQmax_pos hm_pos hwB_le hQ0_ratio_sym hann_L4_sym
    simp only [QuotientAddGroup.mk_zero, add_zero] at h0
    exact h0.trans_eq (by ring)
  exact ⟨pair_term_bound_AB hA hB hN0 hL_ge1 hm_pos hj hCJ'1 hC7'1 hCE_ge hJmidA_top hJremB_top hJmidA_L2 hJremB_L2 hJmidA_L4 hJremB_L4,
    pair_term_bound_AB hA hB hN0 hL_ge1 hm_pos hj hCJ'1 hC7'1 hCE_ge hJremA_top hJmidB_top hJremA_L2 hJmidB_L2 hJremA_L4 hJmidB_L4,
    pair_term_bound_AB hA hB hN0 hL_ge1 hm_pos hj hCJ'1 hC7'1 hCE_ge hJremA_top hJremB_top hJremA_L2 hJremB_L2 hJremA_L4 hJremB_L4⟩

private lemma shifted_circle_cross_three_AB
    {N h C7 CJ y : ℝ} {B' : Finset ℕ} {A B n0 n1 k_step m' m j : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hj : 1 ≤ j) (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m') (hm'_le_m : m' ≤ m)
    (hAm' : A ≤ m' - 1) (hBm' : B ≤ m' - 1)
    (hh_def : h = ((n1 - n0 : ℕ) : ℝ)) (hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h) (hh_le_N : h ≤ N) (hC7 : 0 < C7)
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hJA_en : ∫ x, ‖arcModel (N / (A : ℝ)) (arcQ (N / (A : ℝ))) (arcQ (N / (A : ℝ))) (majorProfile (N / (A : ℝ))) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * (N / (A : ℝ)) * Real.log (3 * (N / (A : ℝ))))
    (hJB_en : ∫ x, ‖arcModel (N / (B : ℝ)) (arcQ (N / (B : ℝ))) (arcQ (N / (B : ℝ))) (majorProfile (N / (B : ℝ))) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * (N / (B : ℝ)) * Real.log (3 * (N / (B : ℝ))))
    (hlem7 : ∀ {N' h' : ℝ} {k' : ℕ}, 3 ≤ N' → 1 ≤ k' → (k' : ℝ) ≤ h' → h' ≤ N' → ∀ β' : ℝ,
      ∑ r ∈ Finset.range k',
        ∫ t in -(1 / h')..(1 / h'),
          ‖circleDiscrepancy N' ((β' + (r : ℝ) / (k' : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C7 * N' * Real.sqrt ((k' : ℝ) / h') * (Real.log (3 * N')) ^ 2) :
    let Q_A := arcQ (N / (A : ℝ))
    let Q_B := arcQ (N / (B : ℝ))
    let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
    let M_rhs : ℝ := (64 * max 1 C7 * (800 + 2 * max 1 CJ) ^ 2) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B'
    ‖∫ x, arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) (B • x) *
        circleDiscrepancy (N / (A : ℝ)) (A • (x + (y : AddCircle (1 : ℝ)))) * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs ∧
    ‖∫ x, arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
        circleDiscrepancy (N / (B : ℝ)) (B • x) * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs ∧
    ‖∫ x, circleDiscrepancy (N / (A : ℝ)) (A • (x + (y : AddCircle (1 : ℝ)))) *
        circleDiscrepancy (N / (B : ℝ)) (B • x) * TB x ∂haarAddCircle‖ ^ (2 * j) ≤ M_rhs := by
  dsimp only
  set Q_A := arcQ (N / (A : ℝ))
  set Q_B := arcQ (N / (B : ℝ))
  set CJ' := max 1 CJ
  set C7' := max 1 C7
  set CE := 800 + 2 * CJ'
  set L := Real.log (3 * N)
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNA0 : 0 < N / (A : ℝ) := by linarith only [hNA]
  have hNB0 : 0 < N / (B : ℝ) := by linarith only [hNB]
  have hN0 : 0 < N := by nlinarith only [(le_div_iff₀ hA').mp hNA, hA']
  have hN3 : 3 ≤ N := hNA.trans (div_le_self hN0.le hA1)
  have hL_ge1 : 1 ≤ L := (Real.le_log_iff_exp_le (by linarith only [hN3])).mpr (by linarith only [hN3, Real.exp_one_lt_d9])
  have hLA_le : Real.log (3 * (N / (A : ℝ))) ≤ L := Real.log_le_log (by positivity) (by have := div_le_self hN0.le hA1; linarith only [this])
  have hLB_le : Real.log (3 * (N / (B : ℝ))) ≤ L := Real.log_le_log (by positivity) (by have := div_le_self hN0.le hB1; linarith only [this])
  have hLA_nn : 0 ≤ Real.log (3 * (N / (A : ℝ))) := Real.log_nonneg (by linarith only [hNA])
  have hLB_nn : 0 ≤ Real.log (3 * (N / (B : ℝ))) := Real.log_nonneg (by linarith only [hNB])
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hCJ'1 : 1 ≤ CJ' := le_max_left 1 CJ
  have hC7'1 : 1 ≤ C7' := le_max_left 1 C7
  have hCJ_le_CE : CJ' ≤ CE := by dsimp [CE]; linarith only [hCJ'1]
  have hCE1 : 1 ≤ CE := by dsimp [CE]; linarith only [hCJ'1]
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  let JA : AddCircle (1 : ℝ) → ℂ := fun x => arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))
  let JB : AddCircle (1 : ℝ) → ℂ := fun x => arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) (B • x)
  let EA : AddCircle (1 : ℝ) → ℂ := fun x => circleDiscrepancy (N / (A : ℝ)) (A • (x + (y : AddCircle (1 : ℝ))))
  let EB : AddCircle (1 : ℝ) → ℂ := fun x => circleDiscrepancy (N / (B : ℝ)) (B • x)
  have hmpA := (measurePreserving_nsmul_haarAddCircle hA).comp (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
  have hmpB := measurePreserving_nsmul_haarAddCircle hB
  have hJA_2 : MemLp JA 2 haarAddCircle := (arcModel_memLp (N / (A : ℝ)) (Q_A : ℝ) Q_A _ (majorProfile_continuous hNA0) 2).comp_measurePreserving hmpA
  have hJB_2 : MemLp JB 2 haarAddCircle := (arcModel_memLp (N / (B : ℝ)) (Q_B : ℝ) Q_B _ (majorProfile_continuous hNB0) 2).comp_measurePreserving hmpB
  have hSA_2 : MemLp (fun x => positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))) 2 haarAddCircle := by
    have hc := series_continuous (mangoldtWeight_summable (by linarith only [hNA] : 1 ≤ N / (A : ℝ)))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ((MemLp.of_bound hc.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).mono_exponent le_top).comp_measurePreserving hmpA
  have hSB_2 : MemLp (fun x => positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x)) 2 haarAddCircle := by
    have hc := series_continuous (mangoldtWeight_summable (by linarith only [hNB] : 1 ≤ N / (B : ℝ)))
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact ((MemLp.of_bound hc.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).mono_exponent le_top).comp_measurePreserving hmpB
  have hEA_2 : MemLp EA 2 haarAddCircle := hSA_2.sub hJA_2
  have hEB_2 : MemLp EB 2 haarAddCircle := hSB_2.sub hJB_2
  have hJA_L2 : ∫ x, ‖JA x‖ ^ 2 ∂haarAddCircle ≤ CE * (N / (A : ℝ)) * L := by
    have h1 : ∫ x, ‖JA x‖ ^ 2 ∂haarAddCircle = ∫ z, ‖arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) z‖ ^ 2 ∂haarAddCircle :=
      integral_shift_nsmul_norm_pow_haarAddCircle hA y (arcModel_memLp (N / (A : ℝ)) (Q_A : ℝ) Q_A _ (majorProfile_continuous hNA0) 2).aestronglyMeasurable
    rw [h1]
    have hCJ_CE : CJ ≤ CE := (le_max_right 1 CJ).trans hCJ_le_CE
    exact hJA_en.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCJ_CE hNA0.le) hLA_le hLA_nn (by positivity))
  have hJB_L2 : ∫ x, ‖JB x‖ ^ 2 ∂haarAddCircle ≤ CE * (N / (B : ℝ)) * L := by
    have h1 : ∫ x, ‖JB x‖ ^ 2 ∂haarAddCircle = ∫ z, ‖arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) z‖ ^ 2 ∂haarAddCircle :=
      integral_nsmul_norm_pow_haarAddCircle hB (arcModel_memLp (N / (B : ℝ)) (Q_B : ℝ) Q_B _ (majorProfile_continuous hNB0) 2).aestronglyMeasurable
    rw [h1]
    have hCJ_CE : CJ ≤ CE := (le_max_right 1 CJ).trans hCJ_le_CE
    exact hJB_en.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCJ_CE hNB0.le) hLB_le hLB_nn (by positivity))
  have hEA_L2 : ∫ x, ‖EA x‖ ^ 2 ∂haarAddCircle ≤ CE * (N / (A : ℝ)) * L := by
    have h1 : ∫ x, ‖EA x‖ ^ 2 ∂haarAddCircle = ∫ z, ‖circleDiscrepancy (N / (A : ℝ)) z‖ ^ 2 ∂haarAddCircle :=
      integral_shift_nsmul_norm_pow_haarAddCircle hA y (((series_continuous (mangoldtWeight_summable (by linarith only [hNA] : 1 ≤ N / (A : ℝ)))).measurable.sub
        (measurable_arcModel_majorProfile hNA0 Q_A Q_A)).aestronglyMeasurable)
    rw [h1]
    have hc : 800 + 2 * CJ ≤ CE := by dsimp [CE, CJ']; linarith only [le_max_right (1 : ℝ) CJ]
    exact (circleDiscrepancy_L2_le hNA hJA_en).trans (mul_le_mul (mul_le_mul_of_nonneg_right hc hNA0.le) hLA_le hLA_nn (by positivity))
  have hEB_L2 : ∫ x, ‖EB x‖ ^ 2 ∂haarAddCircle ≤ CE * (N / (B : ℝ)) * L := by
    have h1 : ∫ x, ‖EB x‖ ^ 2 ∂haarAddCircle = ∫ z, ‖circleDiscrepancy (N / (B : ℝ)) z‖ ^ 2 ∂haarAddCircle :=
      integral_nsmul_norm_pow_haarAddCircle hB (((series_continuous (mangoldtWeight_summable (by linarith only [hNB] : 1 ≤ N / (B : ℝ)))).measurable.sub
        (measurable_arcModel_majorProfile hNB0 Q_B Q_B)).aestronglyMeasurable)
    rw [h1]
    have hc : 800 + 2 * CJ ≤ CE := by dsimp [CE, CJ']; linarith only [le_max_right (1 : ℝ) CJ]
    exact (circleDiscrepancy_L2_le hNB hJB_en).trans (mul_le_mul (mul_le_mul_of_nonneg_right hc hNB0.le) hLB_le hLB_nn (by positivity))
  have hrtm_le : Real.sqrt (m' : ℝ) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hm'_le_m)
  have hE_nn : 0 ≤ energyNat j B' := by
    rw [← trig_poly_L2j_eq_energyNat]; exact MeasureTheory.integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _
  have hEA_sob : ∫ x, ‖EA x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle ≤
      20 * (j : ℝ) * C7' * (N / (A : ℝ)) * L ^ 2 * Real.sqrt (m : ℝ) * energyNat j B' := by
    have h0 := sobolev_grid_energy_pow_shifted_scaled y hA hNA hj hk_step_pos hm'_ge2 hAm'
      hh_def hh_eq hk_le_h hh_le_N hC7 hge_n0 hle_n1 hdvd_step hlem7
    refine h0.trans ?_
    have hc : 20 * (j : ℝ) * C7 * (N / (A : ℝ)) * L ^ 2 ≤ 20 * (j : ℝ) * C7' * (N / (A : ℝ)) * L ^ 2 := by
      have : C7 ≤ C7' := le_max_right 1 C7
      gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc hrtm_le (Real.sqrt_nonneg _) (by positivity)) hE_nn
  have hEB_sob : ∫ x, ‖EB x‖ ^ 2 * ‖TB x‖ ^ (2 * j) ∂haarAddCircle ≤
      20 * (j : ℝ) * C7' * (N / (B : ℝ)) * L ^ 2 * Real.sqrt (m : ℝ) * energyNat j B' := by
    have h0 := sobolev_grid_energy_pow_shifted_scaled 0 hB hNB hj hk_step_pos hm'_ge2 hBm'
      hh_def hh_eq hk_le_h hh_le_N hC7 hge_n0 hle_n1 hdvd_step hlem7
    simp only [QuotientAddGroup.mk_zero, add_zero] at h0
    refine h0.trans ?_
    have hc : 20 * (j : ℝ) * C7 * (N / (B : ℝ)) * L ^ 2 ≤ 20 * (j : ℝ) * C7' * (N / (B : ℝ)) * L ^ 2 := by
      have : C7 ≤ C7' := le_max_right 1 C7
      gcongr
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc hrtm_le (Real.sqrt_nonneg _) (by positivity)) hE_nn
  have hT4 := cross_term_bound_AB hB' hA' hN0 hL_ge1 hm_pos hj hC7'1 hCE1 hJB_2 hEA_2 hJB_L2 hEA_L2 hEA_sob
  have hT5 := cross_term_bound_AB hA' hB' hN0 hL_ge1 hm_pos hj hC7'1 hCE1 hJA_2 hEB_2 hJA_L2 hEB_L2 hEB_sob
  have hT6 := cross_term_bound_AB hA' hB' hN0 hL_ge1 hm_pos hj hC7'1 hCE1 hEA_2 hEB_2 hEA_L2 hEB_L2 hEB_sob
  exact ⟨hT4.trans_eq (by rw [mul_comm (B : ℝ) (A : ℝ)]), hT5, hT6⟩

/-- Pointwise-in-`y` `2j`-th moment bound for `∫ (S_A(A•(x+y))S_B(B•x) - Jcore_A(A•(x+y))Jcore_B(B•x)) TB(x) dx`. -/
lemma shifted_circle_pointwise_2j_AB
    {N h C7 CJ y : ℝ} {B' : Finset ℕ} {A B Q0 n0 n1 k_step m' m j : ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA : 3 ≤ N / (A : ℝ)) (hNB : 3 ≤ N / (B : ℝ))
    (hj : 1 ≤ j) (hQ0 : 1 ≤ Q0) (hQ0_2A : 2 * A ≤ Q0) (hQ0_2B : 2 * B ≤ Q0)
    (hQ0A : Q0 ≤ arcQ (N / (A : ℝ))) (hQ0B : Q0 ≤ arcQ (N / (B : ℝ)))
    (h3A : 3 * (A : ℝ) * (arcQ (N / (A : ℝ)) : ℝ) ^ 2 ≤ N)
    (h3B : 3 * (B : ℝ) * (arcQ (N / (B : ℝ)) : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (arcQ (N / (B : ℝ)) : ℝ))
    (h4B : 4 * (B : ℝ) * (Q0 : ℝ) ≤ (arcQ (N / (A : ℝ)) : ℝ))
    (hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (arcQ (N / (A : ℝ)) : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ))
    (hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (arcQ (N / (B : ℝ)) : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ))
    (hQ0_ratio : (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ) ≤ (Q0 : ℝ))
    (hann_L4 : 8 * (64 * (A : ℝ) * (B : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)) ^ 3 * (Q0 : ℝ) ≤
      32 * (N / ((A : ℝ) * (B : ℝ))) ^ 2 * Real.sqrt (m : ℝ))
    (hk_step_pos : 1 ≤ k_step) (hm'_ge2 : 2 ≤ m') (hm'_le_m : m' ≤ m)
    (hAm' : A ≤ m' - 1) (hBm' : B ≤ m' - 1)
    (hh_def : h = ((n1 - n0 : ℕ) : ℝ)) (hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ))
    (hk_le_h : (k_step : ℝ) ≤ h) (hh_le_N : h ≤ N)
    (hC7 : 0 < C7) (hCJ : 0 < CJ)
    (hy : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max (arcQ (N / (A : ℝ))) (arcQ (N / (B : ℝ))) : ℕ) : ℝ)))
    (hge_n0 : ∀ n ∈ B', n0 ≤ n) (hle_n1 : ∀ n ∈ B', n ≤ n1) (hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0))
    (hJA_en : ∫ x, ‖arcModel (N / (A : ℝ)) (arcQ (N / (A : ℝ))) (arcQ (N / (A : ℝ))) (majorProfile (N / (A : ℝ))) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * (N / (A : ℝ)) * Real.log (3 * (N / (A : ℝ))))
    (hJB_en : ∫ x, ‖arcModel (N / (B : ℝ)) (arcQ (N / (B : ℝ))) (arcQ (N / (B : ℝ))) (majorProfile (N / (B : ℝ))) x‖ ^ 2 ∂haarAddCircle ≤
      CJ * (N / (B : ℝ)) * Real.log (3 * (N / (B : ℝ))))
    (hlem7 : ∀ {N' h' : ℝ} {k' : ℕ}, 3 ≤ N' → 1 ≤ k' → (k' : ℝ) ≤ h' → h' ≤ N' → ∀ β' : ℝ,
      ∑ r ∈ Finset.range k',
        ∫ t in -(1 / h')..(1 / h'),
          ‖circleDiscrepancy N' ((β' + (r : ℝ) / (k' : ℝ) + t : ℝ) : AddCircle (1 : ℝ))‖ ^ 2 ≤
        C7 * N' * Real.sqrt ((k' : ℝ) / h') * (Real.log (3 * N')) ^ 2) :
    let Q_A := arcQ (N / (A : ℝ))
    let Q_B := arcQ (N / (B : ℝ))
    let Qmax := max Q_A Q_B
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let K0 : ℝ := 64 * max 1 C7 * (800 + 2 * max 1 CJ) ^ 2
    ‖∫ x : AddCircle (1 : ℝ),
      (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
      (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle‖ ^ (2 * j) ≤
    (36 * K0) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
      Real.sqrt (m : ℝ) * energyNat j B' := by
  dsimp only
  set Q_A := arcQ (N / (A : ℝ))
  set Q_B := arcQ (N / (B : ℝ))
  set Qmax := max Q_A Q_B
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNA0 : 0 < N / (A : ℝ) := by linarith only [hNA]
  have hNB0 : 0 < N / (B : ℝ) := by linarith only [hNB]
  have hN0 : 0 < N := by nlinarith only [(le_div_iff₀ hA').mp hNA, hA']
  have hLA_le : Real.log (3 * (N / (A : ℝ))) ≤ Real.log (3 * N) := Real.log_le_log (by positivity) (by have := div_le_self hN0.le hA1; linarith only [this])
  have hLB_le : Real.log (3 * (N / (B : ℝ))) ≤ Real.log (3 * N) := Real.log_le_log (by positivity) (by have := div_le_self hN0.le hB1; linarith only [this])
  have hLA_nn : 0 ≤ Real.log (3 * (N / (A : ℝ))) := Real.log_nonneg (by linarith only [hNA])
  have hLB_nn : 0 ≤ Real.log (3 * (N / (B : ℝ))) := Real.log_nonneg (by linarith only [hNB])
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have h3QA : 3 * (Q_A : ℝ) ^ 2 ≤ N / (A : ℝ) := (le_div_iff₀ hA').mpr (by linarith only [h3A])
  have h3QB : 3 * (Q_B : ℝ) ^ 2 ≤ N / (B : ℝ) := (le_div_iff₀ hB').mpr (by linarith only [h3B])
  have hQmax_pos : (0 : ℝ) < (Qmax : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    have h2 : (Q_B : ℝ) ≤ (Qmax : ℝ) := by exact_mod_cast le_max_right Q_A Q_B
    linarith only [h1, h2]
  have hwA_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ)) ≤ arcWidth (N / (A : ℝ)) (Q_A : ℝ) q := fun q hq _ => by
    unfold arcWidth
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hQA_pos : (0 : ℝ) < (Q_A : ℝ) := by exact_mod_cast (hQ0.trans hQ0A)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show (q : ℝ) * (N / (A : ℝ)) = (q : ℝ) * N / (A : ℝ) by ring, div_le_iff₀ hA']
    have heq : 16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ) * (Q_A : ℝ) * (A : ℝ) =
        (q : ℝ) * (16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * (Qmax : ℝ)) := by ring
    nlinarith only [heq, hNA_w, hq_pos]
  have hwB_le : ∀ q, 1 ≤ q → q ≤ Q0 → 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ)) ≤ arcWidth (N / (B : ℝ)) (Q_B : ℝ) q := fun q hq _ => by
    unfold arcWidth
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
    have hQB_pos : (0 : ℝ) < (Q_B : ℝ) := by exact_mod_cast (hQ0.trans hQ0B)
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    rw [show (q : ℝ) * (N / (B : ℝ)) = (q : ℝ) * N / (B : ℝ) by ring, div_le_iff₀ hB']
    have heq : 16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ) * (Q_B : ℝ) * (B : ℝ) =
        (q : ℝ) * (16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * (Qmax : ℝ)) := by ring
    nlinarith only [heq, hNB_w, hq_pos]
  have hJA_L2 : ∫ x, ‖arcModel (N / (A : ℝ)) (Q_A : ℝ) Q_A (majorProfile (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ))))‖ ^ 2 ∂haarAddCircle ≤
      max 1 CJ * (N / (A : ℝ)) * Real.log (3 * N) := by
    rw [integral_shift_nsmul_norm_pow_haarAddCircle hA y (arcModel_memLp (N / (A : ℝ)) (Q_A : ℝ) Q_A _ (majorProfile_continuous hNA0) 2).aestronglyMeasurable]
    exact hJA_en.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 CJ) hNA0.le) hLA_le hLA_nn (by positivity))
  have hJB_L2 : ∫ x, ‖arcModel (N / (B : ℝ)) (Q_B : ℝ) Q_B (majorProfile (N / (B : ℝ))) (B • x)‖ ^ 2 ∂haarAddCircle ≤
      max 1 CJ * (N / (B : ℝ)) * Real.log (3 * N) := by
    rw [integral_nsmul_norm_pow_haarAddCircle hB (arcModel_memLp (N / (B : ℝ)) (Q_B : ℝ) Q_B _ (majorProfile_continuous hNB0) 2).aestronglyMeasurable]
    exact hJB_en.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right 1 CJ) hNB0.le) hLB_le hLB_nn (by positivity))
  have hsplit := shifted_circle_split_AB (B' := B') hA hB hNA hNB hQ0 hQ0A hQ0B h3A h3B h4A h4B hwA_le hwB_le hy
  obtain ⟨hT1, hT2, hT3⟩ := shifted_circle_pair_three_AB (B' := B') hA hB hNA hNB hj hQ0 hQ0_2A hQ0_2B hQ0A hQ0B
    h3QA h3QB hm_pos (le_max_left 1 CJ) (le_max_left 1 C7) le_rfl hwA_le hwB_le hQ0_ratio hann_L4 hJA_L2 hJB_L2
  obtain ⟨hT4, hT5, hT6⟩ := shifted_circle_cross_three_AB hA hB hNA hNB hj hk_step_pos hm'_ge2 hm'_le_m hAm' hBm'
    hh_def hh_eq hk_le_h hh_le_N hC7 hge_n0 hle_n1 hdvd_step hJA_en hJB_en hlem7
  rw [hsplit]
  refine (norm_sum_six_pow_2j hT1 hT2 hT3 hT4 hT5 hT6).trans_eq ?_
  rw [mul_pow 36]; ring

end

end KcTwoCoeff
