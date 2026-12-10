import Mathlib
import Main
import Conjectures.Goldbach.KcDeviationTwoCoefficientsV2.ShiftedMomentB

namespace KcTwoCoeff

open scoped BigOperators Classical
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- Smoothed two-coefficient Goldbach representation sum `∑_{Ap+Bq=n} smoothBox(Ap) * w(p) * w(q)`. -/
def smoothRepAB (σ a b : ℝ) (A B n : ℕ) : ℝ :=
  ∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
    if A * p + B * q = n then smoothBox σ a b ((A * p : ℕ) : ℝ) * (primeWeight p * primeWeight q) else 0

private lemma energyNat_ge_card_pow (j : ℕ) (B' : Finset ℕ) :
    (B'.card : ℝ) ^ j ≤ energyNat j B' := by
  unfold energyNat
  let T := Fintype.piFinset (fun _ : Fin j => B')
  have h1 : ∀ f ∈ T, (1 : ℝ) ≤ ∑ g ∈ T, if ∑ i : Fin j, f i = ∑ i : Fin j, g i then (1 : ℝ) else 0 := fun f hf => by
    calc (1 : ℝ) = (if ∑ i : Fin j, f i = ∑ i : Fin j, f i then (1 : ℝ) else 0) := by simp
      _ ≤ ∑ g ∈ T, if ∑ i : Fin j, f i = ∑ i : Fin j, g i then (1 : ℝ) else 0 :=
          Finset.single_le_sum (f := fun g => if ∑ i : Fin j, f i = ∑ i : Fin j, g i then (1 : ℝ) else 0)
            (fun g _ => by split_ifs <;> norm_num) hf
  calc (B'.card : ℝ) ^ j = (T.card : ℝ) := by dsimp only [T]; rw [Fintype.card_piFinset_const, Nat.cast_pow]
    _ = ∑ _f ∈ T, (1 : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ f ∈ T, ∑ g ∈ T, if ∑ i : Fin j, f i = ∑ i : Fin j, g i then (1 : ℝ) else 0 := Finset.sum_le_sum h1

private lemma diff_n_re_lb_AB {C_main N ϑ sgn a₀ b₀ σ η1 : ℝ} {A B Q0 Q_A Q_B n : ℕ}
    (hC_main : 0 < C_main) (hA : 0 < A) (hB : 0 < B)
    (hAB : Nat.Coprime A B) (hAn : Nat.Coprime A n) (hBn : Nat.Coprime B n) (hev : Even (A * B * n))
    (hAB_le : (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ))
    (hN_ge : max (10 ^ 30 : ℝ) ((max (10 ^ 6) (10 ^ 6 * (C_main + 1))) ^ (64 : ℕ)) ≤ N)
    (hNA3000 : 3000 ≤ N / (A : ℝ)) (hNB3000 : 3000 ≤ N / (B : ℝ))
    (hϑ0 : N ^ (-1 / 10 : ℝ) ≤ ϑ) (hsgn_abs : |sgn| = 1)
    (hσ_pos : 0 < σ) (hab : a₀ ≤ b₀) (hba : b₀ - a₀ ≤ 3 * N)
    (hQ0_ge16 : 16 ≤ Q0) (hQ0A : Q0 ≤ Q_A) (hQ0B : Q0 ≤ Q_B)
    (h3A : 3 * (A : ℝ) * (Q_A : ℝ) ^ 2 ≤ N) (h3B : 3 * (B : ℝ) * (Q_B : ℝ) ^ 2 ≤ N)
    (h4A : 4 * (A : ℝ) * (Q0 : ℝ) ≤ (Q_B : ℝ))
    (hNA_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_A : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hNB_w : N ≤ 16 * (A : ℝ) * (B : ℝ) * (Q_B : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))
    (hABQ0Q : 16 * (A : ℝ) * (B : ℝ) * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ) ≤ N)
    (hQmax_le : ((max Q_A Q_B : ℕ) : ℝ) ≤ Real.sqrt N)
    (hQ0_N14 : N ^ (1 / 4 : ℝ) / 2 ≤ (Q0 : ℝ))
    (hABnQ06 : A * B * n ≤ Q0 ^ 6)
    (hη1_def : η1 = 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * ((max Q_A Q_B : ℕ) : ℝ)))
    (hση_sqrtL : Real.sqrt (Real.log (3 * N)) ≤ σ * η1) (hση_ge1 : 1 ≤ σ * η1)
    (hn_lo : N ≤ (n : ℝ)) (hn_hi : (n : ℝ) ≤ 2 * N)
    (hsg : (1 / 8 : ℝ) * ϑ * ((n : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n) <
      sgn * (smoothRepAB σ a₀ b₀ A B n -
        (1 / ((A : ℝ) * (B : ℝ))) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS (A * B * n)))
    (hMain_n : ‖(∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
        (∫ x, arcCore (N / (A : ℝ)) Q0 (fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 (fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * ((max Q_A Q_B : ℕ) : ℝ))) (B • x) *
          fourier (-(n : ℤ)) x ∂haarAddCircle)) -
      ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) * Complex.exp (-(n : ℝ) / N) *
        ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v : ℝ) : ℂ) * (singularSeriesS (A * B * n) : ℂ)‖ ≤
      C_main * (
        (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
        ((max Q_A Q_B : ℕ) : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
        (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ))) :
    let Qmax := max Q_A Q_B
    let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
    let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
    (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) ≤
      ((sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
        (∫ x : AddCircle (1 : ℝ),
          (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
              positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
            arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
              arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
            fourier (-(n : ℤ)) x ∂haarAddCircle)).re := by
  intro Qmax wA wB
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN0 : 0 < N := by linarith
  have hN3 : 3 ≤ N := by linarith
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hNB0 : 0 < N / (B : ℝ) := by linarith
  have hNA3 : 3 ≤ N / (A : ℝ) := by linarith
  have hNB3 : 3 ≤ N / (B : ℝ) := by linarith
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0 _) hϑ0
  have hn_ge2 : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ (n : ℝ) by linarith)
  have hQ0_le_Qmax : Q0 ≤ Qmax := hQ0A.trans (le_max_left Q_A Q_B)
  have hη1_pos : 0 < η1 := by
    rw [hη1_def]
    have hQ0p : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
    have hQmp : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast (by omega : 0 < Qmax)
    positivity
  have hexp_ge : Real.exp (-2) ≤ Real.exp (-(n : ℝ) / N) :=
    Real.exp_le_exp.mpr (by rw [neg_div, neg_le_neg_iff, div_le_iff₀ hN0]; linarith)
  let SA := positiveFrequencySeries (mangoldtWeight (N / (A : ℝ)))
  let SB := positiveFrequencySeries (mangoldtWeight (N / (B : ℝ)))
  let I_S_full : ℂ := ∫ y : ℝ, smoothBoxHat σ a₀ b₀ y *
    (∫ x, SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)
  let I_S_cut : ℂ := ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
    (∫ x, SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)
  let I_J_cut : ℂ := ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
    (∫ x, arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
      arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)
  let M_val : ℂ := ((1 / ((A : ℝ) * (B : ℝ)) : ℝ) : ℂ) * Complex.exp (-(n : ℝ) / N) *
    ((∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v : ℝ) : ℂ) * (singularSeriesS (A * B * n) : ℂ)
  have hM_re : M_val.re = (1 / ((A : ℝ) * (B : ℝ))) * Real.exp (-(n : ℝ) / N) *
      (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS (A * B * n) := by
    dsimp only [M_val]
    rw [← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hbase : (1 / 8 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) ≤
      sgn * (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - M_val.re) := by
    have h1 : (1 / 8 : ℝ) * ϑ * (N / ((A : ℝ) * (B : ℝ))) ≤
        (1 / 8 : ℝ) * ϑ * ((n : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n) := by
      have hS1 := singularSeriesS_ge_one (A * B * n)
      have hdiv : N / ((A : ℝ) * (B : ℝ)) ≤ (n : ℝ) / ((A : ℝ) * (B : ℝ)) :=
        div_le_div_of_nonneg_right hn_lo (by positivity)
      have hA1 : N / ((A : ℝ) * (B : ℝ)) ≤ ((n : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n) := by
        nlinarith only [hdiv, hS1, show 0 ≤ N / ((A : ℝ) * (B : ℝ)) by positivity]
      have hB1 : 0 ≤ (1 / 8 : ℝ) * ϑ := by positivity
      nlinarith only [hA1, hB1]
    have h2 := mul_le_mul hexp_ge (h1.trans hsg.le) (by positivity) (Real.exp_nonneg _)
    rw [hM_re]
    linarith [show Real.exp (-(n : ℝ) / N) * (sgn * (smoothRepAB σ a₀ b₀ A B n -
        (1 / ((A : ℝ) * (B : ℝ))) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS (A * B * n))) =
      sgn * (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n -
        (1 / ((A : ℝ) * (B : ℝ))) * Real.exp (-(n : ℝ) / N) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) *
          singularSeriesS (A * B * n)) by ring]
  have hIS_re : I_S_full.re = Real.exp (-(n : ℝ) / N) *
      (∑ p ∈ Finset.range (n + 1), ∑ q ∈ Finset.range (n + 1),
        if A * p + B * q = n then smoothBox σ a₀ b₀ ((A * p : ℕ) : ℝ) * (vonMangoldt p * vonMangoldt q) else 0) := by
    have heq := (smoothBox_mangoldt_eq_integral_circle_AB hA hB hNA3 hNB3 hσ_pos hab n).symm
    change (∫ y : ℝ, smoothBoxHat σ a₀ b₀ y *
      (∫ x, SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)).re = _
    rw [heq, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : A * p + B * q = n
    · simp only [h, ↓reduceIte]
      rw [mul_assoc, mangoldtWeight_mul_AB hA hB hN0 h, ← Complex.ofReal_mul, Complex.ofReal_re]
      ring
    · simp [h]
  have hgap0 : |Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - I_S_full.re| ≤
      2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
    rw [hIS_re, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact smoothBox_prime_sub_mangoldt_le_AB hA hB hN3 hσ_pos hab hn_ge2
  have hgap1 : |I_S_full.re - I_S_cut.re| ≤ 400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) := by
    have h1 : |I_S_full.re - I_S_cut.re| = |(I_S_cut - I_S_full).re| := by rw [Complex.sub_re, abs_sub_comm]
    rw [h1]
    exact (Complex.abs_re_le_norm _).trans (shifted_mangoldt_y_tail_le_AB hA hB hNA3 hNB3 hσ_pos hab hη1_pos hση_ge1 n)
  have hgap2 : |I_J_cut.re - M_val.re| ≤ C_main * (
      (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * Real.exp (-(Real.pi ^ 2 * (σ * η1) ^ 2)) +
      (Qmax : ℝ) * (Q0 : ℝ) ^ (1 / 4 : ℝ) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) * (Real.log (3 * N)) ^ 2 +
      (N / ((A : ℝ) * (B : ℝ))) * ((A * B * n : ℕ) : ℝ) ^ (1 / 64 : ℝ) / (Q0 : ℝ) ^ (3 / 4 : ℝ)) := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm (I_J_cut - M_val)).trans hMain_n
  have herr := per_element_err_le_AB hC_main hA hB hAB_le hN_ge hϑ0 hQmax_le hQ0_N14 hQ0_le_Qmax hση_sqrtL hn_lo hn_hi
  have hI_S_ii := intervalIntegrable_shifted_S_AB (σ := σ) (a := a₀) (b := b₀) (η := η1) hA hB hNA3 hNB3 n
  have hI_J_ii : IntervalIntegrable (fun y : ℝ => smoothBoxHat σ a₀ b₀ y *
      (∫ x, arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
        arcCore (N / (B : ℝ)) Q0 wB (B • x) * fourier (-(n : ℤ)) x ∂haarAddCircle)) volume (-η1) η1 := by
    rw [hη1_def]
    exact intervalIntegrable_shifted_Jcore_AB (σ := σ) (a := a₀) (b := b₀) (n := n)
      hA hB hAB hAn hBn (by linarith : 3000 ≤ N) (by omega) hQ0A hQ0B h3A h3B h4A hNA_w hNB_w
  have hdiff_re : ((sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
      (∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle)).re =
      sgn * (I_S_cut.re - I_J_cut.re) := by
    have hsp : (sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
        (∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
            arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle) =
        (sgn : ℂ) * (I_S_cut - I_J_cut) := by
      dsimp only [I_S_cut, I_J_cut]
      rw [← intervalIntegral.integral_sub hI_S_ii hI_J_ii]
      congr 1; refine intervalIntegral.integral_congr fun y _ => by
        rw [← mul_sub, ← integral_shifted_sub_fourier_AB (Q0 := Q0) (wA := wA) (wB := wB) hA hB hNA3 hNB3 y]
    rw [hsp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
  rw [hdiff_re]
  have htot : |sgn * (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - M_val.re) - sgn * (I_S_cut.re - I_J_cut.re)| ≤
      (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) := by
    rw [← mul_sub, abs_mul, hsgn_abs, one_mul]
    have hd' : (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - M_val.re) - (I_S_cut.re - I_J_cut.re) =
        (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - I_S_full.re) +
        (I_S_full.re - I_S_cut.re) + (I_J_cut.re - M_val.re) := by ring
    rw [hd']
    have h1 := abs_add_le ((Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - I_S_full.re) +
      (I_S_full.re - I_S_cut.re)) (I_J_cut.re - M_val.re)
    have h2 := abs_add_le (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - I_S_full.re) (I_S_full.re - I_S_cut.re)
    linarith only [h1, h2, hgap0, hgap1, hgap2, herr]
  linarith only [hbase, htot, le_abs_self (sgn * (Real.exp (-(n : ℝ) / N) * smoothRepAB σ a₀ b₀ A B n - M_val.re) -
    sgn * (I_S_cut.re - I_J_cut.re))]

private lemma small_span_moment_bound_AB {C_mom N ϑ : ℝ} {A B m j : ℕ} {Bset : Finset ℤ} {B' : Finset ℕ}
    (hA : 0 < A) (hB : 0 < B) (hCmom4 : 4 ≤ C_mom) (hϑ_pos : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hL_ge1 : 1 ≤ Real.log (3 * N)) (hm1 : 1 ≤ m)
    (hcard_eq : B'.card = Bset.card) (henergy_eq : energyNat j B' = energy j Bset)
    (hcard_le_AB_nat : B'.card ≤ A * B) :
    (Bset.card : ℝ) ^ (2 * j) ≤
      (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j *
        (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset := by
  have hcard_le_AB : (Bset.card : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
    rw [← hcard_eq]; exact_mod_cast hcard_le_AB_nat
  have hE_ge : (Bset.card : ℝ) ^ j ≤ energy j Bset := by
    rw [← hcard_eq, ← henergy_eq]; exact energyNat_ge_card_pow j B'
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  have hfac1 : (1 : ℝ) ≤ C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 := by
    rw [one_le_div (by positivity)]
    have h1 : (1 / 4 : ℝ) ≤ (Real.log (2 / ϑ)) ^ 2 := by nlinarith only [hLϑ]
    have h2 : ϑ ^ 2 ≤ 1 := by nlinarith only [hϑ_pos, hϑ1]
    nlinarith only [hCmom4, h1, h2]
  have hAB_fac : (A : ℝ) * (B : ℝ) ≤ C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hfac1 (by positivity : (0 : ℝ) ≤ (A : ℝ) * (B : ℝ))
    linarith [show (A : ℝ) * (B : ℝ) * (C_mom * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) =
      C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 by ring]
  have hLpow1 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ (2 * j + 1) := one_le_pow₀ hL_ge1
  have hrtm1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hm1)
  have hE_nn : 0 ≤ energy j Bset := le_trans (by positivity) hE_ge
  calc (Bset.card : ℝ) ^ (2 * j) = (Bset.card : ℝ) ^ j * (Bset.card : ℝ) ^ j := by rw [← pow_add, two_mul]
    _ ≤ ((A : ℝ) * (B : ℝ)) ^ j * energy j Bset :=
        mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_le_AB j) hE_ge (by positivity) (by positivity)
    _ ≤ (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * energy j Bset :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hAB_fac j) hE_nn
    _ ≤ (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j *
          ((Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ)) * energy j Bset := by
        have h1 : (1 : ℝ) ≤ (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) :=
          one_le_mul_of_one_le_of_one_le hLpow1 hrtm1
        rw [mul_assoc ((C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j)]
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE_nn h1)
          (by positivity : (0 : ℝ) ≤ (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j)
    _ = _ := by ring

private lemma final_pow_cancel_AB {K0 N ϑ : ℝ} {A B m j : ℕ} {Bset : Finset ℤ}
    (hA : 0 < A) (hB : 0 < B) (hN0 : 0 < N) (hϑ_pos : 0 < ϑ) (hj : 1 ≤ j)
    (hpow : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) * (Bset.card : ℝ)) ^ (2 * j) ≤
      (64 : ℝ) ^ (2 * j) * (Real.log (2 / ϑ)) ^ (2 * j) *
        ((36 * K0) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
          Real.sqrt (m : ℝ) * energy j Bset)) :
    let C_mom : ℝ := (16 * Real.exp 2 * 64) ^ 2 * (36 * K0)
    (Bset.card : ℝ) ^ (2 * j) ≤
      (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j *
        (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset := by
  intro C_mom
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hden_pos : 0 < ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ (2 * j) := by positivity
  have hfinal : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ (2 * j) * (Bset.card : ℝ) ^ (2 * j) ≤
      ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ (2 * j) *
      ((C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
        Real.sqrt (m : ℝ) * energy j Bset) := by
    have hL_eq : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) * (Bset.card : ℝ)) ^ (2 * j) =
        ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ (2 * j) * (Bset.card : ℝ) ^ (2 * j) := mul_pow _ _ _
    have hR_eq : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ (2 * j) *
        ((C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
          Real.sqrt (m : ℝ) * energy j Bset) =
        64 ^ (2 * j) * (Real.log (2 / ϑ)) ^ (2 * j) *
        ((36 * K0) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) *
          Real.sqrt (m : ℝ) * energy j Bset) := by
      have hsq1 : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ (2 * j) =
          (((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ 2) ^ j := by rw [pow_mul]
      have hsq2 : (64 : ℝ) ^ (2 * j) = (64 ^ 2 : ℝ) ^ j := by rw [pow_mul]
      have hsq3 : (Real.log (2 / ϑ)) ^ (2 * j) = ((Real.log (2 / ϑ)) ^ 2) ^ j := by rw [pow_mul]
      have hbase_eq : ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ 2 *
            (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) =
          (64 ^ 2 : ℝ) * (Real.log (2 / ϑ)) ^ 2 * ((36 * K0) * (N ^ 2 / ((A : ℝ) * (B : ℝ)))) := by
        dsimp only [C_mom]
        have he : Real.exp (-2) * Real.exp 2 = 1 := by rw [← Real.exp_add]; simp
        have he2 : (Real.exp (-2)) ^ 2 * (Real.exp 2) ^ 2 = 1 := by rw [← mul_pow, he, one_pow]
        calc ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ 2 *
              (((16 * Real.exp 2 * 64) ^ 2 * (36 * K0)) * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2)
            = ((Real.exp (-2)) ^ 2 * (Real.exp 2) ^ 2) *
              ((64 ^ 2 : ℝ) * (Real.log (2 / ϑ)) ^ 2 * ((36 * K0) * (N ^ 2 / ((A : ℝ) * (B : ℝ))))) := by
                field_simp [hϑ_pos.ne', hA'.ne', hB'.ne']
          _ = (64 ^ 2 : ℝ) * (Real.log (2 / ϑ)) ^ 2 * ((36 * K0) * (N ^ 2 / ((A : ℝ) * (B : ℝ)))) := by
                rw [he2, one_mul]
      calc _ = ((((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ 2) ^ j *
              (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j) *
            ((Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset) := by rw [hsq1]; ring
        _ = ((((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) ^ 2 *
              (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2))) ^ j *
            ((Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset) := by rw [← mul_pow]
        _ = ((64 ^ 2 : ℝ) * (Real.log (2 / ϑ)) ^ 2 * ((36 * K0) * (N ^ 2 / ((A : ℝ) * (B : ℝ))))) ^ j *
            ((Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset) := by rw [hbase_eq]
        _ = _ := by rw [mul_pow, mul_pow, mul_pow, hsq2, hsq3]; ring
    rw [← hL_eq, hR_eq]; exact hpow
  exact le_of_mul_le_mul_left hfinal hden_pos

private lemma sum_diff_n_eq_int_AB {N sgn σ a₀ b₀ η1 : ℝ} {A B Q0 : ℕ} {wA wB : ℕ → ℝ} {B' : Finset ℕ}
    (hA : 0 < A) (hB : 0 < B) (hNA3 : 3 ≤ N / (A : ℝ)) (hNB3 : 3 ≤ N / (B : ℝ))
    (hterm_ii : ∀ n ∈ B', IntervalIntegrable (fun y : ℝ =>
      (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
        ∫ x, (positiveFrequencySeries (mangoldtWeight (N / (A : ℝ))) (A • (x + (y : AddCircle (1 : ℝ)))) *
            positiveFrequencySeries (mangoldtWeight (N / (B : ℝ))) (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
            arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle)) volume (-η1) η1) :
    let SA := positiveFrequencySeries (mangoldtWeight (N / (A : ℝ)))
    let SB := positiveFrequencySeries (mangoldtWeight (N / (B : ℝ)))
    let F_int : ℝ → ℂ := fun y =>
      (sgn : ℂ) * smoothBoxHat σ a₀ b₀ y *
        ∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
            arcCore (N / (B : ℝ)) Q0 wB (B • x)) * (∑ n ∈ B', fourier (-(n : ℤ)) x) ∂haarAddCircle
    (∑ n ∈ B', (sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
        (∫ x : AddCircle (1 : ℝ),
          (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
            arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
              arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
            fourier (-(n : ℤ)) x ∂haarAddCircle) = ∫ y in -η1..η1, F_int y) ∧
    IntervalIntegrable (fun y => ‖F_int y‖) volume (-η1) η1 := by
  intro SA SB F_int
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hNB0 : 0 < N / (B : ℝ) := by linarith
  have hF_eq_sum : ∀ y : ℝ, F_int y = ∑ n ∈ B', (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
      ∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle) := fun y => by
    have hmpA := (measurePreserving_nsmul_haarAddCircle hA).comp (MeasureTheory.measurePreserving_add_right haarAddCircle (y : AddCircle (1 : ℝ)))
    have hmpB := measurePreserving_nsmul_haarAddCircle hB
    have hSA_cont : Continuous SA := series_continuous (mangoldtWeight_summable (by linarith))
    have hSB_cont : Continuous SB := series_continuous (mangoldtWeight_summable (by linarith))
    have hSA2 : MemLp (fun x => SA (A • (x + (y : AddCircle (1 : ℝ))))) 2 haarAddCircle := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSA_cont.continuousOn
      exact (MemLp.of_bound hSA_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).comp_measurePreserving hmpA
    have hSB2 : MemLp (fun x => SB (B • x)) 2 haarAddCircle := by
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hSB_cont.continuousOn
      exact (MemLp.of_bound hSB_cont.aestronglyMeasurable M (Filter.Eventually.of_forall fun x => hM x (Set.mem_univ x))).comp_measurePreserving hmpB
    have hJA2 : MemLp (fun x => arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ))))) 2 haarAddCircle :=
      (arcCore_memLp hNA0 Q0 wA 2).comp_measurePreserving hmpA
    have hJB2 : MemLp (fun x => arcCore (N / (B : ℝ)) Q0 wB (B • x)) 2 haarAddCircle :=
      (arcCore_memLp hNB0 Q0 wB 2).comp_measurePreserving hmpB
    have hdiff_int : Integrable (fun x => SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) haarAddCircle :=
      (hSA2.integrable_mul hSB2).sub (hJA2.integrable_mul hJB2)
    have hint_n : ∀ n ∈ B', Integrable (fun x => (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
        fourier (-(n : ℤ)) x) haarAddCircle := fun n _ =>
      hdiff_int.norm.mono' (hdiff_int.aestronglyMeasurable.mul (fourier (-(n : ℤ))).continuous.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun x => by rw [norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one])
    dsimp only [F_int]
    have hmul : (fun x => (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
          ∑ n ∈ B', fourier (-(n : ℤ)) x) =
        fun x => ∑ n ∈ B', (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
            fourier (-(n : ℤ)) x := by ext x; rw [Finset.mul_sum]
    rw [hmul, integral_finsetSum _ hint_n, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  refine ⟨?_, ((IntervalIntegrable.sum B' hterm_ii).congr fun y _ => by rw [Finset.sum_apply]; exact (hF_eq_sum y).symm).norm⟩
  have hpull : ∑ n ∈ B', (sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
      (∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
          fourier (-(n : ℤ)) x ∂haarAddCircle) =
      ∫ y in -η1..η1, ∑ n ∈ B', (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
        ∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
            fourier (-(n : ℤ)) x ∂haarAddCircle) := by
    rw [intervalIntegral.integral_finsetSum hterm_ii]
    refine Finset.sum_congr rfl fun n _ => by rw [intervalIntegral.integral_const_mul]
  rw [hpull]; exact intervalIntegral.integral_congr fun y _ => (hF_eq_sum y).symm

private lemma ap_span_extract {B' : Finset ℕ} {a d : ℤ} {m : ℕ}
    (hd : d ≠ 0) (hcard2 : 2 ≤ B'.card)
    (hAP : ∀ n ∈ B', ∃ k ∈ Finset.range m, (n : ℤ) = a + d * (k : ℤ)) :
    ∃ (n0 n1 m' : ℕ), n0 ∈ B' ∧ n1 ∈ B' ∧ n0 < n1 ∧ 2 ≤ m' ∧ m' ≤ m ∧
      B'.card ≤ m' ∧
      (∀ n ∈ B', n0 ≤ n) ∧ (∀ n ∈ B', n ≤ n1) ∧ (∀ n ∈ B', d.natAbs ∣ (n - n0)) ∧
      (m' - 1) * d.natAbs = n1 - n0 := by
  have hne : B'.Nonempty := Finset.card_pos.mp (by omega)
  let n0 := B'.min' hne
  let n1 := B'.max' hne
  have hge_n0 : ∀ n ∈ B', n0 ≤ n := fun n hn => Finset.min'_le B' n hn
  have hle_n1 : ∀ n ∈ B', n ≤ n1 := fun n hn => Finset.le_max' B' n hn
  have hn0_lt_n1 : n0 < n1 := by
    by_contra hle
    have hsub : B' ⊆ {n0} := fun n hn => Finset.mem_singleton.mpr (by have := hge_n0 n hn; have := hle_n1 n hn; omega)
    have := (Finset.card_le_card hsub).trans (by simp : ({n0} : Finset ℕ).card ≤ 1); omega
  let k_step := d.natAbs
  have hk_step_pos : 1 ≤ k_step := Int.natAbs_pos.mpr hd
  have hdvd_step : ∀ n ∈ B', k_step ∣ (n - n0) := fun n hn => by
    obtain ⟨kn, _, hkn⟩ := hAP n hn
    obtain ⟨k0, _, hk0⟩ := hAP n0 (Finset.min'_mem B' hne)
    have hdiff : ((n - n0 : ℕ) : ℤ) = d * ((kn : ℤ) - (k0 : ℤ)) := by rw [Nat.cast_sub (hge_n0 n hn), hkn, hk0]; ring
    exact ⟨((kn : ℤ) - (k0 : ℤ)).natAbs, by simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hdiff⟩
  have hspan_le_m : n1 - n0 ≤ k_step * (m - 1) := by
    obtain ⟨k1, hk1_r, hk1⟩ := hAP n1 (Finset.max'_mem B' hne)
    obtain ⟨k0, hk0_r, hk0⟩ := hAP n0 (Finset.min'_mem B' hne)
    have hk1_lt := Finset.mem_range.mp hk1_r; have hk0_lt := Finset.mem_range.mp hk0_r
    have hdiff : ((n1 - n0 : ℕ) : ℤ) = d * ((k1 : ℤ) - (k0 : ℤ)) := by rw [Nat.cast_sub hn0_lt_n1.le, hk1, hk0]; ring
    have habs : n1 - n0 = k_step * ((k1 : ℤ) - (k0 : ℤ)).natAbs := by
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using congrArg Int.natAbs hdiff
    rw [habs]; exact Nat.mul_le_mul_left k_step (by omega)
  let q_span := (n1 - n0) / k_step
  have hq_span_eq : q_span * k_step = n1 - n0 := Nat.div_mul_cancel (hdvd_step n1 (Finset.max'_mem B' hne))
  have hq_span_pos : 1 ≤ q_span := by
    by_contra h0; have hq0 : q_span = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h0)
    rw [hq0, zero_mul] at hq_span_eq; omega
  let m' := q_span + 1
  have hm'_le_m : m' ≤ m := by
    have hmul : k_step * q_span ≤ k_step * (m - 1) := by rw [mul_comm]; exact hq_span_eq.le.trans hspan_le_m
    have hqm : q_span ≤ m - 1 := Nat.le_of_mul_le_mul_left hmul hk_step_pos
    omega
  have hsub_ap : B' ⊆ (Finset.range m').image (fun r => n0 + r * k_step) := fun n hn => by
    have hdvd := hdvd_step n hn
    have hr_le : (n - n0) / k_step ≤ q_span := Nat.div_le_div_right (Nat.sub_le_sub_right (hle_n1 n hn) n0)
    refine Finset.mem_image.mpr ⟨(n - n0) / k_step, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Nat.div_mul_cancel hdvd]; exact Nat.add_sub_of_le (hge_n0 n hn)
  have hcard_le_m' : B'.card ≤ m' :=
    (Finset.card_le_card hsub_ap).trans (Finset.card_image_le.trans (by rw [Finset.card_range]))
  exact ⟨n0, n1, m', Finset.min'_mem B' hne, Finset.max'_mem B' hne, hn0_lt_n1, by omega, hm'_le_m,
    hcard_le_m', hge_n0, hle_n1, hdvd_step, by dsimp only [m']; simpa only [Nat.add_sub_cancel] using hq_span_eq⟩

/-- Higher-moment bound for a smoothed box exception set `Bset` in an AP for `A * p + B * q = n`. -/
theorem shifted_box_moment_bound_AB :
    ∃ N0 C_mom : ℝ, 3000 ≤ N0 ∧ 4 ≤ C_mom ∧
      ∀ {N ϑ sgn a₀ b₀ : ℝ} {A B : ℕ} {a d : ℤ} {m : ℕ} {Bset : Finset ℤ},
        0 < A → 0 < B → Nat.Coprime A B →
        (A : ℝ) * (B : ℝ) ≤ N ^ (1 / 50 : ℝ) →
        N0 ≤ N → N ^ (-1 / 10 : ℝ) ≤ ϑ → ϑ ≤ 1 → |sgn| = 1 →
        a₀ ≤ b₀ → b₀ - a₀ ≤ 3 * N → d ≠ 0 →
        (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 < (m : ℝ) →
        2 ≤ Bset.card →
        (∀ n ∈ Bset, ∃ k ∈ Finset.range m, n = a + d * (k : ℤ) ∧
          N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
          Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
          (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
            sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
              (1 / ((A : ℝ) * (B : ℝ))) *
                (∫ v in (0 : ℝ)..(n.toNat : ℝ),
                  smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
                singularSeriesS (A * B * n.toNat))) →
        ∀ j : ℕ, 1 ≤ j →
          (Bset.card : ℝ) ^ (2 * j) ≤
            (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ j *
              (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energy j Bset := by
  have hGRH : ∀ (q : ℕ) [NeZero q] (ψ : DirichletCharacter ℂ q), ψ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → ψ.LFunction s = 0 → s.re = 1 / 2 :=
    fun q _ ψ _ s h0 h1 hz => LFunction_eq_zero_re q ψ s h0 h1 hz
  obtain ⟨C7, hC7, hlem7⟩ := translated_grid_l2 hGRH
  obtain ⟨CJ, hCJ, hJ_en⟩ := arcModel_energy_sharp
  obtain ⟨C_main, hC_main, hMain⟩ := majorArcCore_shifted_AB_main_term_error
  let K_err : ℝ := max (10 ^ 6) (10 ^ 6 * (C_main + 1))
  let N0 : ℝ := max (10 ^ 30 : ℝ) (K_err ^ (64 : ℕ))
  let K0 : ℝ := 64 * max 1 C7 * (800 + 2 * max 1 CJ) ^ 2
  let C_mom : ℝ := (16 * Real.exp 2 * 64) ^ 2 * (36 * K0)
  have hN0_ge : 3000 ≤ N0 := le_trans (by norm_num) (le_max_left _ _)
  have hK0_ge1 : 1 ≤ K0 := by
    dsimp [K0]
    have h1 : (1 : ℝ) ≤ max 1 C7 := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (800 + 2 * max 1 CJ) ^ 2 := by nlinarith [le_max_left (1 : ℝ) CJ]
    nlinarith
  have hCmom4 : 4 ≤ C_mom := by
    dsimp [C_mom]; have : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num); nlinarith
  refine ⟨N0, C_mom, hN0_ge, hCmom4, ?_⟩
  intro N ϑ sgn a₀ b₀ A B a d m Bset hA hB hAB hAB_le hN_ge hϑ0 hϑ1 hsgn_abs hab hba hd hm_big hBcard2 hBprop j hj
  have hN1030 : (10 ^ 30 : ℝ) ≤ N := (le_max_left _ _).trans hN_ge
  have hN3000 : 3000 ≤ N := by linarith
  have hN3 : 3 ≤ N := by linarith
  have hN0_pos : 0 < N := by linarith
  have hA' : (0 : ℝ) < (A : ℝ) := by exact_mod_cast hA
  have hB' : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  have hB1 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hϑ_pos : 0 < ϑ := lt_of_lt_of_le (Real.rpow_pos_of_pos hN0_pos _) hϑ0
  have hL_ge1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  set Q_A := arcQ (N / (A : ℝ))
  set Q_B := arcQ (N / (B : ℝ))
  set Qmax := max Q_A Q_B
  set R := Real.sqrt (2 * Real.log (64 / ϑ))
  set σ := ϑ * N / (64 * R)
  set Q0 := max (Nat.floor (N ^ (1 / 4 : ℝ))) (Nat.ceil ((A : ℝ) ^ 2 * (B : ℝ) ^ 2 * Real.sqrt N / (m : ℝ) ^ (1 / 4 : ℝ)))
  set η1 := 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ))
  let wA : ℕ → ℝ := fun q => 1 / (16 * (B : ℝ) * (q : ℝ) * (Qmax : ℝ))
  let wB : ℕ → ℝ := fun q => 1 / (16 * (A : ℝ) * (q : ℝ) * (Qmax : ℝ))
  obtain ⟨hNA3000, hNB3000, hR_pos, hσ_pos, hσ_le_N, hQ0_ge16, hQ0A, hQ0B,
      h3A, h3B, h4A, h4B, hNA_w, hNB_w, hABQ0Q, hQ0_N14, hQ0_ratio,
      h2ABN_Q06, hση_sqrtL, hση_ge1, hann_L4, hm_ge_A, hm_ge_B⟩ :=
    q0_params_ok_AB hA hB hAB_le (le_max_left _ _) hN_ge hϑ0 hϑ1 hm_big
  have hNA3 : 3 ≤ N / (A : ℝ) := by linarith
  have hNB3 : 3 ≤ N / (B : ℝ) := by linarith
  have hNA0 : 0 < N / (A : ℝ) := by linarith
  have hNB0 : 0 < N / (B : ℝ) := by linarith
  have hQmax_le : (Qmax : ℝ) ≤ Real.sqrt N := by
    have h1 : (Q_A : ℝ) ≤ Real.sqrt N := (arcQ_le_sqrt hNA3).trans (Real.sqrt_le_sqrt (by have := div_le_self hN0_pos.le hA1; linarith))
    have h2 : (Q_B : ℝ) ≤ Real.sqrt N := (arcQ_le_sqrt hNB3).trans (Real.sqrt_le_sqrt (by have := div_le_self hN0_pos.le hB1; linarith))
    exact_mod_cast max_le h1 h2
  have h4N : (4 : ℝ) * N ^ (1 / 50 : ℝ) ≤ N ^ (1 / 4 : ℝ) := by
    have h4 : (4 : ℝ) ≤ N ^ (1 / 10 : ℝ) := by
      calc (4 : ℝ) = ((4 : ℝ) ^ (10 : ℕ)) ^ (1 / 10 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ N ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by positivity) (by norm_num; linarith) (by norm_num)
    calc (4 : ℝ) * N ^ (1 / 50 : ℝ) ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 50 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = N ^ (1 / 10 + 1 / 50 : ℝ) := (Real.rpow_add hN0_pos _ _).symm
      _ ≤ N ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hQ0_2A : 2 * A ≤ Q0 := by
    have h2A : (2 * A : ℝ) ≤ (Q0 : ℝ) := by
      have hA_le_AB : (A : ℝ) ≤ (A : ℝ) * (B : ℝ) := le_mul_of_one_le_right hA'.le hB1
      linarith [hAB_le, h4N, hQ0_N14]
    exact_mod_cast h2A
  have hQ0_2B : 2 * B ≤ Q0 := by
    have h2B : (2 * B : ℝ) ≤ (Q0 : ℝ) := by
      have hB_le_AB : (B : ℝ) ≤ (A : ℝ) * (B : ℝ) := le_mul_of_one_le_left hB'.le hA1
      linarith [hAB_le, h4N, hQ0_N14]
    exact_mod_cast h2B
  have hη1_pos : 0 < η1 := by
    have hQ0p : (0 : ℝ) < (Q0 : ℝ) := by exact_mod_cast (by omega : 0 < Q0)
    have hQmp : (0 : ℝ) < (Qmax : ℝ) := by exact_mod_cast (by omega : 0 < Qmax)
    dsimp [η1]; positivity
  -- Convert `Bset : Finset ℤ` to `B' : Finset ℕ` and extract AP geometry
  have hB_nonneg : ∀ z ∈ Bset, 0 ≤ z := fun z hz => by
    obtain ⟨_, _, _, hlo, _, _, _, _, _⟩ := hBprop z hz
    exact_mod_cast (show (0 : ℝ) ≤ (z : ℝ) by linarith)
  obtain ⟨hcard_eq, henergy_eq⟩ := energyNat_eq_energy_of_nonneg j Bset hB_nonneg
  let B' : Finset ℕ := Bset.image Int.toNat
  have hB'_card2 : 2 ≤ B'.card := by rw [hcard_eq]; exact hBcard2
  have hB'_ne : B'.Nonempty := Finset.card_pos.mp (by omega)
  have hB'_mem : ∀ n ∈ B', (n : ℤ) ∈ Bset := fun n hn => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn; rwa [Int.toNat_of_nonneg (hB_nonneg z hz)]
  have hB'_props : ∀ n ∈ B', N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
      Nat.Coprime A n ∧ Nat.Coprime B n ∧ Even (A * B * n) ∧
      (1 / 8 : ℝ) * ϑ * ((n : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n) <
        sgn * (smoothRepAB σ a₀ b₀ A B n -
          (1 / ((A : ℝ) * (B : ℝ))) * (∫ v in (0 : ℝ)..(n : ℝ), smoothBox σ a₀ b₀ v) * singularSeriesS (A * B * n)) := by
    intro n hn
    obtain ⟨_, _, _, hlo, hhi, hAn, hBn, hev, hsgn⟩ := hBprop (n : ℤ) (hB'_mem n hn)
    rw [Int.toNat_natCast] at hAn hBn hev hsgn
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, hAn, hBn, hev, hsgn⟩
  let k_step := d.natAbs
  have hk_step_pos : 1 ≤ k_step := Int.natAbs_pos.mpr hd
  obtain ⟨n0, n1, m', hn0_mem, hn1_mem, hn0_lt_n1, hm'_ge2, hm'_le_m, hcard_le_m',
      hge_n0, hle_n1, hdvd_step, hq_span_eq⟩ :=
    ap_span_extract hd hB'_card2 fun n hn => by
      obtain ⟨k, hk, heq, _⟩ := hBprop (n : ℤ) (hB'_mem n hn)
      exact ⟨k, hk, heq⟩
  by_cases hm'_small : m' ≤ max A B
  · have hcard_le_AB_nat : B'.card ≤ A * B :=
      hcard_le_m'.trans (hm'_small.trans (max_le (Nat.le_mul_of_pos_right A hB) (Nat.le_mul_of_pos_left B hA)))
    exact small_span_moment_bound_AB hA hB hCmom4 hϑ_pos hϑ1 hL_ge1 (by omega) hcard_eq henergy_eq hcard_le_AB_nat
  push Not at hm'_small
  have hAm' : A ≤ m' - 1 := by have := le_max_left A B; omega
  have hBm' : B ≤ m' - 1 := by have := le_max_right A B; omega
  set h : ℝ := ((n1 - n0 : ℕ) : ℝ)
  have hh_eq : h = ((m' - 1 : ℕ) : ℝ) * (k_step : ℝ) := by dsimp only [h, k_step]; exact_mod_cast hq_span_eq.symm
  have hk_le_h : (k_step : ℝ) ≤ h := by
    rw [hh_eq]
    have h1 : (1 : ℝ) ≤ ((m' - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m' - 1 by omega)
    nlinarith only [h1, Nat.cast_nonneg (α := ℝ) k_step]
  have hh_le_N : h ≤ N := by
    have h0 := (hB'_props n0 hn0_mem).1
    have h1 := (hB'_props n1 hn1_mem).2.1
    dsimp only [h]; rw [Nat.cast_sub hn0_lt_n1.le]; linarith only [h0, h1]
  -- Lower bound `‖∑ n ∈ B', diff_n n‖` via `diff_n_re_lb_AB`
  let SA := positiveFrequencySeries (mangoldtWeight (N / (A : ℝ)))
  let SB := positiveFrequencySeries (mangoldtWeight (N / (B : ℝ)))
  let diff_n : ℕ → ℂ := fun n =>
    (sgn : ℂ) * ∫ y in -η1..η1, smoothBoxHat σ a₀ b₀ y *
      (∫ x : AddCircle (1 : ℝ),
        (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
            arcCore (N / (B : ℝ)) Q0 wB (B • x)) *
          fourier (-(n : ℤ)) x ∂haarAddCircle)
  have hdiff_lb : ∀ n ∈ B', (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) ≤ (diff_n n).re := by
    intro n hn
    obtain ⟨hn_lo, hn_hi, hAn, hBn, hev, hsg⟩ := hB'_props n hn
    have hABn_Q06 : A * B * n ≤ Q0 ^ 6 := by
      have h1 : ((A * B * n : ℕ) : ℝ) ≤ (Q0 : ℝ) ^ 6 := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_left hn_hi (by positivity : (0 : ℝ) ≤ (A : ℝ) * (B : ℝ))
        linarith only [hmul, h2ABN_Q06]
      exact_mod_cast h1
    have hmt := hMain hA hB hAB hAn hBn hev hN3000 hσ_pos hab hba hQ0_ge16 hQ0A hQ0B
      h3A h3B h4A hNA_w hNB_w hABQ0Q hn_lo hn_hi hABn_Q06 hση_ge1
    exact diff_n_re_lb_AB hC_main hA hB hAB hAn hBn hev hAB_le hN_ge hNA3000 hNB3000 hϑ0 hsgn_abs
      hσ_pos hab hba hQ0_ge16 hQ0A hQ0B h3A h3B h4A hNA_w hNB_w hABQ0Q hQmax_le hQ0_N14 hABn_Q06
      rfl hση_sqrtL hση_ge1 hn_lo hn_hi hsg hmt
  have hsum_lb : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) * (B'.card : ℝ) ≤ ‖∑ n ∈ B', diff_n n‖ := by
    have h1 : (1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ))) * (B'.card : ℝ) ≤ (∑ n ∈ B', diff_n n).re := by
      rw [Complex.re_sum]
      calc _ = ∑ _n ∈ B', ((1 / 16 : ℝ) * Real.exp (-2) * ϑ * (N / ((A : ℝ) * (B : ℝ)))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ n ∈ B', (diff_n n).re := Finset.sum_le_sum hdiff_lb
    exact h1.trans (Complex.re_le_norm _)
  -- Rewrite `∑ n ∈ B', diff_n n` as `∫ y in -η1..η1, F_int y` and apply `shifted_circle_pointwise_2j_AB`
  let TB : AddCircle (1 : ℝ) → ℂ := fun x => ∑ n ∈ B', fourier (-(n : ℤ)) x
  let F_int : ℝ → ℂ := fun y =>
    (sgn : ℂ) * smoothBoxHat σ a₀ b₀ y *
      ∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
          arcCore (N / (B : ℝ)) Q0 wB (B • x)) * TB x ∂haarAddCircle
  have hterm_ii : ∀ n ∈ B', IntervalIntegrable (fun y : ℝ =>
      (sgn : ℂ) * (smoothBoxHat σ a₀ b₀ y *
        ∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) *
            arcCore (N / (B : ℝ)) Q0 wB (B • x)) * fourier (-(n : ℤ)) x ∂haarAddCircle)) volume (-η1) η1 := fun n hn => by
    obtain ⟨_, _, hAn, hBn, _, _⟩ := hB'_props n hn
    exact intervalIntegrable_shifted_diff_term_AB (σ := σ) (a := a₀) (b := b₀) (c := sgn) (n := n)
      hA hB hAB hAn hBn hNA3 hNB3 hN3000 (by omega) hQ0A hQ0B h3A h3B h4A hNA_w hNB_w
  obtain ⟨hsum_eq_int, hF_norm_ii⟩ := sum_diff_n_eq_int_AB hA hB hNA3 hNB3 hterm_ii
  set R_bd : ℝ := (36 * K0) ^ j * (N ^ 2 / ((A : ℝ) * (B : ℝ))) ^ j * (Real.log (3 * N)) ^ (2 * j + 1) * Real.sqrt (m : ℝ) * energyNat j B'
  have hE_nat_nn : 0 ≤ energyNat j B' := by
    unfold energyNat; exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
  have hR_bd_nn : 0 ≤ R_bd := mul_nonneg (by positivity) hE_nat_nn
  set A_fac : ℝ := R_bd ^ (1 / (2 * j : ℝ))
  have hA_nn : 0 ≤ A_fac := Real.rpow_nonneg hR_bd_nn _
  have hF_pt : ∀ y ∈ Set.Icc (-η1) η1, ‖F_int y‖ ≤ (2 * rhoWeight N σ y) * A_fac := fun y hy => by
    have hy_abs : |y| ≤ 1 / (128 * (A : ℝ) ^ 2 * (B : ℝ) ^ 2 * (Q0 : ℝ) * (Qmax : ℝ)) := abs_le.mpr hy
    have h2j := shifted_circle_pointwise_2j_AB (Q0 := Q0) (B' := B') (m := m) hA hB hNA3 hNB3 hj
      (by omega) hQ0_2A hQ0_2B hQ0A hQ0B h3A h3B h4A h4B hNA_w hNB_w hQ0_ratio hann_L4
      hk_step_pos hm'_ge2 hm'_le_m hAm' hBm' rfl hh_eq hk_le_h hh_le_N hC7 hCJ hy_abs hge_n0 hle_n1 hdvd_step
      (hJ_en (N / (A : ℝ)) hNA3) (hJ_en (N / (B : ℝ)) hNB3)
      (fun {N' h' k'} hN' hk' hkh' hh' β' => hlem7 N' k' h' β' hN' hk' hkh' hh')
    have hI_le : ‖∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
        arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) * TB x ∂haarAddCircle‖ ≤ A_fac := by
      have h2j_pos : (0 : ℝ) < (2 * j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
      have h1 : ‖∫ x, (SA (A • (x + (y : AddCircle (1 : ℝ)))) * SB (B • x) -
          arcCore (N / (A : ℝ)) Q0 wA (A • (x + (y : AddCircle (1 : ℝ)))) * arcCore (N / (B : ℝ)) Q0 wB (B • x)) * TB x ∂haarAddCircle‖ ^ (2 * j : ℝ) ≤ R_bd := by
        rwa [show (2 * j : ℝ) = ((2 * j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) h1 (by positivity : (0 : ℝ) ≤ 1 / (2 * j : ℝ))
      rwa [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel h2j_pos.ne', Real.rpow_one] at h2
    dsimp only [F_int]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsgn_abs, one_mul]
    have hbox_hat := norm_smoothBoxHat_le_two_rhoWeight (σ := σ) hN0_pos hab hba y
    exact mul_le_mul hbox_hat hI_le (norm_nonneg _) (le_trans (norm_nonneg _) hbox_hat)
  have hrho_int : ∫ y in -η1..η1, rhoWeight N σ y ≤ 32 * Real.log (2 / ϑ) := by
    have h1 := integral_rhoWeight_le hN3 hσ_pos hσ_le_N hη1_pos
    have hNdivσ : N / σ = 64 * R / ϑ := by dsimp only [σ]; field_simp [hN0_pos.ne', hϑ_pos.ne', hR_pos.ne']
    rw [hNdivσ] at h1; exact h1.trans (rhoWeight_log_bound hϑ_pos hϑ1)
  have hsum_ub : ‖∑ n ∈ B', diff_n n‖ ≤ 64 * Real.log (2 / ϑ) * A_fac := by
    rw [hsum_eq_int]
    have hη_le : -η1 ≤ η1 := by linarith only [hη1_pos]
    calc ‖∫ y in -η1..η1, F_int y‖
        ≤ ∫ y in -η1..η1, ‖F_int y‖ := intervalIntegral.norm_integral_le_integral_norm hη_le
      _ ≤ ∫ y in -η1..η1, (2 * rhoWeight N σ y) * A_fac :=
          intervalIntegral.integral_mono_on hη_le hF_norm_ii
            (((rhoWeight_intervalIntegrable (σ := σ) (η := η1) hN0_pos).const_mul 2).mul_const A_fac) hF_pt
      _ = (2 * ∫ y in -η1..η1, rhoWeight N σ y) * A_fac := by
          rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
      _ ≤ (2 * (32 * Real.log (2 / ϑ))) * A_fac := mul_le_mul_of_nonneg_right (by linarith only [hrho_int]) hA_nn
      _ = 64 * Real.log (2 / ϑ) * A_fac := by ring
  -- Raise to the `2 * j`-th power and divide out `((1/16) * exp(-2) * ϑ * (N / (A * B)))^(2 * j)`
  have hpow := pow_le_pow_left₀ (by positivity) (hsum_lb.trans hsum_ub) (2 * j)
  have hA_pow : A_fac ^ (2 * j) = R_bd := by
    dsimp only [A_fac]
    have h2j_pos : (0 : ℝ) < (2 * j : ℝ) := by exact_mod_cast (show 0 < 2 * j by omega)
    rw [← Real.rpow_natCast _ (2 * j), ← Real.rpow_mul hR_bd_nn,
      show (1 / (2 * j : ℝ)) * ((2 * j : ℕ) : ℝ) = 1 by push_cast; field_simp [h2j_pos.ne'], Real.rpow_one]
  rw [mul_pow (64 * Real.log (2 / ϑ)) A_fac (2 * j), mul_pow 64 (Real.log (2 / ϑ)) (2 * j), hA_pow] at hpow
  dsimp only [R_bd] at hpow
  rw [hcard_eq, henergy_eq] at hpow
  exact final_pow_cancel_AB hA hB hN0_pos hϑ_pos hj hpow

/-- For `j = 1`, `energy 1 Bset = Bset.card`. -/
private lemma energy_one_eq_card (Bset : Finset ℤ) : energy 1 Bset = (Bset.card : ℝ) := by
  unfold energy
  have h1 : ∀ f ∈ Fintype.piFinset (fun _ : Fin 1 => Bset),
      (∑ g ∈ Fintype.piFinset (fun _ : Fin 1 => Bset),
        if (∑ i : Fin 1, f i) = (∑ i : Fin 1, g i) then (1 : ℝ) else 0) = 1 := fun f hf => by
    rw [Finset.sum_eq_single f]
    · simp
    · intro g _ hne; rw [ite_eq_right]; intro heq
      apply hne; funext i; rw [Fin.eq_zero i]
      simpa only [Fin.sum_univ_one] using heq.symm
    · intro h; exact absurd hf h
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one,
    Fintype.card_piFinset_const, pow_one]

/-- `j = 1` line bound (`|Bset ∩ L| ≤ max(10^12, C_mom) * √t * (log(3N) * F_scale)^3`)
valid for ALL progression lengths `t ≥ 1` where `F_scale = 4 * (A*B)^8 * (log(2/ϑ))^2 / ϑ^2`. -/
theorem shifted_box_line_bound_AB {C_mom N ϑ sgn a₀ b₀ : ℝ} {A B : ℕ} {Bset : Finset ℤ}
    (hA : 0 < A) (hB_pos : 0 < B) (hN3 : 3 ≤ N) (hϑ_pos : 0 < ϑ) (hϑ1 : ϑ ≤ 1)
    (hB : ∀ n ∈ Bset, N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
      Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
      (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
        sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
          (1 / ((A : ℝ) * (B : ℝ))) *
            (∫ v in (0 : ℝ)..(n.toNat : ℝ),
              smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
            singularSeriesS (A * B * n.toNat)))
    (hmom_at : ∀ (x h : ℤ) (t : ℕ) (B₁ : Finset ℤ), h ≠ 0 →
      (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 < (t : ℝ) →
      2 ≤ B₁.card →
      (∀ n ∈ B₁, ∃ k ∈ Finset.range t, n = x + h * (k : ℤ) ∧
        N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
        Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
        (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
          sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
            (1 / ((A : ℝ) * (B : ℝ))) *
              (∫ v in (0 : ℝ)..(n.toNat : ℝ),
                smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
              singularSeriesS (A * B * n.toNat))) →
      (B₁.card : ℝ) ^ (2 * 1) ≤
        (C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) ^ 1 *
          (Real.log (3 * N)) ^ (2 * 1 + 1) * Real.sqrt (t : ℝ) * energy 1 B₁) :
    let F_scale : ℝ := 4 * ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2
    ∀ (x h : ℤ) (t : ℕ), h ≠ 0 → 1 ≤ t →
      ((Bset ∩ ((Finset.range t).image (fun k : ℕ => x + (k : ℤ) * h))).card : ℝ) ≤
        max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N) * F_scale) ^ 3 := by
  intro F_scale x h t hh ht1
  have hL1 : 1 ≤ Real.log (3 * N) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  have hLϑ : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ_pos hϑ1
  have hAB1 : (1 : ℝ) ≤ (A : ℝ) * (B : ℝ) := by
    have ha : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    have hb : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB_pos
    nlinarith only [ha, hb]
  have hAB_le8 : (A : ℝ) * (B : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 8 := le_self_pow₀ hAB1 (by omega)
  have hF1 : 1 ≤ F_scale := by
    dsimp only [F_scale]; rw [one_le_div (by positivity)]
    have h1 : (1 / 4 : ℝ) ≤ (Real.log (2 / ϑ)) ^ 2 := by nlinarith only [hLϑ]
    have h2 : ϑ ^ 2 ≤ 1 := by nlinarith only [hϑ_pos, hϑ1]
    have h3 : (1 : ℝ) ≤ ((A : ℝ) * (B : ℝ)) ^ 8 := one_le_pow₀ hAB1
    nlinarith only [h1, h2, h3]
  have hF_le3 : ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤ F_scale ^ 3 := by
    have h1 : ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤ F_scale := by
      dsimp only [F_scale]
      have hnn : 0 ≤ ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 := by positivity
      linarith only [hnn, show 4 * ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 =
        4 * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) by ring]
    exact h1.trans (le_self_pow₀ hF1 (by omega : 3 ≠ 0))
  have hF1_le3 : ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤ F_scale ^ 3 := by
    have h1 : ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 ≤
        ((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 := by gcongr
    exact h1.trans hF_le3
  let B₁ := Bset ∩ ((Finset.range t).image (fun k : ℕ => x + (k : ℤ) * h))
  change (B₁.card : ℝ) ≤ max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N) * F_scale) ^ 3
  have hRHS_ge_8 : max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) *
      Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 ≤
      max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N) * F_scale) ^ 3 := by
    rw [mul_pow (Real.log (3 * N)) F_scale 3]
    have h1 := mul_le_mul_of_nonneg_left hF_le3 (by positivity : (0 : ℝ) ≤ max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3)
    linarith only [h1, show max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) *
      Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 =
      max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 *
        (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) by ring,
      show max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * ((Real.log (3 * N)) ^ 3 * F_scale ^ 3) =
      max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 * F_scale ^ 3 by ring]
  have hRHS_ge_1 : max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) *
      Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 ≤
      max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N) * F_scale) ^ 3 := by
    rw [mul_pow (Real.log (3 * N)) F_scale 3]
    have h1 := mul_le_mul_of_nonneg_left hF1_le3 (by positivity : (0 : ℝ) ≤ max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3)
    linarith only [h1, show max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) *
      Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 =
      max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 *
        (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) by ring,
      show max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * ((Real.log (3 * N)) ^ 3 * F_scale ^ 3) =
      max (10 ^ 12 : ℝ) C_mom * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 * F_scale ^ 3 by ring]
  by_cases ht_small : (t : ℝ) ≤ (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6
  · have hcard_le : (B₁.card : ℝ) ≤ (t : ℝ) := by
      have h1 : B₁.card ≤ ((Finset.range t).image (fun k : ℕ => x + (k : ℤ) * h)).card :=
        Finset.card_le_card Finset.inter_subset_right
      exact_mod_cast h1.trans (Finset.card_image_le.trans (by simp))
    have hsqrt_le : Real.sqrt (t : ℝ) ≤ 10 ^ 12 * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * (Real.log (3 * N)) ^ 3 := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      calc (t : ℝ) ≤ (10 ^ 6 : ℝ) ^ 4 * ((A : ℝ) * (B : ℝ)) ^ 16 * (1 / ϑ) ^ 4 * (Real.log (2 / ϑ)) ^ 4 * (Real.log (3 * N)) ^ 6 := ht_small
        _ = (10 ^ 12 * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * (Real.log (3 * N)) ^ 3) ^ 2 := by ring
    have hstep : (B₁.card : ℝ) ≤ max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) *
        Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
      calc (B₁.card : ℝ) ≤ (t : ℝ) := hcard_le
        _ = Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) := (Real.mul_self_sqrt (Nat.cast_nonneg t)).symm
        _ ≤ (10 ^ 12 * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * (Real.log (3 * N)) ^ 3) * Real.sqrt (t : ℝ) :=
            mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
        _ = 10 ^ 12 * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by ring
        _ ≤ max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) ^ 8 * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
            gcongr; exact le_max_left _ _
    exact hstep.trans hRHS_ge_8
  push Not at ht_small
  by_cases hB1_small : B₁.card < 2
  · have h1 : (B₁.card : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.mp hB1_small
    have ht1' : (1 : ℝ) ≤ Real.sqrt (t : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast ht1)
    have hLF1 : 1 ≤ (Real.log (3 * N) * F_scale) ^ 3 := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hL1 hF1)
    have hC1 : (1 : ℝ) ≤ max (10 ^ 12 : ℝ) C_mom := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [mul_le_mul hC1 ht1' zero_le_one (by positivity), hLF1]
  push Not at hB1_small
  have hB1_prop : ∀ n ∈ B₁, ∃ k ∈ Finset.range t, n = x + h * (k : ℤ) ∧
      N ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * N ∧
      Nat.Coprime A n.toNat ∧ Nat.Coprime B n.toNat ∧ Even (A * B * n.toNat) ∧
      (1 / 8 : ℝ) * ϑ * ((n.toNat : ℝ) / ((A : ℝ) * (B : ℝ))) * singularSeriesS (A * B * n.toNat) <
        sgn * (smoothRepAB (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ A B n.toNat -
          (1 / ((A : ℝ) * (B : ℝ))) *
            (∫ v in (0 : ℝ)..(n.toNat : ℝ),
              smoothBox (ϑ * N / (64 * Real.sqrt (2 * Real.log (64 / ϑ)))) a₀ b₀ v) *
            singularSeriesS (A * B * n.toNat)) := by
    intro n hn
    obtain ⟨hnB, hnL⟩ := Finset.mem_inter.mp hn
    obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hnL
    exact ⟨k, hk, by linarith [hkx, mul_comm (k : ℤ) h], hB n hnB⟩
  have hm1 := hmom_at x h t B₁ hh ht_small hB1_small hB1_prop
  rw [energy_one_eq_card, pow_one] at hm1
  have hB1_pos : (0 : ℝ) < (B₁.card : ℝ) := by exact_mod_cast (show 0 < B₁.card by omega)
  have hle1 : (B₁.card : ℝ) ≤ C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
    have hsq : (B₁.card : ℝ) * (B₁.card : ℝ) ≤
        (B₁.card : ℝ) * (C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3) := by
      have h21 : 2 * 1 = 2 := rfl
      have h3 : 2 * 1 + 1 = 3 := rfl
      rw [h21, h3, sq] at hm1
      have heq : C_mom * ((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2 * (Real.log (3 * N)) ^ 3 * Real.sqrt (t : ℝ) * (B₁.card : ℝ) =
          (B₁.card : ℝ) * (C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3) := by ring
      linarith
    exact le_of_mul_le_mul_left hsq hB1_pos
  have hle2 : C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 ≤
      max (10 ^ 12 : ℝ) C_mom * (((A : ℝ) * (B : ℝ)) * (Real.log (2 / ϑ)) ^ 2 / ϑ ^ 2) * Real.sqrt (t : ℝ) * (Real.log (3 * N)) ^ 3 := by
    gcongr; exact le_max_right _ _
  exact (hle1.trans hle2).trans hRHS_ge_1

end

end KcTwoCoeff
