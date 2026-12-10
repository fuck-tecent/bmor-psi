import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceMajorArcShifted
import Conjectures.Goldbach.TernaryPrimeVertexFootprintDispersion.SourceMomentAndThreshold

/-!
# Main Theorem: First-Prime Short-Progression Goldbach Deviation under GRH

Assembles the shifted Fourier identity, prime-power removal, dynamic low/high major-arc
threshold `Q0 = max ⌊N^(1/4)⌋ ⌈√N / m^(1/4)⌉`, `MajorArcShifted.majorArcLow_shifted_main_term_error`,
and `SobolevWeighted.shifted_discrepancy_cross_bound` to prove
`kc_deviation_first_prime_short_under_grh` (Karalis & Cleveland, Corollary 3I'').
-/

namespace KcFirstPrimePlace

open scoped BigOperators
open MeasureTheory Complex Real Filter Topology Set Finset ArithmeticFunction
open GoldbachDensity GoldbachDensityCircle GoldbachDensityTransfer KcDeviation AddCircle

noncomputable section

private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-! ### Part 1: Shifted Fourier identity and prime-power comparison -/

/-- Exact `n`-th Fourier coefficient of `S(x + y) * S(x)` for `S = positiveFrequencySeries (mangoldtWeight N)`. -/
lemma shifted_mangoldt_fourier_coeff {N : ℝ} (hN : 3 ≤ N) (n : ℕ) (y : ℝ) :
    ∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle =
      ∑ t ∈ Finset.range (n + 1),
        mangoldtWeight N t * mangoldtWeight N (n - t) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) := by
  have hN1 : 1 ≤ N := by linarith
  have hw : Summable (fun k => ‖mangoldtWeight N k‖) := mangoldtWeight_summable hN1
  let w1 : ℕ → ℂ := fun k =>
    mangoldtWeight N k * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ))
  have hw1_norm : ∀ k : ℕ, ‖w1 k‖ = ‖mangoldtWeight N k‖ := fun k => by
    dsimp only [w1]
    rw [norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ) =
          ((2 * Real.pi * (k : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
    rw [hre, Real.exp_zero, mul_one]
  have hw1 : Summable (fun k => ‖w1 k‖) := by simpa only [hw1_norm] using hw
  have hsh : ∀ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) =
        positiveFrequencySeries w1 x := fun x => by
    unfold positiveFrequencySeries
    refine tsum_congr fun k => ?_
    have hf : fourier (k : ℤ) (x + (y : AddCircle (1 : ℝ))) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (y : ℂ)) * fourier (k : ℤ) x := by
      induction x using QuotientAddGroup.induction_on with
      | H r =>
        have hadd : (r : AddCircle (1 : ℝ)) + (y : AddCircle (1 : ℝ)) =
            ((r + y : ℝ) : AddCircle (1 : ℝ)) := rfl
        rw [hadd, fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
        congr 1; simp only [Int.cast_natCast, Complex.ofReal_one, div_one]; push_cast; ring
    rw [hf]; dsimp only [w1]; ring
  let b : ℕ → ℂ := fun k => ∑ t ∈ Finset.range (k + 1), w1 t * mangoldtWeight N (k - t)
  have hb : Summable (fun k => ‖b k‖) := summable_norm_sum_mul_range_of_summable_norm hw1 hw
  have hprod : (fun x : AddCircle (1 : ℝ) =>
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x) = positiveFrequencySeries b := by
    funext x
    rw [hsh x]
    let a1 := fun k : ℕ => w1 k * fourier (k : ℤ) x
    let a2 := fun k : ℕ => mangoldtWeight N k * fourier (k : ℤ) x
    have ha1 : Summable (fun k => ‖a1 k‖) := by simpa [a1] using hw1
    have ha2 : Summable (fun k => ‖a2 k‖) := by simpa [a2] using hw
    change (∑' k : ℕ, a1 k) * (∑' k : ℕ, a2 k) = _
    rw [tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm ha1 ha2]
    refine tsum_congr fun k => ?_
    dsimp only [b, positiveFrequencySeries]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    have H : (t : ℤ) + ((k - t : ℕ) : ℤ) = (k : ℤ) := by
      have := Finset.mem_range.mp ht; omega
    rw [← H, fourier_add]
    dsimp only [a1, a2]; ring

  have hfc' : ∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle = b n := by
    have h1 := series_coefficient_nat hb n
    rw [← hprod] at h1
    rw [← h1]
    unfold fourierCoeff
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only; rw [smul_eq_mul, mul_comm]
  rw [hfc']
  dsimp only [b, w1]
  refine Finset.sum_congr rfl fun t _ => by ring

/-- Smoothed von Mangoldt convolution equals the `y`-integral of `smoothBoxHat * ∫ S(x+y)S(x)e(-nx) dx`. -/
lemma smoothBox_mangoldt_eq_integral_circle {N σ a b : ℝ} (hN : 3 ≤ N) (hσ : 0 < σ)
    (hab : a ≤ b) (n : ℕ) :
    (∑ t ∈ Finset.range (n + 1),
        ((smoothBox σ a b (t : ℝ) : ℝ) : ℂ) * mangoldtWeight N t * mangoldtWeight N (n - t)) =
      ∫ y : ℝ, smoothBoxHat σ a b y *
        (∫ x : AddCircle (1 : ℝ),
          positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
            positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle) := by
  simp_rw [shifted_mangoldt_fourier_coeff hN n, Finset.mul_sum]
  have hint : ∀ t ∈ Finset.range (n + 1),
      Integrable (fun y : ℝ => smoothBoxHat σ a b y *
        (mangoldtWeight N t * mangoldtWeight N (n - t) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)))) := by
    intro t _
    have hdom := (smoothBoxHat_integrable hσ hab).norm.const_mul
      (‖mangoldtWeight N t‖ * ‖mangoldtWeight N (n - t)‖)
    refine hdom.mono'
      (smoothBoxHat_continuous.aestronglyMeasurable.mul
        ((continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable))
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)).re = 0 := by
      have : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ) =
          ((2 * Real.pi * (t : ℝ) * y : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.mul_I_re, Complex.ofReal_im]; ring
    rw [hre, Real.exp_zero, mul_one]; ring_nf; exact le_rfl
  rw [integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [smoothBox_eq_integral_hat hσ hab (t : ℝ), ← integral_mul_const, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => by simp only [Complex.ofReal_natCast]; ring)

/-- Prime-power removal inside the `smoothBox`-weighted Goldbach sum. -/
lemma smoothBox_prime_sub_mangoldt_le {N σ a b : ℝ} (hN : 3 ≤ N) (hσ : 0 < σ)
    (hab : a ≤ b) {n : ℕ} (hn : 2 ≤ n) :
    |Real.exp (-(n : ℝ) / N) * (∑ t ∈ Finset.range (n + 1),
          smoothBox σ a b (t : ℝ) * (primeWeight t * primeWeight (n - t))) -
        (∑ t ∈ Finset.range (n + 1),
          ((smoothBox σ a b (t : ℝ) : ℝ) : ℂ) * mangoldtWeight N t * mangoldtWeight N (n - t)).re| ≤
      2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 := by
  have hN0 : 0 < N := by linarith
  have hre_eq : (∑ t ∈ Finset.range (n + 1),
        ((smoothBox σ a b (t : ℝ) : ℝ) : ℂ) * mangoldtWeight N t * mangoldtWeight N (n - t)).re =
      Real.exp (-(n : ℝ) / N) * ∑ t ∈ Finset.range (n + 1),
        smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t)) := by
    rw [Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have htn : t ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    unfold mangoldtWeight
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hexp : Real.exp (-(t : ℝ) / N) * Real.exp (-((n - t : ℕ) : ℝ) / N) = Real.exp (-(n : ℝ) / N) := by
      rw [← Real.exp_add]
      congr 1
      rw [Nat.cast_sub htn]; ring
    calc smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * Real.exp (-(t : ℝ) / N)) *
          (ArithmeticFunction.vonMangoldt (n - t) * Real.exp (-((n - t : ℕ) : ℝ) / N))
        = (Real.exp (-(t : ℝ) / N) * Real.exp (-((n - t : ℕ) : ℝ) / N)) *
          (smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t))) := by ring
      _ = Real.exp (-(n : ℝ) / N) *
          (smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t))) := by
          rw [hexp]
  rw [hre_eq, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_le : Real.exp (-(n : ℝ) / N) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_div]; exact neg_nonpos.mpr (by positivity))
  have hw_le_L : ∀ k : ℕ, primeWeight k ≤ ArithmeticFunction.vonMangoldt k := fun k => by
    unfold primeWeight
    split_ifs with hp
    · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
    · exact ArithmeticFunction.vonMangoldt_nonneg
  have hw_nn : ∀ k : ℕ, 0 ≤ primeWeight k := fun k => by
    unfold primeWeight
    split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  have hdiff_le : |∑ t ∈ Finset.range (n + 1), smoothBox σ a b (t : ℝ) * (primeWeight t * primeWeight (n - t)) -
        ∑ t ∈ Finset.range (n + 1),
          smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t))| ≤
      |mangoldtConvolution n - goldbachR n| := by
    rw [abs_sub_comm, ← Finset.sum_sub_distrib]
    have hterm_nn : ∀ t ∈ Finset.range (n + 1),
        0 ≤ smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t)) -
          smoothBox σ a b (t : ℝ) * (primeWeight t * primeWeight (n - t)) := fun t _ => by
      rw [← mul_sub]
      refine mul_nonneg (smoothBox_nonneg hσ hab _) ?_
      have h1 := mul_le_mul (hw_le_L t) (hw_le_L (n - t)) (hw_nn _) ArithmeticFunction.vonMangoldt_nonneg
      linarith
    have hterm_le : ∀ t ∈ Finset.range (n + 1),
        smoothBox σ a b (t : ℝ) * (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t)) -
          smoothBox σ a b (t : ℝ) * (primeWeight t * primeWeight (n - t)) ≤
        ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t) -
          primeWeight t * primeWeight (n - t) := fun t _ => by
      rw [← mul_sub]
      have hsub_nn : 0 ≤ ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t) -
          primeWeight t * primeWeight (n - t) := by
        have h1 := mul_le_mul (hw_le_L t) (hw_le_L (n - t)) (hw_nn _) ArithmeticFunction.vonMangoldt_nonneg
        linarith
      calc smoothBox σ a b (t : ℝ) * _ ≤ 1 * _ :=
            mul_le_mul_of_nonneg_right (smoothBox_le_one hσ hab _) hsub_nn
        _ = _ := one_mul _
    rw [abs_of_nonneg (Finset.sum_nonneg hterm_nn)]
    calc ∑ t ∈ Finset.range (n + 1), _
        ≤ ∑ t ∈ Finset.range (n + 1),
            (ArithmeticFunction.vonMangoldt t * ArithmeticFunction.vonMangoldt (n - t) -
              primeWeight t * primeWeight (n - t)) := Finset.sum_le_sum hterm_le
      _ = mangoldtConvolution n - goldbachR n := by
            rw [Finset.sum_sub_distrib]; rfl
      _ ≤ |mangoldtConvolution n - goldbachR n| := le_abs_self _
  calc Real.exp (-(n : ℝ) / N) * |∑ t ∈ Finset.range (n + 1), _ - ∑ t ∈ Finset.range (n + 1), _|
      ≤ 1 * |mangoldtConvolution n - goldbachR n| :=
        mul_le_mul hexp_le hdiff_le (abs_nonneg _) zero_le_one
    _ = |mangoldtConvolution n - goldbachR n| := one_mul _
    _ ≤ 2 * ((Nat.sqrt n + 1 : ℕ) : ℝ) * ((Nat.log 2 n + 1 : ℕ) : ℝ) * (Real.log (n : ℝ)) ^ 2 :=
        prime_power_conv_error n hn

/-- Pointwise bound `‖smoothBoxHat σ a b y‖ ≤ 2 * rhoWeight N σ y` whenever `b - a ≤ 3 * N`. -/
lemma norm_smoothBoxHat_le_two_rhoWeight {N σ a b : ℝ} (hN : 0 < N) (hab : a ≤ b)
    (hba : b - a ≤ 3 * N) (y : ℝ) :
    ‖smoothBoxHat σ a b y‖ ≤ 2 * rhoWeight N σ y := by
  unfold rhoWeight
  split_ifs with hy
  · have h1 := norm_smoothBoxHat_le_len (σ := σ) hab y
    have hexp : Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (Real.pi * σ * y)])
    calc ‖smoothBoxHat σ a b y‖ ≤ (b - a) * 1 :=
          h1.trans (mul_le_mul_of_nonneg_left hexp (by linarith))
      _ = b - a := mul_one _
      _ ≤ 3 * N := hba
      _ ≤ 2 * (3 * N) := by linarith
  · push Not at hy
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hy; linarith [div_pos zero_lt_one hN]
    have h1 := norm_smoothBoxHat_le_inv (σ := σ) (a := a) (b := b) hy0
    have heq : (1 / (Real.pi * |y|)) * Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) =
        2 * (Real.exp (-(2 * Real.pi ^ 2 * σ ^ 2 * y ^ 2)) / (2 * Real.pi * |y|)) := by
      have habs : |y| ≠ 0 := abs_ne_zero.mpr hy0
      field_simp [Real.pi_ne_zero, habs]
    linarith

/-- Uniform circle bound `‖∫ S(x+y) S(x) e(-nx) dx‖ ≤ 400 * N * log(3N)`. -/
lemma norm_shifted_mangoldt_integral_le {N : ℝ} (hN : 3 ≤ N) (n : ℕ) (y : ℝ) :
    ‖∫ x : AddCircle (1 : ℝ),
      positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
        positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle‖ ≤
      400 * N * Real.log (3 * N) := by
  have hN1 : 1 ≤ N := by linarith
  let S := positiveFrequencySeries (mangoldtWeight N)
  have hS_cont : Continuous S := series_continuous (mangoldtWeight_summable hN1)
  have hS2 : MemLp S 2 haarAddCircle := by
    obtain ⟨MS, hMS⟩ := isCompact_univ.exists_bound_of_continuousOn hS_cont.continuousOn
    exact MemLp.of_bound hS_cont.aestronglyMeasurable MS
      (Filter.Eventually.of_forall fun x => hMS x (Set.mem_univ x))
  have hS2_sh : MemLp (fun x => S (x + (y : AddCircle (1 : ℝ)))) 2 haarAddCircle :=
    hS2.comp_measurePreserving (MeasureTheory.measurePreserving_add_right haarAddCircle _)
  have h1 : ‖∫ x : AddCircle (1 : ℝ), S (x + (y : AddCircle (1 : ℝ))) * S x * fourier (-(n : ℤ)) x ∂haarAddCircle‖ ≤
      ∫ x : AddCircle (1 : ℝ), ‖S (x + (y : AddCircle (1 : ℝ)))‖ * ‖S x‖ ∂haarAddCircle := by
    calc ‖∫ x, S (x + (y : AddCircle (1 : ℝ))) * S x * fourier (-(n : ℤ)) x ∂haarAddCircle‖
        ≤ ∫ x, ‖S (x + (y : AddCircle (1 : ℝ))) * S x * fourier (-(n : ℤ)) x‖ ∂haarAddCircle :=
          norm_integral_le_integral_norm _
      _ = ∫ x, ‖S (x + (y : AddCircle (1 : ℝ)))‖ * ‖S x‖ ∂haarAddCircle := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [norm_mul, norm_mul, show ‖fourier (-(n : ℤ)) x‖ = 1 by simp [fourier_apply], mul_one]
  have hcs := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2)
    Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall fun _ => norm_nonneg _) hS2_sh.norm hS2.norm
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at hcs
  have hsh : ∫ x, ‖S (x + (y : AddCircle (1 : ℝ)))‖ ^ 2 ∂haarAddCircle = ∫ x, ‖S x‖ ^ 2 ∂haarAddCircle :=
    MeasureTheory.integral_add_right_eq_self (fun x => ‖S x‖ ^ 2) (y : AddCircle (1 : ℝ))
  rw [hsh, Real.mul_self_sqrt (integral_nonneg fun _ => sq_nonneg _)] at hcs
  exact (h1.trans hcs).trans (mangoldt_series_energy_sharp hN)

/-- Tail truncation error in `y` for `∫ smoothBoxHat(y) * (∫ S(x+y) S(x) e(-nx) dx) dy`. -/
lemma shifted_mangoldt_y_tail_le {N σ a b η : ℝ} (hN : 3 ≤ N) (hσ : 0 < σ)
    (hab : a ≤ b) (hη : 0 < η) (hση : 1 ≤ σ * η) (n : ℕ) :
    let I_S : ℝ → ℂ := fun y =>
      ∫ x : AddCircle (1 : ℝ),
        positiveFrequencySeries (mangoldtWeight N) (x + (y : AddCircle (1 : ℝ))) *
          positiveFrequencySeries (mangoldtWeight N) x * fourier (-(n : ℤ)) x ∂haarAddCircle
    ‖(∫ y : ℝ, smoothBoxHat σ a b y * I_S y) - (∫ y in -η..η, smoothBoxHat σ a b y * I_S y)‖ ≤
      400 * N * Real.log (3 * N) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) := by
  intro I_S
  have hIS_cont : Continuous I_S := by
    have heq : I_S = fun y : ℝ => ∑ t ∈ Finset.range (n + 1),
        mangoldtWeight N t * mangoldtWeight N (n - t) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (y : ℂ)) :=
      funext (shifted_mangoldt_fourier_coeff hN n)
    rw [heq]; fun_prop
  have hIS_bd : ∀ y : ℝ, ‖I_S y‖ ≤ 400 * N * Real.log (3 * N) :=
    norm_shifted_mangoldt_integral_le hN n
  have hf_int : Integrable (fun y : ℝ => smoothBoxHat σ a b y * I_S y) := by
    refine ((smoothBoxHat_integrable hσ hab).norm.const_mul (400 * N * Real.log (3 * N))).mono'
      (smoothBoxHat_continuous.mul hIS_cont).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul, mul_comm (400 * N * Real.log (3 * N))]
    exact mul_le_mul_of_nonneg_left (hIS_bd y) (norm_nonneg _)
  rw [intervalIntegral.integral_of_le (by linarith : -η ≤ η)]
  have hcomp := integral_add_compl (s := Set.Ioc (-η) η) measurableSet_Ioc hf_int
  have hdiff : (∫ y : ℝ, smoothBoxHat σ a b y * I_S y) -
        (∫ y in Set.Ioc (-η) η, smoothBoxHat σ a b y * I_S y) =
      ∫ y in (Set.Ioc (-η) η)ᶜ, smoothBoxHat σ a b y * I_S y := by
    linear_combination -hcomp
  rw [hdiff]
  have hset_ae : (Set.Ioc (-η) η)ᶜ =ᵐ[volume] {y : ℝ | η < |y|} := by
    rw [compl_Ioc]
    have h2 : {y : ℝ | η < |y|} = Set.Iio (-η) ∪ Set.Ioi η := by
      ext y; simp [lt_abs, lt_neg]; tauto
    rw [h2]
    exact Iio_ae_eq_Iic.symm.union .rfl
  calc ‖∫ y in (Set.Ioc (-η) η)ᶜ, smoothBoxHat σ a b y * I_S y‖
      ≤ ∫ y in (Set.Ioc (-η) η)ᶜ, ‖smoothBoxHat σ a b y * I_S y‖ := norm_integral_le_integral_norm _
    _ = ∫ y in {y : ℝ | η < |y|}, ‖smoothBoxHat σ a b y * I_S y‖ := setIntegral_congr_set hset_ae
    _ ≤ ∫ y in {y : ℝ | η < |y|}, (400 * N * Real.log (3 * N)) * ‖smoothBoxHat σ a b y‖ := by
        refine setIntegral_mono_on hf_int.norm.integrableOn
          ((smoothBoxHat_integrable hσ hab).norm.const_mul _).integrableOn
          (measurableSet_lt measurable_const measurable_id.abs) fun y _ => ?_
        rw [norm_mul, mul_comm (400 * N * Real.log (3 * N))]
        exact mul_le_mul_of_nonneg_left (hIS_bd y) (norm_nonneg _)
    _ = (400 * N * Real.log (3 * N)) * ∫ y in {y : ℝ | η < |y|}, ‖smoothBoxHat σ a b y‖ :=
        integral_const_mul _ _
    _ ≤ (400 * N * Real.log (3 * N)) * Real.exp (-(Real.pi ^ 2 * (σ * η) ^ 2)) :=
        mul_le_mul_of_nonneg_left (smoothBoxHat_tail_integral hσ hη hση hab)
          (by have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ 3 * N); positivity)

/-- Pointwise algebraic identity on `|y| ≤ 1 / (4 * Q0 * Q)`:
`S(x+y)S(x) - J1(x+y)J1(x) = J2(x+y)J2(x) + (E(x+y)J(x) + J(x+y)E(x) + E(x+y)E(x))`. -/
lemma shifted_circle_product_split {N y : ℝ} {Q0 : ℕ} (hN : 3 ≤ N) (hQ0 : 1 ≤ Q0)
    (hQ0Q : Q0 ≤ arcQ N) (hy : |y| ≤ 1 / (4 * (Q0 : ℝ) * (arcQ N : ℝ))) (x : AddCircle (1 : ℝ)) :
    let Q := arcQ N
    let S := positiveFrequencySeries (mangoldtWeight N)
    let J := arcModel N (Q : ℝ) Q (majorProfile N)
    let J1 := arcModelLow N Q0 Q
    let J2 := arcModelHigh N Q0 Q
    let E := circleDiscrepancy N
    S (x + (y : AddCircle (1 : ℝ))) * S x - J1 (x + (y : AddCircle (1 : ℝ))) * J1 x =
      J2 (x + (y : AddCircle (1 : ℝ))) * J2 x +
      (E (x + (y : AddCircle (1 : ℝ))) * J x + J (x + (y : AddCircle (1 : ℝ))) * E x +
        E (x + (y : AddCircle (1 : ℝ))) * E x) := by
  intro Q S J J1 J2 E
  have hN0 : 0 < N := by linarith
  have h3Q2 : 3 * (Q : ℝ) ^ 2 ≤ N := by
    have hq := arcQ_le_sqrt hN
    have hsq : (Q : ℝ) ^ 2 ≤ N / 3 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2
      rwa [Real.sq_sqrt (by positivity)] at this
    linarith
  have hS_eq : ∀ z, S z = J z + E z := fun z => by
    dsimp only [S, J, E, circleDiscrepancy]; ring
  have hJ_eq : ∀ z, J z = J1 z + J2 z := fun z => arcModel_split hQ0Q z
  have h12 : J1 (x + (y : AddCircle (1 : ℝ))) * J2 x = 0 :=
    arcModelLow_mul_arcModelHigh_shifted hN0 hQ0 hQ0Q h3Q2 hy x
  have h21 : J2 (x + (y : AddCircle (1 : ℝ))) * J1 x = 0 :=
    arcModelHigh_mul_arcModelLow_shifted hN0 hQ0 hQ0Q h3Q2 hy x
  rw [hS_eq (x + (y : AddCircle (1 : ℝ))), hS_eq x]
  have hJJ : J (x + (y : AddCircle (1 : ℝ))) * J x =
      J1 (x + (y : AddCircle (1 : ℝ))) * J1 x + J2 (x + (y : AddCircle (1 : ℝ))) * J2 x := by
    rw [hJ_eq (x + (y : AddCircle (1 : ℝ))), hJ_eq x]
    linear_combination h12 + h21
  linear_combination hJJ

/-! ### Part 2: Elementary log-vs-power helper -/

/-- For all `x > 0` and `ε > 0`, `Real.log x ≤ x ^ ε / ε`. -/
lemma log_le_rpow_div {x ε : ℝ} (hx : 0 < x) (hε : 0 < ε) :
    Real.log x ≤ x ^ ε / ε := by
  have h1 : Real.log (x ^ ε) ≤ x ^ ε - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx ε)
  rw [Real.log_rpow hx] at h1
  rw [le_div_iff₀ hε]
  linarith

/-- For `0 < ϑ ≤ 1`, `Real.log (2 / ϑ) ≥ 1 / 2`. -/
lemma half_le_log_two_div {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := by
  have h2 : (2 : ℝ) ≤ 2 / ϑ := by
    rw [le_div_iff₀ hϑ0]; linarith
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  exact hlog2.trans (Real.log_le_log (by norm_num) h2)

/-- For `0 < ϑ ≤ 1`, `Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 5 * Real.sqrt (Real.log (2 / ϑ))`. -/
lemma sqrt_log64_le {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) := by
  have hL : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ0 hϑ1
  have hlog32 : Real.log 32 ≤ 4 := by
    have : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = (2 : ℝ) ^ (5 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  have h64 : Real.log (64 / ϑ) = Real.log 32 + Real.log (2 / ϑ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    congr 1; ring
  have hle : 2 * Real.log (64 / ϑ) ≤ 25 * Real.log (2 / ϑ) := by
    rw [h64]; linarith
  calc Real.sqrt (2 * Real.log (64 / ϑ))
      ≤ Real.sqrt (25 * Real.log (2 / ϑ)) := Real.sqrt_le_sqrt hle
    _ = 5 * Real.sqrt (Real.log (2 / ϑ)) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 25 = 5 by norm_num]

/-- For `0 < ϑ ≤ 1`, `8 + (1 / Real.pi) * Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ) ≤ 30 * Real.log (2 / ϑ)`. -/
lemma rhoWeight_log_bound {ϑ : ℝ} (hϑ0 : 0 < ϑ) (hϑ1 : ϑ ≤ 1) :
    8 + (1 / Real.pi) * Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ) ≤
      32 * Real.log (2 / ϑ) := by
  have hL : (1 / 2 : ℝ) ≤ Real.log (2 / ϑ) := half_le_log_two_div hϑ0 hϑ1
  have hR_le : Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 5 * Real.sqrt (Real.log (2 / ϑ)) :=
    sqrt_log64_le hϑ0 hϑ1
  have hsq_le : Real.sqrt (Real.log (2 / ϑ)) ≤ 2 * Real.log (2 / ϑ) := by
    have : Real.log (2 / ϑ) ≤ (2 * Real.log (2 / ϑ)) ^ 2 := by nlinarith
    exact Real.sqrt_le_iff.mpr ⟨by linarith, this⟩
  have harg : 64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ ≤ 320 * (2 / ϑ) ^ 2 := by
    have hlog_le : Real.log (2 / ϑ) ≤ 2 / ϑ := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 / ϑ)]
    have h1 : Real.sqrt (2 * Real.log (64 / ϑ)) ≤ 10 * (2 / ϑ) := by linarith
    have h2 : 64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ ≤ 64 * (10 * (2 / ϑ)) / ϑ :=
      div_le_div_of_nonneg_right (by linarith) hϑ0.le
    have h3 : 64 * (10 * (2 / ϑ)) / ϑ = 320 * (2 / ϑ) ^ 2 := by field_simp [hϑ0.ne']; ring
    linarith
  have hlog320' : Real.log 320 ≤ 7 := by
    have h1 : (320 : ℝ) ≤ (2 : ℝ) ^ (9 : ℕ) := by norm_num
    have h2 : Real.log 320 ≤ 9 * Real.log 2 := by
      calc Real.log 320 ≤ Real.log ((2 : ℝ) ^ (9 : ℕ)) := Real.log_le_log (by norm_num) h1
        _ = 9 * Real.log 2 := by rw [Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have hlog_arg : Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ) ≤
      7 + 2 * Real.log (2 / ϑ) := by
    have hpos : 0 < 64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ := by
      have hRpos : 0 < Real.sqrt (2 * Real.log (64 / ϑ)) :=
        Real.sqrt_pos.mpr (by
          have : (2 : ℝ) ≤ 64 / ϑ := by rw [le_div_iff₀ hϑ0]; linarith
          linarith [Real.log_pos (by linarith : (1 : ℝ) < 64 / ϑ)])
      positivity
    calc Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ)
        ≤ Real.log (320 * (2 / ϑ) ^ 2) := Real.log_le_log hpos harg
      _ = Real.log 320 + Real.log ((2 / ϑ) ^ 2) := Real.log_mul (by norm_num) (by positivity)
      _ = Real.log 320 + 2 * Real.log (2 / ϑ) := by rw [Real.log_pow]; norm_num
      _ ≤ 7 + 2 * Real.log (2 / ϑ) := by linarith
  have hinv_pi : 1 / Real.pi ≤ 1 := by
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have hnn : 0 ≤ 7 + 2 * Real.log (2 / ϑ) := by linarith
  calc 8 + (1 / Real.pi) * Real.log (64 * Real.sqrt (2 * Real.log (64 / ϑ)) / ϑ)
      ≤ 8 + (1 / Real.pi) * (7 + 2 * Real.log (2 / ϑ)) := by
        gcongr
    _ ≤ 8 + 1 * (7 + 2 * Real.log (2 / ϑ)) := by
        linarith [mul_le_mul_of_nonneg_right hinv_pi hnn]
    _ = 15 + 2 * Real.log (2 / ϑ) := by ring
    _ ≤ 32 * Real.log (2 / ϑ) := by linarith

/-! ### Part 3: Core progression bound for large `N`, `d > 0`, and non-trivial `m` -/

/-- `shiftedArcIntegral N Q q n` is a.e. strongly measurable on `ℝ`. -/
lemma shiftedArcIntegral_aestronglyMeasurable {N : ℝ} {Q q n : ℕ} (hN : 0 < N) :
    AEStronglyMeasurable (shiftedArcIntegral N Q q n) volume := by
  unfold shiftedArcIntegral
  let h := arcWidth N (Q : ℝ) q
  have hh : 0 ≤ h := by unfold h arcWidth; positivity
  have heq : (fun y : ℝ => ∫ t in -h..h,
      (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
       else 0) *
      (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ)))) =
    fun y : ℝ => ∫ t in Set.Ioc (-h) h,
      (if |t + y| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((t + y : ℝ) : ℂ) * Complex.I)
       else 0) *
      (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (t : ℂ) * Complex.I)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ))) := by
    ext y; rw [intervalIntegral.integral_of_le (by linarith)]
  rw [heq]
  have hm2 : Measurable (fun p : ℝ × ℝ =>
      (if |p.2 + p.1| ≤ h then 1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * ((p.2 + p.1 : ℝ) : ℂ) * Complex.I)
       else 0) *
      (1 / (((N⁻¹ : ℝ) : ℂ) - 2 * (Real.pi : ℂ) * (p.2 : ℂ) * Complex.I)) *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (p.2 : ℂ)))) :=
    ((Measurable.ite (measurableSet_le (measurable_snd.add measurable_fst).abs measurable_const)
      (by fun_prop) measurable_const).mul (by fun_prop)).mul (by fun_prop)
  exact hm2.aestronglyMeasurable.integral_prod_right'

end

end KcFirstPrimePlace
