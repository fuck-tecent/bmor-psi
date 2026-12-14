import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped BigOperators

noncomputable def flightFourier (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  ∫ t in (0 : ℝ)..1, f t * Complex.exp (((2 * Real.pi * (-(n : ℝ) * t) : ℝ) : ℂ) * Complex.I)

theorem flightFourier_eq (f : ℝ → ℂ) (n : ℤ) :
    flightFourier f n = fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) f n := by
  rw [flightFourier, fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  congr 1
  funext t
  rw [fourier_coe_apply, Int.cast_neg, sub_zero, Complex.ofReal_one, div_one, mul_comm (f t)]
  congr 2
  push_cast
  ring

theorem flightFourier_bad_card (F : Finset ℤ) (f : ℝ → ℂ) (b : ℝ)
    (hb : 0 ≤ b) (hLp : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1))) :
    (((F.filter fun n => b < ‖flightFourier f n‖).card : ℕ) : ℝ) * b^2 ≤
      ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
  let D := F.filter fun n => b < ‖flightFourier f n‖
  have hsum := hasSum_sq_fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) hLp
  simp only [sub_zero, inv_one, one_smul] at hsum
  have hf : (∑ n ∈ D, ‖flightFourier f n‖ ^ 2) ≤ ∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2 := by
    simp only [flightFourier_eq]
    rw [← hsum.tsum_eq]
    exact hsum.summable.sum_le_tsum D (fun i _ => sq_nonneg ‖fourierCoeffOn (by norm_num : (0 : ℝ) < 1) f i‖)
  have hc : (∑ _n ∈ D, b ^ 2) ≤ ∑ n ∈ D, ‖flightFourier f n‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    exact pow_le_pow_left₀ hb (Finset.mem_filter.mp hn).2.le 2
  exact (by simpa using hc : (D.card : ℝ) * b ^ 2 ≤ ∑ n ∈ D, ‖flightFourier f n‖ ^ 2).trans hf

theorem flightFourier_select (F : Finset ℤ) (f : ℝ → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hLp : MemLp f 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hbudget : (∫ t in (0 : ℝ)..1, ‖f t‖ ^ 2) < (F.card : ℝ) * b ^ 2) :
    ∃ n ∈ F, ‖flightFourier f n‖ ≤ b := by
  by_contra! h
  have he : (F.filter fun n => b < ‖flightFourier f n‖) = F := Finset.filter_true_of_mem h
  have hb' := flightFourier_bad_card F f b hb hLp
  rw [he] at hb'
  exact (not_lt_of_ge hb') hbudget

theorem signed_peak_select_of_fourier_budget (F : Finset ℤ) (deep : ℝ → ℂ)
    (peak main error : ℤ → ℂ) (b A : ℝ) (hb : 0 ≤ b)
    (hLp : MemLp deep 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)))
    (hbudget : (∫ t in (0 : ℝ)..1, ‖deep t‖ ^ 2) < (F.card : ℝ) * b ^ 2)
    (hsplit : ∀ n ∈ F, peak n = main n + flightFourier deep n + error n)
    (hmain : ∀ n ∈ F, (main n).re ≤ -A - 2*b)
    (herror : ∀ n ∈ F, ‖error n‖ ≤ b) :
    ∃ n ∈ F, (peak n).re ≤ -A := by
  obtain ⟨n, hn, hdeep⟩ := flightFourier_select F deep b hb hLp hbudget
  refine ⟨n, hn, ?_⟩
  rw [hsplit n hn]
  simp only [Complex.add_re]
  have hr := (Complex.re_le_norm (flightFourier deep n)).trans hdeep
  have he := (Complex.re_le_norm (error n)).trans (herror n hn)
  linarith only [hmain n hn, hr, he]

noncomputable def maskedSquare (S : ℝ → ℂ) (D : Set ℝ) : ℝ → ℂ :=
  D.indicator (fun t => S t ^ 2)

theorem maskedSquare_memLp (S : ℝ → ℂ) (D : Set ℝ) (hD : MeasurableSet D)
    (hS : Continuous S) (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ D → ‖S t‖ ≤ M) :
    MemLp (maskedSquare S D) 2 (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    ⟨by simp⟩
  apply MemLp.of_bound (((hS.pow 2).measurable.indicator hD).aestronglyMeasurable) (M ^ 2)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards with t ht
  by_cases hd : t ∈ D
  · simpa [maskedSquare, Set.indicator_of_mem hd, norm_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (hbound t ⟨ht.1.le, ht.2⟩ hd) 2
  · simp [Set.indicator_of_notMem hd, sq_nonneg]

theorem maskedSquare_energy (S : ℝ → ℂ) (D : Set ℝ) (hD : MeasurableSet D)
    (hS : Continuous S) (M : ℝ) (_hM : 0 ≤ M)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ D → ‖S t‖ ≤ M) :
    (∫ t in (0 : ℝ)..1, ‖maskedSquare S D t‖ ^ 2) ≤
      M ^ 2 * ∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2 := by
  rw [← intervalIntegral.integral_const_mul]
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hLP := maskedSquare_memLp S D hD hS M _hM hbound
  have h1 : IntervalIntegrable (fun t => ‖maskedSquare S D t‖ ^ 2)
      volume (0 : ℝ) 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01]
    exact (memLp_two_iff_integrable_sq_norm hLP.aestronglyMeasurable).mp hLP
  have h2 : Continuous (fun t => M ^ 2 * ‖S t‖ ^ 2) :=
    continuous_const.mul (hS.norm.pow 2)
  apply intervalIntegral.integral_mono_on h01 h1 (h2.intervalIntegrable 0 1)
  intro t ht
  by_cases hd : t ∈ D
  · simp only [maskedSquare, Set.indicator_of_mem hd, norm_pow]
    calc
      (‖S t‖ ^ 2) ^ 2 = ‖S t‖ ^ 2 * ‖S t‖ ^ 2 := pow_two _
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hbound t ht hd) 2) (sq_nonneg _)
  · simp [maskedSquare, Set.indicator_of_notMem hd,
      mul_nonneg (sq_nonneg M) (sq_nonneg ‖S t‖)]

theorem signed_peak_select_masked_square
    (F : Finset ℤ) (S : ℝ → ℂ) (D : Set ℝ) (hD : MeasurableSet D)
    (hS : Continuous S) (M b A : ℝ) (hM : 0 ≤ M) (hb : 0 ≤ b)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∈ D → ‖S t‖ ≤ M)
    (peak main error : ℤ → ℂ)
    (hbudget : M ^ 2 * (∫ t in (0 : ℝ)..1, ‖S t‖ ^ 2) < (F.card : ℝ) * b ^ 2)
    (hsplit : ∀ n ∈ F,
      peak n = main n + flightFourier (maskedSquare S D) n + error n)
    (hmain : ∀ n ∈ F, (main n).re ≤ -A - 2*b)
    (herror : ∀ n ∈ F, ‖error n‖ ≤ b) :
    ∃ n ∈ F, (peak n).re ≤ -A := by
  apply signed_peak_select_of_fourier_budget F (maskedSquare S D) peak main error b A hb
    (maskedSquare_memLp S D hD hS M hM hbound) _ hsplit hmain herror
  exact (maskedSquare_energy S D hD hS M hM hbound).trans_lt hbudget
