import Mathlib
import Conjectures.Goldbach.Type2SixCellLossTail.EulerSeries

/- The unit-circle orthogonality calculation and integral splitting proof
   are adapted from Conjectures.Goldbach.ArcBudgetTransfer. -/
namespace SixCellPrimeArcs
open Finset MeasureTheory Filter
open GoldbachFourthMoment (phase phase_add primeWeight primeSum)
open GoldbachGRHArcs (cap)
open GoldbachGRHBudget (cutoff width)
open SixCellWideModel (integrand trunc)
open scoped Interval Topology Classical

private theorem integral_integer_frequency (m : ℤ) :
    (∫ t in (0 : ℝ)..1, phase ((m : ℝ) * t)) = if m = 0 then 1 else 0 := by
  by_cases hm : m = 0
  · simp [hm, phase]
  · let a : ℂ := (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have ha : a ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm)
        (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero)
    have hexp (t : ℝ) : phase ((m : ℝ) * t) = Complex.exp (a * (t : ℂ)) := by
      unfold phase
      dsimp only [a]
      push_cast
      congr 1
      ring
    have hend : Complex.exp a = 1 := Complex.exp_int_mul_two_pi_mul_I m
    simp_rw [hexp]
    rw [integral_exp_mul_complex ha]
    simp [hm, hend]

private noncomputable def exponentialSum (n : ℕ) (w : ℕ → ℝ) (t : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (w k : ℂ) * phase ((k : ℝ) * t)

/-- The coefficient at n of the squared exponential sum counts the weighted pairs
with index sum n. -/
private theorem square_coefficient (n : ℕ) (w : ℕ → ℝ) :
    (∫ t in (0 : ℝ)..1, (exponentialSum n w t) ^ 2 * phase (-(n : ℝ) * t)) =
      ((∑ k ∈ range (n + 1), w k * w (n - k) : ℝ) : ℂ) := by
  let indices := range (n + 1)
  let frequency (i j : ℕ) : ℤ := (i : ℤ) + j - n
  let term (i j : ℕ) (t : ℝ) : ℂ :=
    ((w i : ℂ) * (w j : ℂ)) * phase ((frequency i j : ℝ) * t)
  have expand (t : ℝ) :
      (exponentialSum n w t) ^ 2 * phase (-(n : ℝ) * t) =
        ∑ i ∈ indices, ∑ j ∈ indices, term i j t := by
    rw [pow_two]
    change (∑ i ∈ indices, (w i : ℂ) * phase ((i : ℝ) * t)) *
      (∑ j ∈ indices, (w j : ℂ) * phase ((j : ℝ) * t)) * phase (-(n : ℝ) * t) = _
    rw [sum_mul_sum, sum_mul]
    apply sum_congr rfl
    intro i _
    rw [sum_mul]
    apply sum_congr rfl
    intro j _
    have shift : (i : ℝ) * t + (j : ℝ) * t + -(n : ℝ) * t = (frequency i j : ℝ) * t := by
      dsimp [frequency]
      push_cast
      ring
    dsimp only [term]
    rw [← shift, phase_add, phase_add]
    ring
  have hcont (i j : ℕ) : Continuous (term i j) := by
    dsimp [term, phase]
    fun_prop
  have row (i : ℕ) (hi : i ∈ indices) :
      (∫ t in (0 : ℝ)..1, ∑ j ∈ indices, term i j t) = (w i : ℂ) * w (n - i) := by
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hmem : n - i ∈ indices := mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le n i))
    have hfreq (j : ℕ) : frequency i j = 0 ↔ j = n - i := by
      dsimp [frequency]
      omega
    rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont i j).intervalIntegrable 0 1)]
    simp [term, intervalIntegral.integral_const_mul, integral_integer_frequency, hfreq, mul_ite, hmem]
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ i ∈ indices, ∑ j ∈ indices, term i j t := by simp_rw [expand]
    _ = ∑ i ∈ indices, ∫ t in (0 : ℝ)..1, ∑ j ∈ indices, term i j t :=
      intervalIntegral.integral_finsetSum (fun i _ =>
        (continuous_finsetSum indices (fun j _ => hcont i j)).intervalIntegrable 0 1)
    _ = ∑ i ∈ indices, (w i : ℂ) * w (n - i) := sum_congr rfl row
    _ = _ := by simp [indices]

private theorem split_arc_integral {A : Set ℝ} {g : ℝ → ℂ}
    (hA : MeasurableSet A) (hg : Continuous g) :
    (∫ t in (0 : ℝ)..1, A.indicator g t) + (∫ t in (0 : ℝ)..1, Aᶜ.indicator g t) =
      ∫ t in (0 : ℝ)..1, g t := by
  have hint : IntegrableOn g (Set.Ioc (0 : ℝ) 1) volume :=
    (hg.intervalIntegrable (μ := volume) 0 1).1
  simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  rw [MeasureTheory.integral_indicator hA, MeasureTheory.integral_indicator hA.compl]
  exact MeasureTheory.integral_add_compl hA hint

noncomputable def weightedPairs (n : ℕ) : ℝ :=
  ∑ k ∈ range (n + 1), primeWeight k * primeWeight (n-k)

noncomputable def widePrime (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (cap n (cutoff n) (width n)).indicator (integrand n) t

noncomputable def deepPrime (n : ℕ) : ℂ :=
  ∫ t in (0:ℝ)..1, (cap n (cutoff n) (width n))ᶜ.indicator (integrand n) t

theorem deep_eq_pairs_sub_wide (n : ℕ) :
    (deepPrime n).re = weightedPairs n - (widePrime n).re := by
  have hc : Continuous (integrand n) := by
    unfold integrand primeSum phase
    fun_prop
  have hfull : (∫ t in (0:ℝ)..1, integrand n t) = (weightedPairs n : ℂ) :=
    square_coefficient n primeWeight
  have hsplit := split_arc_integral (GoldbachGRHArcs.measurable_cap n (cutoff n) (width n)) hc
  rw [hfull] at hsplit
  have heq := congrArg Complex.re hsplit
  change (widePrime n + deepPrime n).re = ((weightedPairs n : ℝ) : ℂ).re at heq
  rw [Complex.add_re, Complex.ofReal_re] at heq
  linarith

theorem deep_finite_deviation (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, |(deepPrime n).re -
      (weightedPairs n - trunc n * ((n : ℝ) + 1))| ≤ ε * (n : ℝ) := by
  filter_upwards [SixCellWideModel.integral_near_finite_series hGRH ε hε] with n hn
  change |(widePrime n).re - trunc n * ((n : ℝ) + 1)| ≤ _ at hn
  rw [deep_eq_pairs_sub_wide, sub_sub_sub_cancel_left, abs_sub_comm]
  exact hn

private theorem abs_trunc_le (n : ℕ) :
    |trunc n| ≤ BandTail.universal * (cutoff n : ℝ) := by
  calc
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), |(GoldbachExplicitModeledMajor.coefficient q n).re| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ Icc 1 (cutoff n), |BandTail.F n q| := by
      apply sum_le_sum
      intro q hq
      have hq1 := (mem_Icc.mp hq).1
      have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      rw [GoldbachGRHSignedModel.coefficient_re_eq n q hq1, abs_div,
        abs_of_nonneg (show 0 ≤ (q : ℝ) from Nat.cast_nonneg q)]
      exact div_le_self (abs_nonneg _) hq1R
    _ ≤ _ := GoldbachGRHSignedModel.absolute_prefix_le n (cutoff n)

private theorem small_power (C a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ (-a) < ε := by
  have hp := (tendsto_rpow_neg_atTop ha).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun n : ℕ => C * (n : ℝ) ^ (-a)) atTop (𝓝 0) := by
    simpa using hp.const_mul C
  exact ht.eventually_lt_const hε

theorem deep_infinite_deviation (hGRH : Goldbach.GRH) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Even n → |(deepPrime n).re -
      (weightedPairs n - (n : ℝ) * SixCellArithmetic.series n)| ≤ ε * (n : ℝ) := by
  obtain ⟨K, _, htail⟩ := SixCellArithmetic.trunc_to_series
  have he : 0 < ε / 3 := by positivity
  filter_upwards [deep_finite_deviation hGRH (ε / 3) he,
    small_power K (1/24) (ε/3) (by norm_num) he,
    small_power BandTail.universal (2/3) (ε/3) (by norm_num) he,
    eventually_ge_atTop (8 : ℕ)] with n hd hk hu hn
  intro heven
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hr := mul_le_mul_of_nonneg_left ((htail n hn heven).trans hk.le) hnR.le
  have hroot : (cutoff n : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hconst : 0 ≤ BandTail.universal := (Real.exp_pos _).le
  have hpow : (n : ℝ) ^ (1/3 : ℝ) = (n : ℝ) ^ (-(2/3 : ℝ)) * (n : ℝ) := by
    calc
      _ = (n : ℝ) ^ (-(2/3 : ℝ) + 1) := by norm_num
      _ = _ := by rw [Real.rpow_add hnR, Real.rpow_one]
  have hT : |trunc n| ≤ ε / 3 * (n : ℝ) := by
    calc
      _ ≤ BandTail.universal * (n : ℝ) ^ (1/3 : ℝ) :=
        (abs_trunc_le n).trans (mul_le_mul_of_nonneg_left hroot hconst)
      _ = (BandTail.universal * (n : ℝ)^(-(2/3 : ℝ))) * (n : ℝ) := by
        rw [hpow, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right hu.le hnR.le
  have hres : |(n : ℝ) * (trunc n - SixCellArithmetic.series n)| ≤ (n : ℝ) * (ε / 3) := by
    rw [abs_mul, abs_of_pos hnR]
    exact hr
  rw [abs_le] at hd hres hT ⊢
  constructor <;> nlinarith only [hd.1, hd.2, hres.1, hres.2, hT.1, hT.2]

end SixCellPrimeArcs
