import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart027
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart028
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart030

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.PrincipalPNTSourceFromMediumPNT

namespace AnalyticNumberTheory.LargeSieve

open Classical Finset Filter Set

open scoped BigOperators ArithmeticFunction Topology

noncomputable section

theorem coprimeLambdaPrefix_one_eq_psi (y : ℕ) :
    coprimeLambdaPrefix y 1 = (Chebyshev.psi (y : ℝ) : ℂ) := by
  rw [coprimeLambdaPrefix, Chebyshev.psi_eq_sum_range]
  push_cast
  simp [lambdaNatCoeff]

theorem norm_principalLambdaMainError_one_eq_psi_sub (y : ℕ) :
    ‖principalLambdaMainError y 1‖ =
      |Chebyshev.psi (y : ℝ) - (y : ℝ)| := by
  rw [principalLambdaMainError, coprimeLambdaPrefix_one_eq_psi]
  rw [← Complex.ofReal_natCast]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

theorem principalLambdaPrefixMaxError_one_eq_psi_prefixMax (N : ℕ) :
    principalLambdaPrefixMaxError N 1 =
      ((Finset.range (N + 1)).image
        (fun (y : ℕ) => |Chebyshev.psi (y : ℝ) - (y : ℝ)|)).max'
          (Finset.image_nonempty.mpr ⟨0, by simp⟩) := by
  unfold principalLambdaPrefixMaxError
  simp_rw [norm_principalLambdaMainError_one_eq_psi_sub]

theorem discreteAbelLiMain_eq_sum_reciprocalLogWeight (y : ℕ) :
    discreteAbelLiMain y =
      ∑ n ∈ Finset.range (y + 1), reciprocalLogWeight n := by
  induction y with
  | zero => simp [discreteAbelLiMain, reciprocalLogWeight]
  | succ y ih =>
      rw [discreteAbelLiMain, Finset.sum_range_succ]
      rw [show (y + 1 + 1 : ℕ) = (y + 1) + 1 by omega,
        Finset.sum_range_succ, ← ih]
      unfold discreteAbelLiMain
      norm_num
      ring

private lemma wu185_reciprocalLog_integral_unit_bounds (n : ℕ) (hn : 2 ≤ n) :
    1 / Real.log (n + 1 : ℝ) ≤
        ∫ t in (n : ℝ)..(n + 1 : ℝ), 1 / Real.log t ∧
      (∫ t in (n : ℝ)..(n + 1 : ℝ), 1 / Real.log t) ≤
        1 / Real.log (n : ℝ) := by
  have hnreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnn : (n : ℝ) ≤ n + 1 := by norm_num
  have hint :=
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable_of_two_le
      hnreal hnn
  have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  constructor
  · calc
      1 / Real.log (n + 1 : ℝ) =
          ∫ _t in (n : ℝ)..(n + 1 : ℝ), 1 / Real.log (n + 1 : ℝ) := by
            simp [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ ∫ t in (n : ℝ)..(n + 1 : ℝ), 1 / Real.log t := by
        apply intervalIntegral.integral_mono_on hnn intervalIntegrable_const hint
        intro t ht
        apply one_div_le_one_div_of_le (Real.log_pos (by linarith [ht.1]))
        exact Real.log_le_log (by linarith [ht.1]) ht.2
  · calc
      (∫ t in (n : ℝ)..(n + 1 : ℝ), 1 / Real.log t) ≤
          ∫ _t in (n : ℝ)..(n + 1 : ℝ), 1 / Real.log (n : ℝ) := by
        apply intervalIntegral.integral_mono_on hnn hint intervalIntegrable_const
        intro t ht
        apply one_div_le_one_div_of_le hlogn
        exact Real.log_le_log (by linarith) ht.1
      _ = 1 / Real.log (n : ℝ) := by
        simp [intervalIntegral.integral_const, smul_eq_mul]

theorem discreteAbelLiMain_sub_integral_bounds {y : ℕ} (hy : 2 ≤ y) :
    1 / Real.log (y : ℝ) ≤ discreteAbelLiMain y -
        ∫ t in (2 : ℝ)..(y : ℝ), 1 / Real.log t ∧
      discreteAbelLiMain y -
          ∫ t in (2 : ℝ)..(y : ℝ), 1 / Real.log t ≤
        1 / Real.log 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hy
  induction k with
  | zero =>
      rw [discreteAbelLiMain_eq_sum_reciprocalLogWeight]
      norm_num [reciprocalLogWeight, Finset.sum_range_succ]
  | succ k ih =>
      let n : ℕ := 2 + k
      have hn : 2 ≤ n := by omega
      have hb := wu185_reciprocalLog_integral_unit_bounds n hn
      have hint₁ :=
        MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable
          (show (2 : ℝ) ≤ n by exact_mod_cast hn)
      have hint₂ :=
        MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegrand_intervalIntegrable_of_two_le
          (show (2 : ℝ) ≤ n by exact_mod_cast hn) (show (n : ℝ) ≤ n + 1 by norm_num)
      have ih' := ih (by omega)
      rw [discreteAbelLiMain_eq_sum_reciprocalLogWeight,
        show 2 + (k + 1) = n + 1 by omega, Finset.sum_range_succ]
      norm_num only [Nat.cast_add, Nat.cast_one]
      rw [← intervalIntegral.integral_add_adjacent_intervals hint₁ hint₂]
      change 1 / Real.log (n : ℝ) ≤ discreteAbelLiMain n -
          ∫ t in (2 : ℝ)..(n : ℝ), 1 / Real.log t ∧
        discreteAbelLiMain n -
            ∫ t in (2 : ℝ)..(n : ℝ), 1 / Real.log t ≤
          1 / Real.log 2 at ih'
      rw [← discreteAbelLiMain_eq_sum_reciprocalLogWeight n]
      have hw : reciprocalLogWeight (n + 1) = 1 / Real.log (n + 1 : ℝ) := by
        simp [reciprocalLogWeight, show 2 ≤ n + 1 by omega]
      rw [hw]
      constructor
      · linarith only [ih'.1, hb.2]
      · linarith only [ih'.2, hb.1]

theorem globalChebyshevToLiSourceError_le_two_div_log_two
    {y : ℕ} (hy : 2 ≤ y) :
    globalChebyshevToLiSourceError y ≤ 2 / Real.log 2 := by
  have hb := discreteAbelLiMain_sub_integral_bounds hy
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  rw [globalChebyshevToLiSourceError,
    MathlibNt.SieveTheory.BombieriVinogradov.trueLogarithmicIntegral,
    MathlibNt.SieveTheory.LiuWeight.liuLogarithmicIntegral]
  rw [abs_le]
  have hlogy : 0 < Real.log (y : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < y by omega))
  have htwo : 0 < 2 / Real.log 2 := div_pos (by norm_num) hlog
  have hrel : 2 / Real.log 2 = 2 * (1 / Real.log 2) := by ring
  constructor
  · linarith only [hb.1, one_div_pos.mpr hlogy]
  · linarith only [hb.2, hrel, htwo]

noncomputable def globalLiDiscreteErrorBound : ℝ :=
  max (globalChebyshevToLiSourceError 0)
    (max (globalChebyshevToLiSourceError 1) (2 / Real.log 2))

theorem globalChebyshevToLiSourceError_le_bound (y : ℕ) :
    globalChebyshevToLiSourceError y ≤ globalLiDiscreteErrorBound := by
  by_cases hy : 2 ≤ y
  · exact (globalChebyshevToLiSourceError_le_two_div_log_two hy).trans
      (le_max_of_le_right (le_max_right _ _))
  · interval_cases y
    · exact le_max_left _ _
    · exact le_max_of_le_right (le_max_left _ _)

theorem globalChebyshevToLiSourcePrefixMaxError_le_bound (N : ℕ) :
    globalChebyshevToLiSourcePrefixMaxError N ≤ globalLiDiscreteErrorBound := by
  unfold globalChebyshevToLiSourcePrefixMaxError
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, _hy, rfl⟩
  exact globalChebyshevToLiSourceError_le_bound y

private lemma wu185_reciprocalLogWeight_nonneg (n : ℕ) : 0 ≤ reciprocalLogWeight n := by
  unfold reciprocalLogWeight
  split_ifs with hn
  · exact inv_nonneg.mpr (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
  · rfl

private lemma wu185_reciprocalLogWeight_succ_le {n : ℕ} (hn : 2 ≤ n) :
    reciprocalLogWeight (n + 1) ≤ reciprocalLogWeight n := by
  simp only [reciprocalLogWeight, ite_eq_left hn, ite_eq_left (show 2 ≤ n + 1 by omega)]
  apply inv_anti₀
  · exact Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  · exact Real.log_le_log (by exact_mod_cast (show 0 < n by omega)) (by norm_num)

theorem discreteAbelAmplifier_le_two_div_log_two (y : ℕ) :
    discreteAbelAmplifier y ≤ 2 / Real.log 2 := by
  by_cases hy : y < 2
  · interval_cases y <;> norm_num [discreteAbelAmplifier, reciprocalLogWeight] <;> positivity
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ y by omega)
    induction k with
    | zero =>
        norm_num [discreteAbelAmplifier, reciprocalLogWeight, Finset.sum_range_succ]
        have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        rw [abs_of_pos hlog]
        rw [div_eq_mul_inv]
        linarith
    | succ k ih =>
        let n : ℕ := 2 + k
        have hn : 2 ≤ n := by omega
        have hmono := wu185_reciprocalLogWeight_succ_le hn
        have hnon := wu185_reciprocalLogWeight_nonneg n
        have hnons := wu185_reciprocalLogWeight_nonneg (n + 1)
        rw [show 2 + (k + 1) = n + 1 by omega]
        unfold discreteAbelAmplifier
        rw [Finset.sum_range_succ, abs_of_nonneg hnons,
          abs_of_nonneg (sub_nonneg.mpr hmono)]
        have ih' := ih (by omega)
        change discreteAbelAmplifier n ≤ 2 / Real.log 2 at ih'
        unfold discreteAbelAmplifier at ih'
        rw [abs_of_nonneg hnon] at ih'
        linarith [ih']

theorem discreteAbelAmplifierPrefixMax_le_two_div_log_two (N : ℕ) :
    discreteAbelAmplifierPrefixMax N ≤ 2 / Real.log 2 := by
  unfold discreteAbelAmplifierPrefixMax
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, _hy, rfl⟩
  exact discreteAbelAmplifier_le_two_div_log_two y

private lemma wu185_eventually_log_rpow_le_sqrt (A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ A ≤ Real.sqrt x := by
  have h :=
    (isLittleO_log_rpow_rpow_atTop A (show (0 : ℝ) < 1 / 2 by norm_num)).bound
      (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [h, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hx1.le) A),
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith) (1 / 2 : ℝ)),
    one_mul, ← Real.sqrt_eq_rpow] at hx
  exact hx

private lemma wu185_eventually_sqrt_le_div_log_rpow (A : ℝ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.sqrt x ≤ x / Real.log x ^ A := by
  filter_upwards [wu185_eventually_log_rpow_le_sqrt A,
    Filter.eventually_gt_atTop (1 : ℝ)] with x hlog hx
  have hx0 : 0 ≤ x := by linarith
  have hl0 : 0 < Real.log x ^ A :=
    Real.rpow_pos_of_pos (Real.log_pos hx) A
  rw [le_div_iff₀ hl0]
  calc
    Real.sqrt x * Real.log x ^ A ≤ Real.sqrt x * Real.sqrt x :=
      mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg x)
    _ = x := Real.mul_self_sqrt hx0

private lemma wu185_eventually_log_rpow_mul_exp_le_one
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.log x ^ A * Real.exp (-c * Real.log x ^ (1 / 10 : ℝ)) ≤ 1 := by
  have hp : (0 : ℝ) < 1 / 10 := by norm_num
  have hsmall :=
    Real.tendsto_log_atTop.eventually
      ((isLittleO_log_rpow_atTop hp).bound (div_pos hc hA))
  filter_upwards [hsmall, Filter.eventually_gt_atTop (Real.exp 1)] with x hx hxlarge
  have hexp1 : 1 < x := by
    have : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hlog : 0 < Real.log x := Real.log_pos hexp1
  have hlogone : 1 < Real.log x := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hxlarge
  have hpow0 : 0 ≤ Real.log x ^ (1 / 10 : ℝ) :=
    Real.rpow_nonneg hlog.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hlogone.le),
    Real.norm_eq_abs, abs_of_nonneg hpow0] at hx
  have hscaled : A * Real.log (Real.log x) ≤
      c * Real.log x ^ (1 / 10 : ℝ) := by
    calc
      A * Real.log (Real.log x) ≤
          A * ((c / A) * Real.log x ^ (1 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_left hx hA.le
      _ = c * Real.log x ^ (1 / 10 : ℝ) := by field_simp
  rw [Real.rpow_def_of_pos hlog, ← Real.exp_add]
  calc
    Real.exp (Real.log (Real.log x) * A +
        -c * Real.log x ^ (1 / 10 : ℝ)) ≤ Real.exp 0 := by
      rw [Real.exp_le_exp]
      nlinarith
    _ = 1 := Real.exp_zero

private lemma wu185_eventually_half_log_exp_le_inv_log_rpow
    (A c : ℝ) (hA : 0 < A) (hc : 0 < c) :
    ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp (-(c * (1 / 2 : ℝ) ^ (1 / 10 : ℝ)) *
          Real.log x ^ (1 / 10 : ℝ)) ≤ (Real.log x ^ A)⁻¹ := by
  have hd : 0 < c * (1 / 2 : ℝ) ^ (1 / 10 : ℝ) := by positivity
  filter_upwards [wu185_eventually_log_rpow_mul_exp_le_one A
    (c * (1 / 2 : ℝ) ^ (1 / 10 : ℝ)) hA hd,
    Filter.eventually_gt_atTop 1] with x hx hx1
  have hlogpow : 0 < Real.log x ^ A :=
    Real.rpow_pos_of_pos (Real.log_pos hx1) A
  rw [inv_eq_one_div]
  apply (le_div_iff₀ hlogpow).2
  simpa [mul_comm] using hx

theorem principalLambdaPrefixMaxError_one_eventually_le (A : ℝ) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧
      ∀ᶠ N : ℕ in Filter.atTop,
        principalLambdaPrefixMaxError N 1 ≤
          K * (N : ℝ) / Real.log N ^ A := by
  obtain ⟨c, hc, hmedium⟩ := MediumPNT
  rw [Asymptotics.isBigO_iff'] at hmedium
  obtain ⟨M, hM, hmedium⟩ := hmedium
  let d : ℝ := c * (1 / 2 : ℝ) ^ (1 / 10 : ℝ)
  let Ksmall : ℝ := Real.log 4 + 5
  have hKsmall : 0 < Ksmall := by dsimp [Ksmall]; positivity
  let K : ℝ := M + Ksmall
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, ?_⟩
  have hmediumNat : ∀ᶠ y : ℕ in Filter.atTop,
      |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤
        M * ((y : ℝ) * Real.exp (-c * Real.log y ^ (1 / 10 : ℝ))) := by
    have h := tendsto_natCast_atTop_atTop.eventually hmedium
    filter_upwards [h] with y hy
    have hnonneg : 0 ≤ (y : ℝ) *
        Real.exp (-c * Real.log y ^ (1 / 10 : ℝ)) := by positivity
    simpa [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hnonneg] using hy
  rw [Filter.eventually_atTop] at hmediumNat
  obtain ⟨Y, hY⟩ := hmediumNat
  have hsqrtNat := tendsto_natCast_atTop_atTop.eventually
    (wu185_eventually_sqrt_le_div_log_rpow A)
  have hexpNat := tendsto_natCast_atTop_atTop.eventually
    (wu185_eventually_half_log_exp_le_inv_log_rpow A c hA hc)
  filter_upwards [hsqrtNat, hexpNat,
    Filter.eventually_ge_atTop (max (Y * Y) 2)] with N hsqrtPay hexpPay hNlarge
  rw [principalLambdaPrefixMaxError_one_eq_psi_prefixMax]
  apply Finset.max'_le
  intro z hz
  rcases Finset.mem_image.mp hz with ⟨y, hyRange, rfl⟩
  have hyN : y ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hyRange)
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hNlarge
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (lt_of_lt_of_le (by norm_num : 0 < 2) hN2)
  have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hbudget0 : 0 ≤ (N : ℝ) / Real.log N ^ A := by positivity
  by_cases hsmall : (y : ℝ) ≤ Real.sqrt N
  · have hpsi := Chebyshev.psi_le_const_mul_self (x := (y : ℝ)) (by positivity)
    have herr : |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ Ksmall * (y : ℝ) := by
      rw [abs_sub_comm]
      calc
        |(y : ℝ) - Chebyshev.psi (y : ℝ)| ≤
            |(y : ℝ)| + |Chebyshev.psi (y : ℝ)| := abs_sub _ _
        _ = (y : ℝ) + Chebyshev.psi (y : ℝ) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (Chebyshev.psi_nonneg _)]
        _ ≤ Ksmall * (y : ℝ) := by dsimp [Ksmall]; linarith
    calc
      |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤ Ksmall * (y : ℝ) := herr
      _ ≤ Ksmall * Real.sqrt N := mul_le_mul_of_nonneg_left hsmall hKsmall.le
      _ ≤ Ksmall * ((N : ℝ) / Real.log N ^ A) :=
        mul_le_mul_of_nonneg_left hsqrtPay hKsmall.le
      _ ≤ K * (N : ℝ) / Real.log N ^ A := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp [K]; linarith [hM])
          (by positivity)
  · have hsqrty : Real.sqrt N < y := lt_of_not_ge hsmall
    have hyY : Y ≤ y := by
      by_contra hyY
      have hylt : y < Y := Nat.lt_of_not_ge hyY
      have hySq : y * y < Y * Y := Nat.mul_self_lt_mul_self hylt
      have hYSqN : Y * Y ≤ N := le_trans (le_max_left _ _) hNlarge
      have hySqN : y * y < N := lt_of_lt_of_le hySq hYSqN
      have : (y : ℝ) < Real.sqrt N :=
        (Real.lt_sqrt (show 0 ≤ (y : ℝ) by positivity)).mpr (by
          norm_num [pow_two]
          exact_mod_cast hySqN)
      linarith
    have hpnt := hY y hyY
    have hlogLower : (1 / 2 : ℝ) * Real.log N ≤ Real.log y := by
      have hlogsqrt := Real.log_le_log (Real.sqrt_pos.2 hNpos) hsqrty.le
      rw [Real.log_sqrt hNpos.le] at hlogsqrt
      linarith
    have hhalf0 : 0 ≤ (1 / 2 : ℝ) * Real.log N := by positivity
    have hpowLower :
        (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * Real.log N ^ (1 / 10 : ℝ) ≤
          Real.log y ^ (1 / 10 : ℝ) := by
      calc
        (1 / 2 : ℝ) ^ (1 / 10 : ℝ) * Real.log N ^ (1 / 10 : ℝ) =
            ((1 / 2 : ℝ) * Real.log N) ^ (1 / 10 : ℝ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
        _ ≤ Real.log y ^ (1 / 10 : ℝ) :=
          Real.rpow_le_rpow hhalf0 hlogLower (by norm_num)
    have hexpCompare :
        Real.exp (-c * Real.log y ^ (1 / 10 : ℝ)) ≤
          Real.exp (-d * Real.log N ^ (1 / 10 : ℝ)) := by
      rw [Real.exp_le_exp]
      dsimp [d]
      nlinarith [mul_le_mul_of_nonneg_left hpowLower hc.le]
    calc
      |Chebyshev.psi (y : ℝ) - (y : ℝ)| ≤
          M * ((y : ℝ) * Real.exp (-c * Real.log y ^ (1 / 10 : ℝ))) := hpnt
      _ ≤ M * ((N : ℝ) * Real.exp (-d * Real.log N ^ (1 / 10 : ℝ))) := by
        gcongr
      _ ≤ M * ((N : ℝ) * (Real.log N ^ A)⁻¹) := by gcongr
      _ = M * (N : ℝ) / Real.log N ^ A := by rw [div_eq_mul_inv]; ring
      _ ≤ K * (N : ℝ) / Real.log N ^ A := by
        have hMK : M ≤ K := by dsimp [K]; linarith [hKsmall]
        rw [mul_div_assoc, mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hMK hbudget0

theorem globalChebyshevToLiPrincipalPNTSource :
    GlobalChebyshevToLiPrincipalPNTSourceContract := by
  intro A hA
  obtain ⟨K, hK, hprefix⟩ :=
    principalLambdaPrefixMaxError_one_eventually_le A hA
  let D : ℝ := 2 / Real.log 2
  have hD : 0 < D := by dsimp [D]; positivity
  let B : ℝ := globalLiDiscreteErrorBound
  have hB : 0 ≤ B := by
    dsimp [B, globalLiDiscreteErrorBound]
    exact (abs_nonneg _).trans (le_max_left _ _)
  let C : ℝ := D * K + B + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  have hsqrtNat := tendsto_natCast_atTop_atTop.eventually
    (wu185_eventually_sqrt_le_div_log_rpow A)
  filter_upwards [hprefix, hsqrtNat, Filter.eventually_ge_atTop 2] with N hprefix hsqrtPay hN
  intro _hNarg
  have hbudgetNonneg : 0 ≤ (N : ℝ) / Real.log N ^ A := by positivity
  have hbudgetOne : 1 ≤ (N : ℝ) / Real.log N ^ A := by
    calc
      (1 : ℝ) ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by
        exact_mod_cast (show 1 ≤ N by omega))
      _ ≤ (N : ℝ) / Real.log N ^ A := hsqrtPay
  have hprincipalNonneg : 0 ≤ principalLambdaPrefixMaxError N 1 := by
    unfold principalLambdaPrefixMaxError
    have hm := Finset.max'_mem
      ((Finset.range (N + 1)).image (fun y => ‖principalLambdaMainError y 1‖))
      (Finset.image_nonempty.mpr ⟨0, by simp⟩)
    rcases Finset.mem_image.mp hm with ⟨y, _hy, heq⟩
    rw [← heq]
    exact norm_nonneg _
  unfold globalPartialSummationSource
  calc
    discreteAbelAmplifierPrefixMax N * principalLambdaPrefixMaxError N 1 +
        globalChebyshevToLiSourcePrefixMaxError N ≤
      D * (K * (N : ℝ) / Real.log N ^ A) + B := by
        apply add_le_add
        · calc
            discreteAbelAmplifierPrefixMax N * principalLambdaPrefixMaxError N 1 ≤
                D * principalLambdaPrefixMaxError N 1 :=
              mul_le_mul_of_nonneg_right
                (discreteAbelAmplifierPrefixMax_le_two_div_log_two N)
                hprincipalNonneg
            _ ≤ D * (K * (N : ℝ) / Real.log N ^ A) :=
              mul_le_mul_of_nonneg_left hprefix hD.le
        · exact globalChebyshevToLiSourcePrefixMaxError_le_bound N
    _ ≤ (D * K + B) * ((N : ℝ) / Real.log N ^ A) := by
      rw [add_mul, mul_assoc, mul_div_assoc]
      have hBpay : B ≤ B * ((N : ℝ) / Real.log N ^ A) := by
        nth_rewrite 1 [← mul_one B]
        exact mul_le_mul_of_nonneg_left hbudgetOne hB
      linarith
    _ ≤ C * (N : ℝ) / Real.log N ^ A := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (by positivity)

end

end AnalyticNumberTheory.LargeSieve

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerShort

noncomputable section

open Classical Complex Finset Filter

open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

theorem weighted_product_mean_le (S : Finset ℕ)
    (F G : (q : ℕ) → PrimitiveCharacter q → ℂ) :
    (∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ, ‖F q χ * G q χ‖) ≤
      Real.sqrt (∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ, ‖F q χ‖ ^ 2) *
      Real.sqrt (∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ, ‖G q χ‖ ^ 2) := by
  have hw (q : ℕ) : Real.sqrt ((q.totient : ℝ)⁻¹) ^ 2 = (q.totient : ℝ)⁻¹ :=
    Real.sq_sqrt (by positivity)
  have hp (q : ℕ) (χ : PrimitiveCharacter q) :
      Real.sqrt ((q.totient : ℝ)⁻¹) * ‖F q χ‖ *
        (Real.sqrt ((q.totient : ℝ)⁻¹) * ‖G q χ‖) =
      (q.totient : ℝ)⁻¹ * (‖F q χ‖ * ‖G q χ‖) := by
    calc
      _ = Real.sqrt ((q.totient : ℝ)⁻¹) ^ 2 * (‖F q χ‖ * ‖G q χ‖) := by ring
      _ = _ := by rw [hw]
  have h := Real.sum_mul_le_sqrt_mul_sqrt
    (S.sigma (fun q => (univ : Finset (PrimitiveCharacter q))))
    (fun z => Real.sqrt ((z.1.totient : ℝ)⁻¹) * ‖F z.1 z.2‖)
    (fun z => Real.sqrt ((z.1.totient : ℝ)⁻¹) * ‖G z.1 z.2‖)
  simpa only [Finset.sum_sigma, mul_pow, hw, hp, ← Finset.mul_sum, norm_mul] using h

theorem primitive_square_moment_real_cell (c : ℤ → ℂ) (M : ℤ) (N : ℕ)
    {R : ℝ} (hR : 1 ≤ R) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter q,
        ‖∑ n ∈ Icc (M + 1) (M + N), c n * χ.1 (n : ZMod q)‖ ^ 2) ≤
      (2 * chen1973Lemma6Eq19SharpConstant) * (R + (N : ℝ) / R) *
        ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2 := by
  have hR0 : 0 < R := by linarith
  have hD : 0 < ⌊R⌋₊ :=
    (Nat.le_floor_iff hR0.le).mpr (by simpa using hR)
  have hDR : (0 : ℝ) < ⌊R⌋₊ := by exact_mod_cast hD
  have hQ : (⌊2 * R⌋₊ : ℝ) ≤ 2 * R := Nat.floor_le (by positivity)
  have hdiv : (N : ℝ) / ⌊R⌋₊ ≤ 2 * ((N : ℝ) / R) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hDR hR0]
    nlinarith [mul_le_mul_of_nonneg_left (radius_le_two_mul_floor hR) (Nat.cast_nonneg N)]
  have h := chen1973Lemma2_equationThree_complex_fixed c M N ⌊R⌋₊ ⌊2 * R⌋₊ hD
  simp only [one_div] at h
  refine h.trans ?_
  have hC := chen1973Lemma6_eq19SharpConstant_pos.le
  have hE : 0 ≤ ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2 := by positivity
  calc
    _ ≤ chen1973Lemma6Eq19SharpConstant * (2 * (R + (N : ℝ) / R)) *
        ∑ n ∈ Icc (M + 1) (M + N), ‖c n‖ ^ 2 := by gcongr; linarith
    _ = _ := by ring

private theorem wu760_sum_int_toNat_Icc {α : Type*} [AddCommMonoid α]
    (M N : ℕ) (F : ℕ → α) :
    (∑ z ∈ Icc (M : ℤ) (N : ℤ), F z.toNat) = ∑ n ∈ Icc M N, F n := by
  refine sum_bij (fun z _ => z.toNat) ?_ ?_ ?_ ?_
  · intro z hz
    simp only [mem_Icc] at hz ⊢
    omega
  · intro a ha b hb hab
    simp only [mem_Icc] at ha hb
    omega
  · intro n hn
    refine ⟨(n : ℤ), ?_, by simp⟩
    simpa using hn
  · intro z hz
    rfl

def polynomial (S : Finset ℕ) (c : ℕ → ℂ) {q : ℕ}
    (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  ∑ n ∈ S, c n * χ.1 (n : ZMod q) / (n : ℂ) ^ s

theorem polynomial_second_moment_energy (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
    (hS : S ⊆ Icc 1 N) {R : ℝ} (hR : 1 ≤ R) (s : ℂ) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter q, ‖polynomial S c χ s‖ ^ 2) ≤
      (2 * chen1973Lemma6Eq19SharpConstant) * (R + (N : ℝ) / R) *
        ∑ n ∈ S, ‖c n / (n : ℂ) ^ s‖ ^ 2 := by
  let b : ℕ → ℂ := fun n => if n ∈ S then c n / (n : ℂ) ^ s else 0
  have hamp (q : ℕ) (χ : PrimitiveCharacter q) :
      (∑ z ∈ Icc (1 : ℤ) N, b z.toNat * χ.1 (z : ZMod q)) =
        polynomial S c χ s := by
    calc
      _ = ∑ z ∈ Icc (1 : ℤ) N, b z.toNat * χ.1 (z.toNat : ZMod q) := by
        apply sum_congr rfl
        intro z hz
        have hz0 : 0 ≤ z := by have := (mem_Icc.mp hz).1; omega
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
      _ = ∑ n ∈ Icc 1 N, b n * χ.1 (n : ZMod q) := by
        simpa only [Nat.cast_one] using
          wu760_sum_int_toNat_Icc 1 N (fun n => b n * χ.1 (n : ZMod q))
      _ = ∑ n ∈ S, b n * χ.1 (n : ZMod q) := by
        exact (sum_subset hS (by intro n hn hnS; simp [b, hnS])).symm
      _ = _ := by
        apply sum_congr rfl
        intro n hn
        simp only [b, ite_eq_left hn]
        ring
  have henergy : (∑ z ∈ Icc (1 : ℤ) N, ‖b z.toNat‖ ^ 2) =
      ∑ n ∈ S, ‖c n / (n : ℂ) ^ s‖ ^ 2 := by
    have heq := wu760_sum_int_toNat_Icc 1 N (fun n => ‖b n‖ ^ 2)
    simp only [Nat.cast_one] at heq
    rw [heq]
    calc
      _ = ∑ n ∈ S, ‖b n‖ ^ 2 :=
        (sum_subset hS (by intro n hn hnS; simp [b, hnS])).symm
      _ = _ := by apply sum_congr rfl; intro n hn; simp only [b, ite_eq_left hn]
  have h := primitive_square_moment_real_cell (fun z => b z.toNat) 0 N hR
  simpa only [zero_add, hamp, henergy] using h

theorem polynomial_second_moment (S : Finset ℕ) (c : ℕ → ℂ) (N : ℕ)
    (hS : S ⊆ Icc 1 N) (hc : ∀ n ∈ S, ‖c n‖ ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter q, ‖polynomial S c χ s‖ ^ 2) ≤
      (2 * chen1973Lemma6Eq19SharpConstant) * (R + (N : ℝ) / R) *
        ∑ n ∈ S, (n : ℝ)⁻¹ := by
  refine (polynomial_second_moment_energy S c N hS hR s).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_)
      (by have := chen1973Lemma6_eq19SharpConstant_pos; positivity))
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp (hS hn)).1
  have hn0 : (0 : ℝ) < n := by linarith
  have hden : Real.sqrt n ≤ (n : ℝ) ^ s.re := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn1 hs
  have hnorm : ‖c n / (n : ℂ) ^ s‖ ≤ (Real.sqrt n)⁻¹ := by
    rw [norm_div, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hn0]
    calc
      _ ≤ 1 / (n : ℝ) ^ s.re :=
        div_le_div_of_nonneg_right (hc n hn) (Real.rpow_nonneg hn0.le _)
      _ ≤ 1 / Real.sqrt n :=
        one_div_le_one_div_of_le (Real.sqrt_pos.mpr hn0) hden
      _ = _ := one_div _
  calc
    ‖c n / (n : ℂ) ^ s‖ ^ 2 ≤ ((Real.sqrt n)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (n : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt hn0.le]

theorem harmonic_energy_le_log (S : Finset ℕ) (x : ℕ) (hS : S ⊆ Icc 1 x) :
    (∑ n ∈ S, (n : ℝ)⁻¹) ≤ 1 + Real.log x := by
  calc
    _ ≤ ∑ n ∈ Icc 1 x, (n : ℝ)⁻¹ := by
      apply sum_le_sum_of_subset_of_nonneg hS
      intro n _ _
      positivity
    _ ≤ _ := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log x

def shortMean (f : ℕ → ℂ) (m A₁ A₂ k : ℕ) (R : ℝ) (s : ℂ) : ℝ :=
  ∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
    ∑ χ : PrimitiveCharacter q,
      ‖panDyadicG f m A₁ A₂ k χ s * panShortF₁ m (shortCutoff R) χ s‖

private theorem wu760_sqrt_moments_le {U V C R N H L : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hR : 0 < R)
    (hN : 0 ≤ N) (hH : H ≤ R ^ 2) (hL : 0 ≤ L)
    (hUb : U ≤ 2 * C * (R + N / R) * L)
    (hVb : V ≤ 2 * C * (R + H / R) * L) :
    Real.sqrt U * Real.sqrt V ≤ 4 * C * Real.sqrt (R ^ 2 + N) * L := by
  have hHR : H / R ≤ R := (div_le_iff₀ hR).mpr (by nlinarith)
  have hVb' : V ≤ 4 * C * R * L := by
    calc
      V ≤ 2 * C * (R + H / R) * L := hVb
      _ ≤ 2 * C * (R + R) * L := by gcongr
      _ = _ := by ring
  have hprod : U * V ≤ 8 * C ^ 2 * (R ^ 2 + N) * L ^ 2 := by
    calc
      U * V ≤ (2 * C * (R + N / R) * L) * (4 * C * R * L) :=
        mul_le_mul hUb hVb' hV (by positivity)
      _ = _ := by field_simp; ring

  rw [← Real.sqrt_mul hU, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  calc
    U * V ≤ 8 * C ^ 2 * (R ^ 2 + N) * L ^ 2 := hprod
    _ ≤ 16 * C ^ 2 * (R ^ 2 + N) * L ^ 2 := by gcongr; norm_num
    _ = (4 * C * Real.sqrt (R ^ 2 + N) * L) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ R ^ 2 + N)]
      ring

theorem polynomial_product_mean_le (S T : Finset ℕ) (c d : ℕ → ℂ)
    (N H x : ℕ) (hS : S ⊆ Icc 1 N) (hT : T ⊆ Icc 1 H)
    (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) (hd : ∀ n ∈ T, ‖d n‖ ≤ 1)
    (hNx : N ≤ x) (hHx : H ≤ x) (hx : 1 ≤ x)
    {R : ℝ} (hR : 1 ≤ R) (hH : (H : ℝ) ≤ R ^ 2)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter q, ‖polynomial S c χ s * polynomial T d χ s‖) ≤
      (4 * chen1973Lemma6Eq19SharpConstant) *
        Real.sqrt (R ^ 2 + N) * (1 + Real.log x) := by
  have hlog : 0 ≤ 1 + Real.log x := by
    have : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast hx)
    linarith
  have hSx : S ⊆ Icc 1 x := hS.trans (Icc_subset_Icc le_rfl hNx)
  have hTx : T ⊆ Icc 1 x := hT.trans (Icc_subset_Icc le_rfl hHx)
  have hC := chen1973Lemma6_eq19SharpConstant_pos.le
  have hU := (polynomial_second_moment S c N hS hc hR s hs).trans
    (mul_le_mul_of_nonneg_left (harmonic_energy_le_log S x hSx)
      (by positivity))
  have hV := (polynomial_second_moment T d H hT hd hR s hs).trans
    (mul_le_mul_of_nonneg_left (harmonic_energy_le_log T x hTx)
      (by positivity))
  exact (weighted_product_mean_le (conductorCell R) _ _).trans
    (wu760_sqrt_moments_le (by positivity) (by positivity) hC (by linarith)
      (Nat.cast_nonneg N) hH hlog hU hV)

theorem shortMean_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (m A₁ A₂ k x : ℕ) (hAx : A₂ ≤ x) (hx : 1 ≤ x)
    {R : ℝ} (hR : 1 ≤ R) (hHx : shortCutoff R ≤ x)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    shortMean f m A₁ A₂ k R s ≤ (4 * chen1973Lemma6Eq19SharpConstant) *
      Real.sqrt (R ^ 2 + min (2 ^ (k + 1) * A₁) A₂) * (1 + Real.log x) := by
  let N := min (2 ^ (k + 1) * A₁) A₂
  have hS : Ioc (2 ^ k * A₁) N ⊆ Icc 1 N := by
    intro n hn
    simp only [mem_Ioc, mem_Icc] at hn ⊢
    omega
  exact polynomial_product_mean_le
    (Ioc (2 ^ k * A₁) N) (Icc 1 (shortCutoff R))
    (panSourceG f m) (panSourceD m) N (shortCutoff R) x hS (fun _ h => h)
    (fun n _ => panSourceG_norm_le f hf m n) (fun n _ => panSourceD_norm_le m n)
    ((min_le_right _ _).trans hAx) hHx hx hR (shortCutoff_le_square R) s hs

theorem shortMean_le_log_scale (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (m A₁ A₂ k x : ℕ) {B R : ℝ} (hB : 0 ≤ B) (hx : 1 ≤ Real.log x)
    (hR : 1 ≤ R) (hRD : R ≤ upperConductor x B)
    (hA : (A₂ : ℝ) ≤ upperConductor x B ^ 2)
    (s : ℂ) (hs : 1 / 2 ≤ s.re) :
    shortMean f m A₁ A₂ k R s ≤
      (16 * chen1973Lemma6Eq19SharpConstant) *
        Real.sqrt x * Real.log x ^ (1 - B) := by
  have hxpos : (0 : ℝ) < x := by
    by_contra h
    have hz : x = 0 := by exact_mod_cast le_antisymm (le_of_not_gt h) (Nat.cast_nonneg x)
    norm_num [hz] at hx
  have hxnat : 1 ≤ x := by exact_mod_cast hxpos
  have hD : 0 ≤ upperConductor x B := by
    unfold upperConductor lowConductor
    positivity
  have hDs := upperConductor_le_sqrt hx hB
  have hAx : A₂ ≤ x := by
    have h : (A₂ : ℝ) ≤ x := by nlinarith [Real.sq_sqrt hxpos.le]
    exact_mod_cast h
  have hH := shortCutoff_le_x hx hB (by linarith) hRD
  have hN : ((min (2 ^ (k + 1) * A₁) A₂ : ℕ) : ℝ) ≤
      upperConductor x B ^ 2 := by
    have hle : ((min (2 ^ (k + 1) * A₁) A₂ : ℕ) : ℝ) ≤ A₂ := by
      exact_mod_cast min_le_right (2 ^ (k + 1) * A₁) A₂
    exact hle.trans hA
  have hsqrt : Real.sqrt (R ^ 2 + (min (2 ^ (k + 1) * A₁) A₂ : ℕ)) ≤
      2 * upperConductor x B := by
    have he := Real.sq_sqrt
      (by positivity : 0 ≤ R ^ 2 + (min (2 ^ (k + 1) * A₁) A₂ : ℕ))
    nlinarith [sq_nonneg (upperConductor x B - R)]
  have hC := chen1973Lemma6_eq19SharpConstant_pos.le
  have hlog : 0 < Real.log x := by linarith
  have hscale : upperConductor x B * Real.log x =
      Real.sqrt x * Real.log x ^ (1 - B) := by
    rw [Real.rpow_sub hlog, Real.rpow_one]
    unfold upperConductor lowConductor
    ring
  calc
    _ ≤ (4 * chen1973Lemma6Eq19SharpConstant) *
        Real.sqrt (R ^ 2 + (min (2 ^ (k + 1) * A₁) A₂ : ℕ)) *
        (1 + Real.log x) := shortMean_le f hf m A₁ A₂ k x hAx hxnat hR hH s hs
    _ ≤ (4 * chen1973Lemma6Eq19SharpConstant) *
        (2 * upperConductor x B) * (2 * Real.log x) := by gcongr; linarith
    _ = (16 * chen1973Lemma6Eq19SharpConstant) *
        (upperConductor x B * Real.log x) := by ring
    _ = _ := by rw [hscale]; ring

theorem eventually_power_le_upperConductor_square (B ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) ^ (1 - ε) ≤ upperConductor x B ^ 2 := by
  have he := (isLittleO_log_rpow_rpow_atTop (2 * B) hε).bound
    (by norm_num : (0 : ℝ) < 1)
  have hen := tendsto_natCast_atTop_atTop.eventually he
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [hen, hlog, eventually_ge_atTop (1 : ℕ)] with x hx hl hx1
  have hx0 : (0 : ℝ) < x := by exact_mod_cast hx1
  have hl0 : 0 < Real.log x := by linarith
  have hpow : Real.log x ^ (2 * B) ≤ (x : ℝ) ^ ε := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hl0.le _),
      abs_of_nonneg (Real.rpow_nonneg hx0.le _), one_mul] using hx
  have hlow : lowConductor x B ^ 2 = Real.log x ^ (2 * B) := by
    rw [lowConductor, ← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
    congr 1
    ring
  rw [upperConductor_square, le_div_iff₀ (by
    unfold lowConductor
    positivity : 0 < lowConductor x B ^ 2), hlow]
  calc
    _ ≤ (x : ℝ) ^ (1 - ε) * (x : ℝ) ^ ε := by gcongr
    _ = (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num

theorem chosen_short_mean_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ B ε : ℝ, 0 ≤ B → 0 < ε →
      ∃ X₀ : ℕ, ∀ x : ℕ, X₀ ≤ x →
      ∀ (j m A₁ A₂ k : ℕ) (f : ℕ → ℂ) (s : ℂ),
      conductorRadius x B j ≤ upperConductor x B →
      (A₂ : ℝ) ≤ (x : ℝ) ^ (1 - ε) →
      (∀ n, ‖f n‖ ≤ 1) → 1 / 2 ≤ s.re →
      shortMean f m A₁ A₂ k (conductorRadius x B j) s ≤
        C * Real.sqrt x * Real.log x ^ (1 - B) := by
  refine ⟨16 * chen1973Lemma6Eq19SharpConstant,
    mul_pos (by norm_num) chen1973Lemma6_eq19SharpConstant_pos, ?_⟩
  intro B ε hB hε
  have hlog : ∀ᶠ x : ℕ in atTop, 1 ≤ Real.log (x : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ))
  obtain ⟨X₀, hX⟩ := eventually_atTop.mp
    (hlog.and (eventually_power_le_upperConductor_square B ε hε))
  refine ⟨X₀, ?_⟩
  intro x hx j m A₁ A₂ k f s hRD hA hf hs
  exact shortMean_le_log_scale f hf m A₁ A₂ k x hB (hX x hx).1
    (conductorRadius_ge_one j (hX x hx).1 hB) hRD (hA.trans (hX x hx).2) s hs

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerLong

noncomputable section

open Classical Complex Finset Filter

open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

theorem polynomial_dyadic_second_moment (S : Finset ℕ) (c : ℕ → ℂ)
    (L : ℕ) (hL : 0 < L) (hS : S ⊆ Ioc L (2 * L))
    (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) {R : ℝ} (hR : 1 ≤ R)
    (s : ℂ) (hs : 1 ≤ s.re) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter q, ‖polynomial S c χ s‖ ^ 2) ≤
      (2 * chen1973Lemma6Eq19SharpConstant) * (R / L + 2 / R) := by
  have hS' : S ⊆ Icc 1 (2 * L) := by
    intro n hn
    have := mem_Ioc.mp (hS hn)
    exact mem_Icc.mpr ⟨by omega, this.2⟩
  have hE : (∑ n ∈ S, ‖c n / (n : ℂ) ^ s‖ ^ 2) ≤ (L : ℝ)⁻¹ := by
    calc
      _ ≤ ∑ n ∈ S, ((n : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum
        intro n hn
        have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (mem_Icc.mp (hS' hn)).1
        have hn0 : (0 : ℝ) < n := by linarith
        have hden : (n : ℝ) ≤ (n : ℝ) ^ s.re := by
          simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le hn1 hs
        have hnorm : ‖c n / (n : ℂ) ^ s‖ ≤ (n : ℝ)⁻¹ := by
          rw [norm_div, show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
            Complex.norm_cpow_eq_rpow_re_of_pos hn0]
          exact (div_le_div_of_nonneg_right (hc n hn)
            (Real.rpow_nonneg hn0.le _)).trans
              (by simpa only [one_div] using one_div_le_one_div_of_le hn0 hden)
        simpa only [inv_pow] using pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ ≤ ∑ n ∈ Ioc L (2 * L), ((n : ℝ) ^ 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg hS
        intro n _ _
        positivity
      _ ≤ (L : ℝ)⁻¹ - ((2 * L : ℕ) : ℝ)⁻¹ :=
        sum_Ioc_inv_sq_le_sub hL.ne' (by omega)
      _ ≤ _ := sub_le_self _ (by positivity)
  have hC := chen1973Lemma6_eq19SharpConstant_pos.le
  refine (polynomial_second_moment_energy S c (2 * L) hS' hR s).trans ?_
  calc
    _ ≤ (2 * chen1973Lemma6Eq19SharpConstant) *
        (R + ((2 * L : ℕ) : ℝ) / R) * (L : ℝ)⁻¹ := by gcongr
    _ = _ := by
      have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
      have hR0 : R ≠ 0 := by linarith
      push_cast
      field_simp

private theorem wu762_sqrt_long_moments_le {U V C R A H : ℝ}
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hC : 0 ≤ C) (hR : 0 < R)
    (hA : 0 < A) (hH : 0 < H) (hHR : H ≤ R ^ 2) (hRH : R ^ 2 ≤ 2 * H)
    (hUb : U ≤ 2 * C * (R / A + 2 / R))
    (hVb : V ≤ 2 * C * (R / H + 2 / R)) :
    Real.sqrt U * Real.sqrt V ≤ 8 * C * Real.sqrt (1 / A + 1 / H) := by
  have hRH' : R / H ≤ 2 / R := (div_le_div_iff₀ hH hR).mpr (by nlinarith)
  have hVb' : V ≤ 8 * C / R := by
    calc
      V ≤ 2 * C * (R / H + 2 / R) := hVb
      _ ≤ 2 * C * (2 / R + 2 / R) := by gcongr
      _ = _ := by ring
  have hinv : 1 / R ^ 2 ≤ 1 / H :=
    one_div_le_one_div_of_le hH hHR
  have hprod : U * V ≤ 32 * C ^ 2 * (1 / A + 1 / H) := by
    calc
      U * V ≤ (2 * C * (R / A + 2 / R)) * (8 * C / R) :=
        mul_le_mul hUb hVb' hV (by positivity)
      _ = 16 * C ^ 2 * (1 / A + 2 * (1 / R ^ 2)) := by field_simp; ring
      _ ≤ 16 * C ^ 2 * (1 / A + 2 * (1 / H)) := by gcongr
      _ ≤ 32 * C ^ 2 * (1 / A + 1 / H) := by
        have : 0 ≤ C ^ 2 * (1 / A) := by positivity
        nlinarith
  have hlhs : (Real.sqrt U * Real.sqrt V) ^ 2 = U * V := by
    rw [mul_pow, Real.sq_sqrt hU, Real.sq_sqrt hV]
  have hrhs : (8 * C * Real.sqrt (1 / A + 1 / H)) ^ 2 =
      64 * C ^ 2 * (1 / A + 1 / H) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hpos : 0 ≤ 8 * C * Real.sqrt (1 / A + 1 / H) := by positivity
  have hnonneg : 0 ≤ C ^ 2 * (1 / A + 1 / H) := by positivity
  nlinarith

theorem long_block_mean_le (S T : Finset ℕ) (c d : ℕ → ℂ)
    (A L V : ℕ) (hA : 0 < A) (hAL : A ≤ L)
    (hS : S ⊆ Ioc L (2 * L)) (hT : T ⊆ Ioc V (2 * V))
    (hc : ∀ n ∈ S, ‖c n‖ ≤ 1) (hd : ∀ n ∈ T, ‖d n‖ ≤ 1)
    {R : ℝ} (hR : 1 ≤ R) (hHV : shortCutoff R ≤ V)
    (s : ℂ) (hs : 1 ≤ s.re) :
    (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
      ∑ χ : PrimitiveCharacter q, ‖polynomial S c χ s * polynomial T d χ s‖) ≤
      (8 * chen1973Lemma6Eq19SharpConstant) *
        Real.sqrt (1 / (A : ℝ) + 1 / (shortCutoff R : ℝ)) := by
  have hH := shortCutoff_pos hR
  have hL : 0 < L := hA.trans_le hAL
  have hV : 0 < V := hH.trans hHV
  have hAR : (0 : ℝ) < A := by exact_mod_cast hA
  have hHR : (0 : ℝ) < shortCutoff R := by exact_mod_cast hH
  have hC := chen1973Lemma6_eq19SharpConstant_pos.le
  have hU := (polynomial_dyadic_second_moment S c L hL hS hc hR s hs).trans
    (show (2 * chen1973Lemma6Eq19SharpConstant) * (R / L + 2 / R) ≤
      (2 * chen1973Lemma6Eq19SharpConstant) * (R / A + 2 / R) by gcongr)
  have hW := (polynomial_dyadic_second_moment T d V hV hT hd hR s hs).trans
    (show (2 * chen1973Lemma6Eq19SharpConstant) * (R / V + 2 / R) ≤
      (2 * chen1973Lemma6Eq19SharpConstant) *
        (R / (shortCutoff R : ℝ) + 2 / R) by gcongr)
  exact (weighted_product_mean_le (conductorCell R) _ _).trans
    (wu762_sqrt_long_moments_le (by positivity) (by positivity) hC (by linarith)
      hAR hHR (shortCutoff_le_square R) (square_le_two_mul_shortCutoff hR) hU hW)

def longF₂ {q : ℕ} (m H : ℕ) (T : ℝ) (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  polynomial (Ioc H ⌊T⌋₊) (panSourceD m) χ s

def longMean (f : ℕ → ℂ) (m A₁ A₂ k : ℕ) (R T : ℝ) (s : ℂ) : ℝ :=
  ∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
    ∑ χ : PrimitiveCharacter q,
      ‖panDyadicG f m A₁ A₂ k χ s * longF₂ m (shortCutoff R) T χ s‖

theorem polynomial_eq_sum_dyadic (c : ℕ → ℂ) (H K : ℕ) (hH : 0 < H)
    {q : ℕ} (χ : PrimitiveCharacter q) (s : ℂ) :
    polynomial (Ioc H K) c χ s =
      ∑ r ∈ range (panDyadicDepth H K), polynomial (panDyadicCell H K r) c χ s := by
  unfold polynomial
  rw [← panDyadicCells_cover H K hH, sum_biUnion (panDyadicCells_pairwise H K hH)]

theorem longMean_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (m A₁ A₂ k : ℕ) (hA : 0 < A₁) {R : ℝ} (hR : 1 ≤ R)
    (T : ℝ) (s : ℂ) (hs : 1 ≤ s.re) :
    longMean f m A₁ A₂ k R T s ≤
      (panDyadicDepth (shortCutoff R) ⌊T⌋₊ : ℝ) *
        ((8 * chen1973Lemma6Eq19SharpConstant) *
          Real.sqrt (1 / (A₁ : ℝ) + 1 / (shortCutoff R : ℝ))) := by
  let H := shortCutoff R
  let L := 2 ^ k * A₁
  let S := Ioc L (min (2 ^ (k + 1) * A₁) A₂)
  let J := range (panDyadicDepth H ⌊T⌋₊)
  have hH : 0 < H := shortCutoff_pos hR
  have hAL : A₁ ≤ L :=
    Nat.le_mul_of_pos_left A₁ (pow_pos (by norm_num) k)
  have hS : S ⊆ Ioc L (2 * L) := by
    intro n hn
    rcases mem_Ioc.mp hn with ⟨hnL, hnU⟩
    apply mem_Ioc.mpr ⟨hnL, ?_⟩
    have : n ≤ 2 ^ (k + 1) * A₁ := hnU.trans (min_le_left _ _)
    dsimp [L]
    rw [pow_succ] at this
    nlinarith
  have hblock (r : ℕ) :
      (∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
        ∑ χ : PrimitiveCharacter q,
          ‖panDyadicG f m A₁ A₂ k χ s *
            polynomial (panDyadicCell H ⌊T⌋₊ r) (panSourceD m) χ s‖) ≤
      (8 * chen1973Lemma6Eq19SharpConstant) *
        Real.sqrt (1 / (A₁ : ℝ) + 1 / (H : ℝ)) := by
    have hV : H ≤ H * 2 ^ r :=
      Nat.le_mul_of_pos_right H (pow_pos (by norm_num) r)
    have hT : panDyadicCell H ⌊T⌋₊ r ⊆ Ioc (H * 2 ^ r) (2 * (H * 2 ^ r)) := by
      intro n hn
      rcases mem_Ioc.mp hn with ⟨hl, hu⟩
      exact mem_Ioc.mpr ⟨hl, hu.trans (min_le_left _ _)⟩
    exact long_block_mean_le S (panDyadicCell H ⌊T⌋₊ r)
      (panSourceG f m) (panSourceD m) A₁ L (H * 2 ^ r) hA hAL hS hT
      (fun n _ => panSourceG_norm_le f hf m n) (fun n _ => panSourceD_norm_le m n)
      hR hV s hs
  calc
    _ ≤ ∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
        ∑ χ : PrimitiveCharacter q, ∑ r ∈ J,
          ‖panDyadicG f m A₁ A₂ k χ s *
            polynomial (panDyadicCell H ⌊T⌋₊ r) (panSourceD m) χ s‖ := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro χ hχ
      change ‖panDyadicG f m A₁ A₂ k χ s *
        polynomial (Ioc H ⌊T⌋₊) (panSourceD m) χ s‖ ≤ _
      rw [polynomial_eq_sum_dyadic _ _ _ hH, mul_sum]
      exact norm_sum_le _ _
    _ = ∑ r ∈ J, ∑ q ∈ conductorCell R, (q.totient : ℝ)⁻¹ *
        ∑ χ : PrimitiveCharacter q,
          ‖panDyadicG f m A₁ A₂ k χ s *
            polynomial (panDyadicCell H ⌊T⌋₊ r) (panSourceD m) χ s‖ := by
      simp_rw [sum_comm (s := univ) (t := J), mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _r ∈ J, (8 * chen1973Lemma6Eq19SharpConstant) *
        Real.sqrt (1 / (A₁ : ℝ) + 1 / (H : ℝ)) := sum_le_sum fun r _ => hblock r
    _ = _ := by simp [J, H, mul_comm]

theorem depth_at_source_height_le (H x : ℕ) (hx : 1 ≤ Real.log x) :
    (panDyadicDepth H ⌊panSourceHeight x⌋₊ : ℝ) ≤
      (1 + 2 / Real.log 2) * (Real.log x) ^ 2 := by
  have hT : 1 ≤ panSourceHeight x := by
    unfold panSourceHeight
    exact Real.one_le_exp (by positivity)
  have hK : 0 < ⌊panSourceHeight x⌋₊ := Nat.floor_pos.mpr hT
  have hKR : (0 : ℝ) < ⌊panSourceHeight x⌋₊ := by exact_mod_cast hK
  have hlog : Real.log (⌊panSourceHeight x⌋₊ : ℝ) ≤ 2 * (Real.log x) ^ 2 := by
    have h := Real.log_le_log hKR (Nat.floor_le (by linarith : 0 ≤ panSourceHeight x))
    simpa only [panSourceHeight, Real.log_exp] using h
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : (Nat.log 2 (⌊panSourceHeight x⌋₊ / H) : ℝ) ≤
      Real.log (⌊panSourceHeight x⌋₊ : ℝ) / Real.log 2 := by
    calc
      _ ≤ (Nat.log 2 ⌊panSourceHeight x⌋₊ : ℝ) := by
        exact_mod_cast Nat.log_mono_right (Nat.div_le_self ⌊panSourceHeight x⌋₊ H)
      _ ≤ _ := by simpa [Real.logb] using Real.natLog_le_logb ⌊panSourceHeight x⌋₊ 2
  have hn' := hn.trans (div_le_div_of_nonneg_right hlog hln2.le)
  unfold panDyadicDepth
  push_cast
  have hsq : 1 ≤ (Real.log x) ^ 2 := by nlinarith
  calc
    _ ≤ 2 * (Real.log x) ^ 2 / Real.log 2 + (Real.log x) ^ 2 := by
      exact add_le_add hn' hsq
    _ = _ := by ring

theorem longMean_at_source_height_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1)
    (m A₁ A₂ k x : ℕ) (hA : 0 < A₁) (hx : 1 ≤ Real.log x)
    {R : ℝ} (hR : 1 ≤ R) (s : ℂ) (hs : 1 ≤ s.re) :
    longMean f m A₁ A₂ k R (panSourceHeight x) s ≤
      (8 * chen1973Lemma6Eq19SharpConstant * (1 + 2 / Real.log 2)) *
        (Real.log x) ^ 2 *
          Real.sqrt (1 / (A₁ : ℝ) + 1 / (shortCutoff R : ℝ)) := by
  have hC := chen1973Lemma6_eq19SharpConstant_pos.le
  calc
    _ ≤ (panDyadicDepth (shortCutoff R) ⌊panSourceHeight x⌋₊ : ℝ) *
        ((8 * chen1973Lemma6Eq19SharpConstant) *
          Real.sqrt (1 / (A₁ : ℝ) + 1 / (shortCutoff R : ℝ))) :=
      longMean_le f hf m A₁ A₂ k hA hR _ s hs
    _ ≤ ((1 + 2 / Real.log 2) * (Real.log x) ^ 2) *
        ((8 * chen1973Lemma6Eq19SharpConstant) *
          Real.sqrt (1 / (A₁ : ℝ) + 1 / (shortCutoff R : ℝ))) := by
      gcongr
      exact depth_at_source_height_le _ x hx
    _ = _ := by ring

theorem source_reciprocal_scale_le (x y A₁ j : ℕ) {B : ℝ}
    (hB : 0 ≤ B) (hy : 1 ≤ Real.log y) (hyx : y ≤ x)
    (hA : Real.log y ^ (2 * B) ≤ A₁) :
    Real.sqrt (1 / (A₁ : ℝ) +
      1 / (shortCutoff (conductorRadius x B j) : ℝ)) ≤
        2 / Real.log y ^ B := by
  have hypos : (0 : ℝ) < y := by
    by_contra h
    have hz : y = 0 := by exact_mod_cast le_antisymm (le_of_not_gt h) (Nat.cast_nonneg y)
    norm_num [hz] at hy
  have hlogs : Real.log (y : ℝ) ≤ Real.log x :=
    Real.log_le_log hypos (by exact_mod_cast hyx)
  have hx : 1 ≤ Real.log x := hy.trans hlogs
  have hly : 0 < Real.log y := by linarith
  have hpow : (Real.log y ^ B) ^ 2 = Real.log y ^ (2 * B) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hly.le]
    congr 1
    ring
  let R := conductorRadius x B j
  let H := shortCutoff R
  let D := Real.log y ^ B
  have hD : 0 < D := Real.rpow_pos_of_pos hly B
  have hR : 1 ≤ R := conductorRadius_ge_one j hx hB
  have hDR : D ≤ R := by
    have hmono : Real.log y ^ B ≤ Real.log x ^ B :=
      Real.rpow_le_rpow hly.le hlogs hB
    have hp : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have hp0 : 0 ≤ Real.log x ^ B := Real.rpow_nonneg (by linarith) _
    calc
      D ≤ Real.log x ^ B := hmono
      _ ≤ 2 ^ j * Real.log x ^ B := le_mul_of_one_le_left hp0 hp
      _ = R := rfl
  have hH : (0 : ℝ) < H := by exact_mod_cast shortCutoff_pos hR
  have hDH : D ^ 2 ≤ 2 * (H : ℝ) := by
    calc
      D ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hD.le hDR 2
      _ ≤ 2 * (H : ℝ) := square_le_two_mul_shortCutoff hR
  have hDA : D ^ 2 ≤ (A₁ : ℝ) := by simpa only [D, hpow] using hA
  have hApos : (0 : ℝ) < A₁ := lt_of_lt_of_le (sq_pos_of_pos hD) hDA
  have hAi : 1 / (A₁ : ℝ) ≤ 1 / D ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hD) hDA
  have hHi : 1 / (H : ℝ) ≤ 2 / D ^ 2 := by
    rw [div_le_div_iff₀ hH (sq_pos_of_pos hD)]
    simpa only [one_mul] using hDH
  have hsq := Real.sq_sqrt (by positivity : 0 ≤ 1 / (A₁ : ℝ) + 1 / (H : ℝ))
  have hrhs : (2 / D) ^ 2 = 4 / D ^ 2 := by ring
  have hnonneg : 0 ≤ 2 / D := by positivity
  change Real.sqrt (1 / (A₁ : ℝ) + 1 / (H : ℝ)) ≤ 2 / D
  simp only [div_eq_mul_inv] at hAi hHi hsq hrhs hnonneg ⊢
  nlinarith [inv_pos.mpr (sq_pos_of_pos hD)]

theorem chosen_long_mean_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : ℝ) (x y j m A₁ A₂ k : ℕ)
      (f : ℕ → ℂ) (s : ℂ),
      0 ≤ B → 1 ≤ Real.log y → y ≤ x →
      Real.log y ^ (2 * B) ≤ A₁ →
      (∀ n, ‖f n‖ ≤ 1) → 1 ≤ s.re →
      longMean f m A₁ A₂ k (conductorRadius x B j) (panSourceHeight x) s ≤
        C * (Real.log x) ^ 2 / Real.log y ^ B := by
  have hK := chen1973Lemma6_eq19SharpConstant_pos
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨16 * chen1973Lemma6Eq19SharpConstant * (1 + 2 / Real.log 2),
    by positivity, ?_⟩
  intro B x y j m A₁ A₂ k f s hB hy hyx hA hf hs
  have hypos : (0 : ℝ) < y := by
    by_contra h
    have hz : y = 0 := by exact_mod_cast le_antisymm (le_of_not_gt h) (Nat.cast_nonneg y)
    norm_num [hz] at hy
  have hx : 1 ≤ Real.log x := hy.trans
    (Real.log_le_log hypos (by exact_mod_cast hyx))
  have hApos : 0 < A₁ := by
    have : (0 : ℝ) < A₁ := lt_of_lt_of_le
      (Real.rpow_pos_of_pos (by linarith) _) hA
    exact_mod_cast this
  calc
    _ ≤ (8 * chen1973Lemma6Eq19SharpConstant * (1 + 2 / Real.log 2)) *
        (Real.log x) ^ 2 *
          Real.sqrt (1 / (A₁ : ℝ) +
            1 / (shortCutoff (conductorRadius x B j) : ℝ)) :=
      longMean_at_source_height_le f hf m A₁ A₂ k x hApos hx
        (conductorRadius_ge_one j hx hB) s hs
    _ ≤ (8 * chen1973Lemma6Eq19SharpConstant * (1 + 2 / Real.log 2)) *
        (Real.log x) ^ 2 * (2 / Real.log y ^ B) := by
      gcongr
      exact source_reciprocal_scale_le x y A₁ j hB hy hyx hA
    _ = _ := by ring

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerVerticalIntegral

noncomputable section

open Classical Complex Finset MeasureTheory

open MathlibNt.SieveTheory.LiuWeight

open scoped BigOperators Interval

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

private theorem wu765_continuous_vertical_line (σ : ℝ) :
    Continuous (liuPanPerronLine σ) := by
  unfold liuPanPerronLine
  fun_prop

private theorem wu765_vertical_line_ne_zero {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    liuPanPerronLine σ t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp [liuPanPerronLine] at this
  linarith

private theorem wu765_continuous_vertical_reciprocal {σ : ℝ} (hσ : 1 / 2 ≤ σ) :
    Continuous (fun t => 1 / ‖liuPanPerronLine σ t‖) :=
  continuous_const.div (wu765_continuous_vertical_line σ).norm
    (fun t => norm_ne_zero_iff.mpr (wu765_vertical_line_ne_zero hσ t))

theorem vertical_reciprocal_le {σ : ℝ} (hσ : 1 / 2 ≤ σ) (t : ℝ) :
    1 / ‖liuPanPerronLine σ t‖ ≤ 3 / (1 + |t|) := by
  have hre : σ ≤ ‖liuPanPerronLine σ t‖ := by
    simpa [liuPanPerronLine] using Complex.re_le_norm (liuPanPerronLine σ t)
  have him : |t| ≤ ‖liuPanPerronLine σ t‖ := by
    simpa [liuPanPerronLine] using Complex.abs_im_le_norm (liuPanPerronLine σ t)
  apply (div_le_div_iff₀ (norm_pos_iff.mpr (wu765_vertical_line_ne_zero hσ t))
    (by positivity : 0 < 1 + |t|)).mpr
  nlinarith

private theorem wu765_continuous_vertical_log_weight :
    Continuous (fun t : ℝ => 1 / (1 + |t|)) := by
  have hden : Continuous (fun t : ℝ => 1 + |t|) := continuous_const.add continuous_abs
  exact continuous_const.div hden fun t =>
    (add_pos_of_pos_of_nonneg zero_lt_one (abs_nonneg t)).ne'

theorem integral_vertical_log_weight {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in -T..T, 1 / (1 + |t|)) = 2 * Real.log (1 + T) := by
  let f : ℝ → ℝ := fun t => 1 / (1 + |t|)
  have hc : Continuous f := wu765_continuous_vertical_log_weight
  have hi (a b : ℝ) : IntervalIntegrable f volume a b := hc.intervalIntegrable a b
  have hpos : (∫ t in 0..T, f t) = Real.log (1 + T) := by
    calc
      _ = ∫ t in 0..T, 1 / (t + 1) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hT] at ht
        simp [f, abs_of_nonneg ht.1, add_comm]
      _ = ∫ t in (0 + 1 : ℝ)..(T + 1), 1 / t :=
        intervalIntegral.integral_comp_add_right (fun t : ℝ => 1 / t) 1
      _ = _ := by
        rw [integral_one_div_of_pos (by norm_num) (by linarith)]
        simp [add_comm]
  have hneg : (∫ t in -T..0, f t) = ∫ t in 0..T, f t := by
    simpa [f] using
      (intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := T)).symm
  change (∫ t in -T..T, f t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-T) 0) (hi 0 T),
    hneg, hpos]
  ring

theorem vertical_reciprocal_integral_le {σ T : ℝ}
    (hσ : 1 / 2 ≤ σ) (hT : 0 ≤ T) :
    (∫ t in -T..T, 1 / ‖liuPanPerronLine σ t‖) ≤ 6 * Real.log (1 + T) := by
  have hc : Continuous (fun t : ℝ => 3 * (1 / (1 + |t|))) :=
    continuous_const.mul wu765_continuous_vertical_log_weight
  calc
    _ ≤ ∫ t in -T..T, 3 * (1 / (1 + |t|)) := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((wu765_continuous_vertical_reciprocal hσ).intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro t _
      simpa only [mul_one_div] using vertical_reciprocal_le hσ t
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_vertical_log_weight hT]
      ring

theorem primitive_integral_mean_le (S : Finset ℕ)
    (G : (q : ℕ) → PrimitiveCharacter q → ℝ → ℂ)
    {σ Y T M : ℝ} (hσ : 1 / 2 ≤ σ) (hY : 0 < Y) (hT : 0 ≤ T)
    (hM : 0 ≤ M) (hG : ∀ q ∈ S, ∀ χ, Continuous (G q χ))
    (hmean : ∀ t ∈ Set.Icc (-T) T,
      (∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q, ‖G q χ t‖) ≤ M) :
    (∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, G q χ t * (Y : ℂ) ^ (liuPanPerronLine σ t) /
          liuPanPerronLine σ t‖) ≤
      6 * Y ^ σ * M * Real.log (1 + T) := by
  let K : ℝ → ℝ := fun t => Y ^ σ / ‖liuPanPerronLine σ t‖
  let f : (q : ℕ) → PrimitiveCharacter q → ℝ → ℝ :=
    fun q χ t => K t * ‖G q χ t‖
  have hK : Continuous K :=
    continuous_const.div (wu765_continuous_vertical_line σ).norm
      (fun t => norm_ne_zero_iff.mpr (wu765_vertical_line_ne_zero hσ t))
  have hf (q : ℕ) (hq : q ∈ S) (χ : PrimitiveCharacter q) : Continuous (f q χ) :=
    hK.mul (hG q hq χ).norm
  have hfi (q : ℕ) (hq : q ∈ S) (χ : PrimitiveCharacter q) :
      IntervalIntegrable (f q χ) volume (-T) T := (hf q hq χ).intervalIntegrable _ _
  have hnorm : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹‖ ≤ 1 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    apply (inv_le_one₀ (by positivity)).mpr
    have := Real.pi_gt_three
    linarith
  have hsegment : -T ≤ T := by linarith only [hT]

  have hintegrand_norm (q : ℕ) (χ : PrimitiveCharacter q) (t : ℝ) :
      ‖G q χ t * (Y : ℂ) ^ (liuPanPerronLine σ t) /
        liuPanPerronLine σ t‖ = f q χ t := by
    have hline_re : (liuPanPerronLine σ t).re = σ := by simp [liuPanPerronLine]
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, hline_re]
    dsimp [f, K]
    ring
  have hpiece (q : ℕ) (χ : PrimitiveCharacter q) :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in -T..T, G q χ t * (Y : ℂ) ^ (liuPanPerronLine σ t) /
          liuPanPerronLine σ t‖ ≤ ∫ t in -T..T, f q χ t := by
    rw [norm_mul]
    calc
      _ ≤ ‖∫ t in -T..T, G q χ t * (Y : ℂ) ^ (liuPanPerronLine σ t) /
          liuPanPerronLine σ t‖ :=
        mul_le_of_le_one_left (norm_nonneg _) hnorm
      _ ≤ ∫ t in -T..T, ‖G q χ t * (Y : ℂ) ^ (liuPanPerronLine σ t) /
          liuPanPerronLine σ t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hsegment
      _ = _ := intervalIntegral.integral_congr (fun t _ => hintegrand_norm q χ t)
  have hsumc (q : ℕ) (hq : q ∈ S) :
      Continuous (fun t => ∑ χ : PrimitiveCharacter q, f q χ t) := by
    fun_prop
  have htotalc : Continuous
      (fun t => ∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q, f q χ t) := by
    apply continuous_finsetSum
    intro q hq
    exact continuous_const.mul (hsumc q hq)
  calc
    _ ≤ ∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q,
        ∫ t in -T..T, f q χ t := by
      apply sum_le_sum
      intro q hq
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun χ _ => hpiece q χ
    _ = ∫ t in -T..T,
        ∑ q ∈ S, (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q, f q χ t := by
      rw [intervalIntegral.integral_finsetSum
        (f := fun q t => (q.totient : ℝ)⁻¹ * ∑ χ : PrimitiveCharacter q, f q χ t)
        (fun q hq => (continuous_const.mul (hsumc q hq)).intervalIntegrable _ _)]
      apply sum_congr rfl
      intro q hq
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_finsetSum (fun χ _ => hfi q hq χ)]
    _ ≤ ∫ t in -T..T, K t * M := by
      apply intervalIntegral.integral_mono_on hsegment
        (htotalc.intervalIntegrable _ _) ((hK.mul continuous_const).intervalIntegrable _ _)
      intro t ht
      calc
        _ = K t * (∑ q ∈ S, (q.totient : ℝ)⁻¹ *
            ∑ χ : PrimitiveCharacter q, ‖G q χ t‖) := by
          simp only [f, mul_sum, mul_left_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hmean t ht) (by dsimp [K]; positivity)
    _ = (Y ^ σ * M) * (∫ t in -T..T, 1 / ‖liuPanPerronLine σ t‖) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp [K]
      ring
    _ ≤ (Y ^ σ * M) * (6 * Real.log (1 + T)) :=
      mul_le_mul_of_nonneg_left (vertical_reciprocal_integral_le hσ hT) (by positivity)
    _ = _ := by ring

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerPerron

noncomputable section

open Classical Complex Finset Filter

open scoped BigOperators

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiuWeight

theorem source_pos_of_log {x : ℕ} (hx : 1 ≤ Real.log x) : 0 < x := by
  by_contra h
  have : x = 0 := by omega
  norm_num [this] at hx

theorem halfStep_ratio_source_power_le {x y n : ℕ}
    (hx : 1 ≤ Real.log x) (hy : 1 ≤ y) (hyx : y ≤ x) (hn : n ≠ 0) :
    (liuPanPerronHalfStep y / (n : ℝ)) ^ panSourceSigma x ≤
      4 * (x : ℝ) ^ 2 / n := by
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hy.trans hyx
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hy0 : 0 < liuPanPerronHalfStep y := by unfold liuPanPerronHalfStep; positivity
  have hy1 : 1 ≤ liuPanPerronHalfStep y := by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    unfold liuPanPerronHalfStep
    linarith
  have hy2 : liuPanPerronHalfStep y ≤ 2 * (x : ℝ) := by
    have : (y : ℝ) ≤ x := by exact_mod_cast hyx
    unfold liuPanPerronHalfStep
    linarith
  have hs1 : 1 ≤ panSourceSigma x := by
    unfold panSourceSigma
    have : 0 < Real.log (x : ℝ) := by linarith
    linarith [one_div_pos.mpr this]
  have hnum : liuPanPerronHalfStep y ^ panSourceSigma x ≤ 4 * (x : ℝ) ^ 2 := by
    calc
      _ ≤ liuPanPerronHalfStep y ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hy1 (panSourceSigma_bounds hx).2
      _ = liuPanPerronHalfStep y ^ 2 := Real.rpow_two _
      _ ≤ (2 * (x : ℝ)) ^ 2 := pow_le_pow_left₀ hy0.le hy2 2
      _ = _ := by ring
  have hden : (n : ℝ) ≤ (n : ℝ) ^ panSourceSigma x := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn1 hs1
  rw [Real.div_rpow hy0.le hn0.le]
  exact div_le_div₀ (by positivity) hnum hn0 hden

theorem source_kernel_error_le {x y n : ℕ} {T : ℝ}
    (hx : 1 ≤ Real.log x) (hy : 1 ≤ y) (hyx : y ≤ x)
    (hn : n ≠ 0) (hT : 0 < T) :
    ‖(if n ≤ y then 1 else 0 : ℂ) -
      liuPanTruncatedPerronKernel (panSourceSigma x) T
        (liuPanPerronHalfStep y / n)‖ ≤
      (108 * (x : ℝ) ^ 3 / T) / n := by
  have hxN : 1 ≤ x := hy.trans hyx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hxN
  have hx0 : (0 : ℝ) < x := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hs := panSourceSigma_bounds hx
  have hs0 : 0 < panSourceSigma x := by linarith [hs.1]
  let z := liuPanPerronHalfStep y / (n : ℝ)
  have hz : 0 < z := liuPanPerronHalfStep_div_natCast_pos hn
  have hz1 : z ≠ 1 := by
    intro h
    exact natCast_ne_liuPanPerronHalfStep n y
      ((div_eq_one_iff_eq hn0.ne').mp h).symm
  have hcut : 1 < z ↔ n ≤ y := by
    dsimp [z]
    rw [one_lt_div₀ hn0]
    exact natCast_lt_liuPanPerronHalfStep_iff
  have hsep := one_div_eight_mul_le_abs_log_liuPanPerronHalfStep_div hn hxN hyx
  have hlog : 0 < |Real.log z| := lt_of_lt_of_le (by positivity) hsep
  have hinv : 1 / |Real.log z| ≤ 8 * (x : ℝ) := by
    rw [div_le_iff₀ hlog]
    rw [div_le_iff₀ (by positivity : 0 < 8 * (x : ℝ))] at hsep
    nlinarith
  have hkernel := norm_liuPanTruncatedPerronKernel_sub_indicator_le hs0 hT hz hz1
  simp only [hcut] at hkernel
  have hfactor : z ^ panSourceSigma x / Real.pi ≤ 4 * (x : ℝ) ^ 2 / n := by
    exact (div_le_self (by positivity) (by linarith [Real.pi_gt_three])).trans
      (halfStep_ratio_source_power_le hx hy hyx hn)
  have hfirst : 3 / (|Real.log z| * T) ≤ 24 * (x : ℝ) / T := by
    calc
      _ = 3 * (1 / |Real.log z|) / T := by ring
      _ ≤ 3 * (8 * (x : ℝ)) / T := by gcongr
      _ = _ := by ring
  have hsecond : 3 * panSourceSigma x / (2 * T) ≤ 3 * (x : ℝ) / T := by
    calc
      _ ≤ 3 * 2 / (2 * T) := by gcongr; exact hs.2
      _ = 3 / T := by ring
      _ ≤ _ := by gcongr; linarith
  calc
    _ ≤ (z ^ panSourceSigma x / Real.pi) *
        (3 / (|Real.log z| * T) + 3 * panSourceSigma x / (2 * T)) := hkernel
    _ ≤ (4 * (x : ℝ) ^ 2 / n) * (24 * (x : ℝ) / T + 3 * (x : ℝ) / T) := by
      gcongr
    _ = _ := by ring

theorem hyperbola_error_le_harmonic {q x y : ℕ} {T : ℝ}
    (U V : Finset ℕ) (A B : ℕ → ℂ) (χ : DirichletCharacter ℂ q)
    (hU : ∀ u ∈ U, 0 < u) (hV : ∀ v ∈ V, 0 < v)
    (hA : ∀ u ∈ U, ‖A u‖ ≤ 1) (hB : ∀ v ∈ V, ‖B v‖ ≤ 1)
    (hx : 1 ≤ Real.log x) (hy : 1 ≤ y) (hyx : y ≤ x) (hT : 0 < T) :
    ‖liuPanTruncatedPerronError U V A B χ (panSourceSigma x) T y‖ ≤
      (108 * (x : ℝ) ^ 3 / T) *
        (∑ u ∈ U, (u : ℝ)⁻¹) * (∑ v ∈ V, (v : ℝ)⁻¹) := by
  have hs : 0 < panSourceSigma x := by linarith [(panSourceSigma_bounds hx).1]
  rw [liuPanTruncatedPerronError,
    liuPanTruncatedPerronIntegral_eq_kernelSum U V A B χ y hs,
    liuPanPerronHyperbolaSum, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have hterm (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ V) :
      ‖(if u * v ≤ y then liuPanPerronProductCoefficient A B χ u v else 0) -
        liuPanPerronProductCoefficient A B χ u v *
          liuPanTruncatedPerronKernel (panSourceSigma x) T
            (liuPanPerronHalfStep y / (u * v : ℕ))‖ ≤
        (108 * (x : ℝ) ^ 3 / T) * (u : ℝ)⁻¹ * (v : ℝ)⁻¹ := by
    have hu0 := (hU u hu).ne'
    have hv0 := (hV v hv).ne'
    have hcoeff : ‖liuPanPerronProductCoefficient A B χ u v‖ ≤ 1 := by
      simp only [liuPanPerronProductCoefficient, hu0, hv0, or_self, ite_false, norm_mul]
      have hAB : ‖A u‖ * ‖B v‖ ≤ 1 := by
        simpa only [one_mul] using
          mul_le_mul (hA u hu) (hB v hv) (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using
        mul_le_mul hAB (dirichletCharacter_norm_le_one q χ _)
          (norm_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    rw [← mul_boole, ← mul_sub, norm_mul]
    calc
      _ ≤ 1 * ((108 * (x : ℝ) ^ 3 / T) / (u * v : ℕ)) :=
        mul_le_mul hcoeff (source_kernel_error_le hx hy hyx
          (Nat.mul_ne_zero hu0 hv0) hT) (norm_nonneg _) (by norm_num)
      _ = _ := by push_cast; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  calc
    _ ≤ ∑ u ∈ U, ∑ v ∈ V,
        ‖(if u * v ≤ y then liuPanPerronProductCoefficient A B χ u v else 0) -
          liuPanPerronProductCoefficient A B χ u v *
            liuPanTruncatedPerronKernel (panSourceSigma x) T
              (liuPanPerronHalfStep y / (u * v : ℕ))‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun u _ => norm_sum_le _ _)
    _ ≤ ∑ u ∈ U, ∑ v ∈ V,
        (108 * (x : ℝ) ^ 3 / T) * (u : ℝ)⁻¹ * (v : ℝ)⁻¹ :=
      sum_le_sum fun u hu => sum_le_sum fun v hv => hterm u hu v hv
    _ = _ := by simp only [← mul_sum, ← sum_mul]

theorem sourceHeight_ge_pow (K : ℕ) {x : ℕ}
    (hx : 1 ≤ Real.log x) (hK : (K : ℝ) ≤ 2 * Real.log x) :
    (x : ℝ) ^ K ≤ panSourceHeight x := by
  have hx0 : (0 : ℝ) < x := by exact_mod_cast source_pos_of_log hx
  have hlog : 0 ≤ Real.log (x : ℝ) := by linarith
  have h := Real.exp_le_exp.mpr (show (K : ℝ) * Real.log x ≤
      2 * (Real.log x) ^ 2 by nlinarith)
  rw [mul_comm (K : ℝ), Real.exp_mul, Real.exp_log hx0] at h
  simpa only [Real.rpow_natCast, panSourceHeight] using h

theorem sourceHeight_floor_ge {x : ℕ} (hx : 1 ≤ Real.log x) :
    x ≤ ⌊panSourceHeight x⌋₊ := by
  apply (Nat.le_floor_iff (Real.exp_pos _).le).mpr
  simpa only [pow_one, panSourceHeight] using
    sourceHeight_ge_pow 1 hx (by norm_num; linarith)

theorem source_amplitude_eq_hyperbola {q : ℕ}
    (A B : ℕ → ℂ) (y L U M : ℕ) (χ : PrimitiveCharacter q) (hyM : y ≤ M) :
    panSourceCharacterAmplitude A B y L U χ =
      liuPanPerronHyperbolaSum (Ioc L U) (Icc 1 M) A B χ.1 y := by
  unfold panSourceCharacterAmplitude liuPanPerronHyperbolaSum
  apply sum_congr rfl
  intro a ha
  have ha0 : 0 < a := (Nat.zero_le L).trans_lt (mem_Ioc.mp ha).1
  rw [mul_sum]
  have hsub : Icc 1 (y / a) ⊆ Icc 1 M := by
    intro n hn
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
      (mem_Icc.mp hn).2.trans ((Nat.div_le_self y a).trans hyM)⟩
  calc
    _ = ∑ n ∈ Icc 1 (y / a),
        if a * n ≤ y then liuPanPerronProductCoefficient A B χ.1 a n else 0 := by
      apply sum_congr rfl
      intro n hn
      have hn0 : 0 < n := (mem_Icc.mp hn).1
      have han : a * n ≤ y := by
        simpa only [Nat.mul_comm] using
          (Nat.le_div_iff_mul_le ha0).mp (mem_Icc.mp hn).2
      simp only [ite_eq_left han, liuPanPerronProductCoefficient, ha0.ne', hn0.ne',
        or_self, ite_false, Nat.cast_mul, map_mul]
      ring
    _ = _ := sum_subset hsub (by
      intro n hn hnsmall
      have hn1 := (mem_Icc.mp hn).1
      have hnot : ¬ a * n ≤ y := by
        intro h
        apply hnsmall
        exact mem_Icc.mpr ⟨hn1, (Nat.le_div_iff_mul_le ha0).mpr
          (by simpa only [Nat.mul_comm] using h)⟩
      simp only [ite_eq_right hnot])

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducerHalfStepContour

noncomputable section

open Classical Complex Finset MeasureTheory Set Filter

open MathlibNt.SieveTheory.LiuWeight

open scoped BigOperators Topology

namespace AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

def halfStepShortKernel {q : ℕ} (f : ℕ → ℂ) (m H y A₁ A₂ k : ℕ)
    (χ : PrimitiveCharacter q) (s : ℂ) : ℂ :=
  panDyadicG f m A₁ A₂ k χ s * panShortF₁ m H χ s *
    (liuPanPerronHalfStep y : ℂ) ^ s / s

theorem halfStep_pos (y : ℕ) : 0 < liuPanPerronHalfStep y := by
  unfold liuPanPerronHalfStep
  positivity

theorem perronLine_verticalSection (F : ℂ → ℂ) (σ t : ℝ) :
    F (liuPanPerronLine σ t) = chen1973VerticalSection F σ t := rfl

theorem halfStepShortKernel_horizontal_pointwise {q : ℕ} (f : ℕ → ℂ)
    (hf : ∀ n, ‖f n‖ ≤ 1) (m H y A₁ A₂ k : ℕ) (χ : PrimitiveCharacter q)
    (hy : 1 ≤ y) {α T u t : ℝ} (hu : 1 / 2 ≤ u) (huα : u ≤ α)
    (hT : 0 < T) (ht : |t| = T) :
    ‖halfStepShortKernel f m H y A₁ A₂ k χ (u + t * I)‖ ≤
      liuPanPerronHalfStep y ^ α / T * panHalfSum H * panHalfSum A₂ := by
  have hy1 : 1 ≤ liuPanPerronHalfStep y := by
    have : (1 : ℝ) ≤ y := by exact_mod_cast hy
    unfold liuPanPerronHalfStep
    linarith
  have hs : ((u : ℂ) + t * I).re = u := by simp
  have hn : T ≤ ‖(u : ℂ) + t * I‖ := by
    simpa [ht] using Complex.abs_im_le_norm ((u : ℂ) + t * I)
  have hG := panDyadicG_norm_le f hf m A₁ A₂ k χ (u + t * I) (by simpa using hu)
  have hF := panShortF₁_norm_le m H χ (u + t * I) (by simpa using hu)
  have hHN := panHalfSum_nonneg H
  have hAN := panHalfSum_nonneg A₂
  unfold halfStepShortKernel
  rw [norm_div, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos (halfStep_pos y), hs]
  calc
    _ ≤ (panHalfSum A₂ * panHalfSum H * liuPanPerronHalfStep y ^ α) / T := by
      apply div_le_div₀ (by positivity)
      · apply mul_le_mul
        · exact mul_le_mul hG hF (norm_nonneg _) (panHalfSum_nonneg _)
        · exact Real.rpow_le_rpow_of_exponent_le hy1 huα
        · positivity
        · positivity
      · exact hT
      · exact hn
    _ = _ := by ring

theorem halfStep_source_power_le {x y : ℕ} (hx : 1 ≤ Real.log x)
    (hy : 1 ≤ y) (hyx : y ≤ x) :
    liuPanPerronHalfStep y ^ panSourceSigma x ≤ 4 * (x : ℝ) ^ 2 := by
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have hyxR : (y : ℝ) ≤ x := by exact_mod_cast hyx
  have hY1 : 1 ≤ liuPanPerronHalfStep y := by
    unfold liuPanPerronHalfStep
    linarith
  have hYx : liuPanPerronHalfStep y ≤ 2 * (x : ℝ) := by
    unfold liuPanPerronHalfStep
    linarith
  calc
    _ ≤ liuPanPerronHalfStep y ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hY1 (panSourceSigma_bounds hx).2
    _ = liuPanPerronHalfStep y ^ (2 : ℕ) := Real.rpow_two _
    _ ≤ (2 * (x : ℝ)) ^ 2 := by gcongr
    _ = _ := by ring

theorem halfStep_source_height_ge_fifth {x : ℕ} (hx : 4 ≤ Real.log x) :
    (x : ℝ) ^ 5 ≤ panSourceHeight x := by
  have hx0 : (0 : ℝ) < x := by
    have hxne : x ≠ 0 := by rintro rfl; norm_num at hx
    exact_mod_cast Nat.pos_of_ne_zero hxne
  have hh : 5 * Real.log (x : ℝ) ≤ 2 * (Real.log x) ^ 2 := by
    nlinarith only [hx]
  have he := Real.exp_le_exp.mpr hh
  rw [mul_comm (5 : ℝ), Real.exp_mul, Real.exp_log hx0] at he
  rw [← Real.rpow_natCast (x : ℝ) 5]
  exact he

end AnalyticNumberTheory.LargeSieve.ChenLiuCoprimeProducer

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSupportPayment

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

private theorem wu1510_kSupport_sqrt_rpow {x : ℝ} (hx : 0 < x) (η : ℝ) :
    Real.sqrt (2 / Real.sqrt (x ^ η)) = Real.sqrt 2 * x ^ (-η / 4) := by
  have hp : Real.sqrt (Real.sqrt (x ^ η)) = x ^ (η / 4) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
    congr 1
    ring
  rw [Real.sqrt_div (by norm_num), hp, div_eq_mul_inv, ← Real.rpow_neg hx.le]
  congr 2
  ring

theorem eventually_wMaskedOriginal_zero_largeSupport_power_saving_kscale
    {k : ℕ} (hk : 1 ≤ k) (j : ℕ) {η Cscale : ℝ} (hη : 0 < η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T : ℝ,
      1 ≤ M → 1 ≤ T → M * T ≤ x →
      ∀ N Q : Finset ℕ, N ⊆ Ioc 0 ⌊T⌋₊ → Q ⊆ Ioc 0 ⌊x⌋₊ →
      ∀ β c : ℕ → ℝ, (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → (∀ n ∈ N, β n ≠ 0 → ¬(n : ℤ) ∣ a) →
      ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t →
        x ^ η < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) →
      |wMaskedOriginal M N Q β c a P| + |wMaskedZeroMode M N Q β c a P| ≤
        2 * M * T ^ 2 * x ^ (-η / 8) := by
  obtain ⟨C, hC, hb⟩ :=
    wMaskedOriginal_abs_le_largeSupport_kscale hk j
      (show 0 < η / 16 by linarith) hCscale
  let p := k ^ 2 - 1
  let s := 2 * j ^ 2 + 1
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    betaPayment_eventually_log_mul_rpow_le (C * Real.sqrt 2) (by positivity) p
      (b := η / 16 - η / 4) (d := -η / 8) (by linarith),
    betaPayment_eventually_log_mul_rpow_le (|dyadicCutoffMass| * Real.sqrt 2)
      (by positivity) (p + s) (b := -η / 4) (d := -η / 8) (by linarith)]
    with x hx hpayOriginal hpayZero
  intro M T hM hT hMT N Q hN hQ β c hβ hc a ha hs P hP
  have hx0 : 0 < x := by linarith
  have hM0 : 0 ≤ M := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hTx : T ≤ x := (le_mul_of_one_le_left hT0 hM).trans hMT
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; linarith [Real.log_nonneg hx]
  have hHT0 : 0 ≤ 1 + Real.log T := by linarith [Real.log_nonneg hT]
  have hHT : 1 + Real.log T ≤ H := by
    dsimp [H]
    linarith [Real.log_le_log (by linarith : 0 < T) hTx]
  have hO :
      |wMaskedOriginal M N Q β c a P| ≤ M * T ^ 2 * x ^ (-η / 8) := by
    calc
      _ ≤ C * M * x ^ (η / 16) *
          (T ^ 2 * (1 + Real.log T) ^ p *
            Real.sqrt (2 / Real.sqrt (x ^ η))) :=
        hb M T (x ^ η) x hM hT (Real.rpow_pos_of_pos hx0 _) hx hMT
          N Q hN β c hβ hc a ha hs P hP
      _ ≤ C * M * x ^ (η / 16) *
          (T ^ 2 * H ^ p * (Real.sqrt 2 * x ^ (-η / 4))) := by
        rw [wu1510_kSupport_sqrt_rpow hx0]
        gcongr
      _ = M * T ^ 2 *
          (C * Real.sqrt 2 * H ^ p * x ^ (η / 16 - η / 4)) := by
        rw [Real.rpow_sub hx0, show -η / 4 = -(η / 4) by ring,
          Real.rpow_neg hx0.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpayOriginal (by positivity)
  have hZ :
      |wMaskedZeroMode M N Q β c a P| ≤ M * T ^ 2 * x ^ (-η / 8) := by
    calc
      _ ≤ |M * dyadicCutoffMass| *
          (T ^ 2 * (1 + Real.log T) ^ p *
            Real.sqrt (2 / Real.sqrt (x ^ η))) * H ^ s :=
        wMaskedZeroMode_abs_le_largeSupport hk j hT hx
          (Real.rpow_pos_of_pos hx0 _) M N Q hN hQ β c hβ hc a P hP
      _ = M * |dyadicCutoffMass| *
          (T ^ 2 * (1 + Real.log T) ^ p *
            (Real.sqrt 2 * x ^ (-η / 4))) * H ^ s := by
        rw [abs_mul, abs_of_nonneg hM0, wu1510_kSupport_sqrt_rpow hx0]
      _ ≤ M * |dyadicCutoffMass| *
          (T ^ 2 * H ^ p * (Real.sqrt 2 * x ^ (-η / 4))) * H ^ s := by
        gcongr
      _ = M * T ^ 2 *
          (|dyadicCutoffMass| * Real.sqrt 2 * H ^ (p + s) * x ^ (-η / 4)) := by
        rw [pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpayZero (by positivity)
  linarith

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuFouvryKSupportPaymentDyadic

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem betaClean_wMaskedTruncated_largeSupport_dyadic_kscale
    (i k j A : ℕ) {η Cscale : ℝ} (hη : 0 < η) (hCscale : 1 ≤ Cscale) :
    ∀ᶠ x : ℝ in atTop, ∀ M T L : ℝ,
      1 ≤ M → 1 ≤ T → 1 ≤ L → 4 * M * T = x → L ≤ x →
      ∀ S N Q : Finset ℕ,
      (∀ m ∈ S, M ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ N, T ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * T) →
      Q ⊆ Ioc 0 ⌊L⌋₊ →
      ∀ α β c : ℕ → ℝ,
      (∀ m ∈ S, |α m| ≤ (fouvryTau i m : ℝ)) →
      (∀ n ∈ N, |β n| ≤ (fouvryTau k n : ℝ)) →
      (∀ q ∈ Q, |c q| ≤ (fouvryTau j q : ℝ)) →
      ∀ a : ℤ, |(a : ℝ)| ≤ Cscale * x → ∀ P : WOriginalTuple → Prop,
      (∀ t ∈ wOriginalTuples N Q a, P t →
        x ^ η < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) →
      (∑ m ∈ S, α m ^ 2) *
        |wMaskedTruncated M (wUniformCutoff M (x ^ η)) N Q
          (betaClean β a) c a P| ≤ x ^ 2 / Real.log x ^ A := by
  let u : ℕ := (i + 1) ^ 2 - 1
  filter_upwards [
    eventually_wMaskedOriginal_zero_largeSupport_power_saving_kscale
      (by omega : 1 ≤ k + 1) j hη hCscale,
    wMaskedTail_uniformCutoff_alpha_log_payment i k j (A + 1) hη,
    betaPayment_eventually_log_mul_rpow_le 4 (by norm_num) (u + (A + 1))
      (b := -η / 8) (d := 0) (by linarith),
    eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 : ℝ)]
    with x hpower htail hpay hx hlog
  intro M T L hM hT _hL hscale hLx S N Q hS hN hQ
    α β c hα hβ hc a hax P hP
  have hM0 : 0 < M := by linarith
  have hT0 : 0 < T := by linarith
  have hMT : M * (2 * T) ≤ x := by nlinarith
  have hMx : 2 * M ≤ x := by nlinarith
  have hTx : 2 * T ≤ x := by nlinarith
  have hNupper : N ⊆ Ioc 0 ⌊2 * T⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor (hN n hn).2⟩
    have : (0 : ℝ) < n := by have := (hN n hn).1; linarith
    exact_mod_cast this
  have hSx : S ⊆ Ioc 0 ⌊x⌋₊ := by
    intro m hm
    refine mem_Ioc.mpr ⟨?_, Nat.le_floor ((hS m hm).2.trans hMx)⟩
    have : (0 : ℝ) < m := by have := (hS m hm).1; linarith
    exact_mod_cast this
  have hNx : N ⊆ Ioc 0 ⌊x⌋₊ :=
    hNupper.trans (Ioc_subset_Ioc_right (Nat.floor_mono hTx))
  have hQx : Q ⊆ Ioc 0 ⌊x⌋₊ :=
    hQ.trans (Ioc_subset_Ioc_right (Nat.floor_mono hLx))
  have hclean : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau k n : ℝ) :=
    fun n hn ↦ (abs_betaClean_le _ _ _).trans (hβ n hn)
  have hclean' : ∀ n ∈ N, |betaClean β a n| ≤ (fouvryTau (k + 1) n : ℝ) :=
    fun n hn ↦ (hclean n hn).trans (by exact_mod_cast fouvryTau_le_succ k n)
  have hα' : ∀ m ∈ S, |α m| ≤ (fouvryTau (i + 1) m : ℝ) :=
    fun m hm ↦ (hα m hm).trans (by exact_mod_cast fouvryTau_le_succ i m)
  have hheadPower := hpower M (2 * T) hM (by linarith) hMT
    N Q hNupper hQx (betaClean β a) c hclean' hc a hax
    (fun _ _ hn ↦ betaClean_nonzero_not_dvd hn) P hP
  have htailPay := htail M hM0 S N Q hSx hNx hQx α (betaClean β a) c
    hα hclean hc a P
  let H := 1 + Real.log x
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hlog0 : 0 < Real.log x := by linarith
  have hAlpha : (∑ m ∈ S, α m ^ 2) ≤ 2 * M * H ^ u := by
    apply (sum_alpha_sq_dyadic_le (by omega : 1 ≤ i + 1) hM S hS α hα').trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by linarith [Real.log_nonneg (show 1 ≤ 2 * M by linarith)])
    dsimp [H]
    linarith [Real.log_le_log (by positivity : 0 < 2 * M) hMx]
  exact wMaskedTruncated_dyadic_power_payment hM0 hT0 (by linarith) hMT hlog
    (sum_nonneg (fun _ _ ↦ sq_nonneg _)) hAlpha
    (by simpa only [Real.rpow_zero] using hpay)
    (wUniformCutoff M (x ^ η)) N Q (betaClean β a) c a P
    (fun q hq ↦ (mem_Ioc.mp (hQx hq)).1.ne') hheadPower htailPay

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWLargeSupportReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedTruncated_eq_support_small_add_large
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q β c a P =
      wMaskedTruncated M H N Q β c a
        (fun t ↦ P t ∧ ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ) ≤ Y) +
      wMaskedTruncated M H N Q β c a
        (fun t ↦ P t ∧ Y < ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ)) := by
  simp only [wMaskedTruncated, wMaskedTuples, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hp : P t <;>
    by_cases hd : ((wGCDData t.1.1 t.1.2 t.2.1 t.2.2).d₁ : ℝ) ≤ Y <;>
    simp [hp, hd, not_lt_of_ge, lt_of_not_ge]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryWModulusSupportReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem wMaskedTruncated_eq_modulus_support_small_add_large
    (M Y : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q β c a P =
      wMaskedTruncated M H N Q β c a
        (fun t ↦ P t ∧ ((wGCDTuple t).δ₁ : ℝ) ≤ Y ∧ ((wGCDTuple t).δ₂ : ℝ) ≤ Y) +
      wMaskedTruncated M H N Q β c a
        (fun t ↦ P t ∧
          (Y < ((wGCDTuple t).δ₁ : ℝ) ∨ Y < ((wGCDTuple t).δ₂ : ℝ))) := by
  simp only [wMaskedTruncated, wMaskedTuples, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro t _
  by_cases hp : P t <;>
    by_cases h₁ : ((wGCDTuple t).δ₁ : ℝ) ≤ Y <;>
    by_cases h₂ : ((wGCDTuple t).δ₂ : ℝ) ≤ Y <;>
    simp [hp, h₁, h₂, not_lt_of_ge, lt_of_not_ge]

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFactorHighOmegaReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem signedError_sub_modulus (S N Q : Finset ℕ) (α β c d : ℕ → ℝ) (a : ℤ) :
    signedError S N Q α β c a - signedError S N Q α β d a =
      signedError S N Q α β (fun q => c q - d q) a := by
  simp only [signedError, sub_mul, sum_sub_distrib]

theorem signedError_sub_factorLowOmega (S N Q : Finset ℕ)
    (α β γ ζ : ℕ → ℝ) (a : ℤ) (ξ : ℝ) :
    signedError S N Q α β (factorConvolution γ ζ) a -
      signedError S N Q α β (factorConvolution γ (betaLowOmega ζ ξ)) a =
        signedError S N Q α β (factorConvolution γ (betaHighOmega ζ ξ)) a := by
  rw [signedError_sub_modulus, factorConvolution_sub_low]

def c2FiveSmallMask (x η : ℝ) (t : WOriginalTuple) : Prop :=
  ((((t.2.1.gcd t.2.2 : ℝ) ≤ x ^ η ∧
    (t.2.1.primeFactors.card : ℝ) ≤ highOmegaCutoff x ∧
    (t.2.2.primeFactors.card : ℝ) ≤ highOmegaCutoff x) ∧
    (t.1.1.gcd t.1.2 : ℝ) ≤ x ^ η) ∧
    ((wGCDTuple t).d₁ : ℝ) ≤ x ^ η) ∧
    ((wGCDTuple t).δ₁ : ℝ) ≤ x ^ η ∧ ((wGCDTuple t).δ₂ : ℝ) ≤ x ^ η

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDelayedFactorExtraction

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wSecondExtractionDivisor (t : WOriginalTuple) : ℕ :=
  (wGCDTuple t).δ * (wGCDTuple t).δ₂

theorem wSecondExtractionDivisor_pos_dvd {t : WOriginalTuple} (ht : 0 < t.1.2) :
    0 < wSecondExtractionDivisor t ∧ wSecondExtractionDivisor t ∣ t.1.2 := by
  let δ := t.1.1.gcd t.1.2
  have hδ : 0 < δ := Nat.gcd_pos_of_pos_right t.1.1 ht
  have hd : δ ∣ t.1.2 := Nat.gcd_dvd_right t.1.1 t.1.2
  have hquot : 0 < t.1.2 / δ := Nat.div_pos (Nat.le_of_dvd ht hd) hδ
  change 0 < δ * supportedPart (t.1.2 / δ) δ ∧
    δ * supportedPart (t.1.2 / δ) δ ∣ t.1.2
  refine ⟨Nat.mul_pos hδ (supportedPart_pos _ _), coprimePart (t.1.2 / δ) δ, ?_⟩
  rw [mul_assoc, supportedPart_mul_coprimePart hquot, Nat.mul_div_cancel' hd]

def wFactorExtractionMask (Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop)
    (ξ : ℝ) (r s : ℕ) (u : ℕ × (ℕ × ℕ)) : Prop :=
  (s.primeFactors.card : ℝ) ≤ ξ ∧ r * s ∈ reducedModuli Q a ∧
    WCompatible u.1 (r * s) u.2.1 u.2.2 ∧ P ((u.1, r * s), u.2)

def wFactorExtractionTuples (N Q : Finset ℕ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) : Finset (FactorExtractionTuple × (ℕ × (ℕ × ℕ))) :=
  factorExtractionTarget ⌊R⌋₊ ⌊S⌋₊ (reducedModuli Q a ×ˢ (N ×ˢ N))
    (fun r s u => wSecondExtractionDivisor ((u.1, r * s), u.2))
    (wFactorExtractionMask Q a P ξ)

theorem mem_wFactorExtractionTuples_iff {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {R S ξ : ℝ}
    {z : FactorExtractionTuple × (ℕ × (ℕ × ℕ))} :
    z ∈ wFactorExtractionTuples N Q a P R S ξ ↔
      let r := z.1.1.1 * z.1.2.1
      let s := z.1.1.2 * z.1.2.2
      z.1.1.1 ∈ Ioc 0 ⌊R⌋₊ ∧ z.1.1.2 ∈ Ioc 0 ⌊S⌋₊ ∧
      z.1.2.1 ∈ Ioc 0 ⌊R⌋₊ ∧ z.1.2.2 ∈ Ioc 0 ⌊S⌋₊ ∧
      r ≤ ⌊R⌋₊ ∧ s ≤ ⌊S⌋₊ ∧
      z.2.1 ∈ reducedModuli Q a ∧ z.2.2.1 ∈ N ∧ z.2.2.2 ∈ N ∧
      r * s ∈ reducedModuli Q a ∧
      WCompatible z.2.1 (r * s) z.2.2.1 z.2.2.2 ∧ P ((z.2.1, r * s), z.2.2) ∧
      (s.primeFactors.card : ℝ) ≤ ξ ∧
      wSecondExtractionDivisor ((z.2.1, r * s), z.2.2) = z.1.1.1 * z.1.1.2 ∧
      z.1.2.2.Coprime z.1.1.1 := by
  simp only [wFactorExtractionTuples, factorExtractionTarget, mem_filter, mem_product]
  simp only [wFactorExtractionMask]
  tauto

def wMaskedFactorExtractedTruncated (M : ℝ) (H : ℕ → ℕ → ℕ)
    (N Q : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) : ℝ :=
  ∑ z ∈ wFactorExtractionTuples N Q a P R S ξ,
    γ (z.1.1.1 * z.1.2.1) * ζ (z.1.1.2 * z.1.2.2) *
      wSecondModulusKernel M H β c₁ a
        ((z.2.1, (z.1.1.1 * z.1.2.1) * (z.1.1.2 * z.1.2.2)), z.2.2)

theorem wMaskedFactoredTruncated_eq_extracted
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    wMaskedFactoredTruncated M H N Q β c₁ γ ζ a P R S ξ =
      wMaskedFactorExtractedTruncated M H N Q β c₁ γ ζ a P R S ξ := by
  let U := reducedModuli Q a ×ˢ (N ×ˢ N)
  let D := fun r s (u : ℕ × (ℕ × ℕ)) =>
    wSecondExtractionDivisor ((u.1, r * s), u.2)
  let mask := wFactorExtractionMask Q a P ξ
  let F := fun z : (ℕ × ℕ) × (ℕ × (ℕ × ℕ)) =>
    γ z.1.1 * ζ z.1.2 *
      wSecondModulusKernel M H β c₁ a ((z.2.1, z.1.1 * z.1.2), z.2.2)
  have hd : ∀ z ∈ factorExtractionSource ⌊R⌋₊ ⌊S⌋₊ U mask,
      0 < D z.1.1 z.1.2 z.2 ∧ D z.1.1 z.1.2 z.2 ∣ z.1.1 * z.1.2 := by
    intro z hz
    obtain ⟨hz, _⟩ := mem_filter.mp hz
    obtain ⟨hp, _⟩ := mem_product.mp hz
    obtain ⟨hr, hs⟩ := mem_product.mp hp
    exact wSecondExtractionDivisor_pos_dvd
      (Nat.mul_pos (mem_Ioc.mp hr).1 (mem_Ioc.mp hs).1)
  calc
    _ = ∑ z ∈ factorExtractionSource ⌊R⌋₊ ⌊S⌋₊ U mask, F z := by
      simp only [wMaskedFactoredTruncated, factorExtractionSource, sum_filter, sum_product]
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      by_cases hs : (s.primeFactors.card : ℝ) ≤ ξ
      · simp [mask, wFactorExtractionMask, hs, U, F, wDelayedTuples, sum_filter]
      · simp [mask, wFactorExtractionMask, hs]
    _ = _ := sum_factorExtraction ⌊R⌋₊ ⌊S⌋₊ U D mask hd F

theorem wMaskedTruncated_eq_factorExtracted_of_eq
    {R S ξ : ℝ} {γ ζ c : ℕ → ℝ}
    (hγ : factorSupported R γ) (hζ : factorSupported S ζ)
    (hc : c = factorConvolution γ (betaLowOmega ζ ξ))
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) :
    wMaskedTruncated M H N Q β c a P =
      wMaskedFactorExtractedTruncated M H N Q β c γ ζ a P R S ξ := by
  rw [wMaskedTruncated_eq_factored_of_eq hγ hζ hc,
    wMaskedFactoredTruncated_eq_extracted]

theorem c2FiveSmall_factored_eq_extracted
    (M x η R S : ℝ) (N Q : Finset ℕ) (β γ ζ : ℕ → ℝ) (a : ℤ) :
    wMaskedFactoredTruncated M (wUniformCutoff M (x ^ η)) N Q
      (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
      γ ζ a (c2FiveSmallMask x η) R S (highOmegaCutoff x) =
    wMaskedFactorExtractedTruncated M (wUniformCutoff M (x ^ η)) N Q
      (betaClean β a) (factorConvolution γ (betaLowOmega ζ (highOmegaCutoff x)))
      γ ζ a (c2FiveSmallMask x η) R S (highOmegaCutoff x) :=
  wMaskedFactoredTruncated_eq_extracted M _ N Q _ _ γ ζ a _ R S _

open Filter

open scoped Topology

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFrequencyBlocks

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def frequencyBlock {ι : Type*} (T : Finset ι) (h : ι → ℤ) (j : ℕ) : Finset ι :=
  T.filter (fun t => h t ≠ 0 ∧ Nat.log 2 (h t).natAbs = j)

theorem mem_frequencyBlock_iff {ι : Type*} {T : Finset ι} {h : ι → ℤ}
    {j : ℕ} {t : ι} :
    t ∈ frequencyBlock T h j ↔
      t ∈ T ∧ 2 ^ j ≤ (h t).natAbs ∧ (h t).natAbs < 2 ^ (j + 1) := by
  simp only [frequencyBlock, mem_filter]
  constructor
  · rintro ⟨ht, hne, rfl⟩
    exact ⟨ht, Nat.pow_log_le_self 2 (Int.natAbs_ne_zero.mpr hne),
      Nat.lt_pow_succ_log_self (by decide) _⟩
  · rintro ⟨ht, hlo, hhi⟩
    have hn : (h t).natAbs ≠ 0 :=
      (lt_of_lt_of_le (by positivity : 0 < 2 ^ j) hlo).ne'
    exact ⟨ht, Int.natAbs_ne_zero.mp hn,
      (Nat.log_eq_iff (Or.inr ⟨by decide, hn⟩)).mpr ⟨hlo, hhi⟩⟩

theorem sum_eq_frequencyBlocks {ι A : Type*} [AddCommMonoid A]
    (T : Finset ι) (h : ι → ℤ) (F : ι → A) (B : ℕ)
    (hB : ∀ t ∈ T, (h t).natAbs ≤ B)
    (hzero : ∀ t ∈ T, h t = 0 → F t = 0) :
    ∑ t ∈ T, F t =
      ∑ j ∈ range (Nat.log 2 B + 1), ∑ t ∈ frequencyBlock T h j, F t := by
  have he : ∑ t ∈ T.filter (fun t => h t ≠ 0), F t = ∑ t ∈ T, F t :=
    sum_filter_of_ne (fun t ht hne hz => hne (hzero t ht hz))
  rw [← he]
  symm
  convert sum_fiberwise_of_maps_to
    (s := T.filter (fun t => h t ≠ 0))
    (t := range (Nat.log 2 B + 1)) (g := fun t => Nat.log 2 (h t).natAbs)
    (fun t ht => mem_range.mpr (Nat.lt_succ_of_le
      (Nat.log_mono_right (hB t (mem_filter.mp ht).1)))) F using 1
  apply sum_congr rfl
  intro j _
  congr 1
  ext t
  simp [frequencyBlock, and_assoc]

theorem exists_frequencyBlock_norm_bound {ι : Type*}
    (T : Finset ι) (h : ι → ℤ) (F : ι → ℂ) (B : ℕ)
    (hB : ∀ t ∈ T, (h t).natAbs ≤ B)
    (hzero : ∀ t ∈ T, h t = 0 → F t = 0) :
    ∃ j ≤ Nat.log 2 B, ‖∑ t ∈ T, F t‖ ≤
      (Nat.log 2 B + 1 : ℕ) * ‖∑ t ∈ frequencyBlock T h j, F t‖ := by
  obtain ⟨j, hj, hmax⟩ := exists_max_image (range (Nat.log 2 B + 1))
    (fun j => ‖∑ t ∈ frequencyBlock T h j, F t‖)
    ⟨0, mem_range.mpr (by omega)⟩
  refine ⟨j, by simpa using hj, ?_⟩
  rw [sum_eq_frequencyBlocks T h F B hB hzero]
  exact (norm_sum_le _ _).trans (by
    simpa only [card_range, nsmul_eq_mul] using
      sum_le_card_nsmul (range (Nat.log 2 B + 1))
        (fun j => ‖∑ t ∈ frequencyBlock T h j, F t‖)
        ‖∑ t ∈ frequencyBlock T h j, F t‖ hmax)

abbrev WExtractedTuple := FactorExtractionTuple × (ℕ × (ℕ × ℕ))

def wExtractedOriginal (z : WExtractedTuple) : WOriginalTuple :=
  ((z.2.1, (z.1.1.1 * z.1.2.1) * (z.1.1.2 * z.1.2.2)), z.2.2)

def wExtractedCoefficient (β c₁ γ ζ : ℕ → ℝ) (z : WExtractedTuple) : ℝ :=
  γ (z.1.1.1 * z.1.2.1) * ζ (z.1.1.2 * z.1.2.2) *
    (c₁ z.2.1 * β z.2.2.1 * β z.2.2.2)

def wExtractedFrequencies (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    Finset (WExtractedTuple × ℤ) :=
  (wFactorExtractionTuples N Q a P R S ξ).biUnion (fun z =>
    ({z} : Finset WExtractedTuple) ×ˢ
      Icc (-(H (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2 : ℤ))
        (H (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2))

theorem mem_wExtractedFrequencies_iff {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ}
    {t : WExtractedTuple × ℤ} :
    t ∈ wExtractedFrequencies H N Q a P R S ξ ↔
      t.1 ∈ wFactorExtractionTuples N Q a P R S ξ ∧
      -(H (wExtractedOriginal t.1).1.1 (wExtractedOriginal t.1).1.2 : ℤ) ≤ t.2 ∧
      t.2 ≤ H (wExtractedOriginal t.1).1.1 (wExtractedOriginal t.1).1.2 := by
  simp only [wExtractedFrequencies, mem_biUnion, mem_product, mem_singleton, mem_Icc]
  constructor
  · rintro ⟨z, hz, he, hh⟩
    exact he ▸ ⟨hz, hh⟩
  · rintro ⟨hz, hh⟩
    exact ⟨t.1, hz, rfl, hh⟩

def wExtractedFrequencyTerm (M : ℝ) (β c₁ γ ζ : ℕ → ℝ) (a : ℤ)
    (t : WExtractedTuple × ℤ) : ℂ :=
  (wExtractedCoefficient β c₁ γ ζ t.1 : ℂ) *
    wPoissonFrequency M a (wExtractedOriginal t.1).1.1
      (wExtractedOriginal t.1).1.2 (wExtractedOriginal t.1).2.1
      (wExtractedOriginal t.1).2.2 t.2

theorem wExtractedFrequencyTerm_zero (M : ℝ) (β c₁ γ ζ : ℕ → ℝ)
    (a : ℤ) (z : WExtractedTuple) :
    wExtractedFrequencyTerm M β c₁ γ ζ a (z, 0) = 0 := by
  simp [wExtractedFrequencyTerm, wPoissonFrequency, dyadicCutoffPoissonRemainder]

theorem wMaskedFactorExtractedTruncated_eq_frequencies
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    wMaskedFactorExtractedTruncated M H N Q β c₁ γ ζ a P R S ξ =
      (∑ t ∈ wExtractedFrequencies H N Q a P R S ξ,
        wExtractedFrequencyTerm M β c₁ γ ζ a t).re := by
  have hd : (wFactorExtractionTuples N Q a P R S ξ : Set WExtractedTuple).Pairwise
      (fun z u => Disjoint
        (({z} : Finset WExtractedTuple) ×ˢ
          Icc (-(H (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2 : ℤ))
            (H (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2))
        (({u} : Finset WExtractedTuple) ×ˢ
          Icc (-(H (wExtractedOriginal u).1.1 (wExtractedOriginal u).1.2 : ℤ))
            (H (wExtractedOriginal u).1.1 (wExtractedOriginal u).1.2))) := by
    intro z _ u _ hne
    apply disjoint_left.mpr
    intro t ht hu
    exact hne ((mem_singleton.mp (mem_product.mp ht).1).symm.trans
      (mem_singleton.mp (mem_product.mp hu).1))
  rw [wExtractedFrequencies, sum_biUnion hd]
  simp only [sum_product, sum_singleton, Complex.re_sum]
  unfold wMaskedFactorExtractedTruncated wSecondModulusKernel
  apply sum_congr rfl
  intro z _
  simp only [wExtractedFrequencyTerm, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, ← mul_sum, wExtractedCoefficient,
    wExtractedOriginal, Complex.re_sum]
  ring

def wExtractedMaxFrequency (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) : ℕ :=
  (wFactorExtractionTuples N Q a P R S ξ).sup
    (fun z => H (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2)

theorem wExtractedFrequencies_natAbs_le {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ}
    {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedFrequencies H N Q a P R S ξ) :
    t.2.natAbs ≤ wExtractedMaxFrequency H N Q a P R S ξ := by
  obtain ⟨hz, hlo, hhi⟩ := mem_wExtractedFrequencies_iff.mp ht
  have hh : (t.2.natAbs : ℤ) ≤
      H (wExtractedOriginal t.1).1.1 (wExtractedOriginal t.1).1.2 := by
    rw [Int.natCast_natAbs]
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hn : t.2.natAbs ≤
      H (wExtractedOriginal t.1).1.1 (wExtractedOriginal t.1).1.2 := by
    exact_mod_cast hh
  exact hn.trans (le_sup (f := fun z =>
    H (wExtractedOriginal z).1.1 (wExtractedOriginal z).1.2) hz)

theorem wMaskedFactorExtractedTruncated_dyadic_bound
    (M : ℝ) (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop) (R S ξ : ℝ) :
    ∃ j ≤ Nat.log 2 (wExtractedMaxFrequency H N Q a P R S ξ),
      |wMaskedFactorExtractedTruncated M H N Q β c₁ γ ζ a P R S ξ| ≤
        (Nat.log 2 (wExtractedMaxFrequency H N Q a P R S ξ) + 1 : ℕ) *
          ‖∑ t ∈ frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd j,
            wExtractedFrequencyTerm M β c₁ γ ζ a t‖ := by
  obtain ⟨j, hj, hb⟩ := exists_frequencyBlock_norm_bound
    (wExtractedFrequencies H N Q a P R S ξ) Prod.snd
    (wExtractedFrequencyTerm M β c₁ γ ζ a)
    (wExtractedMaxFrequency H N Q a P R S ξ)
    (fun _ ht => wExtractedFrequencies_natAbs_le ht)
    (fun t _ ht => by
      rcases t with ⟨z, h⟩
      dsimp only at ht
      subst h
      exact wExtractedFrequencyTerm_zero M β c₁ γ ζ a z)
  refine ⟨j, hj, ?_⟩
  rw [wMaskedFactorExtractedTruncated_eq_frequencies]
  exact (Complex.abs_re_le_norm _).trans hb

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryFullLevelDomain

noncomputable section

open Classical Finset

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

theorem mem_reducedModuli_fullLevel_iff (L : ℝ) (a : ℤ) (q : ℕ) :
    q ∈ reducedModuli (Ioc 0 ⌊L⌋₊) a ↔
      q ∈ Ioc 0 ⌊L⌋₊ ∧ a.natAbs.Coprime q := by
  rw [reducedModuli, Finset.mem_filter]
  simp only [Int.gcd_def, Int.natAbs_natCast,
    Nat.coprime_iff_gcd_eq_one]

theorem supported_product_mem_fullLevel {R S : ℝ} (hR : 0 ≤ R) (hS : 0 ≤ S)
    {r s : ℕ} (hr : r ∈ Ioc 0 ⌊R⌋₊) (hs : s ∈ Ioc 0 ⌊S⌋₊) :
    r * s ∈ Ioc 0 ⌊R * S⌋₊ := by
  obtain ⟨hr0, hrR⟩ := mem_Ioc.mp hr
  obtain ⟨hs0, hsS⟩ := mem_Ioc.mp hs
  refine mem_Ioc.mpr ⟨Nat.mul_pos hr0 hs0, Nat.le_floor ?_⟩
  rw [Nat.cast_mul]
  exact mul_le_mul
    ((Nat.cast_le.mpr hrR).trans (Nat.floor_le hR))
    ((Nat.cast_le.mpr hsS).trans (Nat.floor_le hS)) (Nat.cast_nonneg _) hR

theorem positive_factor_box_iff {d k F : ℕ} (hd : 0 < d) (hk : 0 < k) :
    d ∈ Ioc 0 F ∧ k ∈ Ioc 0 F ∧ d * k ≤ F ↔ k ∈ Ioc 0 (F / d) := by
  simp only [mem_Ioc, hd, hk, true_and, Nat.le_div_iff_mul_le hd, mul_comm k d]
  constructor
  · exact fun h => h.2.2
  · intro h
    exact ⟨(Nat.le_mul_of_pos_right d hk).trans h,
      (Nat.le_mul_of_pos_left k hd).trans h, h⟩

theorem wExtractedOriginal_reducedModuli {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {R S ξ : ℝ} {z : WExtractedTuple}
    (hz : z ∈ wFactorExtractionTuples N Q a P R S ξ) :
    (wExtractedOriginal z).1.1 ∈ reducedModuli Q a ∧
      (wExtractedOriginal z).1.2 ∈ reducedModuli Q a := by
  have he := mem_wFactorExtractionTuples_iff.mp hz
  dsimp only [wExtractedOriginal]
  tauto

theorem wUniformCutoff_le_fullLevel {M Z L : ℝ}
    (hM : 0 < M) (hZ : 0 ≤ Z) (hL : 0 ≤ L)
    {q r : ℕ} (hq : q ∈ Ioc 0 ⌊L⌋₊) (hr : r ∈ Ioc 0 ⌊L⌋₊) :
    wUniformCutoff M Z q r ≤ ⌈L ^ 2 / M * Z⌉₊ := by
  obtain ⟨hq0, hqL⟩ := mem_Ioc.mp hq
  obtain ⟨hr0, hrL⟩ := mem_Ioc.mp hr
  have hl : q.lcm r ≤ q * r := by
    calc
      q.lcm r ≤ q.gcd r * q.lcm r :=
        Nat.le_mul_of_pos_left _ (Nat.gcd_pos_of_pos_left r hq0)
      _ = q * r := Nat.gcd_mul_lcm q r
  have hqr : (q.lcm r : ℝ) ≤ L ^ 2 := by
    calc
      (q.lcm r : ℝ) ≤ (q * r : ℕ) := Nat.cast_le.mpr hl
      _ ≤ L * L := by
        rw [Nat.cast_mul]
        exact mul_le_mul
          ((Nat.cast_le.mpr hqL).trans (Nat.floor_le hL))
          ((Nat.cast_le.mpr hrL).trans (Nat.floor_le hL)) (Nat.cast_nonneg _) hL
      _ = L ^ 2 := (pow_two L).symm
  exact Nat.ceil_mono
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hqr hM.le) hZ)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryExtractedAnalyticReduction

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

def wExtractedBlockExponential (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) (b : ℕ) (u : ℝ) : ℂ :=
  wFourierExponentialSum
    (frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd b)
    (fun t => wExtractedCoefficient β c₁ γ ζ t.1) a
    (fun t => (wExtractedOriginal t.1).1.1)
    (fun t => (wExtractedOriginal t.1).1.2)
    (fun t => (wExtractedOriginal t.1).2.1)
    (fun t => (wExtractedOriginal t.1).2.2) Prod.snd u

theorem wExtractedFrequencyBlock_le_max {M : ℝ} (hM : 0 < M)
    (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) (b : ℕ) :
    ∃ y ∈ Set.Icc (1 / 2 : ℝ) 3,
      (∀ z ∈ Set.Icc (1 / 2 : ℝ) 3,
        ‖wExtractedBlockExponential H N Q β c₁ γ ζ a P R S ξ b (M * z)‖ ≤
          ‖wExtractedBlockExponential H N Q β c₁ γ ζ a P R S ξ b (M * y)‖) ∧
      ‖∑ t ∈ frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd b,
        wExtractedFrequencyTerm M β c₁ γ ζ a t‖ ≤
          3 * M * ‖wExtractedBlockExponential H N Q β c₁ γ ζ a P R S ξ b (M * y)‖ := by
  exact norm_sum_wPoissonFrequency_le_three_mul_max hM _ _ _ _ _ _ _ _
    (fun _ ht => (Finset.mem_filter.mp ht).2.1)

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end

section

-- Source: MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryExtractedKeyBound

noncomputable section

open Classical Finset Filter

open scoped Topology

namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

abbrev WExtractedKey := (ℕ × ℕ × ℕ × ℕ × ℕ) × ℕ

def wExtractedKey (z : WExtractedTuple) : WExtractedKey :=
  ((wGCDTuple (wExtractedOriginal z)).key, z.1.1.1)

def wExtractedKeyBox (Y : ℝ) : Finset WExtractedKey :=
  (range (⌊Y⌋₊ + 1) ×ˢ
    (range (⌊Y⌋₊ + 1) ×ˢ
      (range (⌊Y⌋₊ + 1) ×ˢ
        (range (⌊Y⌋₊ + 1) ×ˢ range (⌊Y⌋₊ + 1))))) ×ˢ
    range (⌊Y ^ 2⌋₊ + 1)

theorem mem_wExtractedKeyBox_iff {Y : ℝ} {K : WExtractedKey} :
    K ∈ wExtractedKeyBox Y ↔
      K.1.1 ≤ ⌊Y⌋₊ ∧ K.1.2.1 ≤ ⌊Y⌋₊ ∧ K.1.2.2.1 ≤ ⌊Y⌋₊ ∧
      K.1.2.2.2.1 ≤ ⌊Y⌋₊ ∧ K.1.2.2.2.2 ≤ ⌊Y⌋₊ ∧ K.2 ≤ ⌊Y ^ 2⌋₊ := by
  simp [wExtractedKeyBox, and_assoc]

theorem wExtractedKeyBox_nonempty (Y : ℝ) : (wExtractedKeyBox Y).Nonempty :=
  ⟨((0, 0, 0, 0, 0), 0), mem_wExtractedKeyBox_iff.mpr
    ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩⟩

theorem wExtractedKeyBox_card (Y : ℝ) :
    (wExtractedKeyBox Y).card = (⌊Y⌋₊ + 1) ^ 5 * (⌊Y ^ 2⌋₊ + 1) := by
  simp only [wExtractedKeyBox, card_product, card_range]
  ring

theorem wExtractedKeyBox_card_le {Y : ℝ} (hY : 1 ≤ Y) :
    ((wExtractedKeyBox Y).card : ℝ) ≤ 128 * Y ^ 7 := by
  have hY0 : 0 ≤ Y := by linarith
  have hY2 : 1 ≤ Y ^ 2 := by nlinarith
  have hA : (⌊Y⌋₊ : ℝ) + 1 ≤ 2 * Y := by
    linarith [Nat.floor_le hY0]
  have hB : (⌊Y ^ 2⌋₊ : ℝ) + 1 ≤ 2 * Y ^ 2 := by
    linarith [Nat.floor_le (sq_nonneg Y)]
  rw [wExtractedKeyBox_card]
  push_cast
  calc
    _ ≤ (2 * Y) ^ 5 * (2 * Y ^ 2) := by gcongr
    _ = 64 * Y ^ 7 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hY0 7)

theorem wExtracted_extraction_spec {N Q : Finset ℕ} {a : ℤ}
    {P : WOriginalTuple → Prop} {R S ξ : ℝ} {z : WExtractedTuple}
    (hz : z ∈ wFactorExtractionTuples N Q a P R S ξ) :
    0 < z.1.1.1 ∧ 0 < z.1.1.2 ∧
      z.1.1.1 * z.1.1.2 =
        (wGCDTuple (wExtractedOriginal z)).δ * (wGCDTuple (wExtractedOriginal z)).δ₂ ∧
      P (wExtractedOriginal z) := by
  obtain ⟨hD, hD', _, _, _, _, _, _, _, _, _, hP, _, he, _⟩ :=
    mem_wFactorExtractionTuples_iff.mp hz
  exact ⟨(mem_Ioc.mp hD).1, (mem_Ioc.mp hD').1, he.symm, hP⟩

theorem wExtractedKey_mem_box {N Q : Finset ℕ} {a : ℤ}
    {x η R S ξ : ℝ} {z : WExtractedTuple}
    (hz : z ∈ wFactorExtractionTuples N Q a (c2FiveSmallMask x η) R S ξ) :
    wExtractedKey z ∈ wExtractedKeyBox (x ^ η) := by
  obtain ⟨_, hD', he, hP⟩ := wExtracted_extraction_spec hz
  have hd : ((wGCDTuple (wExtractedOriginal z)).d : ℝ) ≤ x ^ η := hP.1.1.1.1
  have hd₁ : ((wGCDTuple (wExtractedOriginal z)).d₁ : ℝ) ≤ x ^ η := hP.1.2
  have hδ : ((wGCDTuple (wExtractedOriginal z)).δ : ℝ) ≤ x ^ η := hP.1.1.2
  have hδ₁ : ((wGCDTuple (wExtractedOriginal z)).δ₁ : ℝ) ≤ x ^ η := hP.2.1
  have hδ₂ : ((wGCDTuple (wExtractedOriginal z)).δ₂ : ℝ) ≤ x ^ η := hP.2.2
  have hY0 : 0 ≤ x ^ η := (Nat.cast_nonneg _).trans hδ
  have hD : (z.1.1.1 : ℝ) ≤ (x ^ η) ^ 2 := by
    have hn : z.1.1.1 ≤ z.1.1.1 * z.1.1.2 := by nlinarith
    have hp : (z.1.1.1 : ℝ) ≤
        (wGCDTuple (wExtractedOriginal z)).δ * (wGCDTuple (wExtractedOriginal z)).δ₂ := by
      exact_mod_cast hn.trans_eq he
    exact hp.trans (by nlinarith [mul_le_mul hδ hδ₂ (Nat.cast_nonneg _) hY0])
  exact mem_wExtractedKeyBox_iff.mpr
    ⟨Nat.le_floor hd, Nat.le_floor hd₁, Nat.le_floor hδ,
      Nat.le_floor hδ₁, Nat.le_floor hδ₂, Nat.le_floor hD⟩

def wExtractedKeyFiber (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (a : ℤ)
    (P : WOriginalTuple → Prop) (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) :
    Finset (WExtractedTuple × ℤ) :=
  (frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd b).filter
    (fun t ↦ wExtractedKey t.1 = K)

theorem mem_wExtractedKeyFiber_iff {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ} :
    t ∈ wExtractedKeyFiber H N Q a P R S ξ b K ↔
      t ∈ frequencyBlock (wExtractedFrequencies H N Q a P R S ξ) Prod.snd b ∧
        wExtractedKey t.1 = K := by
  simp only [wExtractedKeyFiber, mem_filter]

theorem wExtractedKeyFiber_spec {H : ℕ → ℕ → ℕ} {N Q : Finset ℕ}
    {a : ℤ} {P : WOriginalTuple → Prop} {R S ξ : ℝ} {b : ℕ}
    {K : WExtractedKey} {t : WExtractedTuple × ℤ}
    (ht : t ∈ wExtractedKeyFiber H N Q a P R S ξ b K) :
    (wGCDTuple (wExtractedOriginal t.1)).key = K.1 ∧
      t.1.1.1.1 = K.2 ∧ 0 < K.2 ∧ 0 < t.1.1.1.2 ∧
      t.1.1.1.2 = K.1.2.2.1 * K.1.2.2.2.2 / K.2 := by
  obtain ⟨ht, hk⟩ := mem_wExtractedKeyFiber_iff.mp ht
  have hz := (mem_wExtractedFrequencies_iff.mp (mem_filter.mp ht).1).1
  obtain ⟨hD, hD', he, _⟩ := wExtracted_extraction_spec hz
  have hk₁ := congrArg Prod.fst hk
  have hk₂ := congrArg Prod.snd hk
  change (wGCDTuple (wExtractedOriginal t.1)).key = K.1 at hk₁
  change t.1.1.1.1 = K.2 at hk₂
  refine ⟨hk₁, hk₂, hk₂ ▸ hD, hD', ?_⟩
  rw [← hk₁, ← hk₂]
  change t.1.1.1.2 =
    ((wGCDTuple (wExtractedOriginal t.1)).δ *
      (wGCDTuple (wExtractedOriginal t.1)).δ₂) / t.1.1.1.1
  rw [← he, Nat.mul_div_cancel_left _ hD]

def wExtractedKeyExponential (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ)
    (β c₁ γ ζ : ℕ → ℝ) (a : ℤ) (P : WOriginalTuple → Prop)
    (R S ξ : ℝ) (b : ℕ) (K : WExtractedKey) (u : ℝ) : ℂ :=
  wFourierExponentialSum (wExtractedKeyFiber H N Q a P R S ξ b K)
    (fun t ↦ wExtractedCoefficient β c₁ γ ζ t.1) a
    (fun t ↦ (wExtractedOriginal t.1).1.1)
    (fun t ↦ (wExtractedOriginal t.1).1.2)
    (fun t ↦ (wExtractedOriginal t.1).2.1)
    (fun t ↦ (wExtractedOriginal t.1).2.2) Prod.snd u

theorem wExtractedBlockExponential_eq_sum_keys
    (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ)
    (a : ℤ) (x η R S ξ : ℝ) (b : ℕ) (u : ℝ) :
    wExtractedBlockExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b u =
      ∑ K ∈ wExtractedKeyBox (x ^ η),
        wExtractedKeyExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K u := by
  unfold wExtractedBlockExponential wExtractedKeyExponential wFourierExponentialSum
    wExtractedKeyFiber
  symm
  apply sum_fiberwise_of_maps_to
  intro t ht
  exact wExtractedKey_mem_box
    (mem_wExtractedFrequencies_iff.mp (mem_filter.mp ht).1).1

theorem wExtractedBlockExponential_le_keyMax
    (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ)
    (a : ℤ) (x η R S ξ : ℝ) (b : ℕ) (u : ℝ) :
    ∃ K ∈ wExtractedKeyBox (x ^ η),
      (∀ K' ∈ wExtractedKeyBox (x ^ η),
        ‖wExtractedKeyExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K' u‖ ≤
          ‖wExtractedKeyExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K u‖) ∧
      ‖wExtractedBlockExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b u‖ ≤
        ((wExtractedKeyBox (x ^ η)).card : ℝ) *
          ‖wExtractedKeyExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K u‖ := by
  obtain ⟨K, hK, hmax⟩ := exists_max_image (wExtractedKeyBox (x ^ η))
    (fun K ↦ ‖wExtractedKeyExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K u‖)
    (wExtractedKeyBox_nonempty _)
  refine ⟨K, hK, hmax, ?_⟩
  rw [wExtractedBlockExponential_eq_sum_keys]
  exact (norm_sum_le _ _).trans (by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul (wExtractedKeyBox (x ^ η))
      (fun K ↦ ‖wExtractedKeyExponential H N Q β c₁ γ ζ a
        (c2FiveSmallMask x η) R S ξ b K u‖) _ hmax)

theorem wExtractedBlockExponential_le_keyMax_power
    (H : ℕ → ℕ → ℕ) (N Q : Finset ℕ) (β c₁ γ ζ : ℕ → ℝ)
    (a : ℤ) (x η R S ξ : ℝ) (b : ℕ) (u : ℝ) (hY : 1 ≤ x ^ η) :
    ∃ K ∈ wExtractedKeyBox (x ^ η),
      ‖wExtractedBlockExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b u‖ ≤
        128 * (x ^ η) ^ 7 *
          ‖wExtractedKeyExponential H N Q β c₁ γ ζ a (c2FiveSmallMask x η) R S ξ b K u‖ := by
  obtain ⟨K, hK, _, hb⟩ := wExtractedBlockExponential_le_keyMax H N Q β c₁ γ ζ a x η R S ξ b u
  exact ⟨K, hK, hb.trans (mul_le_mul_of_nonneg_right
    (wExtractedKeyBox_card_le hY) (norm_nonneg _))⟩

end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

end

end
