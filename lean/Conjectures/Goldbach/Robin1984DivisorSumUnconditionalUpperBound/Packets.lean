import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Tangent

section



namespace Robin1984

noncomputable section

private theorem exp_one_lt_2719_div_1000 :
    Real.exp 1 < (2719 : Real) / 1000 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (1 : Real)) (by norm_num) (by norm_num)
      (n := 9) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_12_div_25_lt_1617_div_1000 :
    Real.exp ((12 : Real) / 25) < (1617 : Real) / 1000 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (12 : Real) / 25) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_3_div_5_lt_1823_div_1000 :
    Real.exp ((3 : Real) / 5) < (1823 : Real) / 1000 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (3 : Real) / 5) (by norm_num) (by norm_num)
      (n := 9) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_191_div_200_lt_13_div_5 :
    Real.exp ((191 : Real) / 200) < (13 : Real) / 5 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (191 : Real) / 200) (by norm_num) (by norm_num)
      (n := 10) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]


theorem ca5040To55440Cutoff_lt_one_div_27 :
    ca5040To55440Cutoff < (1 : Real) / 27 := by
  rw [<- ca5040To55440Event_threshold_eq_cutoff]
  apply event_threshold_lt_one_div_nat_of_gainRatio_pow_lt_prime
    (e := ca5040To55440Event) (N := 27) (by norm_num)
  norm_num [ca5040To55440Event, Robin1984.layerEventOfPrime,
    Robin1984.eventGainRatio]


private theorem log_143_lt_five :
    Real.log 143 < 5 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : Real) < 143)]
  refine lt_of_lt_of_le ?_
    (Real.sum_le_exp_of_nonneg (by norm_num : (0 : Real) <= 5) 10)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]


theorem ca5040To55440Cutoff_mul_log_143_lt_five_div_27 :
    ca5040To55440Cutoff * Real.log 143 < (5 : Real) / 27 := by
  have hLogPos : 0 < Real.log (143 : Real) := Real.log_pos (by norm_num)
  calc
    ca5040To55440Cutoff * Real.log 143 <
        ((1 : Real) / 27) * Real.log 143 :=
      mul_lt_mul_of_pos_right ca5040To55440Cutoff_lt_one_div_27 hLogPos
    _ < ((1 : Real) / 27) * 5 := by
      exact mul_lt_mul_of_pos_left log_143_lt_five (by norm_num)
    _ = (5 : Real) / 27 := by ring

theorem sigmaOneNat_5040_eq_19344 :
    Robin1984.Core.sigmaOneNat 5040 = 19344 := by
  change ArithmeticFunction.sigma 1 5040 = 19344
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (by decide : 5040 ≠ 0)]
  decide +kernel

theorem abundancy_5040_eq_403_div_105 :
    abundancy 5040 = (403 : Real) / 105 := by
  unfold abundancy
  rw [sigmaOneNat_5040_eq_19344]
  norm_num

theorem log_abundancy_5040_lt_269_div_200 :
    Real.log (abundancy 5040) < (269 : Real) / 200 := by
  rw [abundancy_5040_eq_403_div_105]
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : Real) < 403 / 105)]
  refine lt_of_lt_of_le ?_
    (Real.sum_le_exp_of_nonneg (by norm_num : (0 : Real) <= 269 / 200) 11)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]


private theorem exp_337_div_25_lt_720720 :
    Real.exp ((337 : Real) / 25) < 720720 := by
  calc
    Real.exp ((337 : Real) / 25) =
        Real.exp 1 ^ 13 * Real.exp ((12 : Real) / 25) := by
      rw [show (337 : Real) / 25 = 13 * 1 + 12 / 25 by norm_num,
        Real.exp_add]
      congr 1
      simpa only [Nat.cast_ofNat, mul_one] using
        (Real.exp_nat_mul (1 : Real) 13)
    _ < ((2719 : Real) / 1000) ^ 13 * Real.exp ((12 : Real) / 25) := by
      gcongr
      exact exp_one_lt_2719_div_1000
    _ < ((2719 : Real) / 1000) ^ 13 * ((1617 : Real) / 1000) := by
      gcongr
      exact exp_12_div_25_lt_1617_div_1000
    _ < 720720 := by norm_num

private theorem exp_13_div_5_lt_337_div_25 :
    Real.exp ((13 : Real) / 5) < (337 : Real) / 25 := by
  calc
    Real.exp ((13 : Real) / 5) =
        Real.exp 1 ^ 2 * Real.exp ((3 : Real) / 5) := by
      rw [show (13 : Real) / 5 = 2 * 1 + 3 / 5 by norm_num,
        Real.exp_add]
      congr 1
      simpa only [Nat.cast_ofNat, mul_one] using
        (Real.exp_nat_mul (1 : Real) 2)
    _ < ((2719 : Real) / 1000) ^ 2 * Real.exp ((3 : Real) / 5) := by
      gcongr
      exact exp_one_lt_2719_div_1000
    _ < ((2719 : Real) / 1000) ^ 2 * ((1823 : Real) / 1000) := by
      gcongr
      exact exp_3_div_5_lt_1823_div_1000
    _ < (337 : Real) / 25 := by norm_num

theorem log_log_log_720720_gt_191_div_200 :
    (191 : Real) / 200 <
      Real.log (Real.log (Real.log (720720 : Real))) := by
  have hLog :
      (337 : Real) / 25 < Real.log (720720 : Real) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : Real) < 720720)]
    exact exp_337_div_25_lt_720720
  have hLogPos : 0 < Real.log (720720 : Real) := by positivity
  have hLogLog :
      (13 : Real) / 5 < Real.log (Real.log (720720 : Real)) := by
    rw [Real.lt_log_iff_exp_lt hLogPos]
    exact exp_13_div_5_lt_337_div_25.trans hLog
  have hLogLogPos : 0 < Real.log (Real.log (720720 : Real)) := by positivity
  rw [Real.lt_log_iff_exp_lt hLogLogPos]
  exact exp_191_div_200_lt_13_div_5.trans hLogLog

open Finset Filter
open scoped Topology
private theorem log_step (x : ℝ) (hx : 0<x) :
    Real.log ((x+1)/x) ≤ (1/x+1/(x+1))/2 := by
  let z := 1/(2*x+1)
  have hz : 0≤z := by dsimp [z];positivity
  have h1 : z<1 := by dsimp [z];rw [div_lt_one (by positivity)];linarith
  have h := Real.log_div_le_sum_range_add hz h1 0
  simp only [range_zero,sum_empty,mul_zero,zero_add,pow_one] at h
  have hratio : (1+z)/(1-z)=(x+1)/x := by dsimp [z];field_simp;ring
  rw [hratio] at h
  have he : 2*(z/(1-z^2))=(1/x+1/(x+1))/2 := by
    have hd : 0 < 1-z^2 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+z by linarith)]
    field_simp [hd.ne',hx.ne',show x+1≠0 by positivity]
    dsimp [z]
    field_simp
    ring
  linarith only [h,he]

lemma gamma_lower (k : ℕ) (hk : 0<k) :
    (harmonic k:ℝ)-Real.log k-1/(2*k) ≤ Real.eulerMascheroniConstant := by
  let v (j : ℕ) := (harmonic (j+1):ℝ)-Real.log (j+1:ℕ)-1/(2*(j+1:ℕ))
  have mono : Monotone v := by
    apply monotone_nat_of_le_succ
    intro j
    let x : ℝ := (j:ℝ)+1
    have hx : 0<x := by dsimp [x];positivity
    have hh := log_step x hx
    rw [Real.log_div (by positivity) hx.ne'] at hh
    have hsplit : 1/(2*x)=1/x/2 := by rw [div_div, mul_comm]
    have hsplit' : 1/(2*(x+1))=1/(x+1)/2 := by rw [div_div, mul_comm]
    dsimp only [v]
    rw [harmonic_succ (j+1)]
    push_cast
    change _ ≤ (harmonic (j+1):ℝ)+(x+1)⁻¹-Real.log (x+1)-1/(2*(x+1))
    change (harmonic (j+1):ℝ)-Real.log x-1/(2*x) ≤ _
    rw [hsplit,hsplit',←one_div]
    linarith only [hh]
  have ht : Tendsto v atTop (𝓝 Real.eulerMascheroniConstant) := by
    have h₁ := Real.tendsto_harmonic_sub_log.comp (tendsto_add_atTop_nat 1)
    have hz : Tendsto (fun n : ℕ => 1/(2*((n+1:ℕ):ℝ))) atTop (𝓝 0) := by
      have z := (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const 2
      simpa [Function.comp_def, Nat.cast_add,div_eq_mul_inv,mul_comm] using z.comp (tendsto_add_atTop_nat 1)
    simpa [v,Function.comp_def] using h₁.sub hz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  exact mono.ge_of_tendsto ht j

theorem wavePortGammaFloor : (57718:ℝ)/100000 ≤ Real.eulerMascheroniConstant := by
  have h := gamma_lower 64 (by decide)
  have hlo : (harmonic 64:ℝ) ≥ (474389:ℝ)/100000 := by
    have hv : harmonic 64 ≥ (474389:ℚ)/100000 := by norm_num [harmonic,Finset.sum_range_succ]
    have hc := (Rat.cast_le (K:=ℝ)).2 hv
    push_cast at hc
    exact hc
  have h₆₄ : Real.log 64 = 6*Real.log 2 := by rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow];norm_num
  norm_num only [Nat.cast_ofNat] at h
  rw [h₆₄] at h
  linarith only [h,Real.log_two_lt_d9,hlo]

theorem seventy_two_div_125_lt_eulerMascheroniConstant : (72:ℝ)/125 < Real.eulerMascheroniConstant := by linarith only [wavePortGammaFloor]

theorem ca5040RobinLogTangentGapAtLog_720720_pos :
    0 < ca5040RobinLogTangentGapAtLog
      (Real.log (720720 : Real)) := by
  have hLogRatio :
      Real.log (720720 : Real) - Real.log (5040 : Real) = Real.log 143 := by
    rw [show (720720 : Real) = 5040 * 143 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold ca5040RobinLogTangentGapAtLog
  rw [hLogRatio]
  linarith [seventy_two_div_125_lt_eulerMascheroniConstant,
    log_log_log_720720_gt_191_div_200,
    log_abundancy_5040_lt_269_div_200,
    ca5040To55440Cutoff_mul_log_143_lt_five_div_27]


end

end Robin1984
end

section


namespace Robin1984

noncomputable section

private theorem exp_one_lt_27183_div_10000 :
    Real.exp 1 < (27183 : Real) / 10000 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (1 : Real)) (by norm_num) (by norm_num)
      (n := 12) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_93_div_100_lt_507_div_200 :
    Real.exp ((93 : Real) / 100) < (507 : Real) / 200 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (93 : Real) / 100) (by norm_num) (by norm_num)
      (n := 16) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_3917_div_5000_lt_2189_div_1000 :
    Real.exp ((3917 : Real) / 5000) < (2189 : Real) / 1000 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (3917 : Real) / 5000) (by norm_num) (by norm_num)
      (n := 16) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_189_div_1000_lt_12081_div_10000 :
    Real.exp ((189 : Real) / 1000) < (12081 : Real) / 10000 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (189 : Real) / 1000) (by norm_num) (by norm_num)
      (n := 10) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_2189_div_1000_lt_893_div_100 :
    Real.exp ((2189 : Real) / 1000) < (893 : Real) / 100 := by
  calc
    Real.exp ((2189 : Real) / 1000) =
        Real.exp 1 ^ 2 * Real.exp ((189 : Real) / 1000) := by
      rw [show (2189 : Real) / 1000 = 2 * 1 + 189 / 1000 by norm_num,
        Real.exp_add]
      congr 1
      simpa only [Nat.cast_ofNat, mul_one] using
        (Real.exp_nat_mul (1 : Real) 2)
    _ < ((27183 : Real) / 10000) ^ 2 *
        Real.exp ((189 : Real) / 1000) := by
      gcongr
      exact exp_one_lt_27183_div_10000
    _ < ((27183 : Real) / 10000) ^ 2 *
        ((12081 : Real) / 10000) := by
      gcongr
      exact exp_189_div_1000_lt_12081_div_10000
    _ < (893 : Real) / 100 := by norm_num

private theorem exp_893_div_100_lt_7560 :
    Real.exp ((893 : Real) / 100) < 7560 := by
  calc
    Real.exp ((893 : Real) / 100) =
        Real.exp 1 ^ 8 * Real.exp ((93 : Real) / 100) := by
      rw [show (893 : Real) / 100 = 8 * 1 + 93 / 100 by norm_num,
        Real.exp_add]
      congr 1
      simpa only [Nat.cast_ofNat, mul_one] using
        (Real.exp_nat_mul (1 : Real) 8)
    _ < ((27183 : Real) / 10000) ^ 8 *
        Real.exp ((93 : Real) / 100) := by
      gcongr
      exact exp_one_lt_27183_div_10000
    _ < ((27183 : Real) / 10000) ^ 8 * ((507 : Real) / 200) := by
      gcongr
      exact exp_93_div_100_lt_507_div_200
    _ < 7560 := by norm_num

private theorem exp_3_div_50_lt_531_div_500 :
    Real.exp ((3 : Real) / 50) < (531 : Real) / 500 := by
  refine lt_of_le_of_lt
    (Real.exp_bound' (x := (3 : Real) / 50) (by norm_num) (by norm_num)
      (n := 8) (by norm_num)) ?_
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

private theorem exp_103_div_50_lt_eight :
    Real.exp ((103 : Real) / 50) < 8 := by
  calc
    Real.exp ((103 : Real) / 50) =
        Real.exp 1 ^ 2 * Real.exp ((3 : Real) / 50) := by
      rw [show (103 : Real) / 50 = 2 * 1 + 3 / 50 by norm_num,
        Real.exp_add]
      congr 1
      simpa only [Nat.cast_ofNat, mul_one] using
        (Real.exp_nat_mul (1 : Real) 2)
    _ < ((27183 : Real) / 10000) ^ 2 *
        Real.exp ((3 : Real) / 50) := by
      gcongr
      exact exp_one_lt_27183_div_10000
    _ < ((27183 : Real) / 10000) ^ 2 * ((531 : Real) / 500) := by
      gcongr
      exact exp_3_div_50_lt_531_div_500
    _ < 8 := by norm_num

private theorem exp_eight_lt_5041 :
    Real.exp 8 < 5041 := by
  calc
    Real.exp 8 = Real.exp 1 ^ 8 := by
      simpa only [Nat.cast_ofNat, mul_one] using
        (Real.exp_nat_mul (1 : Real) 8)
    _ < ((27183 : Real) / 10000) ^ 8 := by
      gcongr
      exact exp_one_lt_27183_div_10000
    _ < 5041 := by norm_num

private theorem log_three_halves_lt_203_div_500 :
    Real.log ((3 : Real) / 2) < (203 : Real) / 500 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : Real) < 3 / 2)]
  refine lt_of_lt_of_le ?_
    (Real.sum_le_exp_of_nonneg
      (by norm_num : (0 : Real) <= 203 / 500) 6)
  norm_num [Finset.sum_range_succ, Nat.factorial_succ]

theorem ca5040To55440Cutoff_mul_log_three_halves_lt_203_div_13500 :
    ca5040To55440Cutoff * Real.log ((3 : Real) / 2) <
      (203 : Real) / 13500 := by
  have hLogPos : 0 < Real.log ((3 : Real) / 2) :=
    Real.log_pos (by norm_num)
  calc
    ca5040To55440Cutoff * Real.log ((3 : Real) / 2) <
        ((1 : Real) / 27) * Real.log ((3 : Real) / 2) :=
      mul_lt_mul_of_pos_right ca5040To55440Cutoff_lt_one_div_27 hLogPos
    _ < ((1 : Real) / 27) * ((203 : Real) / 500) := by
      exact mul_lt_mul_of_pos_left log_three_halves_lt_203_div_500
        (by norm_num)
    _ = (203 : Real) / 13500 := by ring

theorem five_hundred_seventy_seven_div_1000_lt_eulerMascheroniConstant : (577:ℝ)/1000 < Real.eulerMascheroniConstant := by linarith only [wavePortGammaFloor]

theorem log_log_log_7560_gt_3917_div_5000 :
    (3917 : Real) / 5000 <
      Real.log (Real.log (Real.log (7560 : Real))) := by
  have hLog : (893 : Real) / 100 < Real.log (7560 : Real) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : Real) < 7560)]
    exact exp_893_div_100_lt_7560
  have hLogPos : 0 < Real.log (7560 : Real) := by positivity
  have hLogLog :
      (2189 : Real) / 1000 < Real.log (Real.log (7560 : Real)) := by
    rw [Real.lt_log_iff_exp_lt hLogPos]
    exact exp_2189_div_1000_lt_893_div_100.trans hLog
  have hLogLogPos : 0 < Real.log (Real.log (7560 : Real)) := by
    positivity
  rw [Real.lt_log_iff_exp_lt hLogLogPos]
  exact exp_3917_div_5000_lt_2189_div_1000.trans hLogLog

theorem ca5040RobinLogTangentGapAtLog_7560_pos :
    0 < ca5040RobinLogTangentGapAtLog
      (Real.log (7560 : Real)) := by
  have hLogRatio :
      Real.log (7560 : Real) - Real.log (5040 : Real) =
        Real.log ((3 : Real) / 2) := by
    rw [show (7560 : Real) = 5040 * (3 / 2) by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
    ring
  unfold ca5040RobinLogTangentGapAtLog
  rw [hLogRatio]
  linarith [five_hundred_seventy_seven_div_1000_lt_eulerMascheroniConstant,
    log_log_log_7560_gt_3917_div_5000,
    log_abundancy_5040_lt_269_div_200,
    ca5040To55440Cutoff_mul_log_three_halves_lt_203_div_13500]

/-- The common CA tangent covers every startup integer from 7560 onward. -/
theorem strictRobinInequality_startup_from_7560
    {n : Nat} (hLower : 7560 <= n) (hUpper : n < 720720) :
    Robin1984.Core.NativeRobinInequality n := by
  apply strictRobinInequality_of_commonStartupTangentEndpoints
    (L := 7560) (U := 720720)
  . norm_num
  . norm_num
  . exact hLower
  . omega
  . exact ca5040RobinLogTangentGapAtLog_7560_pos
  . exact ca5040RobinLogTangentGapAtLog_720720_pos

theorem exp_eulerMascheroniConstant_gt_177_div_100 :
    (177 : Real) / 100 < Real.exp Real.eulerMascheroniConstant := by
  have hTaylor :
      (177 : Real) / 100 < Real.exp ((72 : Real) / 125) := by
    refine lt_of_lt_of_le ?_
      (Real.sum_le_exp_of_nonneg
        (by norm_num : (0 : Real) <= 72 / 125) 7)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  exact hTaylor.trans
    (Real.exp_lt_exp.mpr seventy_two_div_125_lt_eulerMascheroniConstant)

theorem one_hundred_three_div_50_lt_log_log_of_5041_le
    {n : Nat} (hLower : 5041 <= n) :
    (103 : Real) / 50 < Real.log (Real.log (n : Real)) := by
  have hLog5041 : (8 : Real) < Real.log (5041 : Real) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : Real) < 5041)]
    exact exp_eight_lt_5041
  have hLog5041Pos : 0 < Real.log (5041 : Real) := by positivity
  have hFixed :
      (103 : Real) / 50 < Real.log (Real.log (5041 : Real)) := by
    rw [Real.lt_log_iff_exp_lt hLog5041Pos]
    exact exp_103_div_50_lt_eight.trans hLog5041
  have hCast : (5041 : Real) <= (n : Real) := by exact_mod_cast hLower
  have hLogMono :
      Real.log (5041 : Real) <= Real.log (n : Real) :=
    Real.log_le_log (by norm_num) hCast
  have hLogLogMono :
      Real.log (Real.log (5041 : Real)) <=
        Real.log (Real.log (n : Real)) :=
    Real.log_le_log hLog5041Pos hLogMono
  exact hFixed.trans_le hLogLogMono

/-- The exact rational divisor-sum envelope closes Robin on the remaining
finite block. -/
theorem strictRobinInequality_of_sigmaOneNat_le_127_div_35
    {n : Nat} (hLower : 5041 <= n)
    (hSigma : 35 * Robin1984.Core.sigmaOneNat n <= 127 * n) :
    Robin1984.Core.NativeRobinInequality n := by
  have hn : 0 < n := by omega
  have hnReal : (0 : Real) < (n : Real) := by exact_mod_cast hn
  have hSigmaCast :
      (35 : Real) * Robin1984.Core.sigmaOneNat n <=
        127 * (n : Real) := by
    exact_mod_cast hSigma
  have hSigmaLinear :
      (Robin1984.Core.sigmaOneNat n : Real) <=
        ((127 : Real) / 35) * n := by
    nlinarith
  have hAbundancy : abundancy n <= (127 : Real) / 35 := by
    unfold abundancy
    calc
      (Robin1984.Core.sigmaOneNat n : Real) / n <=
          (((127 : Real) / 35) * n) / n :=
        div_le_div_of_nonneg_right hSigmaLinear hnReal.le
      _ = (127 : Real) / 35 := by field_simp [hnReal.ne']
  have hExp := exp_eulerMascheroniConstant_gt_177_div_100
  have hLogLog := one_hundred_three_div_50_lt_log_log_of_5041_le hLower
  have hProduct :
      ((177 : Real) / 100) * ((103 : Real) / 50) <
        Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (n : Real)) := by
    calc
      ((177 : Real) / 100) * ((103 : Real) / 50) <
          Real.exp Real.eulerMascheroniConstant * ((103 : Real) / 50) :=
        mul_lt_mul_of_pos_right hExp (by norm_num)
      _ < Real.exp Real.eulerMascheroniConstant *
          Real.log (Real.log (n : Real)) :=
        mul_lt_mul_of_pos_left hLogLog (Real.exp_pos _)
  have hBound : (127 : Real) / 35 < robinBoundRatio n := by
    unfold robinBoundRatio
    exact (by norm_num : (127 : Real) / 35 <
      (177 / 100) * (103 / 50)).trans hProduct
  exact (strictRobinInequality_iff_abundancy_lt_bound hn).mpr
    (hAbundancy.trans_lt hBound)

end

end Robin1984
end

section



namespace Robin1984.FiniteSupport

/-- Exact simplified gain for adding the `j`th exponent at base `q`.

This is the algebraic form

```text
log ((1 - q^(-(j+1))) / (1 - q^(-j)))
  = log (1 + (q - 1) / (q * (q^j - 1))).
```

The bridge back to `Event.gain` is proved below, so this expression can be
used for concrete event packets.
-/
noncomputable def simplifiedLayerGain (q : Real) (j : Nat) : Real :=
  Real.log (1 + (q - 1) / (q * (q ^ j - 1)))


theorem pow_sub_one_pos_of_one_lt_of_pos_nat
    {q : Real} {j : Nat} (hq : 1 < q) (hj : 0 < j) :
    0 < q ^ j - 1 := by
  have hqnonneg : 0 <= q := le_of_lt (lt_trans zero_lt_one hq)
  have hpow : 1 < q ^ j :=
    (one_lt_pow_iff_of_nonneg hqnonneg hj.ne').mpr hq
  linarith

/-- Denominator of the fixed-layer gain fraction, written as a finite
geometric sum. -/
noncomputable def simplifiedLayerGainDenomSum (q : Real) (j : Nat) : Real :=
  (Finset.range j).sum (fun i => q ^ (i + 1))

/-- The finite geometric sum is the exact denominator
`q * (q^j - 1) / (q - 1)` appearing in the simplified layer gain. -/
theorem simplifiedLayerGainDenomSum_eq
    {q : Real} {j : Nat} (hq : 1 < q) :
    simplifiedLayerGainDenomSum q j =
      q * (q ^ j - 1) / (q - 1) := by
  unfold simplifiedLayerGainDenomSum
  rw [show (Finset.range j).sum (fun i => q ^ (i + 1)) =
      q * (Finset.range j).sum (fun i => q ^ i) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [pow_succ]
    ring]
  have hqne : Ne q 1 := by linarith
  rw [geom_sum_eq hqne j]
  ring

/-- The denominator sum is positive for positive layer index. -/
theorem simplifiedLayerGainDenomSum_pos
    {q : Real} {j : Nat} (hq : 1 < q) (hj : 0 < j) :
    0 < simplifiedLayerGainDenomSum q j := by
  unfold simplifiedLayerGainDenomSum
  apply Finset.sum_pos
  intro i _hi
  exact pow_pos (lt_trans zero_lt_one hq) (i + 1)
  exact Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hj)

/-- Power monotonicity over nonnegative real bases, specialized to natural
exponents. -/
theorem real_natPow_mono_of_nonneg
    {a b : Real} (ha : 0 <= a) (hab : a <= b) (n : Nat) :
    a ^ n <= b ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hb : 0 <= b := le_trans ha hab
      have hb_pow : 0 <= b ^ n := pow_nonneg hb n
      have hmul := mul_le_mul ih hab ha hb_pow
      simpa [pow_succ] using hmul


/-- The fixed-layer denominator sum is monotone in the base. -/
theorem simplifiedLayerGainDenomSum_mono
    {a b : Real} {j : Nat} (ha : 0 <= a) (hab : a <= b) :
    simplifiedLayerGainDenomSum a j <= simplifiedLayerGainDenomSum b j := by
  unfold simplifiedLayerGainDenomSum
  apply Finset.sum_le_sum
  intro i _hi
  exact real_natPow_mono_of_nonneg ha hab (i + 1)

/-- For a fixed layer `j`, the rational part of the simplified gain is
decreasing as the prime base grows. -/
theorem simplifiedLayerGain_fraction_le_of_base_le
    {a b : Real} {j : Nat}
    (ha : 1 < a) (hab : a <= b) (hj : 0 < j) :
    (b - 1) / (b * (b ^ j - 1)) <=
      (a - 1) / (a * (a ^ j - 1)) := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hSa := simplifiedLayerGainDenomSum_eq (q := a) (j := j) ha
  have hSb := simplifiedLayerGainDenomSum_eq (q := b) (j := j) hb
  have hSa_pos := simplifiedLayerGainDenomSum_pos (q := a) (j := j) ha hj
  have hSle := simplifiedLayerGainDenomSum_mono (a := a) (b := b) (j := j)
    (le_of_lt (lt_trans zero_lt_one ha)) hab
  have hinv :
      1 / simplifiedLayerGainDenomSum b j <=
        1 / simplifiedLayerGainDenomSum a j :=
    one_div_le_one_div_of_le hSa_pos hSle
  have ha_pos : 0 < a := lt_trans zero_lt_one ha
  have hb_pos : 0 < b := lt_trans zero_lt_one hb
  have haj_pos : 0 < a ^ j - 1 :=
    pow_sub_one_pos_of_one_lt_of_pos_nat ha hj
  have hbj_pos : 0 < b ^ j - 1 :=
    pow_sub_one_pos_of_one_lt_of_pos_nat hb hj
  have hA :
      1 / simplifiedLayerGainDenomSum a j =
        (a - 1) / (a * (a ^ j - 1)) := by
    rw [hSa]
    field_simp [ne_of_gt ha_pos, ne_of_gt haj_pos,
      sub_ne_zero.mpr (ne_of_gt ha)]
  have hB :
      1 / simplifiedLayerGainDenomSum b j =
        (b - 1) / (b * (b ^ j - 1)) := by
    rw [hSb]
    field_simp [ne_of_gt hb_pos, ne_of_gt hbj_pos,
      sub_ne_zero.mpr (ne_of_gt hb)]
  rwa [hA, hB] at hinv

/-- For a fixed layer `j`, the simplified layer gain is antitone in the
prime base. -/
theorem simplifiedLayerGain_le_of_base_le
    {a b : Real} {j : Nat}
    (ha : 1 < a) (hab : a <= b) (hj : 0 < j) :
    simplifiedLayerGain b j <= simplifiedLayerGain a j := by
  have hfrac :=
    simplifiedLayerGain_fraction_le_of_base_le
      (a := a) (b := b) (j := j) ha hab hj
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hb_num : 0 < b - 1 := by linarith
  have hb_den : 0 < b * (b ^ j - 1) :=
    mul_pos (lt_trans zero_lt_one hb)
      (pow_sub_one_pos_of_one_lt_of_pos_nat hb hj)
  have hb_arg :
      0 < 1 + (b - 1) / (b * (b ^ j - 1)) := by
    have hfrac_pos : 0 < (b - 1) / (b * (b ^ j - 1)) :=
      div_pos hb_num hb_den
    linarith
  have harg_le :
      1 + (b - 1) / (b * (b ^ j - 1)) <=
        1 + (a - 1) / (a * (a ^ j - 1)) := by
    linarith
  unfold simplifiedLayerGain
  exact Real.log_le_log hb_arg harg_le


end Robin1984.FiniteSupport
end

section


namespace Robin1984

noncomputable section

/-- Native event gains agree with the simplified fixed-layer expression used
by the exact cutoff/KKT library. -/
theorem event_gain_eq_caSimplifiedLayerGain
    (e : Robin1984.Event) :
    e.gain = Robin1984.FiniteSupport.simplifiedLayerGain (e.p : Real) e.j := by
  unfold Robin1984.Event.gain Robin1984.FiniteSupport.simplifiedLayerGain
  have hExp1 :
      -((e.j : Int) + 1) = -(((e.j + 1 : Nat) : Int)) := by
    omega
  have hExp0 : -((e.j : Int)) = -(((e.j : Nat) : Int)) := rfl
  rw [hExp1, hExp0]
  rw [zpow_neg, zpow_natCast]
  rw [zpow_neg, zpow_natCast]
  have hp : 1 < (e.p : Real) := by
    exact_mod_cast e.hp.one_lt
  have hp0 : Ne (e.p : Real) 0 :=
    ne_of_gt (lt_trans zero_lt_one hp)
  have hpowj_gt : 1 < (e.p : Real) ^ e.j := by
    have hp_nonneg : 0 <= (e.p : Real) :=
      le_of_lt (lt_trans zero_lt_one hp)
    exact (one_lt_pow_iff_of_nonneg hp_nonneg e.hj.ne').mpr hp
  have hpowj_pos : 0 < (e.p : Real) ^ e.j :=
    lt_trans zero_lt_one hpowj_gt
  have hpowj_ne : Ne ((e.p : Real) ^ e.j - 1) 0 :=
    ne_of_gt (by linarith)
  have hden_left :
      Ne (1 - Inv.inv ((e.p : Real) ^ e.j)) 0 := by
    intro hzero
    have hmul :=
      congrArg (fun x : Real => x * ((e.p : Real) ^ e.j)) hzero
    field_simp [ne_of_gt hpowj_pos] at hmul
    linarith
  have hratio :
      (1 - Inv.inv ((e.p : Real) ^ (e.j + 1))) /
          (1 - Inv.inv ((e.p : Real) ^ e.j)) =
        1 + ((e.p : Real) - 1) /
          ((e.p : Real) * ((e.p : Real) ^ e.j - 1)) := by
    field_simp [hp0, hpowj_ne, hden_left]
    ring
  exact congrArg Real.log hratio


end

end Robin1984
end

section



namespace Robin1984.FiniteSupport

noncomputable section


/-- Positivity of the fixed-layer gain. -/
theorem simplifiedLayerGain_pos
    {q : Real} {j : Nat} (hq : 1 < q) (hj : 0 < j) :
    0 < simplifiedLayerGain q j := by
  unfold simplifiedLayerGain
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  have hnum : 0 < q - 1 := by linarith
  have hpow : 0 < q ^ j - 1 :=
    pow_sub_one_pos_of_one_lt_of_pos_nat hq hj
  have hden : 0 < q * (q ^ j - 1) := mul_pos hqpos hpow
  have hfrac : 0 < (q - 1) / (q * (q ^ j - 1)) := div_pos hnum hden
  exact Real.log_pos (by linarith)

/-- For a fixed layer index, the gain-per-log-cost threshold is antitone in
the base.  This is the formal reason each layer is an initial segment of primes once a
frontier base is known. -/
theorem simplifiedLayerThreshold_le_of_base_le
    {a b : Real} {j : Nat}
    (ha : 1 < a) (hab : a <= b) (hj : 0 < j) :
    simplifiedLayerGain b j / Real.log b <=
      simplifiedLayerGain a j / Real.log a := by
  have hb : 1 < b := lt_of_lt_of_le ha hab
  have hgain_le := simplifiedLayerGain_le_of_base_le
    (a := a) (b := b) (j := j) ha hab hj
  have hgain_b_nonneg : 0 <= simplifiedLayerGain b j :=
    le_of_lt (simplifiedLayerGain_pos hb hj)
  have hlog_a_pos : 0 < Real.log a := Real.log_pos ha
  have hlog_le : Real.log a <= Real.log b :=
    Real.log_le_log (lt_trans zero_lt_one ha) hab
  calc
    simplifiedLayerGain b j / Real.log b <=
        simplifiedLayerGain b j / Real.log a := by
          exact div_le_div_of_nonneg_left hgain_b_nonneg hlog_a_pos hlog_le
    _ <= simplifiedLayerGain a j / Real.log a := by
          exact div_le_div_of_nonneg_right hgain_le (le_of_lt hlog_a_pos)


end

end Robin1984.FiniteSupport
end

section


namespace Robin1984

noncomputable section

private theorem robin_div_le_iff_pos {a b c : Real} (hc : 0 < c) :
    a / c <= b <-> a <= b * c := by
  constructor
  . intro h
    calc
      a = (a / c) * c := by field_simp
      _ <= b * c := mul_le_mul_of_nonneg_right h hc.le
  . intro h
    calc
      a / c <= (b * c) / c := div_le_div_of_nonneg_right h hc.le
      _ = b := by field_simp

private theorem robin_le_div_iff_pos {a b c : Real} (hc : 0 < c) :
    a <= b / c <-> a * c <= b := by
  constructor
  . intro h
    calc
      a * c <= (b / c) * c := mul_le_mul_of_nonneg_right h hc.le
      _ = b := by field_simp
  . intro h
    calc
      a = (a * c) / c := by field_simp
      _ <= b / c := div_le_div_of_nonneg_right h hc.le

def robinRawEventWeight (lambda : Real) (v : Prod Nat Nat) : Real :=
  Robin1984.FiniteSupport.simplifiedLayerGain (v.1 : Real) v.2 - lambda * Real.log v.1

def robinLayerBox (cuts : List Nat) : Finset (Prod Nat Nat) :=
  (Finset.range cuts.length).biUnion (fun i =>
    (Nat.primesLE cuts[i]!).image (fun p => (p, i + 1)))

theorem robinLayerBox_mem {cuts : List Nat} {p j : Nat} :
    Membership.mem (robinLayerBox cuts) (p, j) <->
      And (0 < j) (And (j <= cuts.length)
        (And (Nat.Prime p) (p <= cuts[j - 1]!))) := by
  classical
  unfold robinLayerBox
  constructor
  . intro h
    choose i hi using Finset.mem_biUnion.mp h
    choose q hq using Finset.mem_image.mp hi.2
    have hEq : And (q = p) (i + 1 = j) := Prod.mk.inj hq.2
    have hp := Nat.mem_primesLE.mp hq.1
    have hiLt := Finset.mem_range.mp hi.1
    have hiEq : i = j - 1 := by omega
    have hqEq := hEq.1
    subst q
    subst i
    exact And.intro (by omega) (And.intro (by omega) (And.intro hp.2 hp.1))
  . intro h
    apply Finset.mem_biUnion.mpr
    refine Exists.intro (j - 1) (And.intro (Finset.mem_range.mpr (by omega)) ?_)
    apply Finset.mem_image.mpr
    exact Exists.intro p (And.intro (Nat.mem_primesLE.mpr (And.intro h.2.2.2 h.2.2.1))
      (by congr 1; omega))

theorem robinRawEventWeight_event (lambda : Real) (e : Robin1984.Event) :
    robinRawEventWeight lambda (e.p, e.j) = Robin1984.eventReducedWeight lambda e := by
  unfold robinRawEventWeight Robin1984.eventReducedWeight
  rw [event_gain_eq_caSimplifiedLayerGain]

theorem robinLayerBox_complete_signs {cuts : List Nat} {lambda : Real}
    (hTop : forall i : Nat, i < cuts.length ->
      2 <= cuts[i]! ->
      lambda * Real.log (cuts[i]! : Real) <=
        Robin1984.FiniteSupport.simplifiedLayerGain (cuts[i]! : Real) (i + 1))
    (hNext : forall i : Nat, i < cuts.length ->
      Robin1984.FiniteSupport.simplifiedLayerGain (max 2 (cuts[i]! + 1) : Nat) (i + 1) <=
        lambda * Real.log (max 2 (cuts[i]! + 1) : Nat))
    (hLast : Robin1984.FiniteSupport.simplifiedLayerGain 2 (cuts.length + 1) <=
      lambda * Real.log 2) :
    And
      (forall v, Membership.mem (robinLayerBox cuts) v -> 0 <= robinRawEventWeight lambda v)
      (forall e : Robin1984.Event, Not (Membership.mem (robinLayerBox cuts) (e.p, e.j)) ->
        Robin1984.eventReducedWeight lambda e <= 0) := by
  constructor
  . intro v hv
    have hm := robinLayerBox_mem.mp hv
    have hpOne : (1 : Real) < v.1 := by exact_mod_cast hm.2.2.1.one_lt
    have hcTwo : 2 <= cuts[v.2 - 1]! := hm.2.2.1.two_le.trans hm.2.2.2
    have hcOne : (1 : Real) < cuts[v.2 - 1]! := by exact_mod_cast (by omega : 1 < cuts[v.2 - 1]!)
    have hMono := Robin1984.FiniteSupport.simplifiedLayerThreshold_le_of_base_le
      (b := (cuts[v.2 - 1]! : Real))
      hpOne (by exact_mod_cast hm.2.2.2) hm.1
    have hTopI := hTop (v.2 - 1) (by omega) hcTwo
    have hJ : v.2 - 1 + 1 = v.2 := by omega
    rw [hJ] at hTopI
    have hLower : lambda <= Robin1984.FiniteSupport.simplifiedLayerGain (cuts[v.2 - 1]! : Real) v.2 /
        Real.log (cuts[v.2 - 1]! : Real) :=
      (robin_le_div_iff_pos (Real.log_pos hcOne)).mpr hTopI
    have h := (robin_le_div_iff_pos (Real.log_pos hpOne)).mp (hLower.trans hMono)
    unfold robinRawEventWeight
    linarith
  . intro e he
    have hjPos := e.hj
    have hpOne : (1 : Real) < e.p := by exact_mod_cast e.hp.one_lt
    have hBound : e.threshold <= lambda := by
      by_cases hj : e.j <= cuts.length
      . have hpCut : cuts[e.j - 1]! < e.p := by
          by_contra h
          apply he
          exact robinLayerBox_mem.mpr
            (And.intro e.hj (And.intro hj (And.intro e.hp (le_of_not_gt h))))
        have hBase : max 2 (cuts[e.j - 1]! + 1) <= e.p :=
          max_le e.hp.two_le (by omega)
        have hBaseOne : (1 : Real) < (max 2 (cuts[e.j - 1]! + 1) : Nat) := by
          exact_mod_cast (lt_of_lt_of_le (by norm_num : 1 < 2) (le_max_left _ _))
        have hNextI := hNext (e.j - 1) (by omega)
        have hJ : e.j - 1 + 1 = e.j := by omega
        rw [hJ] at hNextI
        have hUpper := (robin_div_le_iff_pos (Real.log_pos hBaseOne)).mpr hNextI
        have hMono := Robin1984.FiniteSupport.simplifiedLayerThreshold_le_of_base_le
          (b := (e.p : Real))
          hBaseOne (by exact_mod_cast hBase) e.hj
        unfold Robin1984.Event.threshold
        rw [event_gain_eq_caSimplifiedLayerGain]
        exact hMono.trans hUpper
      . let f : Robin1984.Event := { p := e.p, j := cuts.length + 1, hp := e.hp, hj := Nat.succ_pos _ }
        have hLayer : e.threshold <= f.threshold :=
          Robin1984.event_threshold_antitone_same_prime (by rfl) (by dsimp [f]; omega)
        have hMono := Robin1984.FiniteSupport.simplifiedLayerThreshold_le_of_base_le
          (b := (e.p : Real))
          (by norm_num : (1 : Real) < 2) (by exact_mod_cast e.hp.two_le) (Nat.succ_pos cuts.length)
        have hUpper := (robin_div_le_iff_pos (Real.log_pos (by norm_num : (1 : Real) < 2))).mpr hLast
        have hf : f.threshold <= lambda := by
          unfold Robin1984.Event.threshold
          rw [event_gain_eq_caSimplifiedLayerGain]
          exact hMono.trans hUpper
        exact hLayer.trans hf
    exact (Robin1984.eventReducedWeight_nonpos_iff_threshold lambda e).mpr hBound

theorem robin_objective_le_finite_box {cuts : List Nat} {lambda : Real}
    (hSigns : And
      (forall v, Membership.mem (robinLayerBox cuts) v -> 0 <= robinRawEventWeight lambda v)
      (forall e : Robin1984.Event, Not (Membership.mem (robinLayerBox cuts) (e.p, e.j)) ->
        Robin1984.eventReducedWeight lambda e <= 0))
    {n : Nat} (hn : 0 < n) :
    Real.log (abundancy n) - lambda * Real.log (n : Real) <=
      Finset.sum (robinLayerBox cuts) (robinRawEventWeight lambda) := by
  classical
  let f : Robin1984.Event -> Prod Nat Nat := fun e => (e.p, e.j)
  have hInj : Function.Injective f := by
    intro e d h
    have hp : e.p = d.p := congrArg Prod.fst h
    have hj : e.j = d.j := congrArg Prod.snd h
    cases e
    cases d
    cases hp
    cases hj
    rfl
  let actual := (actualExponentEvents n).image f
  let base := robinLayerBox cuts
  let common := actual.filter (fun v => Membership.mem base v)
  have hCommonA : common <= actual := Finset.filter_subset _ _
  have hCommonB : common <= base := by
    intro v hv
    exact (Finset.mem_filter.mp hv).2
  have hSplit := Finset.sum_sdiff hCommonA (f := robinRawEventWeight lambda)
  have hOutside : Finset.sum (SDiff.sdiff actual common) (robinRawEventWeight lambda) <= 0 := by
    apply Finset.sum_nonpos
    intro v hv
    have ha := Finset.mem_sdiff.mp hv
    choose e he using Finset.mem_image.mp ha.1
    have hNot : Not (Membership.mem base v) := by
      intro h
      exact ha.2 (Finset.mem_filter.mpr (And.intro ha.1 h))
    rw [<- he.2] at hNot
    rw [<- he.2]
    change robinRawEventWeight lambda (e.p, e.j) <= 0
    rw [robinRawEventWeight_event]
    exact hSigns.2 e hNot
  have hCommon : Finset.sum common (robinRawEventWeight lambda) <=
      Finset.sum base (robinRawEventWeight lambda) :=
    Finset.sum_le_sum_of_subset_of_nonneg hCommonB (fun v hv _ => hSigns.1 v hv)
  have hActual : Finset.sum actual (robinRawEventWeight lambda) =
      Real.log (abundancy n) - lambda * Real.log (n : Real) := by
    dsimp only [actual]
    rw [Finset.sum_image (fun _ _ _ _ h => hInj h)]
    simp only [f, robinRawEventWeight_event]
    change Robin1984.eventPacketReducedWeight lambda (actualExponentEvents n) = _
    rw [<- caLogObjective_eq_actualExponentEvents_eventPacketReducedWeight hn.ne',
      caLogObjective_eq_log_abundancy_sub hn]
  linarith

end

end Robin1984
end

section


namespace Robin1984

def robinPacketNumerator (S : Finset (Prod Nat Nat)) : Nat :=
  S.prod (fun v => v.1^(v.2 + 1) - 1)

def robinPacketDenominator (S : Finset (Prod Nat Nat)) : Nat :=
  S.prod (fun v => v.1 * (v.1^v.2 - 1))

def robinPacketBaseProduct (S : Finset (Prod Nat Nat)) : Nat :=
  S.prod Prod.fst

theorem robinRawEventWeight_eq_log_products {v : Prod Nat Nat}
    (hp : 2 <= v.1) (hj : 0 < v.2) (lambda : Real) :
    robinRawEventWeight lambda v =
      Real.log ((v.1^(v.2 + 1) - 1 : Nat) : Real) -
        Real.log ((v.1 * (v.1^v.2 - 1) : Nat) : Real) - lambda * Real.log v.1 := by
  have hpOne : 1 < v.1 := by omega
  have hPow : 1 < v.1^v.2 := Nat.one_lt_pow hj.ne' hpOne
  have hPowNext : 1 < v.1^(v.2 + 1) := Nat.one_lt_pow (Nat.succ_ne_zero _) hpOne
  have hpR : (0 : Real) < v.1 := by exact_mod_cast (by omega : 0 < v.1)
  have hPowR : (0 : Real) < (v.1 : Real)^v.2 - 1 := by
    have h : (1 : Real) < (v.1 : Real)^v.2 := by exact_mod_cast hPow
    linarith
  have hPowNextR : (0 : Real) < (v.1 : Real)^(v.2 + 1) - 1 := by
    have h : (1 : Real) < (v.1 : Real)^(v.2 + 1) := by exact_mod_cast hPowNext
    linarith
  have hRatio : 1 + ((v.1 : Real) - 1) / ((v.1 : Real) * ((v.1 : Real)^v.2 - 1)) =
      ((v.1 : Real)^(v.2 + 1) - 1) / ((v.1 : Real) * ((v.1 : Real)^v.2 - 1)) := by
    rw [pow_succ]
    field_simp
    ring
  unfold robinRawEventWeight Robin1984.FiniteSupport.simplifiedLayerGain
  rw [hRatio, Real.log_div hPowNextR.ne' (mul_pos hpR hPowR).ne']
  rw [Nat.cast_sub hPowNext.le, Nat.cast_mul, Nat.cast_sub hPow.le]
  push_cast
  rfl

theorem robinPacketProducts_pos {S : Finset (Prod Nat Nat)}
    (hShape : forall v, Membership.mem S v -> And (2 <= v.1) (0 < v.2)) :
    And (0 < robinPacketNumerator S)
      (And (0 < robinPacketDenominator S) (0 < robinPacketBaseProduct S)) := by
  have hNum : 0 < robinPacketNumerator S := by
    apply Finset.prod_pos
    intro v hv
    have h := hShape v hv
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero _) (by omega))
  have hDen : 0 < robinPacketDenominator S := by
    apply Finset.prod_pos
    intro v hv
    have h := hShape v hv
    exact Nat.mul_pos (by omega)
      (Nat.sub_pos_of_lt (Nat.one_lt_pow h.2.ne' (by omega)))
  have hBase : 0 < robinPacketBaseProduct S := by
    apply Finset.prod_pos
    intro v hv
    have h := hShape v hv
    omega
  exact And.intro hNum (And.intro hDen hBase)

theorem robinRawEventWeight_sum_eq_integer_products {S : Finset (Prod Nat Nat)}
    (hShape : forall v, Membership.mem S v -> And (2 <= v.1) (0 < v.2)) (lambda : Real) :
    S.sum (robinRawEventWeight lambda) =
      Real.log (robinPacketNumerator S : Real) -
        Real.log (robinPacketDenominator S : Real) -
          lambda * Real.log (robinPacketBaseProduct S : Real) := by
  have hNum : forall v, Membership.mem S v -> Not (((v.1^(v.2 + 1) - 1 : Nat) : Real) = 0) := by
    intro v hv
    have h := hShape v hv
    have hPos := Nat.sub_pos_of_lt (Nat.one_lt_pow (Nat.succ_ne_zero v.2) (by omega : 1 < v.1))
    exact_mod_cast hPos.ne'
  have hDen : forall v, Membership.mem S v -> Not (((v.1 * (v.1^v.2 - 1) : Nat) : Real) = 0) := by
    intro v hv
    have h := hShape v hv
    have hPos := Nat.mul_pos (by omega : 0 < v.1)
      (Nat.sub_pos_of_lt (Nat.one_lt_pow h.2.ne' (by omega : 1 < v.1)))
    exact_mod_cast hPos.ne'
  have hBase : forall v, Membership.mem S v -> Not ((v.1 : Real) = 0) := by
    intro v hv
    have h := hShape v hv
    exact_mod_cast (by omega : Not (v.1 = 0))
  unfold robinPacketNumerator robinPacketDenominator robinPacketBaseProduct
  rw [Finset.prod_natCast, Finset.prod_natCast, Finset.prod_natCast,
    Real.log_prod hNum, Real.log_prod hDen, Real.log_prod hBase,
    Finset.mul_sum, <- Finset.sum_sub_distrib, <- Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v hv
  exact robinRawEventWeight_eq_log_products (hShape v hv).1 (hShape v hv).2 lambda

def robinBoxProduct (cuts : List Nat) (f : Prod Nat Nat -> Nat) : Nat :=
  (Finset.range cuts.length).prod (fun i =>
    (Nat.primesLE cuts[i]!).prod (fun p => f (p, i + 1)))

theorem robinLayerBox_prod (cuts : List Nat) (f : Prod Nat Nat -> Nat) :
    (robinLayerBox cuts).prod f = robinBoxProduct cuts f := by
  classical
  unfold robinLayerBox robinBoxProduct
  have hDisjoint : Set.PairwiseDisjoint (Finset.range cuts.length : Set Nat)
      (fun i => (Nat.primesLE cuts[i]!).image (fun p => (p, i + 1))) := by
    intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro v hi hj
    choose p hp using Finset.mem_image.mp hi
    choose q hq using Finset.mem_image.mp hj
    have hiEq : i + 1 = v.2 := congrArg Prod.snd hp.2
    have hjEq : j + 1 = v.2 := congrArg Prod.snd hq.2
    exact hij (by omega)
  rw [Finset.prod_biUnion hDisjoint]
  apply Finset.prod_congr rfl
  intro i _
  rw [Finset.prod_image (fun a _ b _ h => (Prod.mk.inj h).1)]

theorem robinRawEventWeight_sum_eq_box_products (cuts : List Nat) (lambda : Real) :
    (robinLayerBox cuts).sum (robinRawEventWeight lambda) =
      Real.log (robinBoxProduct cuts (fun v => v.1^(v.2 + 1) - 1) : Real) -
        Real.log (robinBoxProduct cuts (fun v => v.1 * (v.1^v.2 - 1)) : Real) -
          lambda * Real.log (robinBoxProduct cuts Prod.fst : Real) := by
  have hShape : forall v, Membership.mem (robinLayerBox cuts) v -> And (2 <= v.1) (0 < v.2) := by
    intro v hv
    have h := robinLayerBox_mem.mp hv
    exact And.intro h.2.2.1.two_le h.1
  rw [robinRawEventWeight_sum_eq_integer_products hShape lambda]
  unfold robinPacketNumerator robinPacketDenominator robinPacketBaseProduct
  rw [robinLayerBox_prod, robinLayerBox_prod, robinLayerBox_prod]

end Robin1984
end
