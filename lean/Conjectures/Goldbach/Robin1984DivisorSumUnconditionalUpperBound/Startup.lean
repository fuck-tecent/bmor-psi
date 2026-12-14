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

private lemma gamma_lower (k : ℕ) (hk : 0<k) :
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

open Finset

private def fastSigma (n : ℕ) : ℕ :=
  let l := n.primeFactorsList
  ∏ p ∈ l.toFinset, ∑ i ∈ range (l.count p+1), p^i

private theorem fastSigma_spec {n : ℕ} (hn : n≠0) :
    ∑ d ∈ n.divisors, d = fastSigma n := by
  rw [← ArithmeticFunction.sigma_one_apply,ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn]
  simp [fastSigma,Nat.primeFactorsList_count_eq]

private def intervalRatio (a len num den : ℕ) : Bool :=
  (List.range' a len).all fun n => fastSigma n * den ≤ num * n

private theorem intervalRatio_bound {a len num den n : ℕ} (h : intervalRatio a len num den = true)
    (hlo : a ≤ n) (hhi : n < a+len) : fastSigma n*den ≤ num*n := by
  simpa using List.all_eq_true.mp h n (List.mem_range'.mpr ⟨n-a,by omega,by simp;omega⟩)


private lemma ratioFrom5041 : intervalRatio 5041 48 127 35 = true := by decide +kernel
private lemma ratioFrom5089 : intervalRatio 5089 48 127 35 = true := by decide +kernel
private lemma ratioFrom5137 : intervalRatio 5137 48 127 35 = true := by decide +kernel
private lemma ratioFrom5185 : intervalRatio 5185 48 127 35 = true := by decide +kernel
private lemma ratioFrom5233 : intervalRatio 5233 48 127 35 = true := by decide +kernel
private lemma ratioFrom5281 : intervalRatio 5281 48 127 35 = true := by decide +kernel
private lemma ratioFrom5329 : intervalRatio 5329 48 127 35 = true := by decide +kernel
private lemma ratioFrom5377 : intervalRatio 5377 48 127 35 = true := by decide +kernel
private lemma ratioFrom5425 : intervalRatio 5425 48 127 35 = true := by decide +kernel
private lemma ratioFrom5473 : intervalRatio 5473 48 127 35 = true := by decide +kernel
private lemma ratioFrom5521 : intervalRatio 5521 48 127 35 = true := by decide +kernel
private lemma ratioFrom5569 : intervalRatio 5569 48 127 35 = true := by decide +kernel
private lemma ratioFrom5617 : intervalRatio 5617 48 127 35 = true := by decide +kernel
private lemma ratioFrom5665 : intervalRatio 5665 48 127 35 = true := by decide +kernel
private lemma ratioFrom5713 : intervalRatio 5713 48 127 35 = true := by decide +kernel
private lemma ratioFrom5761 : intervalRatio 5761 48 127 35 = true := by decide +kernel
private lemma ratioFrom5809 : intervalRatio 5809 48 127 35 = true := by decide +kernel
private lemma ratioFrom5857 : intervalRatio 5857 48 127 35 = true := by decide +kernel
private lemma ratioFrom5905 : intervalRatio 5905 48 127 35 = true := by decide +kernel
private lemma ratioFrom5953 : intervalRatio 5953 48 127 35 = true := by decide +kernel
private lemma ratioFrom6001 : intervalRatio 6001 48 127 35 = true := by decide +kernel
private lemma ratioFrom6049 : intervalRatio 6049 48 127 35 = true := by decide +kernel
private lemma ratioFrom6097 : intervalRatio 6097 48 127 35 = true := by decide +kernel
private lemma ratioFrom6145 : intervalRatio 6145 48 127 35 = true := by decide +kernel
private lemma ratioFrom6193 : intervalRatio 6193 48 127 35 = true := by decide +kernel
private lemma ratioFrom6241 : intervalRatio 6241 48 127 35 = true := by decide +kernel
private lemma ratioFrom6289 : intervalRatio 6289 48 127 35 = true := by decide +kernel
private lemma ratioFrom6337 : intervalRatio 6337 48 127 35 = true := by decide +kernel
private lemma ratioFrom6385 : intervalRatio 6385 48 127 35 = true := by decide +kernel
private lemma ratioFrom6433 : intervalRatio 6433 48 127 35 = true := by decide +kernel
private lemma ratioFrom6481 : intervalRatio 6481 48 127 35 = true := by decide +kernel
private lemma ratioFrom6529 : intervalRatio 6529 48 127 35 = true := by decide +kernel
private lemma ratioFrom6577 : intervalRatio 6577 48 127 35 = true := by decide +kernel
private lemma ratioFrom6625 : intervalRatio 6625 48 127 35 = true := by decide +kernel
private lemma ratioFrom6673 : intervalRatio 6673 48 127 35 = true := by decide +kernel
private lemma ratioFrom6721 : intervalRatio 6721 48 127 35 = true := by decide +kernel
private lemma ratioFrom6769 : intervalRatio 6769 48 127 35 = true := by decide +kernel
private lemma ratioFrom6817 : intervalRatio 6817 48 127 35 = true := by decide +kernel
private lemma ratioFrom6865 : intervalRatio 6865 48 127 35 = true := by decide +kernel
private lemma ratioFrom6913 : intervalRatio 6913 48 127 35 = true := by decide +kernel
private lemma ratioFrom6961 : intervalRatio 6961 48 127 35 = true := by decide +kernel
private lemma ratioFrom7009 : intervalRatio 7009 48 127 35 = true := by decide +kernel
private lemma ratioFrom7057 : intervalRatio 7057 48 127 35 = true := by decide +kernel
private lemma ratioFrom7105 : intervalRatio 7105 48 127 35 = true := by decide +kernel
private lemma ratioFrom7153 : intervalRatio 7153 48 127 35 = true := by decide +kernel
private lemma ratioFrom7201 : intervalRatio 7201 48 127 35 = true := by decide +kernel
private lemma ratioFrom7249 : intervalRatio 7249 48 127 35 = true := by decide +kernel
private lemma ratioFrom7297 : intervalRatio 7297 48 127 35 = true := by decide +kernel
private lemma ratioFrom7345 : intervalRatio 7345 48 127 35 = true := by decide +kernel
private lemma ratioFrom7393 : intervalRatio 7393 48 127 35 = true := by decide +kernel
private lemma ratioFrom7441 : intervalRatio 7441 48 127 35 = true := by decide +kernel
private lemma ratioFrom7489 : intervalRatio 7489 48 127 35 = true := by decide +kernel
private lemma ratioFrom7537 : intervalRatio 7537 23 127 35 = true := by decide +kernel

theorem robinStartupLarge (n : ℕ) (hlo : 5040 < n) (hhi : n < 720720) :
    (∑ d ∈ n.divisors, (d:ℝ)) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) := by
  have h : Robin1984.Core.NativeRobinInequality n := by
    by_cases hsmall : n < 7560
    · apply Robin1984.strictRobinInequality_of_sigmaOneNat_le_127_div_35 (by omega)
      change 35 * ArithmeticFunction.sigma 1 n ≤ 127*n
      rw [ArithmeticFunction.sigma_one_apply,fastSigma_spec (by omega), Nat.mul_comm 35]
      by_cases hc : n < 5089
      · exact intervalRatio_bound ratioFrom5041 (by omega) (by omega)
      by_cases hc : n < 5137
      · exact intervalRatio_bound ratioFrom5089 (by omega) (by omega)
      by_cases hc : n < 5185
      · exact intervalRatio_bound ratioFrom5137 (by omega) (by omega)
      by_cases hc : n < 5233
      · exact intervalRatio_bound ratioFrom5185 (by omega) (by omega)
      by_cases hc : n < 5281
      · exact intervalRatio_bound ratioFrom5233 (by omega) (by omega)
      by_cases hc : n < 5329
      · exact intervalRatio_bound ratioFrom5281 (by omega) (by omega)
      by_cases hc : n < 5377
      · exact intervalRatio_bound ratioFrom5329 (by omega) (by omega)
      by_cases hc : n < 5425
      · exact intervalRatio_bound ratioFrom5377 (by omega) (by omega)
      by_cases hc : n < 5473
      · exact intervalRatio_bound ratioFrom5425 (by omega) (by omega)
      by_cases hc : n < 5521
      · exact intervalRatio_bound ratioFrom5473 (by omega) (by omega)
      by_cases hc : n < 5569
      · exact intervalRatio_bound ratioFrom5521 (by omega) (by omega)
      by_cases hc : n < 5617
      · exact intervalRatio_bound ratioFrom5569 (by omega) (by omega)
      by_cases hc : n < 5665
      · exact intervalRatio_bound ratioFrom5617 (by omega) (by omega)
      by_cases hc : n < 5713
      · exact intervalRatio_bound ratioFrom5665 (by omega) (by omega)
      by_cases hc : n < 5761
      · exact intervalRatio_bound ratioFrom5713 (by omega) (by omega)
      by_cases hc : n < 5809
      · exact intervalRatio_bound ratioFrom5761 (by omega) (by omega)
      by_cases hc : n < 5857
      · exact intervalRatio_bound ratioFrom5809 (by omega) (by omega)
      by_cases hc : n < 5905
      · exact intervalRatio_bound ratioFrom5857 (by omega) (by omega)
      by_cases hc : n < 5953
      · exact intervalRatio_bound ratioFrom5905 (by omega) (by omega)
      by_cases hc : n < 6001
      · exact intervalRatio_bound ratioFrom5953 (by omega) (by omega)
      by_cases hc : n < 6049
      · exact intervalRatio_bound ratioFrom6001 (by omega) (by omega)
      by_cases hc : n < 6097
      · exact intervalRatio_bound ratioFrom6049 (by omega) (by omega)
      by_cases hc : n < 6145
      · exact intervalRatio_bound ratioFrom6097 (by omega) (by omega)
      by_cases hc : n < 6193
      · exact intervalRatio_bound ratioFrom6145 (by omega) (by omega)
      by_cases hc : n < 6241
      · exact intervalRatio_bound ratioFrom6193 (by omega) (by omega)
      by_cases hc : n < 6289
      · exact intervalRatio_bound ratioFrom6241 (by omega) (by omega)
      by_cases hc : n < 6337
      · exact intervalRatio_bound ratioFrom6289 (by omega) (by omega)
      by_cases hc : n < 6385
      · exact intervalRatio_bound ratioFrom6337 (by omega) (by omega)
      by_cases hc : n < 6433
      · exact intervalRatio_bound ratioFrom6385 (by omega) (by omega)
      by_cases hc : n < 6481
      · exact intervalRatio_bound ratioFrom6433 (by omega) (by omega)
      by_cases hc : n < 6529
      · exact intervalRatio_bound ratioFrom6481 (by omega) (by omega)
      by_cases hc : n < 6577
      · exact intervalRatio_bound ratioFrom6529 (by omega) (by omega)
      by_cases hc : n < 6625
      · exact intervalRatio_bound ratioFrom6577 (by omega) (by omega)
      by_cases hc : n < 6673
      · exact intervalRatio_bound ratioFrom6625 (by omega) (by omega)
      by_cases hc : n < 6721
      · exact intervalRatio_bound ratioFrom6673 (by omega) (by omega)
      by_cases hc : n < 6769
      · exact intervalRatio_bound ratioFrom6721 (by omega) (by omega)
      by_cases hc : n < 6817
      · exact intervalRatio_bound ratioFrom6769 (by omega) (by omega)
      by_cases hc : n < 6865
      · exact intervalRatio_bound ratioFrom6817 (by omega) (by omega)
      by_cases hc : n < 6913
      · exact intervalRatio_bound ratioFrom6865 (by omega) (by omega)
      by_cases hc : n < 6961
      · exact intervalRatio_bound ratioFrom6913 (by omega) (by omega)
      by_cases hc : n < 7009
      · exact intervalRatio_bound ratioFrom6961 (by omega) (by omega)
      by_cases hc : n < 7057
      · exact intervalRatio_bound ratioFrom7009 (by omega) (by omega)
      by_cases hc : n < 7105
      · exact intervalRatio_bound ratioFrom7057 (by omega) (by omega)
      by_cases hc : n < 7153
      · exact intervalRatio_bound ratioFrom7105 (by omega) (by omega)
      by_cases hc : n < 7201
      · exact intervalRatio_bound ratioFrom7153 (by omega) (by omega)
      by_cases hc : n < 7249
      · exact intervalRatio_bound ratioFrom7201 (by omega) (by omega)
      by_cases hc : n < 7297
      · exact intervalRatio_bound ratioFrom7249 (by omega) (by omega)
      by_cases hc : n < 7345
      · exact intervalRatio_bound ratioFrom7297 (by omega) (by omega)
      by_cases hc : n < 7393
      · exact intervalRatio_bound ratioFrom7345 (by omega) (by omega)
      by_cases hc : n < 7441
      · exact intervalRatio_bound ratioFrom7393 (by omega) (by omega)
      by_cases hc : n < 7489
      · exact intervalRatio_bound ratioFrom7441 (by omega) (by omega)
      by_cases hc : n < 7537
      · exact intervalRatio_bound ratioFrom7489 (by omega) (by omega)
      exact intervalRatio_bound ratioFrom7537 (by omega) (by omega)

    · exact Robin1984.strictRobinInequality_startup_from_7560 (by omega) hhi
  simpa [Robin1984.Core.NativeRobinInequality,Robin1984.Core.sigmaOneNat,
    ArithmeticFunction.sigma_one_apply] using h
