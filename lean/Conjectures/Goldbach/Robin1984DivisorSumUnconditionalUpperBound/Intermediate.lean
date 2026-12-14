import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R00
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R01
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R02
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R03
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R04
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R05
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R06
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R07
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R08
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.R09
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast10
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast11
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast12
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast13
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast14
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast15
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast16
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast17
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast18
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast19
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast20
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast21
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast22
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast23
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast24
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast25
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast26
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast27
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast28
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast29
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast30
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast31
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast32
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast33
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast34
import Conjectures.Goldbach.Robin1984DivisorSumUnconditionalUpperBound.Fast35
namespace Robin1984
theorem rational_336_div_25_lt_log_720720 :
    (336 : ℝ)/25 < Real.log (720720:ℝ) := by
  have h := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^21/3)
    (by norm_num : (2:ℝ)^21/3 ≤ 720720)
  rw [Real.log_div (by positivity) (by norm_num),Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,Real.log_two_gt_d9,Real.log_three_lt_d9]

theorem intermediateRobin {n : ℕ} (hn : 720720 ≤ n)
    (hlog : Real.log (n:ℝ) ≤ (37283397387 / 500000)) :
    (∑ d ∈ n.divisors,(d:ℝ)) < Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log (n:ℝ)) := by
  have hbase := rational_336_div_25_lt_log_720720.le.trans (Real.log_le_log (by norm_num) (show (720720:ℝ) ≤ n by exact_mod_cast hn))
  have hout : Core.NativeRobinInequality n := by
    by_cases hx0 : Real.log (n:ℝ) ≤ (22117363 / 1000000)
    · apply robinFiniteRow00_checks.sound (by omega)
      · change ((((336 / 25) : ℚ):ℝ)) ≤ _
        push_cast
        exact hbase
      · change _ ≤ ((((22117363 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx0
    by_cases hx1 : Real.log (n:ℝ) ≤ (35788699 / 1000000)
    · apply robinFiniteRow01_checks.sound (by omega)
      · change ((((22117363 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx0
      · change _ ≤ ((((35788699 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx1
    by_cases hx2 : Real.log (n:ℝ) ≤ (29149999 / 500000)
    · apply robinFiniteRow02_checks.sound (by omega)
      · change ((((35788699 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx1
      · change _ ≤ ((((29149999 / 500000) : ℚ):ℝ))
        push_cast
        exact hx2
    by_cases hx3 : Real.log (n:ℝ) ≤ (47544747 / 500000)
    · apply robinFiniteRow03_checks.sound (by omega)
      · change ((((29149999 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx2
      · change _ ≤ ((((47544747 / 500000) : ℚ):ℝ))
        push_cast
        exact hx3
    by_cases hx4 : Real.log (n:ℝ) ≤ (146801491 / 1000000)
    · apply robinFiniteRow04_checks.sound (by omega)
      · change ((((47544747 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx3
      · change _ ≤ ((((146801491 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx4
    by_cases hx5 : Real.log (n:ℝ) ≤ (111686563 / 500000)
    · apply robinFiniteRow05_checks.sound (by omega)
      · change ((((146801491 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx4
      · change _ ≤ ((((111686563 / 500000) : ℚ):ℝ))
        push_cast
        exact hx5
    by_cases hx6 : Real.log (n:ℝ) ≤ (163594351 / 500000)
    · apply robinFiniteRow06_checks.sound (by omega)
      · change ((((111686563 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx5
      · change _ ≤ ((((163594351 / 500000) : ℚ):ℝ))
        push_cast
        exact hx6
    by_cases hx7 : Real.log (n:ℝ) ≤ (464815043 / 1000000)
    · apply robinFiniteRow07_checks.sound (by omega)
      · change ((((163594351 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx6
      · change _ ≤ ((((464815043 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx7
    by_cases hx8 : Real.log (n:ℝ) ≤ (130165559 / 200000)
    · apply robinFiniteRow08_checks.sound (by omega)
      · change ((((464815043 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx7
      · change _ ≤ ((((130165559 / 200000) : ℚ):ℝ))
        push_cast
        exact hx8
    by_cases hx9 : Real.log (n:ℝ) ≤ (893036263 / 1000000)
    · apply robinFiniteRow09_checks.sound (by omega)
      · change ((((130165559 / 200000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx8
      · change _ ≤ ((((893036263 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx9
    by_cases hx10 : Real.log (n:ℝ) ≤ (240770673 / 200000)
    · apply robinFiniteRow10_checks.sound (by omega)
      · change ((((893036263 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx9
      · change _ ≤ ((((240770673 / 200000) : ℚ):ℝ))
        push_cast
        exact hx10
    by_cases hx11 : Real.log (n:ℝ) ≤ (63176719 / 40000)
    · apply robinFiniteRow11_checks.sound (by omega)
      · change ((((240770673 / 200000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx10
      · change _ ≤ ((((63176719 / 40000) : ℚ):ℝ))
        push_cast
        exact hx11
    by_cases hx12 : Real.log (n:ℝ) ≤ (2035337871 / 1000000)
    · apply robinFiniteRow12_checks.sound (by omega)
      · change ((((63176719 / 40000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx11
      · change _ ≤ ((((2035337871 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx12
    by_cases hx13 : Real.log (n:ℝ) ≤ (518900301 / 200000)
    · apply robinFiniteRow13_checks.sound (by omega)
      · change ((((2035337871 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx12
      · change _ ≤ ((((518900301 / 200000) : ℚ):ℝ))
        push_cast
        exact hx13
    by_cases hx14 : Real.log (n:ℝ) ≤ (815385537 / 250000)
    · apply robinFiniteRow14_checks.sound (by omega)
      · change ((((518900301 / 200000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx13
      · change _ ≤ ((((815385537 / 250000) : ℚ):ℝ))
        push_cast
        exact hx14
    by_cases hx15 : Real.log (n:ℝ) ≤ (406392661 / 100000)
    · apply robinFiniteRow15_checks.sound (by omega)
      · change ((((815385537 / 250000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx14
      · change _ ≤ ((((406392661 / 100000) : ℚ):ℝ))
        push_cast
        exact hx15
    by_cases hx16 : Real.log (n:ℝ) ≤ (1248690297 / 250000)
    · apply robinFiniteRow16_checks.sound (by omega)
      · change ((((406392661 / 100000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx15
      · change _ ≤ ((((1248690297 / 250000) : ℚ):ℝ))
        push_cast
        exact hx16
    by_cases hx17 : Real.log (n:ℝ) ≤ (3045165617 / 500000)
    · apply robinFiniteRow17_checks.sound (by omega)
      · change ((((1248690297 / 250000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx16
      · change _ ≤ ((((3045165617 / 500000) : ℚ):ℝ))
        push_cast
        exact hx17
    by_cases hx18 : Real.log (n:ℝ) ≤ (458996953 / 62500)
    · apply robinFiniteRow18_checks.sound (by omega)
      · change ((((3045165617 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx17
      · change _ ≤ ((((458996953 / 62500) : ℚ):ℝ))
        push_cast
        exact hx18
    by_cases hx19 : Real.log (n:ℝ) ≤ (4387795691 / 500000)
    · apply robinFiniteRow19_checks.sound (by omega)
      · change ((((458996953 / 62500) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx18
      · change _ ≤ ((((4387795691 / 500000) : ℚ):ℝ))
        push_cast
        exact hx19
    by_cases hx20 : Real.log (n:ℝ) ≤ (10433152137 / 1000000)
    · apply robinFiniteRow20_checks.sound (by omega)
      · change ((((4387795691 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx19
      · change _ ≤ ((((10433152137 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx20
    by_cases hx21 : Real.log (n:ℝ) ≤ (12279993269 / 1000000)
    · apply robinFiniteRow21_checks.sound (by omega)
      · change ((((10433152137 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx20
      · change _ ≤ ((((12279993269 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx21
    by_cases hx22 : Real.log (n:ℝ) ≤ (179906601 / 12500)
    · apply robinFiniteRow22_checks.sound (by omega)
      · change ((((12279993269 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx21
      · change _ ≤ ((((179906601 / 12500) : ℚ):ℝ))
        push_cast
        exact hx22
    by_cases hx23 : Real.log (n:ℝ) ≤ (16784073643 / 1000000)
    · apply robinFiniteRow23_checks.sound (by omega)
      · change ((((179906601 / 12500) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx22
      · change _ ≤ ((((16784073643 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx23
    by_cases hx24 : Real.log (n:ℝ) ≤ (9718846411 / 500000)
    · apply robinFiniteRow24_checks.sound (by omega)
      · change ((((16784073643 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx23
      · change _ ≤ ((((9718846411 / 500000) : ℚ):ℝ))
        push_cast
        exact hx24
    by_cases hx25 : Real.log (n:ℝ) ≤ (22433188173 / 1000000)
    · apply robinFiniteRow25_checks.sound (by omega)
      · change ((((9718846411 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx24
      · change _ ≤ ((((22433188173 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx25
    by_cases hx26 : Real.log (n:ℝ) ≤ (1287242339 / 50000)
    · apply robinFiniteRow26_checks.sound (by omega)
      · change ((((22433188173 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx25
      · change _ ≤ ((((1287242339 / 50000) : ℚ):ℝ))
        push_cast
        exact hx26
    by_cases hx27 : Real.log (n:ℝ) ≤ (7349340853 / 250000)
    · apply robinFiniteRow27_checks.sound (by omega)
      · change ((((1287242339 / 50000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx26
      · change _ ≤ ((((7349340853 / 250000) : ℚ):ℝ))
        push_cast
        exact hx27
    by_cases hx28 : Real.log (n:ℝ) ≤ (1338267981 / 40000)
    · apply robinFiniteRow28_checks.sound (by omega)
      · change ((((7349340853 / 250000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx27
      · change _ ≤ ((((1338267981 / 40000) : ℚ):ℝ))
        push_cast
        exact hx28
    by_cases hx29 : Real.log (n:ℝ) ≤ (9481137173 / 250000)
    · apply robinFiniteRow29_checks.sound (by omega)
      · change ((((1338267981 / 40000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx28
      · change _ ≤ ((((9481137173 / 250000) : ℚ):ℝ))
        push_cast
        exact hx29
    by_cases hx30 : Real.log (n:ℝ) ≤ (1070418171 / 25000)
    · apply robinFiniteRow30_checks.sound (by omega)
      · change ((((9481137173 / 250000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx29
      · change _ ≤ ((((1070418171 / 25000) : ℚ):ℝ))
        push_cast
        exact hx30
    by_cases hx31 : Real.log (n:ℝ) ≤ (48110318623 / 1000000)
    · apply robinFiniteRow31_checks.sound (by omega)
      · change ((((1070418171 / 25000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx30
      · change _ ≤ ((((48110318623 / 1000000) : ℚ):ℝ))
        push_cast
        exact hx31
    by_cases hx32 : Real.log (n:ℝ) ≤ (10789326747 / 200000)
    · apply robinFiniteRow32_checks.sound (by omega)
      · change ((((48110318623 / 1000000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx31
      · change _ ≤ ((((10789326747 / 200000) : ℚ):ℝ))
        push_cast
        exact hx32
    by_cases hx33 : Real.log (n:ℝ) ≤ (30165067587 / 500000)
    · apply robinFiniteRow33_checks.sound (by omega)
      · change ((((10789326747 / 200000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx32
      · change _ ≤ ((((30165067587 / 500000) : ℚ):ℝ))
        push_cast
        exact hx33
    by_cases hx34 : Real.log (n:ℝ) ≤ (33566442549 / 500000)
    · apply robinFiniteRow34_checks.sound (by omega)
      · change ((((30165067587 / 500000) : ℚ):ℝ)) ≤ _
        push_cast
        exact le_of_not_ge hx33
      · change _ ≤ ((((33566442549 / 500000) : ℚ):ℝ))
        push_cast
        exact hx34
    apply robinFiniteRow35_checks.sound (by omega)
    · change ((((33566442549 / 500000) : ℚ):ℝ)) ≤ _
      push_cast
      exact le_of_not_ge hx34
    · change _ ≤ ((((37283397387 / 500000) : ℚ):ℝ))
      push_cast
      exact hlog
  simpa [Core.NativeRobinInequality,Core.sigmaOneNat,ArithmeticFunction.sigma_one_apply] using hout
end Robin1984
