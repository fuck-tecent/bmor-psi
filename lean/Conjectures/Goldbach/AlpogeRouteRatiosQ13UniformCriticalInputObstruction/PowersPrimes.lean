import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.CertInfra
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.PowersSmall

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

lemma log_cert_17 : ((2833211 : ℝ) / 1000000) ≤ Real.log (17 : ℝ) ∧ Real.log (17 : ℝ) ≤ ((44269 : ℝ) / 15625) :=
  certify_log_box (17 : ℝ) ((2833211 : ℝ) / 1000000) ((44269 : ℝ) / 15625) ((356242719 : ℝ) / 250000000) ((284994353 : ℝ) / 200000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_17 : ((485071 : ℝ) / 2000000) ≤ (17 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (17 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1212679 : ℝ) / 5000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_17 : InBall ((17 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((120933 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (17 : ℝ)) (l := ((2833211 : ℝ) / 1000000)) (u := ((44269 : ℝ) / 15625))
    (lo_h := ((485071 : ℝ) / 2000000)) (hi_h := ((1212679 : ℝ) / 5000000)) (lo := ((48373 : ℝ) / 200000)) (hi := ((120933 : ℝ) / 500000))
    (by norm_num) log_cert_17 (by norm_num) (by norm_num) half_cert_17 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((120933 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_17 : InBall ((17 : ℂ) ^ (-(Complex.I / 4))) (mkC ((3797321 : ℝ) / 5000000) (-(6505441 : ℝ) / 10000000)) ((3 : ℝ) / 500000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_17 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9990201 : ℝ) / 10000000)) (y1 := (-(88509 : ℝ) / 2000000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((7 : ℝ) / 25000000))
    (x2 := ((9960827 : ℝ) / 10000000)) (y2 := (-(884223 : ℝ) / 10000000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((3 : ℝ) / 5000000))
    (x4 := ((4921811 : ℝ) / 5000000)) (y4 := (-(880759 : ℝ) / 5000000)) (d4 := ((7 : ℝ) / 100000000)) (r8 := ((1 : ℝ) / 781250))
    (x8 := ((1875879 : ℝ) / 2000000)) (y8 := (-(3467943 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((131 : ℝ) / 50000000))
    (x16 := ((3797321 : ℝ) / 5000000)) (y16 := (-(6505441 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((3 : ℝ) / 500000)))

lemma cpow_a_17 : InBall ((17 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((184197 : ℝ) / 1000000) (-(7889 : ℝ) / 50000)) ((7 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (17 : ℝ)) (lo_h := ((485071 : ℝ) / 2000000)) (hi_h := ((1212679 : ℝ) / 5000000))
    (x_i := ((3797321 : ℝ) / 5000000)) (y_i := (-(6505441 : ℝ) / 10000000)) (r_i := ((3 : ℝ) / 500000))
    (x_fin := ((184197 : ℝ) / 1000000)) (y_fin := (-(7889 : ℝ) / 50000)) (d_fin := ((1 : ℝ) / 5000000)) (r_fin := ((7 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_17 cpow_i_17
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_17 : InBall ((17 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((44551 : ℝ) / 1000000) (-(19081 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_17 cpow_s_17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((48507 : ℝ) / 200000)) (m₂ := ((120933 : ℝ) / 500000)) (d := ((39 : ℝ) / 100000000)) (x₃ := ((44551 : ℝ) / 1000000)) (y₃ := (-(19081 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_17 : InBall ((17 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((58499 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_17 cpow_s_17 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((120933 : ℝ) / 500000)) (m₂ := ((120933 : ℝ) / 500000)) (d := ((17 : ℝ) / 100000000)) (x₃ := ((58499 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_19 : ((736109 : ℝ) / 250000) ≤ Real.log (19 : ℝ) ∧ Real.log (19 : ℝ) ≤ ((2944441 : ℝ) / 1000000) :=
  certify_log_box (19 : ℝ) ((736109 : ℝ) / 250000) ((2944441 : ℝ) / 1000000) ((722460393 : ℝ) / 500000000) ((1444921687 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_19 : ((573539 : ℝ) / 2500000) ≤ (19 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (19 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((2294159 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_19 : InBall ((19 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((228757 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (19 : ℝ)) (l := ((736109 : ℝ) / 250000)) (u := ((2944441 : ℝ) / 1000000))
    (lo_h := ((573539 : ℝ) / 2500000)) (hi_h := ((2294159 : ℝ) / 10000000)) (lo := ((57189 : ℝ) / 250000)) (hi := ((114379 : ℝ) / 500000))
    (by norm_num) log_cert_19 (by norm_num) (by norm_num) half_cert_19 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((228757 : ℝ) / 1000000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_19 : InBall ((19 : ℂ) ^ (-(Complex.I / 4))) (mkC ((7410841 : ℝ) / 10000000) (-(3357041 : ℝ) / 5000000)) ((3 : ℝ) / 500000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_19 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9989417 : ℝ) / 10000000)) (y1 := (-(229953 : ℝ) / 5000000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((31 : ℝ) / 100000000))
    (x2 := ((4978847 : ℝ) / 5000000)) (y2 := (-(918839 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((17 : ℝ) / 25000000))
    (x4 := ((491557 : ℝ) / 500000)) (y4 := (-(114369 : ℝ) / 625000)) (d4 := ((7 : ℝ) / 100000000)) (r8 := ((9 : ℝ) / 6250000))
    (x8 := ((9330277 : ℝ) / 10000000)) (y8 := (-(449751 : ℝ) / 1250000)) (d8 := ((7 : ℝ) / 100000000)) (r16 := ((37 : ℝ) / 12500000))
    (x16 := ((7410841 : ℝ) / 10000000)) (y16 := (-(3357041 : ℝ) / 5000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((3 : ℝ) / 500000)))

lemma cpow_a_19 : InBall ((19 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((5313 : ℝ) / 31250) (-(9627 : ℝ) / 62500)) ((7 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (19 : ℝ)) (lo_h := ((573539 : ℝ) / 2500000)) (hi_h := ((2294159 : ℝ) / 10000000))
    (x_i := ((7410841 : ℝ) / 10000000)) (y_i := (-(3357041 : ℝ) / 5000000)) (r_i := ((3 : ℝ) / 500000))
    (x_fin := ((5313 : ℝ) / 31250)) (y_fin := (-(9627 : ℝ) / 62500)) (d_fin := ((53 : ℝ) / 100000000)) (r_fin := ((7 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_19 cpow_i_19
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_19 : InBall ((19 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((9723 : ℝ) / 250000) (-(8809 : ℝ) / 250000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_19 cpow_s_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((28677 : ℝ) / 125000)) (m₂ := ((228757 : ℝ) / 1000000)) (d := ((37 : ℝ) / 100000000)) (x₃ := ((9723 : ℝ) / 250000)) (y₃ := (-(8809 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_19 : InBall ((19 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((5233 : ℝ) / 100000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_19 cpow_s_19 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((228757 : ℝ) / 1000000)) (m₂ := ((228757 : ℝ) / 1000000)) (d := ((3 : ℝ) / 12500000)) (x₃ := ((5233 : ℝ) / 100000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_23 : ((783873 : ℝ) / 250000) ≤ Real.log (23 : ℝ) ∧ Real.log (23 : ℝ) ≤ ((3135497 : ℝ) / 1000000) :=
  certify_log_box (23 : ℝ) ((783873 : ℝ) / 250000) ((3135497 : ℝ) / 1000000) ((1479843739 : ℝ) / 1000000000) ((1479844661 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_23 : ((2085143 : ℝ) / 10000000) ≤ (23 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (23 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1042573 : ℝ) / 5000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_23 : InBall ((23 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((207877 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (23 : ℝ)) (l := ((783873 : ℝ) / 250000)) (u := ((3135497 : ℝ) / 1000000))
    (lo_h := ((2085143 : ℝ) / 10000000)) (hi_h := ((1042573 : ℝ) / 5000000)) (lo := ((51969 : ℝ) / 250000)) (hi := ((103939 : ℝ) / 500000))
    (by norm_num) log_cert_23 (by norm_num) (by norm_num) half_cert_23 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((207877 : ℝ) / 1000000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_23 : InBall ((23 : ℂ) ^ (-(Complex.I / 4))) (mkC ((708181 : ℝ) / 1000000) (-(1412051 : ℝ) / 2000000)) ((7 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_23 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9987999 : ℝ) / 10000000)) (y1 := (-(19589 : ℝ) / 400000)) (d1 := ((1 : ℝ) / 50000000)) (r2 := ((37 : ℝ) / 100000000))
    (x2 := ((9952029 : ℝ) / 10000000)) (y2 := (-(39131 : ℝ) / 400000)) (d2 := ((3 : ℝ) / 50000000)) (r4 := ((81 : ℝ) / 100000000))
    (x4 := ((4904293 : ℝ) / 5000000)) (y4 := (-(486791 : ℝ) / 2500000)) (d4 := ((3 : ℝ) / 100000000)) (r8 := ((83 : ℝ) / 50000000))
    (x8 := ((9241691 : ℝ) / 10000000)) (y8 := (-(763957 : ℝ) / 2000000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((21 : ℝ) / 6250000))
    (x16 := ((708181 : ℝ) / 1000000)) (y16 := (-(1412051 : ℝ) / 2000000)) (d16 := ((7 : ℝ) / 100000000)) (r_fin := ((7 : ℝ) / 1000000)))

lemma cpow_a_23 : InBall ((23 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((73833 : ℝ) / 500000) (-(147217 : ℝ) / 1000000)) ((1 : ℝ) / 125000) := by
  simpa using certify_cpow_neg_a_mkC (x := (23 : ℝ)) (lo_h := ((2085143 : ℝ) / 10000000)) (hi_h := ((1042573 : ℝ) / 5000000))
    (x_i := ((708181 : ℝ) / 1000000)) (y_i := (-(1412051 : ℝ) / 2000000)) (r_i := ((7 : ℝ) / 1000000))
    (x_fin := ((73833 : ℝ) / 500000)) (y_fin := (-(147217 : ℝ) / 1000000)) (d_fin := ((49 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 125000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_23 cpow_i_23
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_23 : InBall ((23 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((3837 : ℝ) / 125000) (-(30603 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_23 cpow_s_23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((41703 : ℝ) / 200000)) (m₂ := ((207877 : ℝ) / 1000000)) (d := ((37 : ℝ) / 100000000)) (x₃ := ((3837 : ℝ) / 125000)) (y₃ := (-(30603 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_23 : InBall ((23 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((43213 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_23 cpow_s_23 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((207877 : ℝ) / 1000000)) (m₂ := ((207877 : ℝ) / 1000000)) (d := ((1 : ℝ) / 6250000)) (x₃ := ((43213 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_29 : ((3367293 : ℝ) / 1000000) ≤ Real.log (29 : ℝ) ∧ Real.log (29 : ℝ) ≤ ((1683649 : ℝ) / 500000) :=
  certify_log_box (29 : ℝ) ((3367293 : ℝ) / 1000000) ((1683649 : ℝ) / 500000) ((1523349647 : ℝ) / 1000000000) ((380837649 : ℝ) / 250000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_29 : ((232119 : ℝ) / 1250000) ≤ (29 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (29 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((371391 : ℝ) / 2000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_29 : InBall ((29 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((92543 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (29 : ℝ)) (l := ((3367293 : ℝ) / 1000000)) (u := ((1683649 : ℝ) / 500000))
    (lo_h := ((232119 : ℝ) / 1250000)) (hi_h := ((371391 : ℝ) / 2000000)) (lo := ((37017 : ℝ) / 200000)) (hi := ((92543 : ℝ) / 500000))
    (by norm_num) log_cert_29 (by norm_num) (by norm_num) half_cert_29 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((92543 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_29 : InBall ((29 : ℂ) ^ (-(Complex.I / 4))) (mkC ((6661003 : ℝ) / 10000000) (-(932319 : ℝ) / 1250000)) ((9 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_29 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9986159 : ℝ) / 10000000)) (y1 := (-(525897 : ℝ) / 10000000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((3 : ℝ) / 6250000))
    (x2 := ((248617 : ℝ) / 250000)) (y2 := (-(525169 : ℝ) / 5000000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((51 : ℝ) / 50000000))
    (x4 := ((1955869 : ℝ) / 2000000)) (y4 := (-(417811 : ℝ) / 2000000)) (d4 := ((1 : ℝ) / 100000000)) (r8 := ((103 : ℝ) / 50000000))
    (x8 := ((1140893 : ℝ) / 1250000)) (y8 := (-(2042959 : ℝ) / 5000000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((13 : ℝ) / 3125000))
    (x16 := ((6661003 : ℝ) / 10000000)) (y16 := (-(932319 : ℝ) / 1250000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((9 : ℝ) / 1000000)))

lemma cpow_a_29 : InBall ((29 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((30923 : ℝ) / 250000) (-(69251 : ℝ) / 500000)) ((1 : ℝ) / 100000) := by
  simpa using certify_cpow_neg_a_mkC (x := (29 : ℝ)) (lo_h := ((232119 : ℝ) / 1250000)) (hi_h := ((371391 : ℝ) / 2000000))
    (x_i := ((6661003 : ℝ) / 10000000)) (y_i := (-(932319 : ℝ) / 1250000)) (r_i := ((9 : ℝ) / 1000000))
    (x_fin := ((30923 : ℝ) / 250000)) (y_fin := (-(69251 : ℝ) / 500000)) (d_fin := ((1 : ℝ) / 3125000)) (r_fin := ((1 : ℝ) / 100000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_29 cpow_i_29
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_29 : InBall ((29 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((11447 : ℝ) / 500000) (-(5127 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_29 cpow_s_29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((37139 : ℝ) / 200000)) (m₂ := ((92543 : ℝ) / 500000)) (d := ((41 : ℝ) / 100000000)) (x₃ := ((11447 : ℝ) / 500000)) (y₃ := (-(5127 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_29 : InBall ((29 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((34257 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_29 cpow_s_29 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((92543 : ℝ) / 500000)) (m₂ := ((92543 : ℝ) / 500000)) (d := ((9 : ℝ) / 50000000)) (x₃ := ((34257 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_31 : ((686797 : ℝ) / 200000) ≤ Real.log (31 : ℝ) ∧ Real.log (31 : ℝ) ≤ ((343399 : ℝ) / 100000) :=
  certify_log_box (31 : ℝ) ((686797 : ℝ) / 200000) ((343399 : ℝ) / 100000) ((1536102133 : ℝ) / 1000000000) ((1536103089 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_31 : ((449013 : ℝ) / 2500000) ≤ (31 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (31 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((359211 : ℝ) / 2000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_31 : InBall ((31 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((44751 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (31 : ℝ)) (l := ((686797 : ℝ) / 200000)) (u := ((343399 : ℝ) / 100000))
    (lo_h := ((449013 : ℝ) / 2500000)) (hi_h := ((359211 : ℝ) / 2000000)) (lo := ((179003 : ℝ) / 1000000)) (hi := ((35801 : ℝ) / 200000))
    (by norm_num) log_cert_31 (by norm_num) (by norm_num) half_cert_31 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((44751 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_31 : InBall ((31 : ℂ) ^ (-(Complex.I / 4))) (mkC ((261429 : ℝ) / 400000) (-(7568569 : ℝ) / 10000000)) ((9 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_31 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((1997121 : ℝ) / 2000000)) (y1 := (-(536303 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 50000000)) (r2 := ((1 : ℝ) / 2000000))
    (x2 := ((9942469 : ℝ) / 10000000)) (y2 := (-(535531 : ℝ) / 5000000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((21 : ℝ) / 20000000))
    (x4 := ((1221319 : ℝ) / 1250000)) (y4 := (-(10649 : ℝ) / 50000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((27 : ℝ) / 12500000))
    (x8 := ((2273191 : ℝ) / 2500000)) (y8 := (-(520233 : ℝ) / 1250000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((437 : ℝ) / 100000000))
    (x16 := ((261429 : ℝ) / 400000)) (y16 := (-(7568569 : ℝ) / 10000000)) (d16 := ((7 : ℝ) / 100000000)) (r_fin := ((9 : ℝ) / 1000000)))

lemma cpow_a_31 : InBall ((31 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((23477 : ℝ) / 200000) (-(2124 : ℝ) / 15625)) ((1 : ℝ) / 100000) := by
  simpa using certify_cpow_neg_a_mkC (x := (31 : ℝ)) (lo_h := ((449013 : ℝ) / 2500000)) (hi_h := ((359211 : ℝ) / 2000000))
    (x_i := ((261429 : ℝ) / 400000)) (y_i := (-(7568569 : ℝ) / 10000000)) (r_i := ((9 : ℝ) / 1000000))
    (x_fin := ((23477 : ℝ) / 200000)) (y_fin := (-(2124 : ℝ) / 15625)) (d_fin := ((47 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 100000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_31 cpow_i_31
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_31 : InBall ((31 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((5253 : ℝ) / 250000) (-(24333 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_31 cpow_s_31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((35921 : ℝ) / 200000)) (m₂ := ((44751 : ℝ) / 250000)) (d := ((1 : ℝ) / 2500000)) (x₃ := ((5253 : ℝ) / 250000)) (y₃ := (-(24333 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_31 : InBall ((31 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((16021 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_31 cpow_s_31 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((44751 : ℝ) / 250000)) (m₂ := ((44751 : ℝ) / 250000)) (d := ((11 : ℝ) / 25000000)) (x₃ := ((16021 : ℝ) / 500000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_37 : ((722183 : ℝ) / 200000) ≤ Real.log (37 : ℝ) ∧ Real.log (37 : ℝ) ≤ ((90273 : ℝ) / 25000) :=
  certify_log_box (37 : ℝ) ((722183 : ℝ) / 200000) ((90273 : ℝ) / 25000) ((392613353 : ℝ) / 250000000) ((392613597 : ℝ) / 250000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_37 : ((410997 : ℝ) / 2500000) ≤ (37 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (37 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1643991 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_37 : InBall ((37 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((8191 : ℝ) / 50000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (37 : ℝ)) (l := ((722183 : ℝ) / 200000)) (u := ((90273 : ℝ) / 25000))
    (lo_h := ((410997 : ℝ) / 2500000)) (hi_h := ((1643991 : ℝ) / 10000000)) (lo := ((8191 : ℝ) / 50000)) (hi := ((163821 : ℝ) / 1000000))
    (by norm_num) log_cert_37 (by norm_num) (by norm_num) half_cert_37 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((8191 : ℝ) / 50000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_37 : InBall ((37 : ℂ) ^ (-(Complex.I / 4))) (mkC ((123893 : ℝ) / 200000) (-(3925083 : ℝ) / 5000000)) ((3 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_37 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((2496021 : ℝ) / 2500000)) (y1 := (-(563907 : ℝ) / 10000000)) (d1 := ((7 : ℝ) / 100000000)) (r2 := ((13 : ℝ) / 20000000))
    (x2 := ((4968197 : ℝ) / 5000000)) (y2 := (-(1126019 : ℝ) / 10000000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((67 : ℝ) / 50000000))
    (x4 := ((9746401 : ℝ) / 10000000)) (y4 := (-(1118857 : ℝ) / 5000000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((137 : ℝ) / 50000000))
    (x8 := ((8998497 : ℝ) / 10000000)) (y8 := (-(1090483 : ℝ) / 2500000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((277 : ℝ) / 50000000))
    (x16 := ((123893 : ℝ) / 200000)) (y16 := (-(3925083 : ℝ) / 5000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((3 : ℝ) / 250000)))

lemma cpow_a_37 : InBall ((37 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((101839 : ℝ) / 1000000) (-(4033 : ℝ) / 31250)) ((13 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (37 : ℝ)) (lo_h := ((410997 : ℝ) / 2500000)) (hi_h := ((1643991 : ℝ) / 10000000))
    (x_i := ((123893 : ℝ) / 200000)) (y_i := (-(3925083 : ℝ) / 5000000)) (r_i := ((3 : ℝ) / 250000))
    (x_fin := ((101839 : ℝ) / 1000000)) (y_fin := (-(4033 : ℝ) / 31250)) (d_fin := ((41 : ℝ) / 100000000)) (r_fin := ((13 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_37 cpow_i_37
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_37 : InBall ((37 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((16683 : ℝ) / 1000000) (-(10571 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_37 cpow_s_37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((82199 : ℝ) / 500000)) (m₂ := ((8191 : ℝ) / 50000)) (d := ((27 : ℝ) / 100000000)) (x₃ := ((16683 : ℝ) / 1000000)) (y₃ := (-(10571 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_37 : InBall ((37 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((26837 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_37 cpow_s_37 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((8191 : ℝ) / 50000)) (m₂ := ((8191 : ℝ) / 50000)) (d := ((1 : ℝ) / 100000000)) (x₃ := ((26837 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_41 : ((371357 : ℝ) / 100000) ≤ Real.log (41 : ℝ) ∧ Real.log (41 : ℝ) ≤ ((148543 : ℝ) / 40000) :=
  certify_log_box (41 : ℝ) ((371357 : ℝ) / 100000) ((148543 : ℝ) / 40000) ((795367561 : ℝ) / 500000000) ((1590736109 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_41 : ((195217 : ℝ) / 1250000) ≤ (41 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (41 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1561739 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_41 : InBall ((41 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((19451 : ℝ) / 125000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (41 : ℝ)) (l := ((371357 : ℝ) / 100000)) (u := ((148543 : ℝ) / 40000))
    (lo_h := ((195217 : ℝ) / 1250000)) (hi_h := ((1561739 : ℝ) / 10000000)) (lo := ((19451 : ℝ) / 125000)) (hi := ((155609 : ℝ) / 1000000))
    (by norm_num) log_cert_41 (by norm_num) (by norm_num) half_cert_41 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((19451 : ℝ) / 125000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_41 : InBall ((41 : ℂ) ^ (-(Complex.I / 4))) (mkC ((46806 : ℝ) / 78125) (-(2001633 : ℝ) / 2500000)) ((3 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_41 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4991583 : ℝ) / 5000000)) (y1 := (-(7249 : ℝ) / 125000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((67 : ℝ) / 100000000))
    (x2 := ((993273 : ℝ) / 1000000)) (y2 := (-(9046 : ℝ) / 78125)) (d2 := ((7 : ℝ) / 100000000)) (r4 := ((71 : ℝ) / 50000000))
    (x4 := ((4865921 : ℝ) / 5000000)) (y4 := (-(1150099 : ℝ) / 5000000)) (d4 := ((3 : ℝ) / 100000000)) (r8 := ((9 : ℝ) / 3125000))
    (x8 := ((1117723 : ℝ) / 1250000)) (y8 := (-(4477033 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((581 : ℝ) / 100000000))
    (x16 := ((46806 : ℝ) / 78125)) (y16 := (-(2001633 : ℝ) / 2500000)) (d16 := ((3 : ℝ) / 50000000)) (r_fin := ((3 : ℝ) / 250000)))

lemma cpow_a_41 : InBall ((41 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((46783 : ℝ) / 500000) (-(125041 : ℝ) / 1000000)) ((13 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (41 : ℝ)) (lo_h := ((195217 : ℝ) / 1250000)) (hi_h := ((1561739 : ℝ) / 10000000))
    (x_i := ((46806 : ℝ) / 78125)) (y_i := (-(2001633 : ℝ) / 2500000)) (r_i := ((3 : ℝ) / 250000))
    (x_fin := ((46783 : ℝ) / 500000)) (y_fin := (-(125041 : ℝ) / 1000000)) (d_fin := ((1 : ℝ) / 3125000)) (r_fin := ((13 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_41 cpow_i_41
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_41 : InBall ((41 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((91 : ℝ) / 6250) (-(19457 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_41 cpow_s_41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((156173 : ℝ) / 1000000)) (m₂ := ((19451 : ℝ) / 125000)) (d := ((27 : ℝ) / 50000000)) (x₃ := ((91 : ℝ) / 6250)) (y₃ := (-(19457 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_41 : InBall ((41 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((12107 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_41 cpow_s_41 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((19451 : ℝ) / 125000)) (m₂ := ((19451 : ℝ) / 125000)) (d := ((1 : ℝ) / 6250000)) (x₃ := ((12107 : ℝ) / 500000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_43 : ((1880599 : ℝ) / 500000) ≤ Real.log (43 : ℝ) ∧ Real.log (43 : ℝ) ≤ ((3761203 : ℝ) / 1000000) :=
  certify_log_box (43 : ℝ) ((1880599 : ℝ) / 500000) ((3761203 : ℝ) / 1000000) ((1600233811 : ℝ) / 1000000000) ((1600234803 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_43 : ((190623 : ℝ) / 1250000) ≤ (43 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (43 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1524987 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_43 : InBall ((43 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((7597 : ℝ) / 50000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (43 : ℝ)) (l := ((1880599 : ℝ) / 500000)) (u := ((3761203 : ℝ) / 1000000))
    (lo_h := ((190623 : ℝ) / 1250000)) (hi_h := ((1524987 : ℝ) / 10000000)) (lo := ((151939 : ℝ) / 1000000)) (hi := ((7597 : ℝ) / 50000))
    (by norm_num) log_cert_43 (by norm_num) (by norm_num) half_cert_43 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((7597 : ℝ) / 50000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_43 : InBall ((43 : ℂ) ^ (-(Complex.I / 4))) (mkC ((589541 : ℝ) / 1000000) (-(8077283 : ℝ) / 10000000)) ((13 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_43 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9982731 : ℝ) / 10000000)) (y1 := (-(587349 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((71 : ℝ) / 100000000))
    (x2 := ((4965497 : ℝ) / 5000000)) (y2 := (-(1172669 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((37 : ℝ) / 25000000))
    (x4 := ((9724949 : ℝ) / 10000000)) (y4 := (-(1164577 : ℝ) / 5000000)) (d4 := ((3 : ℝ) / 100000000)) (r8 := ((3 : ℝ) / 1000000))
    (x8 := ((8914967 : ℝ) / 10000000)) (y8 := (-(4530181 : ℝ) / 10000000)) (d8 := ((3 : ℝ) / 50000000)) (r16 := ((607 : ℝ) / 100000000))
    (x16 := ((589541 : ℝ) / 1000000)) (y16 := (-(8077283 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((13 : ℝ) / 1000000)))

lemma cpow_a_43 : InBall ((43 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((5619 : ℝ) / 62500) (-(123177 : ℝ) / 1000000)) ((7 : ℝ) / 500000) := by
  simpa using certify_cpow_neg_a_mkC (x := (43 : ℝ)) (lo_h := ((190623 : ℝ) / 1250000)) (hi_h := ((1524987 : ℝ) / 10000000))
    (x_i := ((589541 : ℝ) / 1000000)) (y_i := (-(8077283 : ℝ) / 10000000)) (r_i := ((13 : ℝ) / 1000000))
    (x_fin := ((5619 : ℝ) / 62500)) (y_fin := (-(123177 : ℝ) / 1000000)) (d_fin := ((43 : ℝ) / 100000000)) (r_fin := ((7 : ℝ) / 500000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_43 cpow_i_43
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_43 : InBall ((43 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((683 : ℝ) / 50000) (-(4679 : ℝ) / 250000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_43 cpow_s_43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((152497 : ℝ) / 1000000)) (m₂ := ((7597 : ℝ) / 50000)) (d := ((49 : ℝ) / 100000000)) (x₃ := ((683 : ℝ) / 50000)) (y₃ := (-(4679 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_43 : InBall ((43 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((11543 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_43 cpow_s_43 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((7597 : ℝ) / 50000)) (m₂ := ((7597 : ℝ) / 50000)) (d := ((3 : ℝ) / 12500000)) (x₃ := ((11543 : ℝ) / 500000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_47 : ((770029 : ℝ) / 200000) ≤ Real.log (47 : ℝ) ∧ Real.log (47 : ℝ) ≤ ((77003 : ℝ) / 20000) :=
  certify_log_box (47 : ℝ) ((770029 : ℝ) / 200000) ((77003 : ℝ) / 20000) ((1618125087 : ℝ) / 1000000000) ((1618126089 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_47 : ((182331 : ℝ) / 1250000) ≤ (47 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (47 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1458651 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_47 : InBall ((47 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((72659 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (47 : ℝ)) (l := ((770029 : ℝ) / 200000)) (u := ((77003 : ℝ) / 20000))
    (lo_h := ((182331 : ℝ) / 1250000)) (hi_h := ((1458651 : ℝ) / 10000000)) (lo := ((145317 : ℝ) / 1000000)) (hi := ((72659 : ℝ) / 500000))
    (by norm_num) log_cert_47 (by norm_num) (by norm_num) half_cert_47 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((72659 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_47 : InBall ((47 : ℂ) ^ (-(Complex.I / 4))) (mkC ((1428587 : ℝ) / 2500000) (-(65651 : ℝ) / 80000)) ((7 : ℝ) / 500000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_47 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((1996381 : ℝ) / 2000000)) (y1 := (-(601223 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 20000000)) (r2 := ((39 : ℝ) / 50000000))
    (x2 := ((620481 : ℝ) / 625000)) (y2 := (-(120027 : ℝ) / 1000000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((1 : ℝ) / 625000))
    (x4 := ((194237 : ℝ) / 200000)) (y4 := (-(2383183 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 50000000)) (r8 := ((323 : ℝ) / 100000000))
    (x8 := ((8864047 : ℝ) / 10000000)) (y8 := (-(4629023 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 50000000)) (r16 := ((649 : ℝ) / 100000000))
    (x16 := ((1428587 : ℝ) / 2500000)) (y16 := (-(65651 : ℝ) / 80000)) (d16 := ((7 : ℝ) / 100000000)) (r_fin := ((7 : ℝ) / 500000)))

lemma cpow_a_47 : InBall ((47 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((10419 : ℝ) / 125000) (-(59851 : ℝ) / 500000)) ((3 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (47 : ℝ)) (lo_h := ((182331 : ℝ) / 1250000)) (hi_h := ((1458651 : ℝ) / 10000000))
    (x_i := ((1428587 : ℝ) / 2500000)) (y_i := (-(65651 : ℝ) / 80000)) (r_i := ((7 : ℝ) / 500000))
    (x_fin := ((10419 : ℝ) / 125000)) (y_fin := (-(59851 : ℝ) / 500000)) (d_fin := ((1 : ℝ) / 2500000)) (r_fin := ((3 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_47 cpow_i_47
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_47 : InBall ((47 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((12113 : ℝ) / 1000000) (-(3479 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_47 cpow_s_47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((18233 : ℝ) / 125000)) (m₂ := ((72659 : ℝ) / 500000)) (d := ((3 : ℝ) / 6250000)) (x₃ := ((12113 : ℝ) / 1000000)) (y₃ := (-(3479 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_47 : InBall ((47 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((21117 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_47 cpow_s_47 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((72659 : ℝ) / 500000)) (m₂ := ((72659 : ℝ) / 500000)) (d := ((33 : ℝ) / 100000000)) (x₃ := ((21117 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_53 : ((3970289 : ℝ) / 1000000) ≤ Real.log (53 : ℝ) ∧ Real.log (53 : ℝ) ≤ ((1985147 : ℝ) / 500000) :=
  certify_log_box (53 : ℝ) ((3970289 : ℝ) / 1000000) ((1985147 : ℝ) / 500000) ((1642609483 : ℝ) / 1000000000) ((1642610497 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_53 : ((343401 : ℝ) / 2500000) ≤ (53 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (53 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1373607 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_53 : InBall ((53 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((136829 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (53 : ℝ)) (l := ((3970289 : ℝ) / 1000000)) (u := ((1985147 : ℝ) / 500000))
    (lo_h := ((343401 : ℝ) / 2500000)) (hi_h := ((1373607 : ℝ) / 10000000)) (lo := ((34207 : ℝ) / 250000)) (hi := ((13683 : ℝ) / 100000))
    (by norm_num) log_cert_53 (by norm_num) (by norm_num) half_cert_53 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((136829 : ℝ) / 1000000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_53 : InBall ((53 : ℂ) ^ (-(Complex.I / 4))) (mkC ((5465319 : ℝ) / 10000000) (-(8374269 : ℝ) / 10000000)) ((3 : ℝ) / 200000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_53 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4990379 : ℝ) / 5000000)) (y1 := (-(15499 : ℝ) / 250000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((17 : ℝ) / 20000000))
    (x2 := ((4961559 : ℝ) / 5000000)) (y2 := (-(618767 : ℝ) / 5000000)) (d2 := ((1 : ℝ) / 50000000)) (r4 := ((173 : ℝ) / 100000000))
    (x4 := ((4846839 : ℝ) / 5000000)) (y4 := (-(2456039 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 50000000)) (r8 := ((349 : ℝ) / 100000000))
    (x8 := ((8793527 : ℝ) / 10000000)) (y8 := (-(476161 : ℝ) / 1000000)) (d8 := ((3 : ℝ) / 50000000)) (r16 := ((141 : ℝ) / 20000000))
    (x16 := ((5465319 : ℝ) / 10000000)) (y16 := (-(8374269 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((3 : ℝ) / 200000)))

lemma cpow_a_53 : InBall ((53 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((1173 : ℝ) / 15625) (-(115029 : ℝ) / 1000000)) ((1 : ℝ) / 62500) := by
  simpa using certify_cpow_neg_a_mkC (x := (53 : ℝ)) (lo_h := ((343401 : ℝ) / 2500000)) (hi_h := ((1373607 : ℝ) / 10000000))
    (x_i := ((5465319 : ℝ) / 10000000)) (y_i := (-(8374269 : ℝ) / 10000000)) (r_i := ((3 : ℝ) / 200000))
    (x_fin := ((1173 : ℝ) / 15625)) (y_fin := (-(115029 : ℝ) / 1000000)) (d_fin := ((43 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 62500))
    (by norm_num) (by norm_num) (by norm_num) half_cert_53 cpow_i_53
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_53 : InBall ((53 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((321 : ℝ) / 31250) (-(15739 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_53 cpow_s_53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((137359 : ℝ) / 1000000)) (m₂ := ((136829 : ℝ) / 1000000)) (d := ((31 : ℝ) / 100000000)) (x₃ := ((321 : ℝ) / 31250)) (y₃ := (-(15739 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_53 : InBall ((53 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((9361 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_53 cpow_s_53 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((136829 : ℝ) / 1000000)) (m₂ := ((136829 : ℝ) / 1000000)) (d := ((9 : ℝ) / 50000000)) (x₃ := ((9361 : ℝ) / 500000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_59 : ((815507 : ℝ) / 200000) ≤ Real.log (59 : ℝ) ∧ Real.log (59 : ℝ) ≤ ((203877 : ℝ) / 50000) :=
  certify_log_box (59 : ℝ) ((815507 : ℝ) / 200000) ((203877 : ℝ) / 50000) ((1664778157 : ℝ) / 1000000000) ((832389591 : ℝ) / 500000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_59 : ((10171 : ℝ) / 78125) ≤ (59 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (59 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1301891 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_59 : InBall ((59 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((16209 : ℝ) / 125000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (59 : ℝ)) (l := ((815507 : ℝ) / 200000)) (u := ((203877 : ℝ) / 50000))
    (lo_h := ((10171 : ℝ) / 78125)) (hi_h := ((1301891 : ℝ) / 10000000)) (lo := ((129671 : ℝ) / 1000000)) (hi := ((16209 : ℝ) / 125000))
    (by norm_num) log_cert_59 (by norm_num) (by norm_num) half_cert_59 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((16209 : ℝ) / 125000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_59 : InBall ((59 : ℂ) ^ (-(Complex.I / 4))) (mkC ((2619421 : ℝ) / 5000000) (-(1703553 : ℝ) / 2000000)) ((1 : ℝ) / 62500) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_59 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((1247463 : ℝ) / 1250000)) (y1 := (-(159171 : ℝ) / 2500000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((47 : ℝ) / 50000000))
    (x2 := ((9918913 : ℝ) / 10000000)) (y2 := (-(9928 : ℝ) / 78125)) (d2 := ((7 : ℝ) / 100000000)) (r4 := ((49 : ℝ) / 25000000))
    (x4 := ((4838497 : ℝ) / 5000000)) (y4 := (-(2520959 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 25000000)) (r8 := ((397 : ℝ) / 100000000))
    (x8 := ((4364449 : ℝ) / 5000000)) (y8 := (-(4879061 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 50000000)) (r16 := ((797 : ℝ) / 100000000))
    (x16 := ((2619421 : ℝ) / 5000000)) (y16 := (-(1703553 : ℝ) / 2000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((1 : ℝ) / 62500)))

lemma cpow_a_59 : InBall ((59 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((17051 : ℝ) / 250000) (-(27723 : ℝ) / 250000)) ((17 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (59 : ℝ)) (lo_h := ((10171 : ℝ) / 78125)) (hi_h := ((1301891 : ℝ) / 10000000))
    (x_i := ((2619421 : ℝ) / 5000000)) (y_i := (-(1703553 : ℝ) / 2000000)) (r_i := ((1 : ℝ) / 62500))
    (x_fin := ((17051 : ℝ) / 250000)) (y_fin := (-(27723 : ℝ) / 250000)) (d_fin := ((13 : ℝ) / 100000000)) (r_fin := ((17 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_59 cpow_i_59
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_59 : InBall ((59 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((2211 : ℝ) / 250000) (-(719 : ℝ) / 50000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_59 cpow_s_59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((32547 : ℝ) / 250000)) (m₂ := ((16209 : ℝ) / 125000)) (d := ((11 : ℝ) / 25000000)) (x₃ := ((2211 : ℝ) / 250000)) (y₃ := (-(719 : ℝ) / 50000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_59 : InBall ((59 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((3363 : ℝ) / 200000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_59 cpow_s_59 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((16209 : ℝ) / 125000)) (m₂ := ((16209 : ℝ) / 125000)) (d := ((9 : ℝ) / 50000000)) (x₃ := ((3363 : ℝ) / 200000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_61 : ((4110871 : ℝ) / 1000000) ≤ Real.log (61 : ℝ) ∧ Real.log (61 : ℝ) ≤ ((1027719 : ℝ) / 250000) :=
  certify_log_box (61 : ℝ) ((4110871 : ℝ) / 1000000) ((1027719 : ℝ) / 250000) ((1671729761 : ℝ) / 1000000000) ((167173079 : ℝ) / 100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_61 : ((1280367 : ℝ) / 10000000) ≤ (61 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (61 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((128037 : ℝ) / 1000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_61 : InBall ((61 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((31881 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (61 : ℝ)) (l := ((4110871 : ℝ) / 1000000)) (u := ((1027719 : ℝ) / 250000))
    (lo_h := ((1280367 : ℝ) / 10000000)) (hi_h := ((128037 : ℝ) / 1000000)) (lo := ((127523 : ℝ) / 1000000)) (hi := ((5101 : ℝ) / 40000))
    (by norm_num) log_cert_61 (by norm_num) (by norm_num) half_cert_61 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((31881 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_61 : InBall ((61 : ℂ) ^ (-(Complex.I / 4))) (mkC ((516767 : ℝ) / 1000000) (-(8561123 : ℝ) / 10000000)) ((17 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_61 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9979371 : ℝ) / 10000000)) (y1 := (-(320941 : ℝ) / 5000000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((49 : ℝ) / 50000000))
    (x2 := ((9917583 : ℝ) / 10000000)) (y2 := (-(320279 : ℝ) / 2500000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((101 : ℝ) / 50000000))
    (x4 := ((9671719 : ℝ) / 10000000)) (y4 := (-(508223 : ℝ) / 2000000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((41 : ℝ) / 10000000))
    (x8 := ((1088561 : ℝ) / 1250000)) (y8 := (-(491539 : ℝ) / 1000000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((33 : ℝ) / 4000000))
    (x16 := ((516767 : ℝ) / 1000000)) (y16 := (-(8561123 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((17 : ℝ) / 1000000)))

lemma cpow_a_61 : InBall ((61 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((13233 : ℝ) / 200000) (-(54807 : ℝ) / 500000)) ((9 : ℝ) / 500000) := by
  simpa using certify_cpow_neg_a_mkC (x := (61 : ℝ)) (lo_h := ((1280367 : ℝ) / 10000000)) (hi_h := ((128037 : ℝ) / 1000000))
    (x_i := ((516767 : ℝ) / 1000000)) (y_i := (-(8561123 : ℝ) / 10000000)) (r_i := ((17 : ℝ) / 1000000))
    (x_fin := ((13233 : ℝ) / 200000)) (y_fin := (-(54807 : ℝ) / 500000)) (d_fin := ((3 : ℝ) / 12500000)) (r_fin := ((9 : ℝ) / 500000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_61 cpow_i_61
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_61 : InBall ((61 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((4219 : ℝ) / 500000) (-(6989 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_61 cpow_s_61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((32009 : ℝ) / 250000)) (m₂ := ((31881 : ℝ) / 250000)) (d := ((7 : ℝ) / 12500000)) (x₃ := ((4219 : ℝ) / 500000)) (y₃ := (-(6989 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_61 : InBall ((61 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((8131 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_61 cpow_s_61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((31881 : ℝ) / 250000)) (m₂ := ((31881 : ℝ) / 250000)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((8131 : ℝ) / 500000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_67 : ((420469 : ℝ) / 100000) ≤ Real.log (67 : ℝ) ∧ Real.log (67 : ℝ) ≤ ((840939 : ℝ) / 200000) :=
  certify_log_box (67 : ℝ) ((420469 : ℝ) / 100000) ((840939 : ℝ) / 200000) ((1691450171 : ℝ) / 1000000000) ((1691451209 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_67 : ((1221693 : ℝ) / 10000000) ≤ (67 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (67 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((19089 : ℝ) / 156250) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_67 : InBall ((67 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((30417 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (67 : ℝ)) (l := ((420469 : ℝ) / 100000)) (u := ((840939 : ℝ) / 200000))
    (lo_h := ((1221693 : ℝ) / 10000000)) (hi_h := ((19089 : ℝ) / 156250)) (lo := ((30417 : ℝ) / 250000)) (hi := ((121669 : ℝ) / 1000000))
    (by norm_num) log_cert_67 (by norm_num) (by norm_num) half_cert_67 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((30417 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_67 : InBall ((67 : ℂ) ^ (-(Complex.I / 4))) (mkC ((993093 : ℝ) / 2000000) (-(4339983 : ℝ) / 5000000)) ((19 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_67 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9978419 : ℝ) / 10000000)) (y1 := (-(656511 : ℝ) / 10000000)) (d1 := ((3 : ℝ) / 50000000)) (r2 := ((109 : ℝ) / 100000000))
    (x2 := ((1239223 : ℝ) / 1250000)) (y2 := (-(327547 : ℝ) / 2500000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((223 : ℝ) / 100000000))
    (x4 := ((2414163 : ℝ) / 2500000)) (y4 := (-(324723 : ℝ) / 1250000)) (d4 := ((1 : ℝ) / 50000000)) (r8 := ((449 : ℝ) / 100000000))
    (x8 := ((1730049 : ℝ) / 2000000)) (y8 := (-(5017179 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((113 : ℝ) / 12500000))
    (x16 := ((993093 : ℝ) / 2000000)) (y16 := (-(4339983 : ℝ) / 5000000)) (d16 := ((3 : ℝ) / 50000000)) (r_fin := ((19 : ℝ) / 1000000)))

lemma cpow_a_67 : InBall ((67 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((60663 : ℝ) / 1000000) (-(106043 : ℝ) / 1000000)) ((1 : ℝ) / 50000) := by
  simpa using certify_cpow_neg_a_mkC (x := (67 : ℝ)) (lo_h := ((1221693 : ℝ) / 10000000)) (hi_h := ((19089 : ℝ) / 156250))
    (x_i := ((993093 : ℝ) / 2000000)) (y_i := (-(4339983 : ℝ) / 5000000)) (r_i := ((19 : ℝ) / 1000000))
    (x_fin := ((60663 : ℝ) / 1000000)) (y_fin := (-(106043 : ℝ) / 1000000)) (d_fin := ((39 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 50000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_67 cpow_i_67
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_67 : InBall ((67 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((7381 : ℝ) / 1000000) (-(6451 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_67 cpow_s_67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((122169 : ℝ) / 1000000)) (m₂ := ((30417 : ℝ) / 250000)) (d := ((13 : ℝ) / 50000000)) (x₃ := ((7381 : ℝ) / 1000000)) (y₃ := (-(6451 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_67 : InBall ((67 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((14803 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_67 cpow_s_67 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((30417 : ℝ) / 250000)) (m₂ := ((30417 : ℝ) / 250000)) (d := ((11 : ℝ) / 100000000)) (x₃ := ((14803 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_71 : ((4262677 : ℝ) / 1000000) ≤ Real.log (71 : ℝ) ∧ Real.log (71 : ℝ) ≤ ((2131341 : ℝ) / 500000) :=
  certify_log_box (71 : ℝ) ((4262677 : ℝ) / 1000000) ((2131341 : ℝ) / 500000) ((851877489 : ℝ) / 500000000) ((85187801 : ℝ) / 50000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_71 : ((59339 : ℝ) / 500000) ≤ (71 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (71 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1186783 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_71 : InBall ((71 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((23637 : ℝ) / 200000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (71 : ℝ)) (l := ((4262677 : ℝ) / 1000000)) (u := ((2131341 : ℝ) / 500000))
    (lo_h := ((59339 : ℝ) / 500000)) (hi_h := ((1186783 : ℝ) / 10000000)) (lo := ((14773 : ℝ) / 125000)) (hi := ((59093 : ℝ) / 500000))
    (by norm_num) log_cert_71 (by norm_num) (by norm_num) half_cert_71 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((23637 : ℝ) / 200000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_71 : InBall ((71 : ℂ) ^ (-(Complex.I / 4))) (mkC ((604889 : ℝ) / 1250000) (-(8751011 : ℝ) / 10000000)) ((19 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_71 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9977819 : ℝ) / 10000000)) (y1 := (-(665551 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((7 : ℝ) / 6250000))
    (x2 := ((9911391 : ℝ) / 10000000)) (y2 := (-(1328149 : ℝ) / 10000000)) (d2 := ((7 : ℝ) / 100000000)) (r4 := ((29 : ℝ) / 12500000))
    (x4 := ((9647169 : ℝ) / 10000000)) (y4 := (-(2632761 : ℝ) / 10000000)) (d4 := ((3 : ℝ) / 100000000)) (r8 := ((117 : ℝ) / 25000000))
    (x8 := ((2153411 : ℝ) / 2500000)) (y8 := (-(2539869 : ℝ) / 5000000)) (d8 := ((1 : ℝ) / 100000000)) (r16 := ((469 : ℝ) / 50000000))
    (x16 := ((604889 : ℝ) / 1250000)) (y16 := (-(8751011 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((19 : ℝ) / 1000000)))

lemma cpow_a_71 : InBall ((71 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((5743 : ℝ) / 100000) (-(20771 : ℝ) / 200000)) ((1 : ℝ) / 50000) := by
  simpa using certify_cpow_neg_a_mkC (x := (71 : ℝ)) (lo_h := ((59339 : ℝ) / 500000)) (hi_h := ((1186783 : ℝ) / 10000000))
    (x_i := ((604889 : ℝ) / 1250000)) (y_i := (-(8751011 : ℝ) / 10000000)) (r_i := ((19 : ℝ) / 1000000))
    (x_fin := ((5743 : ℝ) / 100000)) (y_fin := (-(20771 : ℝ) / 200000)) (d_fin := ((1 : ℝ) / 2000000)) (r_fin := ((1 : ℝ) / 50000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_71 cpow_i_71
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_71 : InBall ((71 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((6787 : ℝ) / 1000000) (-(6137 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_71 cpow_s_71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((118677 : ℝ) / 1000000)) (m₂ := ((23637 : ℝ) / 200000)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((6787 : ℝ) / 1000000)) (y₃ := (-(6137 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_71 : InBall ((71 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((873 : ℝ) / 62500) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_71 cpow_s_71 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((23637 : ℝ) / 200000)) (m₂ := ((23637 : ℝ) / 200000)) (d := ((31 : ℝ) / 100000000)) (x₃ := ((873 : ℝ) / 62500)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_73 : ((4290457 : ℝ) / 1000000) ≤ Real.log (73 : ℝ) ∧ Real.log (73 : ℝ) ≤ ((2145231 : ℝ) / 500000) :=
  certify_log_box (73 : ℝ) ((4290457 : ℝ) / 1000000) ((2145231 : ℝ) / 500000) ((1709681551 : ℝ) / 1000000000) ((427420649 : ℝ) / 250000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_73 : ((117041 : ℝ) / 1000000) ≤ (73 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (73 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1170413 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_73 : InBall ((73 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((14569 : ℝ) / 125000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (73 : ℝ)) (l := ((4290457 : ℝ) / 1000000)) (u := ((2145231 : ℝ) / 500000))
    (lo_h := ((117041 : ℝ) / 1000000)) (hi_h := ((1170413 : ℝ) / 10000000)) (lo := ((116551 : ℝ) / 1000000)) (hi := ((14569 : ℝ) / 125000))
    (by norm_num) log_cert_73 (by norm_num) (by norm_num) half_cert_73 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((14569 : ℝ) / 125000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_73 : InBall ((73 : ℂ) ^ (-(Complex.I / 4))) (mkC ((4778219 : ℝ) / 10000000) (-(4392203 : ℝ) / 5000000)) ((1 : ℝ) / 50000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_73 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9977529 : ℝ) / 10000000)) (y1 := (-(334941 : ℝ) / 5000000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((57 : ℝ) / 50000000))
    (x2 := ((4955117 : ℝ) / 5000000)) (y2 := (-(1336753 : ℝ) / 10000000)) (d2 := ((3 : ℝ) / 50000000)) (r4 := ((47 : ℝ) / 20000000))
    (x4 := ((9642583 : ℝ) / 10000000)) (y4 := (-(2649507 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 100000000)) (r8 := ((59 : ℝ) / 12500000))
    (x8 := ((537247 : ℝ) / 625000)) (y8 := (-(2554809 : ℝ) / 5000000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((237 : ℝ) / 25000000))
    (x16 := ((4778219 : ℝ) / 10000000)) (y16 := (-(4392203 : ℝ) / 5000000)) (d16 := ((3 : ℝ) / 50000000)) (r_fin := ((1 : ℝ) / 50000)))

lemma cpow_a_73 : InBall ((73 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((2237 : ℝ) / 40000) (-(51407 : ℝ) / 500000)) ((21 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (73 : ℝ)) (lo_h := ((117041 : ℝ) / 1000000)) (hi_h := ((1170413 : ℝ) / 10000000))
    (x_i := ((4778219 : ℝ) / 10000000)) (y_i := (-(4392203 : ℝ) / 5000000)) (r_i := ((1 : ℝ) / 50000))
    (x_fin := ((2237 : ℝ) / 40000)) (y_fin := (-(51407 : ℝ) / 500000)) (d_fin := ((7 : ℝ) / 20000000)) (r_fin := ((21 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_73 cpow_i_73
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_73 : InBall ((73 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((3259 : ℝ) / 500000) (-(11983 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_73 cpow_s_73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1463 : ℝ) / 12500)) (m₂ := ((14569 : ℝ) / 125000)) (d := ((1 : ℝ) / 4000000)) (x₃ := ((3259 : ℝ) / 500000)) (y₃ := (-(11983 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_73 : InBall ((73 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((849 : ℝ) / 62500) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_73 cpow_s_73 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((14569 : ℝ) / 125000)) (m₂ := ((14569 : ℝ) / 125000)) (d := ((37 : ℝ) / 100000000)) (x₃ := ((849 : ℝ) / 62500)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_79 : ((873889 : ℝ) / 200000) ≤ Real.log (79 : ℝ) ∧ Real.log (79 : ℝ) ≤ ((87389 : ℝ) / 20000) :=
  certify_log_box (79 : ℝ) ((873889 : ℝ) / 200000) ((87389 : ℝ) / 20000) ((863322851 : ℝ) / 500000000) ((1726646753 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_79 : ((562543 : ℝ) / 5000000) ≤ (79 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (79 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1125089 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_79 : InBall ((79 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((11203 : ℝ) / 100000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (79 : ℝ)) (l := ((873889 : ℝ) / 200000)) (u := ((87389 : ℝ) / 20000))
    (lo_h := ((562543 : ℝ) / 5000000)) (hi_h := ((1125089 : ℝ) / 10000000)) (lo := ((112029 : ℝ) / 1000000)) (hi := ((11203 : ℝ) / 100000))
    (by norm_num) log_cert_79 (by norm_num) (by norm_num) half_cert_79 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((11203 : ℝ) / 100000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_79 : InBall ((79 : ℂ) ^ (-(Complex.I / 4))) (mkC ((2301911 : ℝ) / 5000000) (-(8877039 : ℝ) / 10000000)) ((21 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_79 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4988347 : ℝ) / 5000000)) (y1 := (-(170549 : ℝ) / 2500000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((123 : ℝ) / 100000000))
    (x2 := ((9906903 : ℝ) / 10000000)) (y2 := (-(340303 : ℝ) / 2500000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((1 : ℝ) / 400000))
    (x4 := ((9629383 : ℝ) / 10000000)) (y4 := (-(2697079 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 50000000)) (r8 := ((503 : ℝ) / 100000000))
    (x8 := ((4272539 : ℝ) / 5000000)) (y8 := (-(5194241 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((1011 : ℝ) / 100000000))
    (x16 := ((2301911 : ℝ) / 5000000)) (y16 := (-(8877039 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 50000000)) (r_fin := ((21 : ℝ) / 1000000)))

lemma cpow_a_79 : InBall ((79 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((51797 : ℝ) / 1000000) (-(49937 : ℝ) / 500000)) ((11 : ℝ) / 500000) := by
  simpa using certify_cpow_neg_a_mkC (x := (79 : ℝ)) (lo_h := ((562543 : ℝ) / 5000000)) (hi_h := ((1125089 : ℝ) / 10000000))
    (x_i := ((2301911 : ℝ) / 5000000)) (y_i := (-(8877039 : ℝ) / 10000000)) (r_i := ((21 : ℝ) / 1000000))
    (x_fin := ((51797 : ℝ) / 1000000)) (y_fin := (-(49937 : ℝ) / 500000)) (d_fin := ((23 : ℝ) / 50000000)) (r_fin := ((11 : ℝ) / 500000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_79 cpow_i_79
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_79 : InBall ((79 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((5803 : ℝ) / 1000000) (-(11189 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_79 cpow_s_79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((112507 : ℝ) / 1000000)) (m₂ := ((11203 : ℝ) / 100000)) (d := ((11 : ℝ) / 50000000)) (x₃ := ((5803 : ℝ) / 1000000)) (y₃ := (-(11189 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_79 : InBall ((79 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((12551 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_79 cpow_s_79 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((11203 : ℝ) / 100000)) (m₂ := ((11203 : ℝ) / 100000)) (d := ((7 : ℝ) / 25000000)) (x₃ := ((12551 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_83 : ((2209419 : ℝ) / 500000) ≤ Real.log (83 : ℝ) ∧ Real.log (83 : ℝ) ≤ ((4418843 : ℝ) / 1000000) :=
  certify_log_box (83 : ℝ) ((2209419 : ℝ) / 500000) ((4418843 : ℝ) / 1000000) ((868669603 : ℝ) / 500000000) ((1737340261 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_83 : ((1097641 : ℝ) / 10000000) ≤ (83 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (83 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((274411 : ℝ) / 2500000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_83 : InBall ((83 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((27323 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (83 : ℝ)) (l := ((2209419 : ℝ) / 500000)) (u := ((4418843 : ℝ) / 1000000))
    (lo_h := ((1097641 : ℝ) / 10000000)) (hi_h := ((274411 : ℝ) / 2500000)) (lo := ((109291 : ℝ) / 1000000)) (hi := ((27323 : ℝ) / 250000))
    (by norm_num) log_cert_83 (by norm_num) (by norm_num) half_cert_83 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((27323 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_83 : InBall ((83 : ℂ) ^ (-(Complex.I / 4))) (mkC ((224693 : ℝ) / 500000) (-(8933197 : ℝ) / 10000000)) ((11 : ℝ) / 500000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_83 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((2494041 : ℝ) / 2500000)) (y1 := (-(137979 : ℝ) / 2000000)) (d1 := ((1 : ℝ) / 20000000)) (r2 := ((129 : ℝ) / 100000000))
    (x2 := ((9904789 : ℝ) / 10000000)) (y2 := (-(1376501 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((263 : ℝ) / 100000000))
    (x4 := ((9621009 : ℝ) / 10000000)) (y4 := (-(272679 : ℝ) / 1000000)) (d4 := ((1 : ℝ) / 25000000)) (r8 := ((531 : ℝ) / 100000000))
    (x8 := ((8512843 : ℝ) / 10000000)) (y8 := (-(2623447 : ℝ) / 5000000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((533 : ℝ) / 50000000))
    (x16 := ((224693 : ℝ) / 500000)) (y16 := (-(8933197 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 100000000)) (r_fin := ((11 : ℝ) / 500000)))

lemma cpow_a_83 : InBall ((83 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((49327 : ℝ) / 1000000) (-(19611 : ℝ) / 200000)) ((23 : ℝ) / 1000000) := by
  simpa using certify_cpow_neg_a_mkC (x := (83 : ℝ)) (lo_h := ((1097641 : ℝ) / 10000000)) (hi_h := ((274411 : ℝ) / 2500000))
    (x_i := ((224693 : ℝ) / 500000)) (y_i := (-(8933197 : ℝ) / 10000000)) (r_i := ((11 : ℝ) / 500000))
    (x_fin := ((49327 : ℝ) / 1000000)) (y_fin := (-(19611 : ℝ) / 200000)) (d_fin := ((13 : ℝ) / 20000000)) (r_fin := ((23 : ℝ) / 1000000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_83 cpow_i_83
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_83 : InBall ((83 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((5391 : ℝ) / 1000000) (-(10717 : ℝ) / 1000000)) ((1 : ℝ) / 250000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_83 cpow_s_83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((27441 : ℝ) / 250000)) (m₂ := ((27323 : ℝ) / 250000)) (d := ((19 : ℝ) / 50000000)) (x₃ := ((5391 : ℝ) / 1000000)) (y₃ := (-(10717 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 250000)))

lemma cpow_2s_83 : InBall ((83 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((2389 : ℝ) / 200000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_83 cpow_s_83 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((27323 : ℝ) / 250000)) (m₂ := ((27323 : ℝ) / 250000)) (d := ((13 : ℝ) / 50000000)) (x₃ := ((2389 : ℝ) / 200000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma log_cert_89 : ((2244317 : ℝ) / 500000) ≤ Real.log (89 : ℝ) ∧ Real.log (89 : ℝ) ≤ ((4488639 : ℝ) / 1000000) :=
  certify_log_box (89 : ℝ) ((2244317 : ℝ) / 500000) ((4488639 : ℝ) / 1000000) ((350512587 : ℝ) / 200000000) ((350512799 : ℝ) / 200000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_89 : ((264999 : ℝ) / 2500000) ≤ (89 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (89 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1059999 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_89 : InBall ((89 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((1649 : ℝ) / 15625) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (89 : ℝ)) (l := ((2244317 : ℝ) / 500000)) (u := ((4488639 : ℝ) / 1000000))
    (lo_h := ((264999 : ℝ) / 2500000)) (hi_h := ((1059999 : ℝ) / 10000000)) (lo := ((21107 : ℝ) / 200000)) (hi := ((105537 : ℝ) / 1000000))
    (by norm_num) log_cert_89 (by norm_num) (by norm_num) half_cert_89 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((1649 : ℝ) / 15625)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_89 : InBall ((89 : ℂ) ^ (-(Complex.I / 4))) (mkC ((2168651 : ℝ) / 5000000) (-(4505119 : ℝ) / 5000000)) ((23 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_89 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((1995081 : ℝ) / 2000000)) (y1 := (-(350387 : ℝ) / 5000000)) (d1 := ((7 : ℝ) / 100000000)) (r2 := ((139 : ℝ) / 100000000))
    (x2 := ((4950881 : ℝ) / 5000000)) (y2 := (-(1398101 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 50000000)) (r4 := ((281 : ℝ) / 100000000))
    (x4 := ((480451 : ℝ) / 500000)) (y4 := (-(2768733 : ℝ) / 10000000)) (d4 := ((3 : ℝ) / 50000000)) (r8 := ((569 : ℝ) / 100000000))
    (x8 := ((4233369 : ℝ) / 5000000)) (y8 := (-(2660481 : ℝ) / 5000000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((1143 : ℝ) / 100000000))
    (x16 := ((2168651 : ℝ) / 5000000)) (y16 := (-(4505119 : ℝ) / 5000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((23 : ℝ) / 1000000)))

lemma cpow_a_89 : InBall ((89 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((1839 : ℝ) / 40000) (-(23877 : ℝ) / 250000)) ((3 : ℝ) / 125000) := by
  simpa using certify_cpow_neg_a_mkC (x := (89 : ℝ)) (lo_h := ((264999 : ℝ) / 2500000)) (hi_h := ((1059999 : ℝ) / 10000000))
    (x_i := ((2168651 : ℝ) / 5000000)) (y_i := (-(4505119 : ℝ) / 5000000)) (r_i := ((23 : ℝ) / 1000000))
    (x_fin := ((1839 : ℝ) / 40000)) (y_fin := (-(23877 : ℝ) / 250000)) (d_fin := ((21 : ℝ) / 50000000)) (r_fin := ((3 : ℝ) / 125000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_89 cpow_i_89
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_89 : InBall ((89 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((1213 : ℝ) / 250000) (-(63 : ℝ) / 6250)) ((1 : ℝ) / 250000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_89 cpow_s_89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((52999 : ℝ) / 500000)) (m₂ := ((1649 : ℝ) / 15625)) (d := ((47 : ℝ) / 100000000)) (x₃ := ((1213 : ℝ) / 250000)) (y₃ := (-(63 : ℝ) / 6250)) (r₃ := ((1 : ℝ) / 250000)))

lemma cpow_2s_89 : InBall ((89 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((5569 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_89 cpow_s_89 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1649 : ℝ) / 15625)) (m₂ := ((1649 : ℝ) / 15625)) (d := ((1 : ℝ) / 6250000)) (x₃ := ((5569 : ℝ) / 500000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma cpow_i_13pi : InBall (((13 : ℂ) / (Real.pi : ℂ)) ^ (-(Complex.I / 4))) (mkC ((375051 : ℝ) / 400000) (-(1738209 : ℝ) / 5000000)) ((3 : ℝ) / 1000000) := by
  have hpi_lo : ((392699 : ℝ) / 125000) ≤ Real.pi := le_trans (by norm_num) Real.pi_gt_d6.le
  have hpi_hi : Real.pi ≤ ((3141593 : ℝ) / 1000000) := le_trans Real.pi_lt_d6.le (by norm_num)
  have h13_lo : (13 : ℝ) / ((3141593 : ℝ) / 1000000) ≤ 13 / Real.pi := div_le_div_of_nonneg_left (by norm_num) Real.pi_pos hpi_hi
  have h13_hi : 13 / Real.pi ≤ (13 : ℝ) / ((392699 : ℝ) / 125000) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpi_lo
  have hlog : ((710107 : ℝ) / 500000) ≤ Real.log (13 / Real.pi) ∧ Real.log (13 / Real.pi) ≤ ((56809 : ℝ) / 40000) := by
    refine certify_log_box (13 / Real.pi) ((710107 : ℝ) / 500000) ((56809 : ℝ) / 40000) ((298565001 : ℝ) / 250000000) ((597130823 : ℝ) / 500000000)
      (div_pos (by norm_num) Real.pi_pos) (by norm_num) (by norm_num) (by norm_num [expPoly9]) ?_ (by norm_num) (by norm_num [expPoly9]) ?_
    · exact le_trans (by norm_num) h13_lo
    · exact le_trans h13_hi (by norm_num)
  have hcast : (((13 / Real.pi : ℝ) : ℂ)) = (13 : ℂ) / (Real.pi : ℂ) := by push_cast; rfl
  rw [← hcast]
  exact (certify_exp_neg_i_div4_mkC (div_pos (by norm_num) Real.pi_pos) hlog (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4998769 : ℝ) / 5000000)) (y1 := (-(221891 : ℝ) / 10000000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((13 : ℝ) / 100000000))
    (x2 := ((9990153 : ℝ) / 10000000)) (y2 := (-(443673 : ℝ) / 10000000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((3 : ℝ) / 10000000))
    (x4 := ((9960631 : ℝ) / 10000000)) (y4 := (-(110809 : ℝ) / 1250000)) (d4 := ((3 : ℝ) / 100000000)) (r8 := ((1 : ℝ) / 1562500))
    (x8 := ((4921417 : ℝ) / 5000000)) (y8 := (-(441491 : ℝ) / 2500000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((33 : ℝ) / 25000000))
    (x16 := ((375051 : ℝ) / 400000)) (y16 := (-(1738209 : ℝ) / 5000000)) (d16 := ((3 : ℝ) / 100000000)) (r_fin := ((3 : ℝ) / 1000000)))

lemma cpow_i_81_4 : InBall (((((81 : ℝ) / 4)) : ℂ) ^ (-(Complex.I / 4))) (mkC ((1460591 : ℝ) / 2000000) (-(3415633 : ℝ) / 5000000)) ((3 : ℝ) / 500000) := by
  have hlog : ((376019 : ℝ) / 125000) ≤ Real.log ((81 : ℝ) / 4) ∧ Real.log ((81 : ℝ) / 4) ≤ ((3008157 : ℝ) / 1000000) :=
    certify_log_box ((81 : ℝ) / 4) ((376019 : ℝ) / 125000) ((3008157 : ℝ) / 1000000) ((1456474807 : ℝ) / 1000000000) ((291295143 : ℝ) / 200000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
      (by norm_num [expPoly9]) (by norm_num)
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) hlog (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4994477 : ℝ) / 5000000)) (y1 := (-(469851 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 50000000)) (r2 := ((1 : ℝ) / 3125000))
    (x2 := ((2488961 : ℝ) / 2500000)) (y2 := (-(117333 : ℝ) / 1250000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((17 : ℝ) / 25000000))
    (x4 := ((4911887 : ℝ) / 5000000)) (y4 := (-(934519 : ℝ) / 5000000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((71 : ℝ) / 50000000))
    (x8 := ((9301323 : ℝ) / 10000000)) (y8 := (-(3672201 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((29 : ℝ) / 10000000))
    (x16 := ((1460591 : ℝ) / 2000000)) (y16 := (-(3415633 : ℝ) / 5000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((3 : ℝ) / 500000)))

lemma cpow_i_83_4 : InBall (((((83 : ℝ) / 4)) : ℂ) ^ (-(Complex.I / 4))) (mkC ((7261157 : ℝ) / 10000000) (-(6875673 : ℝ) / 10000000)) ((7 : ℝ) / 1000000) := by
  have hlog : ((94767 : ℝ) / 31250) ≤ Real.log ((83 : ℝ) / 4) ∧ Real.log ((83 : ℝ) / 4) ≤ ((3032549 : ℝ) / 1000000) :=
    certify_log_box ((83 : ℝ) / 4) ((94767 : ℝ) / 31250) ((3032549 : ℝ) / 1000000) ((182615297 : ℝ) / 125000000) ((1460923287 : ℝ) / 1000000000)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
      (by norm_num [expPoly9]) (by norm_num)
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) hlog (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4994387 : ℝ) / 5000000)) (y1 := (-(236829 : ℝ) / 5000000)) (d1 := ((1 : ℝ) / 100000000)) (r2 := ((1 : ℝ) / 3125000))
    (x2 := ((79641 : ℝ) / 80000)) (y2 := (-(946253 : ℝ) / 10000000)) (d2 := ((7 : ℝ) / 100000000)) (r4 := ((9 : ℝ) / 12500000))
    (x4 := ((613807 : ℝ) / 625000)) (y4 := (-(1884013 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 25000000)) (r8 := ((149 : ℝ) / 100000000))
    (x8 := ((9290081 : ℝ) / 10000000)) (y8 := (-(740109 : ℝ) / 2000000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((303 : ℝ) / 100000000))
    (x16 := ((7261157 : ℝ) / 10000000)) (y16 := (-(6875673 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((7 : ℝ) / 1000000)))


end Conjectures.Goldbach.AlpogeQ13
