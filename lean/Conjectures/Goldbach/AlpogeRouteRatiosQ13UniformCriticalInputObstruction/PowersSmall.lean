import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosQ13UniformCriticalInputObstruction.CertInfra

open scoped BigOperators

namespace Conjectures.Goldbach.AlpogeQ13

lemma log_cert_2 : ((138629 : ℝ) / 200000) ≤ Real.log (2 : ℝ) ∧ Real.log (2 : ℝ) ≤ ((13863 : ℝ) / 20000) :=
  certify_log_box (2 : ℝ) ((138629 : ℝ) / 200000) ((13863 : ℝ) / 20000) ((272626859 : ℝ) / 250000000) ((272627029 : ℝ) / 250000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_2 : ((3535533 : ℝ) / 5000000) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((7071069 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_2 : InBall ((2 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((176657 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (2 : ℝ)) (l := ((138629 : ℝ) / 200000)) (u := ((13863 : ℝ) / 20000))
    (lo_h := ((3535533 : ℝ) / 5000000)) (hi_h := ((7071069 : ℝ) / 10000000)) (lo := ((176657 : ℝ) / 250000)) (hi := ((706629 : ℝ) / 1000000))
    (by norm_num) log_cert_2 (by norm_num) (by norm_num) half_cert_2 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((176657 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_2 : InBall ((2 : ℂ) ^ (-(Complex.I / 4))) (mkC ((15391 : ℝ) / 15625) (-(862101 : ℝ) / 5000000)) ((3 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_2 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4999707 : ℝ) / 5000000)) (y1 := (-(54151 : ℝ) / 5000000)) (d1 := ((3 : ℝ) / 50000000)) (r2 := ((1 : ℝ) / 10000000))
    (x2 := ((1999531 : ℝ) / 2000000)) (y2 := (-(216591 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((1 : ℝ) / 4000000))
    (x4 := ((9990619 : ℝ) / 10000000)) (y4 := (-(10827 : ℝ) / 250000)) (d4 := ((3 : ℝ) / 50000000)) (r8 := ((57 : ℝ) / 100000000))
    (x8 := ((9962491 : ℝ) / 10000000)) (y8 := (-(865347 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((3 : ℝ) / 2500000))
    (x16 := ((15391 : ℝ) / 15625)) (y16 := (-(862101 : ℝ) / 5000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((3 : ℝ) / 1000000)))

lemma cpow_a_2 : InBall ((2 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((696517 : ℝ) / 1000000) (-(121919 : ℝ) / 1000000)) ((1 : ℝ) / 250000) := by
  simpa using certify_cpow_neg_a_mkC (x := (2 : ℝ)) (lo_h := ((3535533 : ℝ) / 5000000)) (hi_h := ((7071069 : ℝ) / 10000000))
    (x_i := ((15391 : ℝ) / 15625)) (y_i := (-(862101 : ℝ) / 5000000)) (r_i := ((3 : ℝ) / 1000000))
    (x_fin := ((696517 : ℝ) / 1000000)) (y_fin := (-(121919 : ℝ) / 1000000)) (d_fin := ((51 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 250000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_2 cpow_i_2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_2 : InBall ((2 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((246089 : ℝ) / 500000) (-(86151 : ℝ) / 1000000)) ((1 : ℝ) / 200000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_2 cpow_s_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((707107 : ℝ) / 1000000)) (m₂ := ((176657 : ℝ) / 250000)) (d := ((57 : ℝ) / 100000000)) (x₃ := ((246089 : ℝ) / 500000)) (y₃ := (-(86151 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 200000)))

lemma cpow_2s_2 : InBall ((2 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((499323 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 500000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_2 cpow_s_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((176657 : ℝ) / 250000)) (m₂ := ((176657 : ℝ) / 250000)) (d := ((7 : ℝ) / 50000000)) (x₃ := ((499323 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 500000)))

lemma cpow_2a_2 : InBall ((2 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((7348 : ℝ) / 15625) (-(84919 : ℝ) / 500000)) ((1 : ℝ) / 250000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_2 cpow_i_2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := ((1000001 : ℝ) / 1000000)) (d := ((23 : ℝ) / 50000000)) (x₃ := ((14696 : ℝ) / 15625)) (y₃ := (-(84919 : ℝ) / 250000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hinv_n : InBall ((2 : ℂ)⁻¹) (mkC ((1 : ℝ) / 2) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 2) 0 = (2 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 2)) (m₂ := ((500001 : ℝ) / 500000)) (d := (0 : ℝ)) (x₃ := ((7348 : ℝ) / 15625)) (y₃ := (-(84919 : ℝ) / 500000)) (r₃ := ((1 : ℝ) / 250000)))

lemma log_cert_3 : ((109861 : ℝ) / 100000) ≤ Real.log (3 : ℝ) ∧ Real.log (3 : ℝ) ≤ ((219723 : ℝ) / 200000) :=
  certify_log_box (3 : ℝ) ((109861 : ℝ) / 100000) ((219723 : ℝ) / 200000) ((1147202363 : ℝ) / 1000000000) ((1147203079 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_3 : ((5773501 : ℝ) / 10000000) ≤ (3 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (3 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((90211 : ℝ) / 156250) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_3 : InBall ((3 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((144183 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (3 : ℝ)) (l := ((109861 : ℝ) / 100000)) (u := ((219723 : ℝ) / 200000))
    (lo_h := ((5773501 : ℝ) / 10000000)) (hi_h := ((90211 : ℝ) / 156250)) (lo := ((576731 : ℝ) / 1000000)) (hi := ((144183 : ℝ) / 250000))
    (by norm_num) log_cert_3 (by norm_num) (by norm_num) half_cert_3 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((144183 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_3 : InBall ((3 : ℂ) ^ (-(Complex.I / 4))) (mkC ((9625197 : ℝ) / 10000000) (-(1356067 : ℝ) / 5000000)) ((3 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_3 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9998527 : ℝ) / 10000000)) (y1 := (-(3433 : ℝ) / 200000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((9 : ℝ) / 100000000))
    (x2 := ((2498527 : ℝ) / 2500000)) (y2 := (-(343249 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((3 : ℝ) / 12500000))
    (x4 := ((9976437 : ℝ) / 10000000)) (y4 := (-(343047 : ℝ) / 5000000)) (d4 := ((7 : ℝ) / 100000000)) (r8 := ((7 : ℝ) / 12500000))
    (x8 := ((9905857 : ℝ) / 10000000)) (y8 := (-(273791 : ℝ) / 2000000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((29 : ℝ) / 25000000))
    (x16 := ((9625197 : ℝ) / 10000000)) (y16 := (-(1356067 : ℝ) / 5000000)) (d16 := ((7 : ℝ) / 100000000)) (r_fin := ((3 : ℝ) / 1000000)))

lemma cpow_a_3 : InBall ((3 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((555711 : ℝ) / 1000000) (-(31317 : ℝ) / 200000)) ((1 : ℝ) / 250000) := by
  simpa using certify_cpow_neg_a_mkC (x := (3 : ℝ)) (lo_h := ((5773501 : ℝ) / 10000000)) (hi_h := ((90211 : ℝ) / 156250))
    (x_i := ((9625197 : ℝ) / 10000000)) (y_i := (-(1356067 : ℝ) / 5000000)) (r_i := ((3 : ℝ) / 1000000))
    (x_fin := ((555711 : ℝ) / 1000000)) (y_fin := (-(31317 : ℝ) / 200000)) (d_fin := ((13 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 250000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_3 cpow_i_3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_3 : InBall ((3 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((20031 : ℝ) / 62500) (-(22577 : ℝ) / 250000)) ((1 : ℝ) / 250000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_3 cpow_s_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((577351 : ℝ) / 1000000)) (m₂ := ((144183 : ℝ) / 250000)) (d := ((53 : ℝ) / 100000000)) (x₃ := ((20031 : ℝ) / 62500)) (y₃ := (-(22577 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 250000)))

lemma cpow_2s_3 : InBall ((3 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((16631 : ℝ) / 50000) (0 : ℝ)) ((1 : ℝ) / 500000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_3 cpow_s_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((144183 : ℝ) / 250000)) (m₂ := ((144183 : ℝ) / 250000)) (d := ((21 : ℝ) / 100000000)) (x₃ := ((16631 : ℝ) / 50000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 500000)))

lemma cpow_2a_3 : InBall ((3 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((35537 : ℝ) / 125000) (-(10877 : ℝ) / 62500)) ((3 : ℝ) / 1000000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_3 cpow_i_3 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := ((1000001 : ℝ) / 1000000)) (d := ((67 : ℝ) / 100000000)) (x₃ := ((852887 : ℝ) / 1000000)) (y₃ := (-(32631 : ℝ) / 62500)) (r₃ := ((7 : ℝ) / 1000000)))
  have hinv_n : InBall ((3 : ℂ)⁻¹) (mkC ((1 : ℝ) / 3) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 3) 0 = (3 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((166667 : ℝ) / 500000)) (m₂ := ((1000001 : ℝ) / 1000000)) (d := ((17 : ℝ) / 50000000)) (x₃ := ((35537 : ℝ) / 125000)) (y₃ := (-(10877 : ℝ) / 62500)) (r₃ := ((3 : ℝ) / 1000000)))

lemma log_cert_4 : ((346573 : ℝ) / 250000) ≤ Real.log (4 : ℝ) ∧ Real.log (4 : ℝ) ≤ ((1386297 : ℝ) / 1000000) :=
  certify_log_box (4 : ℝ) ((346573 : ℝ) / 250000) ((1386297 : ℝ) / 1000000) ((237841353 : ℝ) / 200000000) ((1189207507 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_4 : ((4999999 : ℝ) / 10000000) ≤ (4 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (4 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((5000001 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_4 : InBall ((4 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((124831 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (4 : ℝ)) (l := ((346573 : ℝ) / 250000)) (u := ((1386297 : ℝ) / 1000000))
    (lo_h := ((4999999 : ℝ) / 10000000)) (hi_h := ((5000001 : ℝ) / 10000000)) (lo := ((499323 : ℝ) / 1000000)) (hi := ((124831 : ℝ) / 250000))
    (by norm_num) log_cert_4 (by norm_num) (by norm_num) half_cert_4 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((124831 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_4 : InBall ((4 : ℂ) ^ (-(Complex.I / 4))) (mkC ((1881083 : ℝ) / 2000000) (-(3396773 : ℝ) / 10000000)) ((3 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_4 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4998827 : ℝ) / 5000000)) (y1 := (-(13537 : ℝ) / 625000)) (d1 := ((1 : ℝ) / 20000000)) (r2 := ((11 : ℝ) / 100000000))
    (x2 := ((9990617 : ℝ) / 10000000)) (y2 := (-(216541 : ℝ) / 5000000)) (d2 := ((3 : ℝ) / 50000000)) (r4 := ((29 : ℝ) / 100000000))
    (x4 := ((9962487 : ℝ) / 10000000)) (y4 := (-(865351 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 25000000)) (r8 := ((63 : ℝ) / 100000000))
    (x8 := ((9850231 : ℝ) / 10000000)) (y8 := (-(172421 : ℝ) / 1000000)) (d8 := ((7 : ℝ) / 100000000)) (r16 := ((67 : ℝ) / 50000000))
    (x16 := ((1881083 : ℝ) / 2000000)) (y16 := (-(3396773 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((3 : ℝ) / 1000000)))

lemma cpow_a_4 : InBall ((4 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((470271 : ℝ) / 1000000) (-(169839 : ℝ) / 1000000)) ((1 : ℝ) / 250000) := by
  simpa using certify_cpow_neg_a_mkC (x := (4 : ℝ)) (lo_h := ((4999999 : ℝ) / 10000000)) (hi_h := ((5000001 : ℝ) / 10000000))
    (x_i := ((1881083 : ℝ) / 2000000)) (y_i := (-(3396773 : ℝ) / 10000000)) (r_i := ((3 : ℝ) / 1000000))
    (x_fin := ((470271 : ℝ) / 1000000)) (y_fin := (-(169839 : ℝ) / 1000000)) (d_fin := ((11 : ℝ) / 25000000)) (r_fin := ((1 : ℝ) / 250000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_4 cpow_i_4
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_4 : InBall ((4 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((117409 : ℝ) / 500000) (-(16961 : ℝ) / 200000)) ((1 : ℝ) / 250000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_4 cpow_s_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((500001 : ℝ) / 1000000)) (m₂ := ((124831 : ℝ) / 250000)) (d := ((51 : ℝ) / 100000000)) (x₃ := ((117409 : ℝ) / 500000)) (y₃ := (-(16961 : ℝ) / 200000)) (r₃ := ((1 : ℝ) / 250000)))

lemma cpow_2a_4 : InBall ((4 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((19231 : ℝ) / 100000) (-(7987 : ℝ) / 50000)) ((3 : ℝ) / 1000000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_4 cpow_i_4 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((41 : ℝ) / 100000000)) (x₃ := ((384619 : ℝ) / 500000)) (y₃ := (-(638961 : ℝ) / 1000000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hinv_n : InBall ((4 : ℂ)⁻¹) (mkC ((1 : ℝ) / 4) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 4) 0 = (4 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 4)) (m₂ := (1 : ℝ)) (d := ((7 : ℝ) / 12500000)) (x₃ := ((19231 : ℝ) / 100000)) (y₃ := (-(7987 : ℝ) / 50000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma log_cert_5 : ((321887 : ℝ) / 200000) ≤ Real.log (5 : ℝ) ∧ Real.log (5 : ℝ) ≤ ((10059 : ℝ) / 6250) :=
  certify_log_box (5 : ℝ) ((321887 : ℝ) / 200000) ((10059 : ℝ) / 6250) ((12228441 : ℝ) / 10000000) ((19106951 : ℝ) / 15625000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_5 : ((2236067 : ℝ) / 5000000) ≤ (5 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (5 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((4472137 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_5 : InBall ((5 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((27907 : ℝ) / 62500) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (5 : ℝ)) (l := ((321887 : ℝ) / 200000)) (u := ((10059 : ℝ) / 6250))
    (lo_h := ((2236067 : ℝ) / 5000000)) (hi_h := ((4472137 : ℝ) / 10000000)) (lo := ((446511 : ℝ) / 1000000)) (hi := ((27907 : ℝ) / 62500))
    (by norm_num) log_cert_5 (by norm_num) (by norm_num) half_cert_5 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((27907 : ℝ) / 62500)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_5 : InBall ((5 : ℂ) ^ (-(Complex.I / 4))) (mkC ((9201393 : ℝ) / 10000000) (-(39159 : ℝ) / 100000)) ((3 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_5 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4998419 : ℝ) / 5000000)) (y1 := (-(31431 : ℝ) / 1250000)) (d1 := ((1 : ℝ) / 50000000)) (r2 := ((1 : ℝ) / 12500000))
    (x2 := ((4993677 : ℝ) / 5000000)) (y2 := (-(502737 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((21 : ℝ) / 100000000))
    (x4 := ((198989 : ℝ) / 200000)) (y4 := (-(502101 : ℝ) / 5000000)) (d4 := ((7 : ℝ) / 100000000)) (r8 := ((1 : ℝ) / 2000000))
    (x8 := ((9798313 : ℝ) / 10000000)) (y8 := (-(499563 : ℝ) / 2500000)) (d8 := ((7 : ℝ) / 100000000)) (r16 := ((27 : ℝ) / 25000000))
    (x16 := ((9201393 : ℝ) / 10000000)) (y16 := (-(39159 : ℝ) / 100000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((3 : ℝ) / 1000000)))

lemma cpow_a_5 : InBall ((5 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((411499 : ℝ) / 1000000) (-(43781 : ℝ) / 250000)) ((1 : ℝ) / 250000) := by
  simpa using certify_cpow_neg_a_mkC (x := (5 : ℝ)) (lo_h := ((2236067 : ℝ) / 5000000)) (hi_h := ((4472137 : ℝ) / 10000000))
    (x_i := ((9201393 : ℝ) / 10000000)) (y_i := (-(39159 : ℝ) / 100000)) (r_i := ((3 : ℝ) / 1000000))
    (x_fin := ((411499 : ℝ) / 1000000)) (y_fin := (-(43781 : ℝ) / 250000)) (d_fin := ((43 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 250000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_5 cpow_i_5
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_5 : InBall ((5 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((183739 : ℝ) / 1000000) (-(15639 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_5 cpow_s_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((223607 : ℝ) / 500000)) (m₂ := ((27907 : ℝ) / 62500)) (d := ((1 : ℝ) / 4000000)) (x₃ := ((183739 : ℝ) / 1000000)) (y₃ := (-(15639 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_5 : InBall ((5 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((199373 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_5 cpow_s_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((27907 : ℝ) / 62500)) (m₂ := ((27907 : ℝ) / 62500)) (d := ((1 : ℝ) / 25000000)) (x₃ := ((199373 : ℝ) / 1000000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma cpow_2a_5 : InBall ((5 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((138663 : ℝ) / 1000000) (-(144127 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_5 cpow_i_5 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 2000000)) (x₃ := ((346657 : ℝ) / 500000)) (y₃ := (-(144127 : ℝ) / 200000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hinv_n : InBall ((5 : ℂ)⁻¹) (mkC ((1 : ℝ) / 5) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 5) 0 = (5 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 5)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 5000000)) (x₃ := ((138663 : ℝ) / 1000000)) (y₃ := (-(144127 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_6 : ((1791757 : ℝ) / 1000000) ≤ Real.log (6 : ℝ) ∧ Real.log (6 : ℝ) ≤ ((895881 : ℝ) / 500000) :=
  certify_log_box (6 : ℝ) ((1791757 : ℝ) / 1000000) ((895881 : ℝ) / 500000) ((1251033019 : ℝ) / 1000000000) ((6255169 : ℝ) / 5000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_6 : ((4082481 : ℝ) / 10000000) ≤ (6 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (6 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1020621 : ℝ) / 2500000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_6 : InBall ((6 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((203767 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (6 : ℝ)) (l := ((1791757 : ℝ) / 1000000)) (u := ((895881 : ℝ) / 500000))
    (lo_h := ((4082481 : ℝ) / 10000000)) (hi_h := ((1020621 : ℝ) / 2500000)) (lo := ((203767 : ℝ) / 500000)) (hi := ((81507 : ℝ) / 200000))
    (by norm_num) log_cert_6 (by norm_num) (by norm_num) half_cert_6 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((203767 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_6 : InBall ((6 : ℂ) ^ (-(Complex.I / 4))) (mkC ((901341 : ℝ) / 1000000) (-(43311 : ℝ) / 100000)) ((3 : ℝ) / 1000000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_6 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9996081 : ℝ) / 10000000)) (y1 := (-(139963 : ℝ) / 5000000)) (d1 := ((1 : ℝ) / 50000000)) (r2 := ((1 : ℝ) / 10000000))
    (x2 := ((1248041 : ℝ) / 1250000)) (y2 := (-(559633 : ℝ) / 10000000)) (d2 := ((3 : ℝ) / 50000000)) (r4 := ((27 : ℝ) / 100000000))
    (x4 := ((4968681 : ℝ) / 5000000)) (y4 := (-(139689 : ℝ) / 1250000)) (d4 := ((1 : ℝ) / 25000000)) (r8 := ((59 : ℝ) / 100000000))
    (x8 := ((9750233 : ℝ) / 10000000)) (y8 := (-(69407 : ℝ) / 312500)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((61 : ℝ) / 50000000))
    (x16 := ((901341 : ℝ) / 1000000)) (y16 := (-(43311 : ℝ) / 100000)) (d16 := ((3 : ℝ) / 50000000)) (r_fin := ((3 : ℝ) / 1000000)))

lemma cpow_a_6 : InBall ((6 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((367971 : ℝ) / 1000000) (-(11051 : ℝ) / 62500)) ((1 : ℝ) / 250000) := by
  simpa using certify_cpow_neg_a_mkC (x := (6 : ℝ)) (lo_h := ((4082481 : ℝ) / 10000000)) (hi_h := ((1020621 : ℝ) / 2500000))
    (x_i := ((901341 : ℝ) / 1000000)) (y_i := (-(43311 : ℝ) / 100000)) (r_i := ((3 : ℝ) / 1000000))
    (x_fin := ((367971 : ℝ) / 1000000)) (y_fin := (-(11051 : ℝ) / 62500)) (d_fin := ((21 : ℝ) / 50000000)) (r_fin := ((1 : ℝ) / 250000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_6 cpow_i_6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_6 : InBall ((6 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((149961 : ℝ) / 1000000) (-(72059 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_6 cpow_s_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((408249 : ℝ) / 1000000)) (m₂ := ((203767 : ℝ) / 500000)) (d := ((7 : ℝ) / 12500000)) (x₃ := ((149961 : ℝ) / 1000000)) (y₃ := (-(72059 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2a_6 : InBall ((6 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((52069 : ℝ) / 500000) (-(130127 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_6 cpow_i_6 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((13 : ℝ) / 25000000)) (x₃ := ((624831 : ℝ) / 1000000)) (y₃ := (-(19519 : ℝ) / 25000)) (r₃ := ((7 : ℝ) / 1000000)))
  have hinv_n : InBall ((6 : ℂ)⁻¹) (mkC ((1 : ℝ) / 6) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 6) 0 = (6 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((166667 : ℝ) / 1000000)) (m₂ := (1 : ℝ)) (d := ((61 : ℝ) / 100000000)) (x₃ := ((52069 : ℝ) / 500000)) (y₃ := (-(130127 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_7 : ((486477 : ℝ) / 250000) ≤ Real.log (7 : ℝ) ∧ Real.log (7 : ℝ) ≤ ((1945913 : ℝ) / 1000000) :=
  certify_log_box (7 : ℝ) ((486477 : ℝ) / 250000) ((1945913 : ℝ) / 1000000) ((255074553 : ℝ) / 200000000) ((1275373561 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_7 : ((3779643 : ℝ) / 10000000) ≤ (7 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (7 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1889823 : ℝ) / 5000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_7 : InBall ((7 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((377247 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (7 : ℝ)) (l := ((486477 : ℝ) / 250000)) (u := ((1945913 : ℝ) / 1000000))
    (lo_h := ((3779643 : ℝ) / 10000000)) (hi_h := ((1889823 : ℝ) / 5000000)) (lo := ((188623 : ℝ) / 500000)) (hi := ((11789 : ℝ) / 31250))
    (by norm_num) log_cert_7 (by norm_num) (by norm_num) half_cert_7 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((377247 : ℝ) / 1000000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_7 : InBall ((7 : ℂ) ^ (-(Complex.I / 4))) (mkC ((4419921 : ℝ) / 5000000) (-(292197 : ℝ) / 625000)) ((1 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_7 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4997689 : ℝ) / 5000000)) (y1 := (-(152001 : ℝ) / 5000000)) (d1 := ((1 : ℝ) / 20000000)) (r2 := ((7 : ℝ) / 50000000))
    (x2 := ((2495379 : ℝ) / 2500000)) (y2 := (-(607723 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((17 : ℝ) / 50000000))
    (x4 := ((9926133 : ℝ) / 10000000)) (y4 := (-(1213199 : ℝ) / 10000000)) (d4 := ((3 : ℝ) / 50000000)) (r8 := ((3 : ℝ) / 4000000))
    (x8 := ((4852813 : ℝ) / 5000000)) (y8 := (-(96339 : ℝ) / 400000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((39 : ℝ) / 25000000))
    (x16 := ((4419921 : ℝ) / 5000000)) (y16 := (-(292197 : ℝ) / 625000)) (d16 := ((7 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 250000)))

lemma cpow_a_7 : InBall ((7 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((66823 : ℝ) / 200000) (-(2761 : ℝ) / 15625)) ((1 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (7 : ℝ)) (lo_h := ((3779643 : ℝ) / 10000000)) (hi_h := ((1889823 : ℝ) / 5000000))
    (x_i := ((4419921 : ℝ) / 5000000)) (y_i := (-(292197 : ℝ) / 625000)) (r_i := ((1 : ℝ) / 250000))
    (x_fin := ((66823 : ℝ) / 200000)) (y_fin := (-(2761 : ℝ) / 15625)) (d_fin := ((21 : ℝ) / 50000000)) (r_fin := ((1 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_7 cpow_i_7
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_7 : InBall ((7 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((31511 : ℝ) / 250000) (-(66661 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_7 cpow_s_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((75593 : ℝ) / 200000)) (m₂ := ((377247 : ℝ) / 1000000)) (d := ((7 : ℝ) / 50000000)) (x₃ := ((31511 : ℝ) / 250000)) (y₃ := (-(66661 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_7 : InBall ((7 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((28463 : ℝ) / 200000) (0 : ℝ)) ((1 : ℝ) / 500000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_7 cpow_s_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((377247 : ℝ) / 1000000)) (m₂ := ((377247 : ℝ) / 1000000)) (d := ((3 : ℝ) / 10000000)) (x₃ := ((28463 : ℝ) / 200000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 500000)))

lemma cpow_2a_7 : InBall ((7 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((10051 : ℝ) / 125000) (-(118079 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_7 cpow_i_7 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((41 : ℝ) / 100000000)) (x₃ := ((281429 : ℝ) / 500000)) (y₃ := (-(103319 : ℝ) / 125000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hinv_n : InBall ((7 : ℂ)⁻¹) (mkC ((1 : ℝ) / 7) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 7) 0 = (7 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((71429 : ℝ) / 500000)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((1 : ℝ) / 3125000)) (x₃ := ((10051 : ℝ) / 125000)) (y₃ := (-(118079 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_8 : ((2079439 : ℝ) / 1000000) ≤ Real.log (8 : ℝ) ∧ Real.log (8 : ℝ) ≤ ((519861 : ℝ) / 250000) :=
  certify_log_box (8 : ℝ) ((2079439 : ℝ) / 1000000) ((519861 : ℝ) / 250000) ((1296839143 : ℝ) / 1000000000) ((1296839953 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_8 : ((883883 : ℝ) / 2500000) ≤ (8 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (8 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((707107 : ℝ) / 2000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_8 : InBall ((8 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((88209 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (8 : ℝ)) (l := ((2079439 : ℝ) / 1000000)) (u := ((519861 : ℝ) / 250000))
    (lo_h := ((883883 : ℝ) / 2500000)) (hi_h := ((707107 : ℝ) / 2000000)) (lo := ((70567 : ℝ) / 200000)) (hi := ((352837 : ℝ) / 1000000))
    (by norm_num) log_cert_8 (by norm_num) (by norm_num) half_cert_8 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((88209 : ℝ) / 250000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_8 : InBall ((8 : ℂ) ^ (-(Complex.I / 4))) (mkC ((1735777 : ℝ) / 2000000) (-(1241899 : ℝ) / 2500000)) ((1 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_8 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4997361 : ℝ) / 5000000)) (y1 := (-(40607 : ℝ) / 1250000)) (d1 := ((3 : ℝ) / 50000000)) (r2 := ((1 : ℝ) / 6250000))
    (x2 := ((4989447 : ℝ) / 5000000)) (y2 := (-(649369 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((37 : ℝ) / 100000000))
    (x4 := ((1983133 : ℝ) / 2000000)) (y4 := (-(1295997 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((1 : ℝ) / 1250000))
    (x8 := ((120801 : ℝ) / 125000)) (y8 := (-(1285067 : ℝ) / 5000000)) (d8 := ((3 : ℝ) / 50000000)) (r16 := ((167 : ℝ) / 100000000))
    (x16 := ((1735777 : ℝ) / 2000000)) (y16 := (-(1241899 : ℝ) / 2500000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((1 : ℝ) / 250000)))

lemma cpow_a_8 : InBall ((8 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((61369 : ℝ) / 200000) (-(175631 : ℝ) / 1000000)) ((1 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (8 : ℝ)) (lo_h := ((883883 : ℝ) / 2500000)) (hi_h := ((707107 : ℝ) / 2000000))
    (x_i := ((1735777 : ℝ) / 2000000)) (y_i := (-(1241899 : ℝ) / 2500000)) (r_i := ((1 : ℝ) / 250000))
    (x_fin := ((61369 : ℝ) / 200000)) (y_fin := (-(175631 : ℝ) / 1000000)) (d_fin := ((3 : ℝ) / 25000000)) (r_fin := ((1 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_8 cpow_i_8
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_8 : InBall ((8 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((54133 : ℝ) / 500000) (-(61969 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_8 cpow_s_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((176777 : ℝ) / 500000)) (m₂ := ((88209 : ℝ) / 250000)) (d := ((1 : ℝ) / 12500000)) (x₃ := ((54133 : ℝ) / 500000)) (y₃ := (-(61969 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2a_8 : InBall ((8 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((15827 : ℝ) / 250000) (-(107783 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_8 cpow_i_8 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1000001 : ℝ) / 1000000)) (m₂ := ((1000001 : ℝ) / 1000000)) (d := ((37 : ℝ) / 100000000)) (x₃ := ((25323 : ℝ) / 50000)) (y₃ := (-(107783 : ℝ) / 125000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hinv_n : InBall ((8 : ℂ)⁻¹) (mkC ((1 : ℝ) / 8) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 8) 0 = (8 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 8)) (m₂ := ((1000001 : ℝ) / 1000000)) (d := ((1 : ℝ) / 2000000)) (x₃ := ((15827 : ℝ) / 250000)) (y₃ := (-(107783 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_9 : ((1098611 : ℝ) / 500000) ≤ Real.log (9 : ℝ) ∧ Real.log (9 : ℝ) ≤ ((2197227 : ℝ) / 1000000) :=
  certify_log_box (9 : ℝ) ((1098611 : ℝ) / 500000) ((2197227 : ℝ) / 1000000) ((1316073589 : ℝ) / 1000000000) ((1316074411 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_9 : ((833333 : ℝ) / 2500000) ≤ (9 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (9 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((666667 : ℝ) / 2000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_9 : InBall ((9 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((332619 : ℝ) / 1000000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (9 : ℝ)) (l := ((1098611 : ℝ) / 500000)) (u := ((2197227 : ℝ) / 1000000))
    (lo_h := ((833333 : ℝ) / 2500000)) (hi_h := ((666667 : ℝ) / 2000000)) (lo := ((166309 : ℝ) / 500000)) (hi := ((16631 : ℝ) / 50000))
    (by norm_num) log_cert_9 (by norm_num) (by norm_num) half_cert_9 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((332619 : ℝ) / 1000000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_9 : InBall ((9 : ℂ) ^ (-(Complex.I / 4))) (mkC ((8528863 : ℝ) / 10000000) (-(5220947 : ℝ) / 10000000)) ((1 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_9 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9994107 : ℝ) / 10000000)) (y1 := (-(343249 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((1 : ℝ) / 6250000))
    (x2 := ((1995287 : ℝ) / 2000000)) (y2 := (-(686093 : ℝ) / 10000000)) (d2 := ((7 : ℝ) / 100000000)) (r4 := ((1 : ℝ) / 2500000))
    (x4 := ((9905853 : ℝ) / 10000000)) (y4 := (-(171119 : ℝ) / 1250000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((43 : ℝ) / 50000000))
    (x8 := ((9625189 : ℝ) / 10000000)) (y8 := (-(2712127 : ℝ) / 10000000)) (d8 := ((7 : ℝ) / 100000000)) (r16 := ((9 : ℝ) / 5000000))
    (x16 := ((8528863 : ℝ) / 10000000)) (y16 := (-(5220947 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 250000)))

lemma cpow_a_9 : InBall ((9 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((56859 : ℝ) / 200000) (-(10877 : ℝ) / 62500)) ((1 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (9 : ℝ)) (lo_h := ((833333 : ℝ) / 2500000)) (hi_h := ((666667 : ℝ) / 2000000))
    (x_i := ((8528863 : ℝ) / 10000000)) (y_i := (-(5220947 : ℝ) / 10000000)) (r_i := ((1 : ℝ) / 250000))
    (x_fin := ((56859 : ℝ) / 200000)) (y_fin := (-(10877 : ℝ) / 62500)) (d_fin := ((31 : ℝ) / 50000000)) (r_fin := ((1 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_9 cpow_i_9
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_9 : InBall ((9 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((47281 : ℝ) / 500000) (-(28943 : ℝ) / 500000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_9 cpow_s_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((333333 : ℝ) / 1000000)) (m₂ := ((332619 : ℝ) / 1000000)) (d := ((9 : ℝ) / 25000000)) (x₃ := ((47281 : ℝ) / 500000)) (y₃ := (-(28943 : ℝ) / 500000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2a_9 : InBall ((9 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((50537 : ℝ) / 1000000) (-(98953 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_9 cpow_i_9 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((999999 : ℝ) / 1000000)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((3 : ℝ) / 12500000)) (x₃ := ((28427 : ℝ) / 62500)) (y₃ := (-(35623 : ℝ) / 40000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hinv_n : InBall ((9 : ℂ)⁻¹) (mkC ((1 : ℝ) / 9) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 9) 0 = (9 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((13889 : ℝ) / 125000)) (m₂ := ((499999 : ℝ) / 500000)) (d := ((1 : ℝ) / 4000000)) (x₃ := ((50537 : ℝ) / 1000000)) (y₃ := (-(98953 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_10 : ((2302583 : ℝ) / 1000000) ≤ Real.log (10 : ℝ) ∧ Real.log (10 : ℝ) ≤ ((575647 : ℝ) / 250000) :=
  certify_log_box (10 : ℝ) ((2302583 : ℝ) / 1000000) ((575647 : ℝ) / 250000) ((333380271 : ℝ) / 250000000) ((333380479 : ℝ) / 250000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_10 : ((790569 : ℝ) / 2500000) ≤ (10 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (10 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((3162279 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_10 : InBall ((10 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((157759 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (10 : ℝ)) (l := ((2302583 : ℝ) / 1000000)) (u := ((575647 : ℝ) / 250000))
    (lo_h := ((790569 : ℝ) / 2500000)) (hi_h := ((3162279 : ℝ) / 10000000)) (lo := ((315517 : ℝ) / 1000000)) (hi := ((157759 : ℝ) / 500000))
    (by norm_num) log_cert_10 (by norm_num) (by norm_num) half_cert_10 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((157759 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_10 : InBall ((10 : ℂ) ^ (-(Complex.I / 4))) (mkC ((2097101 : ℝ) / 2500000) (-(5443759 : ℝ) / 10000000)) ((1 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_10 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((1249191 : ℝ) / 1250000)) (y1 := (-(359701 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 25000000)) (r2 := ((17 : ℝ) / 100000000))
    (x2 := ((4987061 : ℝ) / 5000000)) (y2 := (-(89867 : ℝ) / 1250000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((1 : ℝ) / 2500000))
    (x4 := ((618539 : ℝ) / 625000)) (y4 := (-(1434151 : ℝ) / 10000000)) (d4 := ((1 : ℝ) / 50000000)) (r8 := ((83 : ℝ) / 100000000))
    (x8 := ((4794319 : ℝ) / 5000000)) (y8 := (-(2838651 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((43 : ℝ) / 25000000))
    (x16 := ((2097101 : ℝ) / 2500000)) (y16 := (-(5443759 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((1 : ℝ) / 250000)))

lemma cpow_a_10 : InBall ((10 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((53053 : ℝ) / 200000) (-(172147 : ℝ) / 1000000)) ((1 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (10 : ℝ)) (lo_h := ((790569 : ℝ) / 2500000)) (hi_h := ((3162279 : ℝ) / 10000000))
    (x_i := ((2097101 : ℝ) / 2500000)) (y_i := (-(5443759 : ℝ) / 10000000)) (r_i := ((1 : ℝ) / 250000))
    (x_fin := ((53053 : ℝ) / 200000)) (y_fin := (-(172147 : ℝ) / 1000000)) (d_fin := ((23 : ℝ) / 50000000)) (r_fin := ((1 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_10 cpow_i_10
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_10 : InBall ((10 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((5231 : ℝ) / 62500) (-(10863 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_10 cpow_s_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((79057 : ℝ) / 250000)) (m₂ := ((157759 : ℝ) / 500000)) (d := ((1 : ℝ) / 2000000)) (x₃ := ((5231 : ℝ) / 62500)) (y₃ := (-(10863 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2a_10 : InBall ((10 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((40731 : ℝ) / 1000000) (-(91329 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_10 cpow_i_10 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := (1 : ℝ)) (m₂ := (1 : ℝ)) (d := ((1 : ℝ) / 10000000)) (x₃ := ((101827 : ℝ) / 250000)) (y₃ := (-(913289 : ℝ) / 1000000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hinv_n : InBall ((10 : ℂ)⁻¹) (mkC ((1 : ℝ) / 10) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 10) 0 = (10 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((1 : ℝ) / 10)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((23 : ℝ) / 100000000)) (x₃ := ((40731 : ℝ) / 1000000)) (y₃ := (-(91329 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_11 : ((2397893 : ℝ) / 1000000) ≤ Real.log (11 : ℝ) ∧ Real.log (11 : ℝ) ≤ ((1198949 : ℝ) / 500000) :=
  certify_log_box (11 : ℝ) ((2397893 : ℝ) / 1000000) ((1198949 : ℝ) / 500000) ((168687917 : ℝ) / 125000000) ((674752089 : ℝ) / 500000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_11 : ((376889 : ℝ) / 1250000) ≤ (11 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (11 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((603023 : ℝ) / 2000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_11 : InBall ((11 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((150403 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (11 : ℝ)) (l := ((2397893 : ℝ) / 1000000)) (u := ((1198949 : ℝ) / 500000))
    (lo_h := ((376889 : ℝ) / 1250000)) (hi_h := ((603023 : ℝ) / 2000000)) (lo := ((60161 : ℝ) / 200000)) (hi := ((300807 : ℝ) / 1000000))
    (by norm_num) log_cert_11 (by norm_num) (by norm_num) half_cert_11 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := (0 : ℝ)) (x₂ := ((150403 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_11 : InBall ((11 : ℂ) ^ (-(Complex.I / 4))) (mkC ((1032039 : ℝ) / 1250000) (-(35263 : ℝ) / 62500)) ((1 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_11 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9992981 : ℝ) / 10000000)) (y1 := (-(46823 : ℝ) / 1250000)) (d1 := ((1 : ℝ) / 20000000)) (r2 := ((1 : ℝ) / 5000000))
    (x2 := ((311623 : ℝ) / 312500)) (y2 := (-(374321 : ℝ) / 5000000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((23 : ℝ) / 50000000))
    (x4 := ((308997 : ℝ) / 312500)) (y4 := (-(746541 : ℝ) / 5000000)) (d4 := ((3 : ℝ) / 100000000)) (r8 := ((3 : ℝ) / 3125000))
    (x8 := ((1910827 : ℝ) / 2000000)) (y8 := (-(295269 : ℝ) / 1000000)) (d8 := ((1 : ℝ) / 25000000)) (r16 := ((197 : ℝ) / 100000000))
    (x16 := ((1032039 : ℝ) / 1250000)) (y16 := (-(35263 : ℝ) / 62500)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((1 : ℝ) / 250000)))

lemma cpow_a_11 : InBall ((11 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((248937 : ℝ) / 1000000) (-(34023 : ℝ) / 200000)) ((1 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (11 : ℝ)) (lo_h := ((376889 : ℝ) / 1250000)) (hi_h := ((603023 : ℝ) / 2000000))
    (x_i := ((1032039 : ℝ) / 1250000)) (y_i := (-(35263 : ℝ) / 62500)) (r_i := ((1 : ℝ) / 250000))
    (x_fin := ((248937 : ℝ) / 1000000)) (y_fin := (-(34023 : ℝ) / 200000)) (d_fin := ((11 : ℝ) / 50000000)) (r_fin := ((1 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_11 cpow_i_11
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_11 : InBall ((11 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((37441 : ℝ) / 500000) (-(12793 : ℝ) / 250000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_11 cpow_s_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((301511 : ℝ) / 1000000)) (m₂ := ((150403 : ℝ) / 500000)) (d := ((47 : ℝ) / 100000000)) (x₃ := ((37441 : ℝ) / 500000)) (y₃ := (-(12793 : ℝ) / 250000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2s_11 : InBall ((11 : ℂ) ^ (-(513 / 1024 : ℂ) - (513 / 1024 : ℂ))) (mkC ((22621 : ℝ) / 250000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_s_11 cpow_s_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((150403 : ℝ) / 500000)) (m₂ := ((150403 : ℝ) / 500000)) (d := ((1 : ℝ) / 4000000)) (x₃ := ((22621 : ℝ) / 250000)) (y₃ := (0 : ℝ)) (r₃ := ((1 : ℝ) / 1000000)))

lemma cpow_2a_11 : InBall ((11 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((33031 : ℝ) / 1000000) (-(10587 : ℝ) / 125000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_11 cpow_i_11 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((999999 : ℝ) / 1000000)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((51 : ℝ) / 100000000)) (x₃ := ((45417 : ℝ) / 125000)) (y₃ := (-(186331 : ℝ) / 200000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hinv_n : InBall ((11 : ℂ)⁻¹) (mkC ((1 : ℝ) / 11) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 11) 0 = (11 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((9091 : ℝ) / 100000)) (m₂ := ((499999 : ℝ) / 500000)) (d := ((47 : ℝ) / 100000000)) (x₃ := ((33031 : ℝ) / 1000000)) (y₃ := (-(10587 : ℝ) / 125000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_12 : ((310613 : ℝ) / 125000) ≤ Real.log (12 : ℝ) ∧ Real.log (12 : ℝ) ≤ ((2484909 : ℝ) / 1000000) :=
  certify_log_box (12 : ℝ) ((310613 : ℝ) / 125000) ((2484909 : ℝ) / 1000000) ((27285223 : ℝ) / 20000000) ((682131001 : ℝ) / 500000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_12 : ((11547 : ℝ) / 40000) ≤ (12 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (12 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((2886753 : ℝ) / 10000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_12 : InBall ((12 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((35997 : ℝ) / 125000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (12 : ℝ)) (l := ((310613 : ℝ) / 125000)) (u := ((2484909 : ℝ) / 1000000))
    (lo_h := ((11547 : ℝ) / 40000)) (hi_h := ((2886753 : ℝ) / 10000000)) (lo := ((11519 : ℝ) / 40000)) (hi := ((35997 : ℝ) / 125000))
    (by norm_num) log_cert_12 (by norm_num) (by norm_num) half_cert_12 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((35997 : ℝ) / 125000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_12 : InBall ((12 : ℂ) ^ (-(Complex.I / 4))) (mkC ((8131633 : ℝ) / 10000000) (-(5820317 : ℝ) / 10000000)) ((1 : ℝ) / 200000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_12 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4996231 : ℝ) / 5000000)) (y1 := (-(388169 : ℝ) / 10000000)) (d1 := ((1 : ℝ) / 20000000)) (r2 := ((21 : ℝ) / 100000000))
    (x2 := ((4984931 : ℝ) / 5000000)) (y2 := (-(775753 : ℝ) / 10000000)) (d2 := ((3 : ℝ) / 100000000)) (r4 := ((23 : ℝ) / 50000000))
    (x4 := ((2469909 : ℝ) / 2500000)) (y4 := (-(154683 : ℝ) / 1000000)) (d4 := ((1 : ℝ) / 20000000)) (r8 := ((49 : ℝ) / 50000000))
    (x8 := ((2380363 : ℝ) / 2500000)) (y8 := (-(3056423 : ℝ) / 10000000)) (d8 := ((7 : ℝ) / 100000000)) (r16 := ((51 : ℝ) / 25000000))
    (x16 := ((8131633 : ℝ) / 10000000)) (y16 := (-(5820317 : ℝ) / 10000000)) (d16 := ((1 : ℝ) / 25000000)) (r_fin := ((1 : ℝ) / 200000)))

lemma cpow_a_12 : InBall ((12 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((11737 : ℝ) / 50000) (-(84009 : ℝ) / 500000)) ((3 : ℝ) / 500000) := by
  simpa using certify_cpow_neg_a_mkC (x := (12 : ℝ)) (lo_h := ((11547 : ℝ) / 40000)) (hi_h := ((2886753 : ℝ) / 10000000))
    (x_i := ((8131633 : ℝ) / 10000000)) (y_i := (-(5820317 : ℝ) / 10000000)) (r_i := ((1 : ℝ) / 200000))
    (x_fin := ((11737 : ℝ) / 50000)) (y_fin := (-(84009 : ℝ) / 500000)) (d_fin := ((1 : ℝ) / 10000000)) (r_fin := ((3 : ℝ) / 500000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_12 cpow_i_12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_12 : InBall ((12 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((67599 : ℝ) / 1000000) (-(9677 : ℝ) / 200000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_12 cpow_s_12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((11547 : ℝ) / 40000)) (m₂ := ((35997 : ℝ) / 125000)) (d := ((51 : ℝ) / 100000000)) (x₃ := ((67599 : ℝ) / 1000000)) (y₃ := (-(9677 : ℝ) / 200000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2a_12 : InBall ((12 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((26873 : ℝ) / 1000000) (-(78881 : ℝ) / 1000000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_12 cpow_i_12 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((499999 : ℝ) / 500000)) (m₂ := ((499999 : ℝ) / 500000)) (d := ((51 : ℝ) / 100000000)) (x₃ := ((161237 : ℝ) / 500000)) (y₃ := (-(473287 : ℝ) / 500000)) (r₃ := ((11 : ℝ) / 1000000)))
  have hinv_n : InBall ((12 : ℂ)⁻¹) (mkC ((1 : ℝ) / 12) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 12) 0 = (12 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((41667 : ℝ) / 500000)) (m₂ := ((249999 : ℝ) / 250000)) (d := ((3 : ℝ) / 12500000)) (x₃ := ((26873 : ℝ) / 1000000)) (y₃ := (-(78881 : ℝ) / 1000000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_13 : ((2564947 : ℝ) / 1000000) ≤ Real.log (13 : ℝ) ∧ Real.log (13 : ℝ) ≤ ((320619 : ℝ) / 125000) :=
  certify_log_box (13 : ℝ) ((2564947 : ℝ) / 1000000) ((320619 : ℝ) / 125000) ((137797961 : ℝ) / 100000000) ((137798047 : ℝ) / 100000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_13 : ((2773499 : ℝ) / 10000000) ≤ (13 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (13 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1386751 : ℝ) / 5000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_13 : InBall ((13 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((17291 : ℝ) / 62500) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (13 : ℝ)) (l := ((2564947 : ℝ) / 1000000)) (u := ((320619 : ℝ) / 125000))
    (lo_h := ((2773499 : ℝ) / 10000000)) (hi_h := ((1386751 : ℝ) / 5000000)) (lo := ((17291 : ℝ) / 62500)) (hi := ((276657 : ℝ) / 1000000))
    (by norm_num) log_cert_13 (by norm_num) (by norm_num) half_cert_13 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((17291 : ℝ) / 62500)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_13 : InBall ((13 : ℂ) ^ (-(Complex.I / 4))) (mkC ((8013549 : ℝ) / 10000000) (-(299093 : ℝ) / 500000)) ((1 : ℝ) / 250000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_13 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((9991969 : ℝ) / 10000000)) (y1 := (-(200333 : ℝ) / 5000000)) (d1 := ((1 : ℝ) / 100000000)) (r2 := ((19 : ℝ) / 100000000))
    (x2 := ((9967891 : ℝ) / 10000000)) (y2 := (-(50043 : ℝ) / 625000)) (d2 := ((1 : ℝ) / 20000000)) (r4 := ((11 : ℝ) / 25000000))
    (x4 := ((394871 : ℝ) / 400000)) (y4 := (-(798117 : ℝ) / 5000000)) (d4 := ((1 : ℝ) / 50000000)) (r8 := ((91 : ℝ) / 100000000))
    (x8 := ((4745199 : ℝ) / 5000000)) (y8 := (-(3151533 : ℝ) / 10000000)) (d8 := ((1 : ℝ) / 20000000)) (r16 := ((47 : ℝ) / 25000000))
    (x16 := ((8013549 : ℝ) / 10000000)) (y16 := (-(299093 : ℝ) / 500000)) (d16 := ((7 : ℝ) / 100000000)) (r_fin := ((1 : ℝ) / 250000)))

lemma cpow_a_13 : InBall ((13 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((13891 : ℝ) / 62500) (-(165907 : ℝ) / 1000000)) ((1 : ℝ) / 200000) := by
  simpa using certify_cpow_neg_a_mkC (x := (13 : ℝ)) (lo_h := ((2773499 : ℝ) / 10000000)) (hi_h := ((1386751 : ℝ) / 5000000))
    (x_i := ((8013549 : ℝ) / 10000000)) (y_i := (-(299093 : ℝ) / 500000)) (r_i := ((1 : ℝ) / 250000))
    (x_fin := ((13891 : ℝ) / 62500)) (y_fin := (-(165907 : ℝ) / 1000000)) (d_fin := ((1 : ℝ) / 5000000)) (r_fin := ((1 : ℝ) / 200000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_13 cpow_i_13
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_13 : InBall ((13 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((3843 : ℝ) / 62500) (-(45899 : ℝ) / 1000000)) ((3 : ℝ) / 1000000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_13 cpow_s_13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((5547 : ℝ) / 20000)) (m₂ := ((17291 : ℝ) / 62500)) (d := ((49 : ℝ) / 100000000)) (x₃ := ((3843 : ℝ) / 62500)) (y₃ := (-(45899 : ℝ) / 1000000)) (r₃ := ((3 : ℝ) / 1000000)))

lemma cpow_2a_13 : InBall ((13 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)))) (mkC ((21873 : ℝ) / 1000000) (-(18437 : ℝ) / 250000)) ((1 : ℝ) / 500000) := by
  rw [show -((1 / 2 : ℂ) + Complex.I / 4 + ((1 / 2 : ℂ) + Complex.I / 4)) =
      (-1 : ℂ) + (-(Complex.I / 4) + -(Complex.I / 4)) by ring,
    Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ (by norm_num), Complex.cpow_neg_one]
  have hi2 := (mkC_mul_round cpow_i_13 cpow_i_13 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((999999 : ℝ) / 1000000)) (m₂ := ((999999 : ℝ) / 1000000)) (d := ((3 : ℝ) / 6250000)) (x₃ := ((284343 : ℝ) / 1000000)) (y₃ := (-(958719 : ℝ) / 1000000)) (r₃ := ((9 : ℝ) / 1000000)))
  have hinv_n : InBall ((13 : ℂ)⁻¹) (mkC ((1 : ℝ) / 13) 0) 0 := by
    rw [show mkC ((1 : ℝ) / 13) 0 = (13 : ℂ)⁻¹ by simp [mkC]]
    simp [InBall]
  exact (mkC_mul_round hinv_n hi2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((19231 : ℝ) / 250000)) (m₂ := ((999997 : ℝ) / 1000000)) (d := ((61 : ℝ) / 100000000)) (x₃ := ((21873 : ℝ) / 1000000)) (y₃ := (-(18437 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 500000)))

lemma log_cert_14 : ((527811 : ℝ) / 200000) ≤ Real.log (14 : ℝ) ∧ Real.log (14 : ℝ) ≤ ((131953 : ℝ) / 50000) :=
  certify_log_box (14 : ℝ) ((527811 : ℝ) / 200000) ((131953 : ℝ) / 50000) ((1390803831 : ℝ) / 1000000000) ((1390804699 : ℝ) / 1000000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly9]) (by norm_num) (by norm_num)
    (by norm_num [expPoly9]) (by norm_num)

lemma half_cert_14 : ((2672611 : ℝ) / 10000000) ≤ (14 : ℝ) ^ (-(1 / 2 : ℝ)) ∧ (14 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ((1336307 : ℝ) / 5000000) :=
  certify_rpow_neg_half (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_s_14 : InBall ((14 : ℂ) ^ (-(513 / 1024 : ℂ))) (mkC ((133287 : ℝ) / 500000) (0 : ℝ)) ((1 : ℝ) / 1000000) := by
  have hrs := certify_rpow_neg_s_mkC (x := (14 : ℝ)) (l := ((527811 : ℝ) / 200000)) (u := ((131953 : ℝ) / 50000))
    (lo_h := ((2672611 : ℝ) / 10000000)) (hi_h := ((1336307 : ℝ) / 5000000)) (lo := ((266573 : ℝ) / 1000000)) (hi := ((133287 : ℝ) / 500000))
    (by norm_num) log_cert_14 (by norm_num) (by norm_num) half_cert_14 (by norm_num) (by norm_num) (by norm_num)
  simpa using (mkC_round hrs (by norm_num) (by norm_num) (by norm_num) (d := ((1 : ℝ) / 2000000)) (x₂ := ((133287 : ℝ) / 500000)) (y₂ := (0 : ℝ)) (r₂ := ((1 : ℝ) / 1000000)))

lemma cpow_i_14 : InBall ((14 : ℂ) ^ (-(Complex.I / 4))) (mkC ((3950673 : ℝ) / 5000000) (-(3064647 : ℝ) / 5000000)) ((1 : ℝ) / 200000) := by
  simpa using (certify_exp_neg_i_div4_mkC (by norm_num) log_cert_14 (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
    (x1 := ((4995749 : ℝ) / 5000000)) (y1 := (-(103059 : ℝ) / 2500000)) (d1 := ((3 : ℝ) / 100000000)) (r2 := ((23 : ℝ) / 100000000))
    (x2 := ((9966009 : ℝ) / 10000000)) (y2 := (-(823771 : ℝ) / 10000000)) (d2 := ((1 : ℝ) / 25000000)) (r4 := ((51 : ℝ) / 100000000))
    (x4 := ((4932137 : ℝ) / 5000000)) (y4 := (-(820971 : ℝ) / 5000000)) (d4 := ((1 : ℝ) / 25000000)) (r8 := ((107 : ℝ) / 100000000))
    (x8 := ((9460793 : ℝ) / 10000000)) (y8 := (-(3239313 : ℝ) / 10000000)) (d8 := ((3 : ℝ) / 100000000)) (r16 := ((109 : ℝ) / 50000000))
    (x16 := ((3950673 : ℝ) / 5000000)) (y16 := (-(3064647 : ℝ) / 5000000)) (d16 := ((1 : ℝ) / 20000000)) (r_fin := ((1 : ℝ) / 200000)))

lemma cpow_a_14 : InBall ((14 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4))) (mkC ((52793 : ℝ) / 250000) (-(40953 : ℝ) / 250000)) ((3 : ℝ) / 500000) := by
  simpa using certify_cpow_neg_a_mkC (x := (14 : ℝ)) (lo_h := ((2672611 : ℝ) / 10000000)) (hi_h := ((1336307 : ℝ) / 5000000))
    (x_i := ((3950673 : ℝ) / 5000000)) (y_i := (-(3064647 : ℝ) / 5000000)) (r_i := ((1 : ℝ) / 200000))
    (x_fin := ((52793 : ℝ) / 250000)) (y_fin := (-(40953 : ℝ) / 250000)) (d_fin := ((23 : ℝ) / 50000000)) (r_fin := ((3 : ℝ) / 500000))
    (by norm_num) (by norm_num) (by norm_num) half_cert_14 cpow_i_14
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

lemma cpow_as_14 : InBall ((14 : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I / 4) - (513 / 1024 : ℂ))) (mkC ((56293 : ℝ) / 1000000) (-(10917 : ℝ) / 250000)) ((1 : ℝ) / 500000) := by
  rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num)]
  exact (mkC_mul_round cpow_a_14 cpow_s_14 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (m₁ := ((267261 : ℝ) / 1000000)) (m₂ := ((133287 : ℝ) / 500000)) (d := ((1 : ℝ) / 20000000)) (x₃ := ((56293 : ℝ) / 1000000)) (y₃ := (-(10917 : ℝ) / 250000)) (r₃ := ((1 : ℝ) / 500000)))


end Conjectures.Goldbach.AlpogeQ13
