import Conjectures.PlanarJacobian.BlueWindowInverseBound.LowerSlope

noncomputable section
namespace BlueWindowClass.C80

open DegreeWindow DegreeWindow.Chain LaurentAudit Polynomial AddMonoidAlgebra BlueWindowClass.Chain

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k]


set_option maxHeartbeats 5000000 in
omit [IsAlgClosed k] in
theorem step2_field_contra
    {b3 d3 b2 d2 b1 d1 e1 b0 d0 e0 c6 c4 c3 c2 c1 c' α hm3 hm2 : k}
    {q4_0 q4_m1 q3_0 q3_m1 q3_m2 q2_0 q2_m1 q2_m2 q1_0 q1_m1 q1_m2 q1_m3 q0_m1 q0_m2 q0_m3 : k}
    (hc' : c' ≠ 0) (hα : α ≠ 0)
    (hq4_0 : q4_0 = 7 * b2 / 5 + 6 * b3 * c6 / 5 + c4)
    (hq4_m1 : q4_m1 = 6 * c6 * d3 / 5 + 7 * d2 / 5)
    (hq3_0 : q3_0 = 7 * b1 / 5 + 6 * b2 * c6 / 5 + 7 * b3 ^ 2 / 25 + c3)
    (hq3_m1 : q3_m1 = 14 * b3 * d3 / 25 + 6 * c6 * d2 / 5 + 7 * d1 / 5)
    (hq3_m2 : q3_m2 = 7 * d3 ^ 2 / 25 + 7 * e1 / 5)
    (hq2_0 : q2_0 = 7 * b0 / 5 + 6 * b1 * c6 / 5 + 14 * b2 * b3 / 25 +
      3 * b3 ^ 2 * c6 / 25 + 4 * b3 * c4 / 5 + c2)
    (hq2_m1 : q2_m1 = 14 * b2 * d3 / 25 + 6 * b3 * c6 * d3 / 25 + 14 * b3 * d2 / 25 +
      4 * c4 * d3 / 5 + 6 * c6 * d1 / 5 + 7 * d0 / 5)
    (hq2_m2 : q2_m2 = 3 * c6 * d3 ^ 2 / 25 + 6 * c6 * e1 / 5 + 14 * d2 * d3 / 25 + 7 * e0 / 5)
    (hq1_0 : q1_0 = 6 * b0 * c6 / 5 + 14 * b1 * b3 / 25 + 7 * b2 ^ 2 / 25 +
      6 * b2 * b3 * c6 / 25 + 4 * b2 * c4 / 5 - 7 * b3 ^ 3 / 125 + 3 * b3 * c3 / 5 + c1)
    (hq1_m1 : q1_m1 = 14 * b1 * d3 / 25 + 6 * b2 * c6 * d3 / 25 + 14 * b2 * d2 / 25 -
      21 * b3 ^ 2 * d3 / 125 + 6 * b3 * c6 * d2 / 25 + 14 * b3 * d1 / 25 +
      3 * c3 * d3 / 5 + 4 * c4 * d2 / 5 + 6 * c6 * d0 / 5)
    (hq1_m2 : q1_m2 = -21 * b3 * d3 ^ 2 / 125 + 14 * b3 * e1 / 25 + 6 * c6 * d2 * d3 / 25 +
      6 * c6 * e0 / 5 + 14 * d1 * d3 / 25 + 7 * d2 ^ 2 / 25)
    (hq1_m3 : q1_m3 = -7 * d3 ^ 3 / 125 + 14 * d3 * e1 / 25)
    (hq0_m1 : q0_m1 = 14 * b0 * d3 / 25 + 6 * b1 * c6 * d3 / 25 + 14 * b1 * d2 / 25 -
      42 * b2 * b3 * d3 / 125 + 6 * b2 * c6 * d2 / 25 + 14 * b2 * d1 / 25 -
      12 * b3 ^ 2 * c6 * d3 / 125 - 21 * b3 ^ 2 * d2 / 125 - 4 * b3 * c4 * d3 / 25 +
      6 * b3 * c6 * d1 / 25 + 14 * b3 * d0 / 25 + 2 * c2 * d3 / 5 + 3 * c3 * d2 / 5 + 4 * c4 * d1 / 5)
    (hq0_m2 : q0_m2 = -21 * b2 * d3 ^ 2 / 125 + 14 * b2 * e1 / 25 - 12 * b3 * c6 * d3 ^ 2 / 125 +
      6 * b3 * c6 * e1 / 25 - 42 * b3 * d2 * d3 / 125 + 14 * b3 * e0 / 25 -
      2 * c4 * d3 ^ 2 / 25 + 4 * c4 * e1 / 5 + 6 * c6 * d1 * d3 / 25 +
      3 * c6 * d2 ^ 2 / 25 + 14 * d0 * d3 / 25 + 14 * d1 * d2 / 25)
    (hq0_m3 : q0_m3 = -4 * c6 * d3 ^ 3 / 125 + 6 * c6 * d3 * e1 / 25 -
      21 * d2 * d3 ^ 2 / 125 + 14 * d2 * e1 / 25 + 14 * d3 * e0 / 25)
    (hJ3m5 : -8 * d3 * q1_m3 + 4 * e1 * q3_m2 = 0)
    (hJ3m4 : -9 * b3 * q1_m3 + d1 * q3_m2 - 2 * d2 * q2_m2 - 5 * d3 * q1_m2 + 8 * e0 * q4_m1 + 5 * e1 * q3_m1 = 0)
    (hJ3m3 : -2 * b1 * q3_m2 - 4 * b2 * q2_m2 - 6 * b3 * q1_m2 + 4 * d0 * q4_m1 +
      2 * d1 * q3_m1 - 2 * d3 * q1_m1 + 8 * e0 * q4_0 + 6 * e1 * q3_0 = 0)
    (hJ3m2 : -b1 * q3_m1 - 2 * b2 * q2_m1 - 3 * b3 * q1_m1 + 4 * d0 * q4_0 +
      3 * d1 * q3_0 + 2 * d2 * q2_0 + d3 * q1_0 = 0)
    (hJ2m5 : -5 * d2 * q1_m3 - 9 * d3 * q0_m3 + 6 * e0 * q3_m2 + 2 * e1 * q2_m2 = 0)
    (hJ2m4 : -6 * b2 * q1_m3 - 9 * b3 * q0_m3 + 3 * d0 * q3_m2 - 3 * d2 * q1_m2 -
      6 * d3 * q0_m2 + 6 * e0 * q3_m1 + 3 * e1 * q2_m1 = 0)
    (hJ2m3 : -2 * b1 * q2_m2 - 4 * b2 * q1_m2 - 6 * b3 * q0_m2 + 3 * d0 * q3_m1 + d1 * q2_m1 -
      d2 * q1_m1 - 3 * d3 * q0_m1 + 6 * e0 * q3_0 + 4 * e1 * q2_0 = 0)
    (hJ2m2 : -b1 * q2_m1 - 2 * b2 * q1_m1 - 3 * b3 * q0_m1 + 3 * d0 * q3_0 + 2 * d1 * q2_0 + d2 * q1_0 = 0)
    (hJ1m6 : -e1 * q1_m3 = c')
    (hJ1m5 : -2 * d1 * q1_m3 - 6 * d2 * q0_m3 + 4 * e0 * q2_m2 = 0)
    (hJ1m4 : -3 * b1 * q1_m3 - 6 * b2 * q0_m3 + 2 * d0 * q2_m2 - d1 * q1_m2 -
      4 * d2 * q0_m2 + 4 * e0 * q2_m1 + e1 * q1_m1 = 0)
    (hJ1m3 : -2 * b1 * q1_m2 - 4 * b2 * q0_m2 + 2 * d0 * q2_m1 - 2 * d2 * q0_m1 + 4 * e0 * q2_0 + 2 * e1 * q1_0 = 0)
    (hJ0m6 : 2 * e0 * q1_m3 - 3 * e1 * q0_m3 = -c' * hm3)
    (hJ0m5 : d0 * q1_m3 - 3 * d1 * q0_m3 + 2 * e0 * q1_m2 - 2 * e1 * q0_m2 = -c' * hm2)
    (hJ0m2 : -b1 * q0_m1 + d0 * q1_0 = -c' * α)
    (hP0m2 : e0 + e1 * hm3 = 0)
    (hP0m1 : d0 + d1 * hm3 + d2 * hm3 ^ 2 + d3 * hm3 ^ 3 + e1 * hm2 = 0) : False := by
  subst hq4_0 hq4_m1 hq3_0 hq3_m1 hq3_m2 hq2_0 hq2_m1 hq2_m2 hq1_0 hq1_m1 hq1_m2 hq1_m3 hq0_m1 hq0_m2 hq0_m3
  have hd3_ne : d3 ≠ 0 := by
    intro hd30; rw [hd30] at hJ1m6; apply hc'; linear_combination -hJ1m6
  have he1_fac : (2 * d3 ^ 2 - 5 * e1) * (d3 ^ 2 - 5 * e1) = 0 := by
    have : (28 : k) / 125 * ((2 * d3 ^ 2 - 5 * e1) * (d3 ^ 2 - 5 * e1)) = 0 := by
      linear_combination hJ3m5
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)
  rcases mul_eq_zero.mp he1_fac with hB1 | hB2
  · -- Branch 1: e1 = 2/5 * d3^2
    have he1 : e1 = (2 : k) / 5 * d3 ^ 2 := by linear_combination -hB1 / 5
    set s : k := d2 / (19 * d3)
    have hd2 : d2 = 19 * d3 * s := by dsimp only [s]; field_simp [hd3_ne]
    simp only [he1, hd2] at hJ1m6 hJ2m5 hJ0m6 hJ1m5 hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m2 hP0m1
    have hc'_eq : c' = -(42 : k) / 625 * d3 ^ 5 := by linear_combination -hJ1m6
    have he0_rel : 3 * c6 * d3 ^ 2 + 532 * d3 ^ 2 * s - 35 * e0 = 0 := by
      have : -(4 : k) / 125 * d3 ^ 2 * (3 * c6 * d3 ^ 2 + 532 * d3 ^ 2 * s - 35 * e0) = 0 := by
        linear_combination hJ2m5
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
    have hhm3_rel : 7 * d3 ^ 2 * hm3 = -(8 * c6 * d3 ^ 2 + 133 * d3 ^ 2 * s + 35 * e0) := by
      rw [hc'_eq] at hJ0m6
      have : -(6 : k) / 625 * d3 ^ 3 * (7 * d3 ^ 2 * hm3 + (8 * c6 * d3 ^ 2 + 133 * d3 ^ 2 * s + 35 * e0)) = 0 := by
        linear_combination hJ0m6
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
      linear_combination h0
    have hp0m2_rel : 16 * c6 * d3 ^ 2 + 266 * d3 ^ 2 * s + 35 * e0 = 0 := by
      linear_combination -35 * hP0m2 + 2 * hhm3_rel
    have hc6 : c6 = -42 * s := by
      have : 19 * d3 ^ 2 * (c6 + 42 * s) = 0 := by linear_combination hp0m2_rel + he0_rel
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0
    have he0 : e0 = (58 : k) / 5 * d3 ^ 2 * s := by
      rw [hc6] at he0_rel; linear_combination -he0_rel / 35
    have hhm3 : hm3 = -29 * s := by
      rw [hc6, he0] at hhm3_rel
      have : 7 * d3 ^ 2 * (hm3 + 29 * s) = 0 := by linear_combination hhm3_rel
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0
    simp only [hc6, he0, hhm3] at hJ1m5 hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hd1 : d1 = -1421 * d3 * s ^ 2 := by
      have : -(42 : k) / 125 * d3 ^ 3 * (d1 + 1421 * d3 * s ^ 2) = 0 := by linear_combination hJ1m5
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
      linear_combination h0
    simp only [hd1] at hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hb3 : b3 = -2985 * s ^ 2 := by
      have : -(84 : k) / 125 * d3 ^ 3 * (b3 + 2985 * s ^ 2) = 0 := by linear_combination hJ3m4
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
      linear_combination h0
    simp only [hb3] at hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hd0 : d0 = d3 * (28 * b2 + 20 * c4 - 184625 * s ^ 3) / 35 := by
      have : -(3 : k) / 125 * d3 ^ 2 * (35 * d0 - d3 * (28 * b2 + 20 * c4 - 184625 * s ^ 3)) = 0 := by
        linear_combination -hJ2m4
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0 / 35
    simp only [hd0] at hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have h33 : 7 * b1 + 70 * b2 * s + 15 * c3 + 820 * c4 * s + 10107370 * s ^ 4 = 0 := by
      have : (2 : k) / 25 * d3 ^ 2 * (7 * b1 + 70 * b2 * s + 15 * c3 + 820 * c4 * s + 10107370 * s ^ 4) = 0 := by
        linear_combination hJ3m3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
    have h14 : -7 * b1 - 70 * b2 * s + 6 * c3 + 704 * c4 * s + 42315056 * s ^ 4 = 0 := by
      have : (1 : k) / 25 * d3 ^ 3 * (-7 * b1 - 70 * b2 * s + 6 * c3 + 704 * c4 * s + 42315056 * s ^ 4) = 0 := by
        linear_combination hJ1m4
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
    have hc3 : c3 = -2 * s * (254 * c4 + 8737071 * s ^ 3) / 7 := by linear_combination (h33 + h14) / 21
    have hb1 : b1 = 10 * s * (-49 * b2 + 188 * c4 + 19136054 * s ^ 3) / 49 := by
      rw [hc3] at h33; linear_combination h33 / 7
    simp only [hc3, hb1] at hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2
    have hc2 : c2 = (-49 * b0 - 55419 * b2 * s ^ 2 + 50710 * c4 * s ^ 2 + 2496529350 * s ^ 5) / 35 := by
      have : -(2 : k) / 175 * d3 ^ 2 * (35 * c2 - (-49 * b0 - 55419 * b2 * s ^ 2 +
          50710 * c4 * s ^ 2 + 2496529350 * s ^ 5)) = 0 := by linear_combination -hJ2m3
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0 / 35
    simp only [hc2] at hJ3m2 hJ1m3 hJ2m2 hJ0m2
    have hc1 : c1 = (1764 * b0 * s - 49 * b2 ^ 2 - 140 * b2 * c4 - 3191174 * b2 * s ^ 3 -
        80 * c4 ^ 2 - 7620400 * c4 * s ^ 3 - 211966810825 * s ^ 6) / 35 := by
      have : (1 : k) / 35 * d3 * (35 * c1 - (1764 * b0 * s - 49 * b2 ^ 2 - 140 * b2 * c4 -
          3191174 * b2 * s ^ 3 - 80 * c4 ^ 2 - 7620400 * c4 * s ^ 3 - 211966810825 * s ^ 6)) = 0 := by
        linear_combination hJ3m2
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd3_ne)
      linear_combination h0 / 35
    simp only [hc1] at hJ1m3 hJ2m2 hJ0m2
    have hhm2 : 21 * d3 * hm2 = -2 * (42 * b2 + 55 * c4 + 2093070 * s ^ 3) := by
      rw [hc'_eq] at hJ0m5
      have : (2 : k) / 625 * d3 ^ 4 * (21 * d3 * hm2 + 2 * (42 * b2 + 55 * c4 + 2093070 * s ^ 3)) = 0 := by
        linear_combination -hJ0m5
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd3_ne))
      linear_combination h0
    have hc4 : c4 = -21 * (b2 + 65265 * s ^ 3) / 40 := by
      have : -(4 : k) / 105 * d3 * (21 * b2 + 40 * c4 + 1370565 * s ^ 3) = 0 := by
        linear_combination hP0m1 - (2 : k) / 105 * d3 * hhm2
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd3_ne)
      linear_combination h0 / 40
    simp only [hc4] at hJ1m3 hJ2m2 hJ0m2
    have hq1_b1 : b2 ^ 2 + 36770 * b2 * s ^ 3 - 54472775 * s ^ 6 = 0 := by
      have : -(7 : k) / 125 * d3 ^ 2 * (b2 ^ 2 + 36770 * b2 * s ^ 3 - 54472775 * s ^ 6) = 0 := by
        linear_combination hJ1m3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
    have hq2_b1 : s * (7 * b2 ^ 2 + 223775 * b2 * s ^ 3 + 1681483150 * s ^ 6) = 0 := by
      have : -(16 : k) / 25 * d3 * (s * (7 * b2 ^ 2 + 223775 * b2 * s ^ 3 + 1681483150 * s ^ 6)) = 0 := by
        linear_combination hJ2m2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd3_ne)
    have hs0 : s = 0 := by
      rcases mul_eq_zero.mp hq2_b1 with hs0 | hq2_fac
      · exact hs0
      · have hlin : 83 * b2 * s ^ 3 = 5093315 * s ^ 6 := by
          linear_combination -(hq2_fac - 7 * hq1_b1) / 405
        have hs6 : (41110933723900 : k) * s ^ 12 = 0 := by
          have hsub : (83 * b2 * s ^ 3) ^ 2 + 36770 * 83 * (83 * b2 * s ^ 3) * s ^ 6 -
              54472775 * 83 ^ 2 * s ^ 12 = 0 := by linear_combination 83 ^ 2 * s ^ 6 * hq1_b1
          rw [hlin] at hsub
          linear_combination hsub
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hs6).resolve_left (by norm_num))
    rw [hs0] at hq1_b1 hJ0m2
    have hb20 : b2 = 0 := eq_zero_of_pow_eq_zero (show b2 ^ 2 = 0 by linear_combination hq1_b1)
    rw [hb20] at hJ0m2
    have : -c' * α = 0 := by linear_combination -hJ0m2
    exact mul_ne_zero (neg_ne_zero.mpr hc') hα this
  · -- Branch 2: e1 = 1/5 * d3^2
    have he1 : e1 = (1 : k) / 5 * d3 ^ 2 := by linear_combination -hB2 / 5
    set s : k := d2 / d3
    have hd2 : d2 = d3 * s := by dsimp only [s]; field_simp [hd3_ne]
    simp only [he1, hd2] at hJ1m6 hJ2m5 hJ0m6 hJ1m5 hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m2 hP0m1
    have hc'_eq : c' = -(7 : k) / 625 * d3 ^ 5 := by linear_combination -hJ1m6
    have he0 : e0 = (2 : k) / 5 * d3 ^ 2 * s := by
      have : (28 : k) / 125 * d3 ^ 2 * (2 * d3 ^ 2 * s - 5 * e0) = 0 := by linear_combination hJ2m5
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination -h0 / 5
    simp only [he0] at hJ0m6 hJ1m5 hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m2
    have hhm3_rel : 7 * hm3 = -(6 * c6 + 35 * s) := by
      rw [hc'_eq] at hJ0m6
      have : -(1 : k) / 625 * d3 ^ 5 * (7 * hm3 + (6 * c6 + 35 * s)) = 0 := by linear_combination hJ0m6
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 5 hd3_ne))
      linear_combination h0
    have hc6 : c6 = -(7 : k) / 2 * s := by
      have : -(3 : k) / 35 * d3 ^ 2 * (2 * c6 + 7 * s) = 0 := by
        linear_combination hP0m2 - (1 : k) / 35 * d3 ^ 2 * hhm3_rel
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0 / 2
    have hhm3 : hm3 = -2 * s := by rw [hc6] at hhm3_rel; linear_combination hhm3_rel / 7
    simp only [hc6, hhm3] at hJ1m5 hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hd1 : d1 = -8 * d3 * s ^ 2 := by
      have : -(14 : k) / 125 * d3 ^ 3 * (d1 + 8 * d3 * s ^ 2) = 0 := by linear_combination hJ1m5
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
      linear_combination h0
    simp only [hd1] at hJ3m4 hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hb3 : b3 = -15 * s ^ 2 := by
      have : (42 : k) / 125 * d3 ^ 3 * (b3 + 15 * s ^ 2) = 0 := by linear_combination hJ3m4
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
      linear_combination h0
    simp only [hb3] at hJ2m4 hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hd0 : d0 = d3 * (2 * b2 - 45 * s ^ 3) / 5 := by
      have : -(21 : k) / 125 * d3 ^ 2 * (5 * d0 - d3 * (2 * b2 - 45 * s ^ 3)) = 0 := by
        linear_combination hJ2m4
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0 / 5
    simp only [hd0] at hJ3m3 hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2 hP0m1
    have hb1 : b1 = -s * (7 * b2 - 20 * c4 - 875 * s ^ 3) / 7 := by
      have : -(2 : k) / 25 * d3 ^ 2 * (7 * b1 + s * (7 * b2 - 20 * c4 - 875 * s ^ 3)) = 0 := by
        linear_combination hJ3m3
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0 / 7
    simp only [hb1] at hJ1m4 hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2
    have hc3 : c3 = -s * (8 * c4 + 175 * s ^ 3) := by
      have : (3 : k) / 25 * d3 ^ 3 * (c3 + s * (8 * c4 + 175 * s ^ 3)) = 0 := by linear_combination hJ1m4
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 3 hd3_ne))
      linear_combination h0
    simp only [hc3] at hJ2m3 hJ3m2 hJ0m5 hJ1m3 hJ2m2 hJ0m2
    have hc2 : c2 = -(7 * b0 + 42 * b2 * s ^ 2 - 50 * c4 * s ^ 2 - 1295 * s ^ 5) / 5 := by
      have : -(2 : k) / 25 * d3 ^ 2 * (5 * c2 + (7 * b0 + 42 * b2 * s ^ 2 - 50 * c4 * s ^ 2 - 1295 * s ^ 5)) = 0 := by
        linear_combination hJ2m3
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
      linear_combination h0 / 5
    simp only [hc2] at hJ3m2 hJ1m3 hJ2m2 hJ0m2
    have hc1 : c1 = (105 * b0 * s - 7 * b2 ^ 2 - 20 * b2 * c4 + 175 * b2 * s ^ 3 -
        1000 * c4 * s ^ 3 - 30100 * s ^ 6) / 25 := by
      have : (1 : k) / 25 * d3 * (25 * c1 - (105 * b0 * s - 7 * b2 ^ 2 - 20 * b2 * c4 +
          175 * b2 * s ^ 3 - 1000 * c4 * s ^ 3 - 30100 * s ^ 6)) = 0 := by linear_combination hJ3m2
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd3_ne)
      linear_combination h0 / 25
    simp only [hc1] at hJ1m3 hJ2m2 hJ0m2
    have hhm2 : 7 * d3 * hm2 = -4 * (7 * b2 + 5 * c4 + 140 * s ^ 3) := by
      rw [hc'_eq] at hJ0m5
      have : (1 : k) / 625 * d3 ^ 4 * (7 * d3 * hm2 + 4 * (7 * b2 + 5 * c4 + 140 * s ^ 3)) = 0 := by
        linear_combination -hJ0m5
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 4 hd3_ne))
      linear_combination h0
    have hc4 : c4 = -(7 : k) / 10 * b2 - (91 : k) / 4 * s ^ 3 := by
      have : -(1 : k) / 35 * d3 * (14 * b2 + 20 * c4 + 455 * s ^ 3) = 0 := by
        linear_combination hP0m1 - (1 : k) / 35 * d3 * hhm2
      have h0 := (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd3_ne)
      linear_combination h0 / 20
    simp only [hc4] at hJ1m3 hJ2m2 hJ0m2
    have h13_b2 : s ^ 3 * (-11 * b2 + 65 * s ^ 3) = 0 := by
      have : (14 : k) / 25 * d3 ^ 2 * (s ^ 3 * (-11 * b2 + 65 * s ^ 3)) = 0 := by
        linear_combination hJ1m3
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero 2 hd3_ne))
    have h22_b2 : s ^ 4 * (-7 * b2 + 60 * s ^ 3) = 0 := by
      have : (7 : k) / 5 * d3 * (s ^ 4 * (-7 * b2 + 60 * s ^ 3)) = 0 := by
        linear_combination hJ2m2
      exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero (by norm_num) hd3_ne)
    have hs0 : s = 0 := by
      by_contra hs_ne
      have h1 : -11 * b2 + 65 * s ^ 3 = 0 := (mul_eq_zero.mp h13_b2).resolve_left (pow_ne_zero 3 hs_ne)
      have h2 : -7 * b2 + 60 * s ^ 3 = 0 := (mul_eq_zero.mp h22_b2).resolve_left (pow_ne_zero 4 hs_ne)
      have : (-205 : k) * s ^ 3 = 0 := by linear_combination 7 * h1 - 11 * h2
      exact pow_ne_zero 3 hs_ne ((mul_eq_zero.mp this).resolve_left (by norm_num))
    rw [hs0] at hJ0m2
    have : -c' * α = 0 := by linear_combination -hJ0m2
    exact mul_ne_zero (neg_ne_zero.mpr hc') hα this

end BlueWindowClass.C80
