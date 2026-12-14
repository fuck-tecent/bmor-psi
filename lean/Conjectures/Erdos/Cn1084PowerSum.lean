import Mathlib

theorem Conjectures.Erdos.Cn1084PowerSum : (by
  classical
  exact
    ∀ d : ℕ, 2 ≤ d →
    ∀ m : ℕ, 1 ≤ m →
      (∑ i ∈ Finset.Icc 1 m, (i : ℝ)^(-1/(d : ℝ))) ≤
        (d : ℝ) / (d - 1 : ℝ) * (m : ℝ)^(1 - 1/(d : ℝ))) := by
  intro d hd m hm
  have hdR : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d:ℝ) := by linarith
  have hd0 : (d:ℝ) ≠ 0 := hdpos.ne'
  have hd1 : (d:ℝ) - 1 ≠ 0 := by
    have : (0:ℝ) < (d:ℝ) - 1 := by linarith
    exact this.ne'
  have e1 : (-1/(d:ℝ)) = -(1/(d:ℝ)) := by ring
  rw [e1]
  have ha0 : 0 < 1/(d:ℝ) := by positivity
  have ha1 : 1/(d:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hdR
  have hca : (d:ℝ)/((d:ℝ)-1) * (1 - 1/(d:ℝ)) = 1 := by
    first
      | (field_simp; ring)
      | field_simp
  have hc0 : 0 < (d:ℝ)/((d:ℝ)-1) := by
    apply div_pos <;> linarith
  generalize ha : (1/(d:ℝ)) = a at ha0 ha1 hca ⊢
  generalize hc : (d:ℝ)/((d:ℝ)-1) = c at hca hc0 ⊢
  have hc1 : 1 ≤ c := by
    have := mul_pos hc0 ha0
    nlinarith
  induction m, hm using Nat.le_induction with
  | base =>
    first
      | (simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow,
          mul_one]; linarith)
      | (norm_num; linarith)
      | norm_num [hc1]
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    push_cast
    have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
    have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
    have hX : 0 < ((n:ℝ)+1)^a := Real.rpow_pos_of_pos hn1 a
    have hXY : ((n:ℝ)+1)^a * ((n:ℝ)+1)^(1-a) = (n:ℝ)+1 := by
      rw [← Real.rpow_add hn1]
      have h : a + (1 - a) = 1 := by ring
      rw [h, Real.rpow_one]
    have hXZ : ((n:ℝ)+1)^a * ((n:ℝ)+1)^(-a) = 1 := by
      rw [← Real.rpow_add hn1]
      have h : a + -a = 0 := by ring
      rw [h, Real.rpow_zero]
    have hAM : (n:ℝ)^(1-a) * ((n:ℝ)+1)^a ≤ (1-a) * (n:ℝ) + a * ((n:ℝ)+1) :=
      Real.geom_mean_le_arith_mean2_weighted (by linarith) ha0.le hn0 hn1.le (by ring)
    have key : c * (n:ℝ)^(1-a) + ((n:ℝ)+1)^(-a) ≤ c * ((n:ℝ)+1)^(1-a) := by
      have h2 : 0 ≤ ((n:ℝ)+1)^a *
          (c * ((n:ℝ)+1)^(1-a) - (c * (n:ℝ)^(1-a) + ((n:ℝ)+1)^(-a))) := by
        have e : ((n:ℝ)+1)^a *
            (c * ((n:ℝ)+1)^(1-a) - (c * (n:ℝ)^(1-a) + ((n:ℝ)+1)^(-a))) =
            c * (((n:ℝ)+1)^a * ((n:ℝ)+1)^(1-a)) - c * ((n:ℝ)^(1-a) * ((n:ℝ)+1)^a)
              - ((n:ℝ)+1)^a * ((n:ℝ)+1)^(-a) := by ring
        rw [e, hXY, hXZ]
        nlinarith [mul_le_mul_of_nonneg_left hAM hc0.le]
      have h3 : 0 ≤ c * ((n:ℝ)+1)^(1-a) - (c * (n:ℝ)^(1-a) + ((n:ℝ)+1)^(-a)) := by
        by_contra hneg
        push_neg at hneg
        have := mul_neg_of_pos_of_neg hX hneg
        linarith
      linarith
    linarith [ih, key]
