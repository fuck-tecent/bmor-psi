import Mathlib

theorem Conjectures.Goldbach.AlpogeWangRamanujanDivisorSquareMomentFloor : (by
  classical
  exact
    ∀ (R N : ℕ) (w : ℕ → ℂ),
      let D := Finset.Icc 1 R
      let G := fun n : ℕ => ∑ d ∈ D.filter (fun d => d ∣ n), w d
      let c := fun d h : ℕ => (w d * star (w h)).re
      let moment := ∑ n ∈ Finset.Icc 1 N, ‖G n‖^2
      moment =
        (∑ d ∈ D, ∑ h ∈ D, c d h * ((N/(Nat.lcm d h) : ℕ) : ℝ)) ∧
      |moment - (N : ℝ) *
        (∑ d ∈ D, ∑ h ∈ D, c d h/(Nat.lcm d h : ℝ))| ≤
        (∑ d ∈ D, ‖w d‖)^2) := by
  classical
  intro R N w D G c moment
  have hsq_re : ∀ n : ℕ, ‖G n‖ ^ 2 = ∑ d ∈ D, ∑ h ∈ D,
      if d ∣ n ∧ h ∣ n then c d h else 0 := by
    intro n
    have hC : ((‖G n‖ ^ 2 : ℝ) : ℂ) = G n * star (G n) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hG_eq : G n = ∑ d ∈ D, if d ∣ n then w d else 0 := by
      dsimp only [G]
      rw [Finset.sum_filter]
    have hexp : G n * star (G n) =
        ∑ d ∈ D, ∑ h ∈ D, if d ∣ n ∧ h ∣ n then w d * star (w h) else 0 := by
      rw [hG_eq, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl ?_
      intro d _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro h _
      by_cases hd : d ∣ n <;> by_cases hh : h ∣ n <;> simp [hd, hh]
    have hre := congrArg Complex.re (hC.trans hexp)
    simp only [Complex.ofReal_re, Complex.re_sum] at hre
    rw [hre]
    refine Finset.sum_congr rfl ?_
    intro d _
    refine Finset.sum_congr rfl ?_
    intro h _
    split_ifs <;> simp [c]
  have hcard_mult : ∀ m : ℕ, 0 < m →
      ((Finset.Icc 1 N).filter (fun n => m ∣ n)).card = N / m := by
    intro m hm
    have hbij : ((Finset.Icc 1 N).filter (fun n => m ∣ n)) =
        (Finset.Icc 1 (N / m)).image (fun k => m * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, ⟨k, rfl⟩⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0
          have : k = 0 := by omega
          subst this; omega
        · exact (Nat.le_div_iff_mul_le hm).mpr (by linarith [mul_comm m k])
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨?_, ?_⟩, dvd_mul_right m k⟩
        · exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hm.ne' (by omega))
        · have := (Nat.le_div_iff_mul_le hm).mp hkdiv
          linarith [mul_comm m k]
    rw [hbij, Finset.card_image_of_injective _ (fun k₁ k₂ h => Nat.eq_of_mul_eq_mul_left hm h),
      Nat.card_Icc, Nat.add_sub_cancel]
  have hmoment : moment = ∑ d ∈ D, ∑ h ∈ D, c d h * ((N / Nat.lcm d h : ℕ) : ℝ) := by
    dsimp only [moment]
    simp_rw [hsq_re]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro d hd
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro h hh
    have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
    have hh0 : 0 < h := (Finset.mem_Icc.mp hh).1
    have hlcm_pos : 0 < Nat.lcm d h := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0.ne' hh0.ne')
    have hfilt : (∑ n ∈ Finset.Icc 1 N, if d ∣ n ∧ h ∣ n then c d h else 0) =
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.lcm d h ∣ n), c d h := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro n _
      simp [Nat.lcm_dvd_iff]
    rw [hfilt, Finset.sum_const, hcard_mult (Nat.lcm d h) hlcm_pos, nsmul_eq_mul, mul_comm]
  refine ⟨hmoment, ?_⟩
  rw [hmoment, Finset.mul_sum]
  have hsub :
      (∑ d ∈ D, ∑ h ∈ D, c d h * ((N / Nat.lcm d h : ℕ) : ℝ)) -
        (∑ d ∈ D, (N : ℝ) * ∑ h ∈ D, c d h / (Nat.lcm d h : ℝ)) =
      ∑ d ∈ D, ∑ h ∈ D, c d h * (((N / Nat.lcm d h : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d h : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro d _
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro h _
    ring
  rw [hsub]
  calc
    |∑ d ∈ D, ∑ h ∈ D, c d h * (((N / Nat.lcm d h : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d h : ℝ))|
        ≤ ∑ d ∈ D, |∑ h ∈ D, c d h * (((N / Nat.lcm d h : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d h : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ h ∈ D, |c d h * (((N / Nat.lcm d h : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d h : ℝ))| := by
          refine Finset.sum_le_sum ?_
          intro d _
          exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ D, ∑ h ∈ D, ‖w d‖ * ‖w h‖ := by
          refine Finset.sum_le_sum ?_
          intro d hd
          refine Finset.sum_le_sum ?_
          intro h hh
          have hd0 : 0 < d := (Finset.mem_Icc.mp hd).1
          have hh0 : 0 < h := (Finset.mem_Icc.mp hh).1
          have hlcm_pos : 0 < Nat.lcm d h := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd0.ne' hh0.ne')
          have hlcm_r : (0 : ℝ) < (Nat.lcm d h : ℝ) := by exact_mod_cast hlcm_pos
          rw [abs_mul]
          have hc_le : |c d h| ≤ ‖w d‖ * ‖w h‖ := by
            dsimp only [c]
            calc
              |(w d * star (w h)).re| ≤ ‖w d * star (w h)‖ := Complex.abs_re_le_norm _
              _ = ‖w d‖ * ‖w h‖ := by rw [norm_mul, norm_star]
          have hfrac_le : |((N / Nat.lcm d h : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d h : ℝ)| ≤ 1 := by
            have hdiv1 : ((N / Nat.lcm d h : ℕ) : ℝ) * (Nat.lcm d h : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast Nat.div_mul_le_self N (Nat.lcm d h)
            have hdiv2 : (N : ℝ) ≤ (((N / Nat.lcm d h : ℕ) : ℝ) + 1) * (Nat.lcm d h : ℝ) := by
              have hlt : N < (N / Nat.lcm d h + 1) * Nat.lcm d h := by
                have := Nat.div_add_mod N (Nat.lcm d h)
                have hmod := Nat.mod_lt N hlcm_pos
                nlinarith
              exact_mod_cast hlt.le
            have hle1 : ((N / Nat.lcm d h : ℕ) : ℝ) ≤ (N : ℝ) / (Nat.lcm d h : ℝ) :=
              (le_div_iff₀ hlcm_r).mpr hdiv1
            have hle2 : (N : ℝ) / (Nat.lcm d h : ℝ) ≤ ((N / Nat.lcm d h : ℕ) : ℝ) + 1 :=
              (div_le_iff₀ hlcm_r).mpr hdiv2
            rw [abs_le]
            constructor <;> linarith
          calc
            |c d h| * |((N / Nat.lcm d h : ℕ) : ℝ) - (N : ℝ) / (Nat.lcm d h : ℝ)|
                ≤ (‖w d‖ * ‖w h‖) * 1 :=
                  mul_le_mul hc_le hfrac_le (abs_nonneg _) (by positivity)
            _ = ‖w d‖ * ‖w h‖ := mul_one _
    _ = (∑ d ∈ D, ‖w d‖) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl ?_
          intro d _
          rw [Finset.mul_sum]
