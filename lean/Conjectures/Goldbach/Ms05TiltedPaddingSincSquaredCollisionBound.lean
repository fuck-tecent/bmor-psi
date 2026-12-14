import Mathlib

theorem Conjectures.Goldbach.Ms05TiltedPaddingSincSquaredCollisionBound : (letI := Classical.propDecidable;
let sinc1 : ℝ → ℝ := fun x => if x = 0 then 1 else Real.sin x / x
(∀ x : ℝ, |x| ≤ 1 → (Real.sin 1) ^ 2 ≤ (sinc1 x) ^ 2) ∧
(∀ x : ℝ,
  sinc1 x =
    (1 / 2 : ℝ) * intervalIntegral (fun u : ℝ => Real.cos (u * x)) (-1) 1 MeasureTheory.volume) ∧
(∀ (Q_set : Finset ℕ),
  (∀ P ∈ Q_set, 5 ≤ P) →
  let phi : ℝ → ℝ := fun t =>
    Q_set.prod (fun P =>
      1 - (8 * (1 - Real.cos (t * Real.log (P : ℝ)))) / (5 * ((P : ℝ) + 4)))
  (∀ t : ℝ, 0 ≤ phi t ∧ phi t ≤ 1) ∧
  (∀ (m : ℕ) (prob Z : Fin m → ℝ),
    (∀ i : Fin m, 0 ≤ prob i) →
    (Finset.univ : Finset (Fin m)).sum prob = 1 →
    (∀ t : ℝ, |t| ≤ 2 →
      (Finset.univ : Finset (Fin m)).sum (fun i => prob i * Real.cos (t * Z i)) = phi t) →
    (((Finset.univ : Finset (Fin m)).filter (fun i => |Z i| ≤ 1)).sum prob) ≤
      (1 / (2 * ((Real.sin 1) ^ 2))) *
        intervalIntegral phi (-2) 2 MeasureTheory.volume))) := by
  intro sinc1
  have hs1 : 0 < Real.sin 1 := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  have hA : ∀ x : ℝ, |x| ≤ 1 → Real.sin 1 ≤ sinc1 x := by
    intro x hx
    by_cases h0 : x = 0
    · simp only [sinc1, h0, ite_true]
      exact Real.sin_le_one 1
    · simp only [sinc1, h0, ite_false]
      have hpos : 0 < |x| := abs_pos.mpr h0
      have heq : Real.sin x / x = Real.sin |x| / |x| := by
        rcases abs_cases x with ⟨h1, _⟩ | ⟨h1, _⟩
        · rw [h1]
        · rw [h1, Real.sin_neg, neg_div_neg_eq]
      rw [heq, le_div_iff₀ hpos]
      have hc := (strictConcaveOn_sin_Icc.concaveOn).2 (x := 1) (y := 0)
        ⟨by norm_num, by linarith [Real.pi_gt_three]⟩ ⟨le_refl 0, Real.pi_pos.le⟩
        (abs_nonneg x) (by linarith : (0:ℝ) ≤ 1 - |x|) (by ring)
      simp only [smul_eq_mul, Real.sin_zero, mul_zero, mul_one, add_zero] at hc
      linarith
  have hK : ∀ z : ℝ, intervalIntegral (fun t : ℝ => (1 - t / 2) * Real.cos (t * z)) 0 2
      MeasureTheory.volume = (sinc1 z) ^ 2 := by
    intro z
    by_cases h0 : z = 0
    · simp only [sinc1, h0, ite_true, mul_zero, Real.cos_zero, mul_one]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => t - t ^ 2 / 4)
        (fun t _ => ?_) (by apply Continuous.intervalIntegrable; fun_prop)]
      · norm_num
      · have := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 2 t).div_const 4))
        convert this using 1
        norm_num <;> ring
    · simp only [sinc1, h0, ite_false]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => (1 - t / 2) * (Real.sin (t * z) / z) - Real.cos (t * z) / (2 * z ^ 2))
        (fun t _ => ?_) (by apply Continuous.intervalIntegrable; fun_prop)]
      · have hc2 : Real.cos (2 * z) = 1 - 2 * Real.sin z ^ 2 := by
          rw [Real.cos_two_mul]; nlinarith [Real.sin_sq_add_cos_sq z]
        simp only [zero_mul, Real.sin_zero, Real.cos_zero]
        rw [hc2]
        field_simp
        ring
      · have h1 : HasDerivAt (fun t : ℝ => t * z) z t := by
          simpa using (hasDerivAt_id t).mul_const z
        have h2 : HasDerivAt (fun t : ℝ => 1 - t / 2) (-(1/2)) t := by
          simpa using ((hasDerivAt_id t).div_const 2).const_sub 1
        have h3 := (h2.mul (h1.sin.div_const z)).sub (h1.cos.div_const (2 * z ^ 2))
        convert h3 using 1
        field_simp
        ring
  refine ⟨fun x hx => ?_, fun x => ?_, fun Q_set hQ => ?_⟩
  · have := hA x hx
    exact pow_le_pow_left₀ hs1.le this 2
  · by_cases h0 : x = 0
    · simp only [sinc1, h0, ite_true, mul_zero, Real.cos_zero]
      simp
      norm_num
    · simp only [sinc1, h0, ite_false]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u : ℝ => Real.sin (u * x) / x)
        (fun u _ => ?_) (by apply Continuous.intervalIntegrable; fun_prop)]
      · simp only [one_mul, neg_mul, Real.sin_neg]
        ring
      · have h1 : HasDerivAt (fun t : ℝ => t * x) x u := by
          simpa using (hasDerivAt_id u).mul_const x
        convert h1.sin.div_const x using 1
        field_simp
  · intro phi
    have hfac : ∀ P ∈ Q_set, ∀ t : ℝ, 0 ≤ 1 - (8 * (1 - Real.cos (t * Real.log (P : ℝ)))) / (5 * ((P : ℝ) + 4))
        ∧ 1 - (8 * (1 - Real.cos (t * Real.log (P : ℝ)))) / (5 * ((P : ℝ) + 4)) ≤ 1 := by
      intro P hP t
      have hP5 : (5 : ℝ) ≤ P := by exact_mod_cast hQ P hP
      have hc1 := Real.cos_le_one (t * Real.log (P : ℝ))
      have hc2 := Real.neg_one_le_cos (t * Real.log (P : ℝ))
      have hd : 0 < 5 * ((P : ℝ) + 4) := by linarith
      constructor
      · rw [sub_nonneg, div_le_one hd]; linarith
      · have : 0 ≤ (8 * (1 - Real.cos (t * Real.log (P : ℝ)))) / (5 * ((P : ℝ) + 4)) :=
          div_nonneg (by linarith) hd.le
        linarith
    have hphi : ∀ t : ℝ, 0 ≤ phi t ∧ phi t ≤ 1 := by
      intro t
      exact ⟨Finset.prod_nonneg (fun P hP => (hfac P hP t).1),
        Finset.prod_le_one₀ (fun P hP => (hfac P hP t).1) (fun P hP => (hfac P hP t).2)⟩
    refine ⟨hphi, ?_⟩
    intro m prob Z hp hsum hphiZ
    have hcont : Continuous phi := by
      simp only [phi]
      fun_prop
    have heven : ∀ t, phi (-t) = phi t := by
      intro t
      simp only [phi, neg_mul, Real.cos_neg]
    have hsplit : intervalIntegral phi (-2) 2 MeasureTheory.volume =
        intervalIntegral phi (-2) 0 MeasureTheory.volume + intervalIntegral phi 0 2 MeasureTheory.volume :=
      (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)).symm
    have hneg : intervalIntegral phi (-2) 0 MeasureTheory.volume = intervalIntegral phi 0 2 MeasureTheory.volume := by
      have := intervalIntegral.integral_comp_neg (a := 0) (b := 2) phi
      simp only [heven, neg_zero] at this
      exact this.symm
    have hmono : intervalIntegral (fun t => (1 - t / 2) * phi t) 0 2 MeasureTheory.volume ≤
        intervalIntegral phi 0 2 MeasureTheory.volume := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous (fun t => (1 - t / 2) * phi t)).intervalIntegrable _ _)
        (hcont.intervalIntegrable _ _)
      intro t ht
      have := hphi t
      nlinarith [ht.1, ht.2]
    have hexp : intervalIntegral (fun t => (1 - t / 2) * phi t) 0 2 MeasureTheory.volume =
        (Finset.univ : Finset (Fin m)).sum (fun i => prob i * (sinc1 (Z i)) ^ 2) := by
      have hc : intervalIntegral (fun t => (1 - t / 2) * phi t) 0 2 MeasureTheory.volume =
          intervalIntegral (fun t => (Finset.univ : Finset (Fin m)).sum
            (fun i => prob i * ((1 - t / 2) * Real.cos (t * Z i)))) 0 2 MeasureTheory.volume := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (by norm_num)] at ht
        have h2 : |t| ≤ 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
        simp only
        rw [← hphiZ t h2, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hc, intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro i _
        rw [intervalIntegral.integral_const_mul, hK]
      · intro i _
        apply Continuous.intervalIntegrable
        fun_prop
    have hlow : Real.sin 1 ^ 2 * ((Finset.univ : Finset (Fin m)).filter (fun i => |Z i| ≤ 1)).sum prob ≤
        (Finset.univ : Finset (Fin m)).sum (fun i => prob i * (sinc1 (Z i)) ^ 2) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_le_sum
      intro i _
      split_ifs with h
      · have := pow_le_pow_left₀ hs1.le (hA (Z i) h) 2
        nlinarith [hp i]
      · exact mul_nonneg (hp i) (sq_nonneg _)
    have hs2 : 0 < 2 * Real.sin 1 ^ 2 := by positivity
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hs2]
    linarith
