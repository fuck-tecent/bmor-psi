import Mathlib

private lemma jorSmall {t s : ℝ} (ht : 0 < t) (hs : t ≤ s) (x : ℝ) :
    1 - Real.exp (-(s*x)) ≤ (s/t) * (1 - Real.exp (-(t*x))) := by
  have h : 0 < s := lt_of_lt_of_le ht hs
  have hc := convexOn_exp.2 (Set.mem_univ (-(s*x))) (Set.mem_univ (0:ℝ))
    (show 0 ≤ t/s by positivity) (show 0 ≤ 1 - t/s by
      exact sub_nonneg.mpr ((div_le_one h).mpr hs)) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  rw [show t/s * -(s*x) = -(t*x) by field_simp] at hc
  field_simp at hc ⊢
  linarith

private lemma jorLarge {x : ℝ} (hx : 0 ≤ x) :
    1 - Real.exp (-x) ≤ (Real.exp (x/2) / 2) * (1 - Real.exp (-(2*x))) := by
  have hc := convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (0:ℝ))
    (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have h₁ := mul_le_mul_of_nonneg_left hc (Real.exp_pos (x/2)).le
  rw [← Real.exp_add, show x/2 + 1/2 * -x = 0 by ring, Real.exp_zero] at h₁
  have h₂ : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr
    (Real.exp_le_one_iff.mpr (by linarith))
  have hh := mul_le_mul_of_nonneg_right h₁ h₂
  rw [show -(2*x) = -x + -x by ring, Real.exp_add]
  linarith


theorem Conjectures.Goldbach.FixedEvenJordanWeightsAcrossThreeParameters : (by
  classical
  exact ∀ (U : Finset ℕ) (P : ℕ → Finset ℕ) (v : ℕ → ℕ → ℝ)
    (c : ℕ → ℝ) (t s : ℝ) (k : ℕ),
    0 < t → t ≤ s →
    (∀ r ∈ U, 0 ≤ c r ∧ (∀ i ∈ P r, 0 ≤ v r i) ∧
      (∑ i ∈ P r, v r i) ≤ 1) →
    let A := fun (r : ℕ) (z : ℝ) => ∏ i ∈ P r, (1 - Real.exp (-(z * v r i)))
    let M := fun z : ℝ => ∑ r ∈ U, c r * A r z
    0 ≤ M t ∧ M t ≤ M s ∧
      M s ≤ (s/t)^k * M t + Real.exp (s/2) / (2 : ℝ)^(k+1) * M (2*s)) := by
  classical
  intro U P v c t s k ht hs hu A M
  have hs₀ : 0 < s := ht.trans_le hs
  have hbase (r : ℕ) (hr : r ∈ U) (z : ℝ) (hz : 0 ≤ z) (i : ℕ) (hi : i ∈ P r) :
      0 ≤ 1 - Real.exp (-(z * v r i)) := by
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hz ((hu r hr).2.1 i hi))))
  have hpos (r : ℕ) (hr : r ∈ U) (z : ℝ) (hz : 0 ≤ z) : 0 ≤ A r z :=
    Finset.prod_nonneg (hbase r hr z hz)
  refine ⟨Finset.sum_nonneg (fun r hr => mul_nonneg (hu r hr).1 (hpos r hr _ ht.le)),
    Finset.sum_le_sum ?_, ?_⟩
  · intro r hr
    apply mul_le_mul_of_nonneg_left _ (hu r hr).1
    refine Finset.prod_le_prod₀ (hbase r hr t ht.le) ?_
    intro i hi
    exact sub_le_sub_left (Real.exp_le_exp.mpr
      (neg_le_neg (mul_le_mul_of_nonneg_right hs ((hu r hr).2.1 i hi)))) _
  unfold M
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hc := (hu r hr).1
  have ha := hpos r hr t ht.le
  have hb := hpos r hr (2*s) (by positivity)
  have ht' : 1 ≤ s/t := (one_le_div ht).mpr hs
  by_cases h : (P r).card ≤ k
  · apply le_add_of_le_of_nonneg _ (by positivity)
    calc
      _ ≤ c r * (∏ i ∈ P r, (s/t)*(1 - Real.exp (-(t*v r i)))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (hbase r hr s hs₀.le)
          (fun i _ => jorSmall ht hs (v r i))) hc
      _ = (s/t)^(P r).card * (c r * A r t) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        unfold A
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ht' h) (mul_nonneg hc ha)
  · apply le_add_of_nonneg_of_le (by positivity)
    have he : ∑ i ∈ P r, s*v r i/2 ≤ s/2 := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have := mul_le_mul_of_nonneg_left (hu r hr).2.2 hs₀.le
      linarith
    calc
      _ ≤ c r * (∏ i ∈ P r, (Real.exp (s*v r i/2)/2)*(1 - Real.exp (-(2*s*v r i)))) := by
        apply mul_le_mul_of_nonneg_left _ hc
        apply Finset.prod_le_prod₀ (hbase r hr s hs₀.le)
        intro i hi
        rw [mul_assoc (2:ℝ) s (v r i)]
        exact jorLarge (mul_nonneg hs₀.le ((hu r hr).2.1 i hi))
      _ = Real.exp (∑ i ∈ P r, s*v r i/2) / 2^(P r).card * (c r * A r (2*s)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Real.exp_sum]
        unfold A
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr he)
          (by positivity) (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)))
        (mul_nonneg hc hb)
