import Mathlib

-- Independent proof of the moving radius estimates in Nero-17,
-- Improved-sieve-for-the-finite-range-of-the-1-plus-2-Goldbach-problem,
-- lean-section4-middle-high/src/SwitchedGeometry.lean#L98-L104
-- at 7403b9ed8d6842ffe3c2a7c703322b8fec0f0d6b.
open Real

private theorem exp_lower_cut (n : ℕ) (u : ℝ) {x : ℝ} (hu : 0 ≤ u) (hx : n + u ≤ x) :
    2.71828 ^ n * (1 + u + u^2/2) ≤ exp x := by
  have he : (2.71828 : ℝ) ≤ exp 1 := by linarith only [exp_one_gt_d9]
  calc
    _ ≤ exp 1 ^ n * exp u := mul_le_mul (pow_le_pow_left₀ (by norm_num) he n)
        (quadratic_le_exp_of_nonneg hu) (by positivity) (by positivity)
    _ ≤ exp x := by rw [← exp_nat_mul, mul_one, ← exp_add]; exact exp_le_exp.mpr hx

private theorem exp_upper_cut (n : ℕ) (u : ℝ) {x : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hx : x ≤ n + u) :
    exp x ≤ 2.71829 ^ n * (1 + u + u^2/2 + u^3*2/9) := by
  have he : exp 1 ≤ 2.71829 := by linarith only [exp_one_lt_d9]
  have h : exp u ≤ 1 + u + u^2/2 + u^3*2/9 := by
    apply (exp_bound' hu hv (n := 3) (by decide)).trans
    norm_num [Finset.sum_range_succ, Nat.factorial]
    exact le_of_eq (by ring)
  calc
    _ ≤ exp 1 ^ n * exp u := by rw [← exp_nat_mul, mul_one, ← exp_add]; exact exp_le_exp.mpr hx
    _ ≤ _ := mul_le_mul (pow_le_pow_left₀ (exp_pos _).le he n) h (exp_pos _).le (by positivity)

private theorem radius_numerical {a b : ℝ} (ha : 1126 ≤ a) (ha' : a ≤ 1193.5)
    (hb : 0 < b) (hb' : b ≤ 0.0002) :
    689 < a * ((1+b)/(49/30+b)) ∧ a * ((1+b)/(49/30+b)) < 731 := by
  rw [← mul_div_assoc, lt_div_iff₀ (by positivity), div_lt_iff₀ (by positivity)]
  constructor
  · have h := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 1+b)
    linarith only [h, hb]
  · have h := mul_le_mul_of_nonneg_right ha' (by positivity : 0 ≤ 1+b)
    linarith only [h, hb']

theorem Conjectures.Goldbach.PortSwitchedMovingRadiusNumericBounds : (by
  classical
  exact
    ∀ {length : ℝ}, 46.43 ≤ length → length ≤ 46.67 →
      let radius :=
        Real.exp (-4 + 19 * length / 80) *
          ((1 + Real.exp ((length - 75) / 3)) / (49 / 30 + Real.exp ((length - 75) / 3)))
      689 < radius ∧ radius < 731 ∧
        77 < Real.exp (3 * length / 32) ∧ Real.exp (3 * length / 32) < 80) := by
  intro length hl hu radius
  have h1 : 1126 ≤ exp (-4 + 19 * length / 80) := by
    refine le_trans ?_ (exp_lower_cut 7 0.027 (by norm_num) ?_)
    · norm_num
    · push_cast; linarith only [hl]
  have h2 : exp (-4 + 19 * length / 80) ≤ 1193.5 := by
    refine (exp_upper_cut 7 0.0842 (by norm_num) (by norm_num) ?_).trans ?_
    · push_cast; linarith only [hu]
    · norm_num
  have h3 : exp ((length - 75) / 3) ≤ 0.0002 := by
    rw [← neg_neg ((length - 75) / 3), exp_neg, inv_eq_one_div,
      div_le_iff₀ (exp_pos _)]
    have h := exp_lower_cut 9 0 (x := -((length - 75) / 3)) le_rfl
      (by push_cast; linarith only [hu])
    norm_num at h
    linarith only [h]
  obtain ⟨hlo, hhi⟩ := radius_numerical h1 h2 (exp_pos _) h3
  refine ⟨hlo, hhi, ?_, ?_⟩
  · refine lt_of_lt_of_le ?_ (exp_lower_cut 4 0.352 (by norm_num) ?_)
    · norm_num
    · push_cast; linarith only [hl]
  · refine lt_of_le_of_lt (exp_upper_cut 4 0.376 (by norm_num) (by norm_num) ?_) ?_
    · push_cast; linarith only [hu]
    · norm_num
