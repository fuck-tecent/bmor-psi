import Mathlib

open scoped ComplexConjugate

private theorem unitPowerBound (left right : ℂ) (hl : ‖left‖ = 1) (hr : ‖right‖ = 1)
    (num : ℕ) : ‖left ^ num - right ^ num‖ ≤ (num : ℝ) * ‖left - right‖ := by
  induction num with
  | zero => simp
  | succ num ih =>
    calc
      _ = ‖(left ^ num - right ^ num) * left + right ^ num * (left - right)‖ := by
        rw [pow_succ, pow_succ]
        congr 1
        ring
      _ ≤ _ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_pow, hl, hr, one_pow, Nat.cast_succ]
        linarith

theorem Conjectures.TriangleLogSaving.SI1 : (let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
∀ (n k m : ℕ) (L v β : ℝ) (γ θ R G : Fin n → ℝ) (F : Fin n → ℂ) (w : Fin k → ℂ),
  0 < L → 1 ≤ m → (∀ i, 0 ≤ G i ∧ 2*(e (θ i)*F i).re+R i = 0) →
  (∀ j, ‖w j‖ ≤ Real.cosh 1) →
  let ξ := fun i => Complex.arg (e ((v-L/(2*(m:ℝ)))*γ i)*F i)
  let Q := fun i => if F i = 0 then (2:ℝ) else min 2 ((m:ℝ)*
    (Real.pi*|R i|/(2*‖F i‖)+|2*θ i-2*v*γ i+β|))
  ‖(∑ i, (G i:ℂ)*e (L*γ i)) + (∑ j, w j) -
   (-e β)^m*(∑ i, (G i:ℂ)*e (-2*(m:ℝ)*ξ i))‖ ≤
   (∑ i, G i*Q i)+(k:ℝ)*Real.cosh 1) := by
  intro e n k m L v β γ θ R G F w _ hm hdata hw ξ Q
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have unit : ∀ angle, ‖e angle‖ = 1 := Complex.norm_exp_I_mul_ofReal
  have add : ∀ angle shift, e (angle + shift) = e angle * e shift := by
    intro angle shift
    simp only [e, Complex.ofReal_add, mul_add, Complex.exp_add]
  have power : ∀ angle, e ((m : ℝ) * angle) = e angle ^ m := by
    intro angle
    dsimp [e]
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, mul_left_comm, Complex.exp_nat_mul]
  have point (idx : Fin n) :
      ‖e (L * γ idx) - (-e β) ^ m * e (-2 * (m : ℝ) * ξ idx)‖ ≤ Q idx := by
    have trivialBound : ‖e (L * γ idx) - (-e β) ^ m * e (-2 * (m : ℝ) * ξ idx)‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_pow, norm_neg, unit, unit, unit, one_pow]
      norm_num
    dsimp only [Q]
    split
    · exact trivialBound
    next hne =>
      refine le_min trivialBound ?_
      let shift := (v - L / (2 * (m : ℝ))) * γ idx
      let angle := θ idx - shift + ξ idx
      let offset := 2 * θ idx - 2 * v * γ idx + β
      have polar : (‖F idx‖ : ℂ) * e (ξ idx) = e shift * F idx := by
        have eqn := Complex.norm_mul_exp_arg_mul_I (e shift * F idx)
        rw [norm_mul, unit, one_mul, mul_comm _ Complex.I] at eqn
        exact eqn
      have align : (‖F idx‖ : ℂ) * e angle = e (θ idx) * F idx := by
        unfold angle
        rw [add, mul_left_comm, polar, ← mul_assoc, ← add, sub_add_cancel]
      have hre : ‖F idx‖ * (2 * (e angle).re) = -R idx := by
        have eqn := congrArg Complex.re align
        rw [Complex.re_ofReal_mul] at eqn
        linarith [(hdata idx).2]
      have hnorm := norm_pos_iff.mpr hne
      have quad : ‖e (2 * angle) + 1‖ ≤ Real.pi * |R idx| / (2 * ‖F idx‖) := by
        have factor : e (2 * angle) + 1 = e angle * (e angle + conj (e angle)) := by
          rw [two_mul, add, mul_add, Complex.mul_conj, Complex.normSq_eq_norm_sq, unit]
          simp
        rw [factor, norm_mul, unit, one_mul, Complex.add_conj, Complex.norm_real,
          Real.norm_eq_abs, le_div_iff₀ (by positivity)]
        have eqn := congrArg abs hre
        rw [abs_mul, abs_of_pos hnorm, abs_neg] at eqn
        nlinarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
          (abs_nonneg (R idx))]
      let left := e (L * γ idx / (m : ℝ))
      let right := -e β * e (-2 * ξ idx)
      have hr : ‖right‖ = 1 := by
        unfold right
        rw [norm_mul, norm_neg, unit, unit, one_mul]
      have step : ‖left - right‖ ≤ Real.pi * |R idx| / (2 * ‖F idx‖) + |offset| := by
        let rotate := 2 * θ idx - 2 * v * γ idx + 2 * ξ idx
        have eqn : e rotate * (left - right) = (e (2 * angle) + 1) + (e offset - 1) := by
          unfold left right
          rw [mul_sub, ← add, neg_mul, mul_neg, ← add, ← add]
          have first : rotate + L * γ idx / (m : ℝ) = 2 * angle := by
            unfold rotate angle shift
            field_simp
            ring
          have second : rotate + (β + -2 * ξ idx) = offset := by
            unfold rotate offset
            ring
          rw [first, second]
          ring
        have close : ‖e offset - 1‖ ≤ |offset| := by
          simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := offset)
        calc
          _ = ‖e rotate * (left - right)‖ := by rw [norm_mul, unit, one_mul]
          _ ≤ _ := by rw [eqn]; exact (norm_add_le _ _).trans (add_le_add quad close)
      have bound := (unitPowerBound left right (unit _) hr m).trans
        (mul_le_mul_of_nonneg_left step hmpos.le)
      unfold left right at bound
      rw [mul_pow, ← power, ← power, mul_div_cancel₀ _ hmpos.ne',
        show (m : ℝ) * (-2 * ξ idx) = -2 * m * ξ idx by ring] at bound
      exact bound
  have noise : ‖∑ j, w j‖ ≤ (k : ℝ) * Real.cosh 1 := by
    refine (norm_sum_le _ _).trans ?_
    simpa using (Finset.sum_le_sum (s := Finset.univ) (fun idx _ => hw idx))
  rw [add_sub_right_comm, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_add_le _ _).trans (add_le_add ((norm_sum_le _ _).trans ?_) noise)
  apply Finset.sum_le_sum
  intro idx _
  rw [mul_left_comm ((-e β) ^ m), ← mul_sub, norm_mul, Complex.norm_of_nonneg (hdata idx).1]
  exact mul_le_mul_of_nonneg_left (point idx) (hdata idx).1
