import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

private theorem sideBound : (∀ u : ℝ, 1 ≤ u → u ≤ 2 → 2 * Real.cosh (2*u) * (Real.cos (Real.pi*(u-1)/2))^4 ≤ 91/10) := by
  intro u hu hv
  let x := Real.pi*(u-1)/2
  have hx : 0 ≤ x := by unfold x; exact div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) (by norm_num)
  have hx' : x ≤ Real.pi/2 := by
    unfold x
    linarith [mul_le_mul_of_nonneg_left hv Real.pi_pos.le]
  have grow (f : ℝ → ℝ)
      (hf : ∀ t ∈ Set.Icc (0 : ℝ) x, ∃ d : ℝ, HasDerivAt f d t ∧ 0 ≤ d) :
      MonotoneOn f (Set.Icc 0 x) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    · exact fun t ht => (hf t ht).choose_spec.1.continuousAt.continuousWithinAt
    · exact fun t ht => (hf t (interior_subset ht)).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd, hp⟩ := hf t (interior_subset ht)
      rwa [hd.deriv]
  have sine (t : ℝ) (ht : t ∈ Set.Icc 0 x) : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans (by linarith [Real.pi_pos]))
  -- Two derivative comparisons retain the cubic correction to tan t.
  have first : MonotoneOn (fun t => Real.sin t - t * Real.cos t) (Set.Icc 0 x) := by
    apply grow
    intro t ht
    refine ⟨_, (Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)), ?_⟩
    linarith only [mul_nonneg ht.1 (sine t ht)]
  have second : MonotoneOn (fun t => Real.sin t - (t+t^3/3)*Real.cos t) (Set.Icc 0 x) := by
    apply grow
    intro t ht
    have h := first (Set.left_mem_Icc.mpr hx) ht ht.1
    simp only [Real.sin_zero, zero_mul, sub_zero] at h
    have ht' := ht.1
    have der := (hasDerivAt_id' t).add (((hasDerivAt_id' t).pow 3).div_const 3)
    refine ⟨_, (Real.hasDerivAt_sin t).sub (der.mul (Real.hasDerivAt_cos t)), ?_⟩
    norm_num
    linarith only [mul_nonneg ht' h, mul_nonneg (pow_nonneg ht' 3) (sine t ht)]
  let p := fun t : ℝ => t^2/2 + t^4/12
  have third : MonotoneOn (fun t => -(Real.cos t * Real.exp (p t))) (Set.Icc 0 x) := by
    apply grow
    intro t ht
    have h := second (Set.left_mem_Icc.mpr hx) ht ht.1
    norm_num at h
    have der := (((hasDerivAt_id' t).pow 2).div_const 2).add
      (((hasDerivAt_id' t).pow 4).div_const 12)
    refine ⟨_, ((Real.hasDerivAt_cos t).mul der.exp).neg, ?_⟩
    norm_num
    have hp := mul_le_mul_of_nonneg_right h (Real.exp_pos (p t)).le
    unfold p at hp
    linarith only [hp]
  have cosine : Real.cos x ≤ Real.exp (-p x) := by
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)]
    have h := third (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
    simp [p] at h
    simpa [p] using h
  -- Bound the negative exponential by a rational quadratic about u = 6/5.
  have h120 : (120 : ℝ) ≤ Real.exp (24/5) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 24/5) 11)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  let q := 4*u-24/5
  have hq : -(4/5 : ℝ) ≤ q := by unfold q; linarith
  have htail : Real.exp (-(4*u)) ≤ (1-q+5*q^2)/120 := by
    have he : 120*(q+1) ≤ Real.exp (4*u) := by
      rw [show 4*u = 24/5 + q by unfold q; ring, Real.exp_add]
      exact mul_le_mul h120 (Real.add_one_le_exp q) (by linarith) (Real.exp_pos _).le
    rw [Real.exp_neg, ← one_div]
    refine le_trans (div_le_div_of_nonneg_left zero_le_one (by linarith : 0 < 120*(q+1)) he) ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith only [mul_nonneg (sq_nonneg q) (show 0 ≤ 4+5*q by linarith)]
  have major : 2*u + Real.exp (-(4*u)) + 4*(-p x) ≤ 2.2081 := by
    have hx0 : (6283/4000 : ℝ)*(u-1) ≤ x := by
      unfold x
      linarith only [mul_le_mul_of_nonneg_right Real.pi_gt_d4.le (sub_nonneg.mpr hu)]
    have hx2 := pow_le_pow_left₀ (show 0 ≤ (6283/4000 : ℝ)*(u-1) by
      exact mul_nonneg (by norm_num) (by linarith)) hx0 2
    have hx4 : 4*(3/10 : ℝ)^3*x - 3*(3/10 : ℝ)^4 ≤ x^4 := by
      linarith only [mul_nonneg (sq_nonneg (x-3/10))
        (show 0 ≤ x^2 + 2*(3/10)*x + 3*(3/10)^2 by positivity)]
    unfold p
    unfold q at htail
    linarith only [hx0, hx2, hx4, htail, sq_nonneg (u-1-19721436/102428267)]
  have last : Real.exp 2.2081 ≤ 91/10 := by
    have ht : Real.exp 0.2081 ≤ 1.2315 := by
      refine le_trans (Real.exp_bound' (by norm_num : (0 : ℝ) ≤ 0.2081) (by norm_num)
        (by decide : 0 < 5)) ?_
      norm_num [Finset.sum_range_succ, Nat.factorial]
    rw [show (2.2081 : ℝ) = (1+1) + 0.2081 by norm_num, Real.exp_add, Real.exp_add]
    refine le_trans (mul_le_mul (mul_le_mul Real.exp_one_lt_d9.le Real.exp_one_lt_d9.le
      (Real.exp_pos _).le (by norm_num)) ht (Real.exp_pos _).le (by norm_num)) ?_
    norm_num
  have hcos : 0 ≤ Real.cos x := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (by linarith [Real.pi_pos]) hx'
  change 2 * Real.cosh (2*u) * Real.cos x ^ 4 ≤ _
  rw [show 2 * Real.cosh (2*u) = Real.exp (2*u) * (Real.exp (-(4*u)) + 1) by
    rw [Real.cosh_eq, mul_add, ← Real.exp_add, show 2*u + -(4*u) = -(2*u) by ring]; ring]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp (Real.exp (-(4*u)))) (Real.exp_pos _).le)
    (pow_le_pow_left₀ hcos cosine 4) (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  norm_num only [Nat.cast_ofNat]
  exact (Real.exp_le_exp.mpr major).trans last

theorem Conjectures.TriangleLogSaving.R03c : (∀ (t Δθ Δtop Δbot Δleft Δright C1 C2 : ℝ) (nb nreal npair : ℕ)
  (g2real : Fin nreal → ℝ) (g2pair upair : Fin npair → ℝ),
  2 ≤ t → 0 ≤ C1 → 0 ≤ C2 →
  |Δtop + Δθ| ≤ C1 →
  |Δbot + Δθ| ≤ C1 →
  |Δleft| ≤ C2 * Real.log t →
  |Δright| ≤ C2 * Real.log t →
  2 * Real.pi * (nb : ℝ) = -(Δtop + Δbot) + Δleft + Δright →
  nb = nreal + 2 * npair →
  (∀ i : Fin nreal, 0 ≤ g2real i ∧ g2real i ≤ 1) →
  (∀ j : Fin npair, 0 ≤ g2pair j ∧ g2pair j ≤ 1) →
  let wcut : ℝ → ℝ := fun u =>
    if |u| ≤ 1 then 1
    else if |u| ≤ 2 then (Real.cos (Real.pi * (|u| - 1) / 2)) ^ 2
    else 0
  let D : ℝ :=
    (∑ i : Fin nreal, g2real i) +
    (∑ j : Fin npair, 2 * g2pair j * Real.cosh (2 * upair j) * (wcut (upair j)) ^ 2)
  |(nb : ℝ) - Δθ / Real.pi| ≤ (C1 + C2 * Real.log t) / Real.pi ∧
  D ≤ (91 / 20 : ℝ) * (nb : ℝ)) := by
  intro t a top bot l r A B n m k f g u ht ha hb T U L R eq count hf hg wc D
  constructor
  · rw [← mul_le_mul_iff_right₀ Real.pi_pos, ← abs_of_pos Real.pi_pos, ← abs_mul,
        abs_of_pos Real.pi_pos, mul_div_cancel₀ _ Real.pi_pos.ne', mul_sub,
        mul_div_cancel₀ _ Real.pi_pos.ne',abs_le]
    constructor <;> linarith only [eq,(abs_le.mp T).1,(abs_le.mp T).2,
      (abs_le.mp U).1,(abs_le.mp U).2,(abs_le.mp L).1,(abs_le.mp L).2,
      (abs_le.mp R).1,(abs_le.mp R).2]
  have hw (s : ℝ) : 2 * Real.cosh (2*s) * wc s ^ 2 ≤ 91/10 := by
    rw [show Real.cosh (2*s) = Real.cosh (2*|s|) by
      simpa [abs_mul] using (Real.cosh_abs (2*s)).symm]
    unfold wc
    split_ifs with h h'
    · have he : Real.exp (2*|s|) ≤ 2.72*2.72 := by
        refine (Real.exp_le_exp.mpr (show 2*|s| ≤ 1+1 by linarith)).trans ?_
        rw [Real.exp_add]
        have he : Real.exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
        exact mul_le_mul he he (Real.exp_pos _).le (by norm_num)
      rw [Real.cosh_eq]
      linarith [Real.exp_le_one_iff.mpr (show -(2*|s|) ≤ 0 by exact neg_nonpos.mpr (by positivity))]
    · rw [← pow_mul]
      exact sideBound _ (le_of_not_ge h) h'
    · norm_num
  have b1 : (∑ i, f i) ≤ ∑ _ : Fin m, (91/20 : ℝ) := by
    exact Finset.sum_le_sum fun i _ => (hf i).2.trans (by norm_num)
  have b2 : (∑ j, 2*g j * Real.cosh (2*u j) * wc (u j)^2) ≤ ∑ _ : Fin k, (91/10 : ℝ) := by
    apply Finset.sum_le_sum
    intro j _
    have hp := Real.cosh_pos (2*u j)
    linarith only [hw (u j),mul_nonneg (sub_nonneg.mpr (hg j).2) (mul_nonneg hp.le (sq_nonneg (wc (u j))))]
  unfold D
  refine (add_le_add b1 b2).trans_eq ?_
  simp [count]
  <;> ring
