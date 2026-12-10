import Mathlib
import Conjectures.Goldbach.AlpogeRouteRatiosSqrtConcentratedSelectorMoments.Moment

/-!
# A lower bound for the doubled selector

Use an eighth degree upper bound for cosine and integrate the resulting
sixth degree lower bound for the squared sinc. The Gamma calculation uses
fboostr's `moment` and `integrate` in the Goldbach project's
`AlpogeRouteRatiosSqrtConcentratedSelectorMoments/Moment.lean` (e9c940aa5).
The exponential comparison follows stardustlc666's
`AlpogeRouteRatiosSqrtConcentratedPrincipalMomentLower.lean` (2d7b8ea4e).
-/

open Set MeasureTheory ConcentratedMoments

namespace DoubleSincFloor
noncomputable section

private lemma lift_bound {f g : ℝ → ℝ} (hz : f 0 = 0)
    (hd : ∀ x, HasDerivAt f (g x) x) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Differentiable.continuous fun x => (hd x).differentiableAt).continuousOn
    · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x).deriv]
      exact hg x (interior_subset hx)
  intro x hx
  exact hz ▸ hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx

private lemma cos_upper (t : ℝ) :
    Real.cos t ≤ 1-t^2/2+t^4/24-t^6/720+t^8/40320 := by
  let p1 := fun x : ℝ => x - Real.sin x
  let p2 := fun x : ℝ => x^2/2 - 1 + Real.cos x
  let p3 := fun x : ℝ => x^3/6 - p1 x
  let p4 := fun x : ℝ => x^4/24 - p2 x
  let p5 := fun x : ℝ => x^5/120 - p3 x
  let p6 := fun x : ℝ => x^6/720 - p4 x
  let p7 := fun x : ℝ => x^7/5040 - p5 x
  let p8 := fun x : ℝ => x^8/40320 - p6 x
  have d1 (x : ℝ) : HasDerivAt p1 (1-Real.cos x) x :=
    (hasDerivAt_id' x).fun_sub (Real.hasDerivAt_sin x)
  have d2 (x : ℝ) : HasDerivAt p2 (p1 x) x := by
    refine ((((hasDerivAt_pow 2 x).div_const 2).sub_const 1).add
      (Real.hasDerivAt_cos x)).congr_deriv ?_
    simp only [p1]
    norm_num
    ring
  have d3 (x : ℝ) : HasDerivAt p3 (p2 x) x := by
    refine (((hasDerivAt_pow 3 x).div_const 6).fun_sub (d1 x)).congr_deriv ?_
    norm_num [p2]
    ring
  have d4 (x : ℝ) : HasDerivAt p4 (p3 x) x := by
    refine (((hasDerivAt_pow 4 x).div_const 24).fun_sub (d2 x)).congr_deriv ?_
    norm_num [p3]
    ring
  have d5 (x : ℝ) : HasDerivAt p5 (p4 x) x := by
    refine (((hasDerivAt_pow 5 x).div_const 120).fun_sub (d3 x)).congr_deriv ?_
    norm_num [p4]
    ring
  have d6 (x : ℝ) : HasDerivAt p6 (p5 x) x := by
    refine (((hasDerivAt_pow 6 x).div_const 720).fun_sub (d4 x)).congr_deriv ?_
    norm_num [p5]
    ring
  have d7 (x : ℝ) : HasDerivAt p7 (p6 x) x := by
    refine (((hasDerivAt_pow 7 x).div_const 5040).fun_sub (d5 x)).congr_deriv ?_
    norm_num [p6]
    ring
  have d8 (x : ℝ) : HasDerivAt p8 (p7 x) x := by
    refine (((hasDerivAt_pow 8 x).div_const 40320).fun_sub (d6 x)).congr_deriv ?_
    norm_num [p7]
    ring
  have h3 (x : ℝ) (hx : 0 ≤ x) : 0 ≤ p3 x := by
    dsimp only [p3, p1]
    linarith [Real.sin_ge_sub_cube hx]
  have h4 := lift_bound (by norm_num [p4,p2]) d4 h3
  have h5 := lift_bound (by norm_num [p5,p3,p1]) d5 h4
  have h6 := lift_bound (by norm_num [p6,p4,p2]) d6 h5
  have h7 := lift_bound (by norm_num [p7,p5,p3,p1]) d7 h6
  have h8 := lift_bound (by norm_num [p8,p6,p4,p2]) d8 h7
  rcases le_total 0 t with ht|ht
  · have h := h8 t ht
    dsimp only [p8,p6,p4,p2] at h
    linarith
  · have h := h8 (-t) (neg_nonneg.mpr ht)
    simp only [p8,p6,p4,p2,Real.cos_neg] at h
    linarith

private lemma sinc_bound (t : ℝ) :
    1-t^2/3+2*t^4/45-t^6/315 ≤ Real.sinc t ^ 2 := by
  by_cases ht : t = 0
  · simp [ht]
  rw [Real.sinc_of_ne_zero ht, div_pow, le_div_iff₀ (sq_pos_of_ne_zero ht)]
  have h := cos_upper (2*t)
  rw [Real.cos_two_mul_eq_one_sub] at h
  linarith only [h]

private lemma lower (x : ℝ) :
    5 - 66*x^2 + 345*x^4 - 980*x^6 ≤ 5 * Real.sinc (Real.pi * 2 * x)^2 := by
  have hl : 157/25 ≤ Real.pi*2 := by linarith [Real.pi_gt_d20]
  have hu : Real.pi*2 ≤ 44/7 := by linarith [Real.pi_lt_d20]
  have h2 : (Real.pi*2)^2 ≤ 198/5 :=
    (pow_le_pow_left₀ (by positivity) hu 2).trans (by norm_num)
  have h4 : (3105/2 : ℝ) ≤ (Real.pi*2)^4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hl 4)
  have h6 : (Real.pi*2)^6 ≤ 61740 :=
    (pow_le_pow_left₀ (by positivity) hu 6).trans (by norm_num)
  linarith only [sinc_bound (Real.pi*2*x), mul_le_mul_of_nonneg_right h2 (sq_nonneg x),
    mul_le_mul_of_nonneg_right h4 (show 0 ≤ x^4 by positivity),
    mul_le_mul_of_nonneg_right h6 (show 0 ≤ x^6 by positivity)]

-- Coefficients of the positive and negative parts after expanding at u = 1.
private def posTerms : List (ℕ × ℕ) := [(4632,67), (18220,69), (5880,71)]
private def negTerms : List (ℕ × ℕ) := [(696,66), (12696,68), (14355,70), (980,72)]

private lemma expand (u : ℝ) : poly posTerms u - poly negTerms u =
    mon 66 u * (5-66*(u-1)^2+345*(u-1)^4-980*(u-1)^6) := by
  norm_num [posTerms, negTerms, poly, mon]
  ring

private def kernel (u : ℝ) := mon 66 u * Real.sinc (Real.pi*2*(u-1))^2

private lemma sinc_weighted {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    IntegrableOn (fun u => f u * Real.sinc (Real.pi*2*(u-1))^2) (Ioi 0) := by
  have hm : Continuous (fun u : ℝ => Real.sinc (Real.pi*2*(u-1))^2) :=
    (Real.continuous_sinc.comp (show Continuous (fun u : ℝ => Real.pi*2*(u-1))
      by fun_prop)).pow 2
  apply hf.norm.mono' (hf.aestronglyMeasurable.mul hm.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun u => by
    simp only [Pi.mul_apply, Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (by
      simpa only [one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sinc_le_one (Real.pi*2*(u-1))) 2)

private lemma aux_int : IntegrableOn kernel (Ioi 0) := sinc_weighted (moment 66).1

private lemma minorant :
    Real.exp 84 * (total posTerms - total negTerms) ≤
      5 * ∫ u in Ioi (0:ℝ), kernel u := by
  rw [mul_sub, ← (integrate posTerms).2, ← (integrate negTerms).2,
    ← integral_sub (integrate posTerms).1 (integrate negTerms).1, ← integral_const_mul]
  refine setIntegral_mono_on ((integrate posTerms).1.sub (integrate negTerms).1)
    (aux_int.const_mul 5) measurableSet_Ioi ?_
  intro u _
  change poly posTerms u - poly negTerms u ≤ 5 * kernel u
  rw [expand, kernel, mul_left_comm (5:ℝ)]
  exact mul_le_mul_of_nonneg_left (lower (u-1)) (by unfold mon; positivity)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 1000000 in
private lemma numeric :
    0 ≤ total posTerms - total negTerms ∧
    (2/5:ℝ) ≤ (157/50/8)*((2718281/1000000)^84 * (total posTerms - total negTerms)/5) := by
  norm_num [posTerms, negTerms, total, value, Nat.factorial]

end
end DoubleSincFloor

open DoubleSincFloor

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtDoubledSelectorPrincipalFloor : (by
  classical
  exact
    let selector := fun (k : ℕ) (r : ℝ) =>
      Real.sinc (Real.pi*(k : ℝ)*(r-1))^2
    (2/5 : ℝ) ≤ (Real.pi/8)*
      (∫ u : ℝ in Set.Ioi (0 : ℝ), u^66*Real.exp (84*(1-u))*selector 2 u)) := by
  intro selector
  change (2/5:ℝ) ≤ Real.pi/8 * ∫ u in Ioi (0:ℝ), kernel u
  have he : (2718281/1000000:ℝ)^84 ≤ Real.exp 84 := by
    rw [show Real.exp 84 = Real.exp 1 ^ (84:ℕ) by norm_num [← Real.exp_nat_mul]]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
  have h := (mul_le_mul_of_nonneg_right he numeric.1).trans minorant
  refine numeric.2.trans (mul_le_mul (by linarith [Real.pi_gt_d20]) ?_ ?_ (by positivity))
  · linarith only [h]
  · have := numeric.1
    positivity
