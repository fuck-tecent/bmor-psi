import Mathlib
import Conjectures.EmberEdisonNumberTheory.ChenraySwitchedPremises.Premises
import Conjectures.Goldbach.RhSchoenfeldPsi

open Real MeasureTheory ChenRay.Switched
noncomputable section
namespace SumEstimate

private lemma growth {b t : ℝ} (hb : 48 ≤ b) (ht : b ≤ t) (n : ℕ) (hn : (n : ℝ) ≤ 5) :
    t ^ n ≤ b ^ n * exp ((t-b)/2) := by
  have bp : 0 < b := by linarith
  have h : t/b ≤ exp ((t-b)/10) := by
    apply le_trans _ (add_one_le_exp _)
    rw [div_le_iff₀ bp]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ b-10 by linarith)]
  rw [← div_le_iff₀' (by positivity : 0 < b^n), ← div_pow]
  refine (pow_le_pow_left₀ (by exact div_nonneg (by linarith) bp.le) h n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr ht)]

private lemma big : 15000000000 ≤ exp 24 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
    (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 24
  rw [← exp_nat_mul] at h
  norm_num at h
  linarith

private lemma large {x : ℝ} (hx : exp 48 ≤ x) : 74 ≤ x ∧ 48 ≤ log x := by
  have h := (exp_le_exp.mpr (by norm_num : (24:ℝ) ≤ 48)).trans hx
  exact ⟨by linarith [big], (le_log_iff_exp_le (by linarith [big])).mpr hx⟩

private lemma thetaBound (rh : RiemannHypothesis) {x : ℝ} (hx : exp 48 ≤ x) :
    |Chebyshev.theta x - x| ≤ x / (40 * log x ^ 3) := by
  obtain ⟨h,l⟩ := large hx
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have hp := Conjectures.Goldbach.RhSchoenfeldPsi (by
    intro s hs hs1 hz
    have he := rh s hz (by
      rintro ⟨n,rfl⟩
      simp at hs
      linarith [Nat.cast_nonneg (α := ℝ) n]) hs1
    linarith) x (by linarith)
  have rng : Finset.Icc 1 ⌊x⌋₊ = Finset.Ioc 0 ⌊x⌋₊ := by ext; simp [Nat.succ_le_iff]
  rw [rng, ← Chebyshev.psi] at hp
  have hg : 40 * log x ^ 5 ≤ √x := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, show log x * (1/2) = 24 + (log x-48)/2 by ring, exp_add]
    have hg := growth (le_refl 48) l 5 (by norm_num)
    calc
      _ ≤ 40 * (48 ^ 5 * exp ((log x-48)/2)) := by gcongr
      _ ≤ _ := by rw [← mul_assoc]; gcongr; linarith [big]
  calc
    _ ≤ |Chebyshev.psi x - Chebyshev.theta x| + |Chebyshev.psi x - x| := by
      rw [abs_sub_comm (Chebyshev.psi x) (Chebyshev.theta x)]
      exact abs_sub_le _ _ _
    _ ≤ √x * log x ^ 2 := by
      have h1 := Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (show 1 ≤ x by linarith)
      have h2 : √x * log x ^ 2 / (8 * π) ≤ √x * log x ^ 2 / 2 := by
        gcongr
        linarith [pi_gt_three]
      linarith [mul_nonneg (sqrt_nonneg x) (show 0 ≤ log x ^ 2 - 4 * log x by nlinarith)]
    _ ≤ _ := by
      rw [le_div_iff₀ (by positivity)]
      convert mul_le_mul_of_nonneg_left hg (sqrt_nonneg x) using 1
      · ring
      · rw [mul_self_sqrt xp.le]

private def w (x : ℝ) := x / log x
private def d (x : ℝ) := (log x - 1) / log x ^ 2
private def G (c x : ℝ) := x^2 * (1/(2*log x) - 1/(4*log x^2) - 1/(4*log x^3) - c/log x^4)
private def D (c x : ℝ) := d x * x + x / log x^4 * (3/4 - 2*c + 4*c/log x)

private lemma dw {x : ℝ} (hx : exp 48 ≤ x) : HasDerivAt w (d x) x := by
  obtain ⟨h,l⟩ := large hx
  have xp : 0 < x := by linarith
  unfold w d
  convert (hasDerivAt_id' x).div (hasDerivAt_log (by linarith : x ≠ 0)) (by linarith : log x ≠ 0) using 1
  field_simp

set_option maxHeartbeats 1000000 in
private lemma dG (c : ℝ) {x : ℝ} (hx : exp 48 ≤ x) : HasDerivAt (G c) (D c x) x := by
  obtain ⟨h,l⟩ := large hx
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have p := hasDerivAt_log xp.ne'
  have q := fun (a : ℝ) (n : ℕ) => (hasDerivAt_const x a).div (p.pow n) (pow_ne_zero n lp.ne')
  unfold G D d
  have e : G c = fun y => y^2 * ((1/2)/log y^1 - (1/4)/log y^2 - (1/4)/log y^3 - c/log y^4) := by
    funext y
    unfold G
    ring
  change HasDerivAt (G c) _ _
  rw [e]
  convert ((hasDerivAt_id' x).pow 2).mul ((((q (1/2) 1).sub (q (1/4) 2)).sub (q (1/4) 3)).sub (q c 4)) using 1
  norm_num
  field_simp
  ring

private def coeff (n : ℕ) : ℝ := if n.Prime then log n else 0
private lemma thetaSum (x : ℝ) :
    Chebyshev.theta x = ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coeff n := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  rfl

private lemma sumW (x : ℝ) : psum x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, w n * coeff n := by
  unfold psum
  rw [Nat.range_succ_eq_Icc_zero, Finset.sum_filter,
    ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]
  simp only [Nat.not_prime_zero, ite_false, zero_add]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h : n.Prime
  · have p := log_pos (show (1:ℝ) < n by exact_mod_cast h.one_lt)
    simp [w, coeff, h, div_mul_cancel₀ _ p.ne']
  · simp [coeff,h]

private def F (x : ℝ) := d x * Chebyshev.theta x

private lemma abel {a b : ℝ} (ha : exp 48 ≤ a) (hab : a ≤ b) :
    psum b - psum a = w b * Chebyshev.theta b - w a * Chebyshev.theta a -
      (∫ x in Set.Ioc a b, F x) ∧ IntegrableOn F (Set.Ioc a b) := by
  have a0 := (exp_pos _).le.trans ha
  have dr : Set.EqOn (deriv w) d (Set.Icc a b) := fun x hx => (dw (ha.trans hx.1)).deriv
  have di : IntegrableOn (deriv w) (Set.Icc a b) := by
    apply ContinuousOn.integrableOn_Icc
    apply ContinuousOn.congr (f := d) _ dr
    intro x hx
    obtain ⟨h,l⟩ := large (ha.trans hx.1)
    have xp : x ≠ 0 := by linarith
    have lp : log x ≠ 0 := by linarith
    unfold d
    fun_prop (disch := positivity)
  have hi := integrableOn_mul_sum_Icc coeff (m := 0) a0 di
  have he : Set.EqOn F (fun x => deriv w x * ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, coeff n) (Set.Ioc a b) := by
    intro x hx
    simp only [F, thetaSum, dr (Set.Ioc_subset_Icc_self hx)]
  refine ⟨?_, (hi.mono_set Set.Ioc_subset_Icc_self).congr_fun he.symm measurableSet_Ioc⟩
  rw [setIntegral_congr_fun measurableSet_Ioc he, thetaSum, thetaSum, sumW, sumW]
  have hs := Finset.sum_Ioc_consecutive (fun n : ℕ => w n * coeff n)
    (Nat.zero_le ⌊a⌋₊) (Nat.floor_le_floor hab)
  rw [← hs, add_sub_cancel_left]
  exact sum_mul_eq_sub_sub_integral_mul coeff a0 hab
    (fun x hx => (dw (ha.trans hx.1)).differentiableAt) di

private lemma bounds (rh : RiemannHypothesis) {x : ℝ} (hx : exp 48 ≤ x) :
    |w x * Chebyshev.theta x - x^2/log x| ≤ x^2/log x^4/40 ∧
    D (1/2) x ≤ F x ∧ F x ≤ D (1/4) x := by
  obtain ⟨h,l⟩ := large hx
  have xp : 0 < x := by linarith
  have lp : 0 < log x := by linarith
  have th := thetaBound rh hx
  constructor
  · rw [show w x * Chebyshev.theta x - x^2/log x = w x * (Chebyshev.theta x - x) by unfold w; ring,
      abs_mul, abs_of_pos (show 0 < w x by unfold w; positivity)]
    refine (mul_le_mul_of_nonneg_left th (show 0 ≤ w x by unfold w; positivity)).trans ?_
    unfold w
    apply le_of_eq
    field_simp
  have hd : 0 ≤ d x := div_nonneg (by linarith) (sq_nonneg _)
  have hu : d x ≤ 1/log x := by
    unfold d
    field_simp
    linarith
  have e : |F x - d x * x| ≤ x / log x^4 / 40 := by
    unfold F
    rw [← mul_sub, abs_mul, abs_of_nonneg hd]
    refine (mul_le_mul hu th (abs_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
  have z : 0 ≤ x/log x^4 := by positivity
  unfold D
  constructor
  · have H := mul_le_mul_of_nonneg_left (show 3/4 - 2*(1/2) + 4*(1/2)/log x ≤ -(1/40) by
      field_simp
      linarith) z
    linarith [(abs_le.mp e).1]
  · have H := mul_le_mul_of_nonneg_left (show (1:ℝ)/40 ≤ 3/4 - 2*(1/4) + 4*(1/4)/log x by
      field_simp
      linarith) z
    linarith [(abs_le.mp e).2]

private lemma integ (c : ℝ) {a b : ℝ} (ha : exp 48 ≤ a) (hab : a ≤ b) :
    IntegrableOn (D c) (Set.Ioc a b) ∧ (∫ x in Set.Ioc a b, D c x) = G c b - G c a := by
  have hc : ContinuousOn (D c) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro x hx
    obtain ⟨h,l⟩ := large (ha.trans hx.1)
    have xp : x ≠ 0 := by linarith
    have lp : log x ≠ 0 := by linarith
    unfold D d
    fun_prop (disch := positivity)
  have hi : IntervalIntegrable (D c) volume a b := hc.intervalIntegrable
  rw [← intervalIntegral.integral_of_le hab]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hi,
    intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi⟩
  rw [Set.uIcc_of_le hab]
  exact fun x hx => dG c (ha.trans hx.1)

private lemma start (rh : RiemannHypothesis) :
    -(3 * exp 48 ^ 2) ≤ psum (exp 48) - w (exp 48) * Chebyshev.theta (exp 48) + G (1/4) (exp 48) ∧
    psum (exp 48) - w (exp 48) * Chebyshev.theta (exp 48) + G (1/2) (exp 48) ≤ 3 * exp 48 ^ 2 := by
  have h := (large (le_refl (exp 48))).1
  have p : 0 ≤ psum (exp 48) := by unfold psum; positivity
  have q : psum (exp 48) ≤ 2 * exp 48 ^ 2 := by
    unfold psum
    refine (Finset.sum_le_card_nsmul _ _ (exp 48) ?_).trans ?_
    · intro n hn
      exact (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hn).1))).trans
        (Nat.floor_le (exp_pos _).le)
    · rw [nsmul_eq_mul]
      have hc := Finset.card_filter_le (Finset.range (⌊exp 48⌋₊+1)) Nat.Prime
      rw [Finset.card_range] at hc
      have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
      push_cast at hc'
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith [Nat.floor_le (exp_pos (48:ℝ)).le]) (exp_pos _).le
  have v := abs_le.mp (bounds rh (le_refl (exp 48))).1
  unfold G
  rw [log_exp] at v ⊢
  constructor <;> linarith [sq_nonneg (exp 48)]

private lemma small {t : ℝ} (ht : 60 ≤ t) :
    3 * exp 48 ^ 2 ≤ exp t ^ 2 / t^4 / 10 := by
  have tp : 0 < t := by linarith
  have hg := growth (by norm_num : (48:ℝ) ≤ 60) ht 4 (by norm_num)
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<10), le_div_iff₀ (by positivity)]
  calc
    _ ≤ 3 * exp 48 ^ 2 * 10 * (60 ^ 4 * exp ((t-60)/2)) := by gcongr
    _ = exp 48 ^ 2 * (30 * 60 ^ 4) * exp ((t-60)/2) := by ring
    _ ≤ exp 48 ^ 2 * exp 24 * exp ((t-60)/2) := by gcongr; linarith [big]
    _ ≤ _ := by
      rw [sq, sq, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith

private lemma core (rh : RiemannHypothesis) {t : ℝ} (ht : 60 ≤ t) :
    exp t ^ 2 / t - G (1/4) (exp t) - exp t ^ 2 / t^4/5 ≤ psum (exp t) ∧
    psum (exp t) ≤ exp t ^ 2 / t - G (1/2) (exp t) + exp t ^ 2 / t^4/5 := by
  have h : exp 48 ≤ exp t := exp_le_exp.mpr (by linarith)
  obtain ⟨ab, fi⟩ := abel (le_refl _) h
  obtain ⟨i₁,e₁⟩ := integ (1/4) (le_refl _) h
  obtain ⟨i₂,e₂⟩ := integ (1/2) (le_refl _) h
  have u := setIntegral_mono_on fi i₁ measurableSet_Ioc
    (fun x hx => (bounds rh hx.1.le).2.2)
  have v := setIntegral_mono_on i₂ fi measurableSet_Ioc
    (fun x hx => (bounds rh hx.1.le).2.1)
  rw [e₁] at u
  rw [e₂] at v
  have b := abs_le.mp (bounds rh h).1
  rw [log_exp] at b
  constructor <;> linarith [start rh, small ht, sq_nonneg (exp 48)]

private lemma finish (rh : RiemannHypothesis) {t : ℝ} (ht : 60 ≤ t) :
    exp (2*t) * Plow t ≤ psum (exp t) ∧ psum (exp t) ≤ exp (2*t) * Pup t := by
  have tp : 0 < t := by linarith
  have h := core rh ht
  unfold G at h
  rw [log_exp] at h
  rw [two_mul, exp_add, ← sq]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left
      (show Plow t ≤ (1 + 1 / (2*t) + (1/2)/t^2)/(2*t) by
        unfold Plow
        exact (sub_le_self _ (by positivity)).trans (sub_le_self _ (by positivity))) (sq_nonneg _)) ?_
    refine le_trans ?_ h.1
    field_simp
    linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (show (1 + 1 / (2*t) + (13/20)/t^2)/(2*t) ≤ Pup t by
        unfold Pup
        exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))) (sq_nonneg _))
    refine h.2.trans ?_
    field_simp
    nlinarith [mul_nonneg (sq_nonneg (exp t)) (show 0 ≤ t - 60 by linarith)]

end SumEstimate
end

theorem Conjectures.Goldbach.ChenraySwitchedPrimeSumTwoSided : ((∀ (s : ℂ), riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) →
    s ≠ 1 → s.re = 1 / 2) →
    ∀ t : ℝ, 60 ≤ t →
      let upper : ℝ :=
        (1 + 1 / (2 * t) + (13 / 20) / t ^ 2) / (2 * t) +
          t * Real.exp (-t / 2) / 15 + 8000000 * Real.exp (-2 * t)
      let lower : ℝ :=
        (1 + 1 / (2 * t) + (1 / 2) / t ^ 2) / (2 * t) -
          t * Real.exp (-t / 2) / 15 - 8000000 * Real.exp (-2 * t)
      let total := ChenRay.Switched.psum (Real.exp t)
      Real.exp (2 * t) * lower ≤ total ∧ total ≤ Real.exp (2 * t) * upper) := by
  intro rh t ht
  exact SumEstimate.finish rh ht
