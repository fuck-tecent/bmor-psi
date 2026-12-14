import Conjectures.Erdos.EpsMrtL2ShortVariance.Affine
import Conjectures.Erdos.EpsMrtL2ShortVariance.Phase
import Conjectures.Erdos.EpsMrtL2ShortVariance.Reduction

namespace MrtShortVariance

open Filter Finset MeasureTheory OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

def centeredCoefficient (f : ℕ → ℂ) (t : ℝ) (c : ℂ) (n : ℕ) : ℂ :=
  (f n - c * halaszPowerPhase (-t) n) / 3

theorem centeredCoefficient_oneBounded (f : ℕ → ℂ) (hf : OneBounded f)
    (t : ℝ) {c : ℂ} (hc : ‖c‖ ≤ 2) : OneBounded (centeredCoefficient f t c) := by
  intro n hn
  unfold centeredCoefficient
  rw [norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num]
  apply (div_le_one (by norm_num : (0 : ℝ) < 3)).mpr
  apply (norm_sub_le _ _).trans
  rw [norm_mul, halasz_power_phase_norm, mul_one]
  linarith [hf n hn]

private theorem residual_shortMean_centered (f : ℕ → ℂ) (t x H : ℝ) (c : ℂ) :
    residual f t c H x =
      3 * shortMean (centeredCoefficient f t c) x H +
        c * (shortMean (fun n : ℕ => halaszPowerPhase (-t) n) x H - phaseMean t x H) := by
  unfold residual shortMean centeredCoefficient
  rw [← sum_div, sum_sub_distrib, ← mul_sum]
  ring

theorem centered_variance_of_affine_energy (f : ℕ → ℂ) (hf : OneBounded f)
    {X H A B t : ℝ} (hX : 1 ≤ X) (hH : 1 ≤ H) (hHX : H ≤ X)
    (ht : |t| ≤ X) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    let c := shortMean (fun n : ℕ => f n * halaszPowerPhase t n) X X
    (∀ T : ℝ, 1 ≤ T →
      (∫ u in -T..T, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊)
        (centeredCoefficient f t c) u‖ ^ 2) ≤ A + B * T) →
    (∫ x in X..3 * X, ‖residual f t c H x‖ ^ 2) ≤
      104976 * X * (A + B * X / H) +
        72 * X * ((H + 1) / X) ^ 2 + 640000 * X / H := by
  intro c hs
  have hXp : 0 < X := by linarith
  have hHp : 0 < H := by linarith
  have htwist : OneBounded (fun n : ℕ => f n * halaszPowerPhase t n) := by
    intro n hn
    rw [norm_mul, halasz_power_phase_norm, mul_one]
    exact hf n hn
  have hc : ‖c‖ ≤ 2 := (norm_shortMean_le _ htwist hXp.le hXp).trans
    ((div_le_iff₀ hXp).mpr (by linarith))
  let g := centeredCoefficient f t c
  have hg := centeredCoefficient_oneBounded f hf t hc
  have hmain := shortMean_of_affine_energy g hg hXp hHp hHX hA hB hs
  have hpoint (x : ℝ) (hx : x ∈ Set.Icc X (3 * X)) :
      ‖residual f t c H x‖ ^ 2 ≤ 18 * ‖shortMean g x H‖ ^ 2 + 320000 / H := by
    have hph := discrete_phase_le X H x t hX hH hHX hx ht
    have hterm : ‖c * (shortMean (fun n : ℕ => halaszPowerPhase (-t) n) x H - phaseMean t x H)‖ ≤
        400 / Real.sqrt H := by
      rw [norm_mul]
      apply (mul_le_mul hc hph (norm_nonneg _) (by norm_num)).trans_eq
      ring
    rw [residual_shortMean_centered]
    have hh := (norm_add_le (3 * shortMean g x H) _).trans
      (add_le_add (show ‖3 * shortMean g x H‖ ≤ 3 * ‖shortMean g x H‖ by
        rw [norm_mul]; norm_num) hterm)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
    have hphaseSq : 2 * (400 / Real.sqrt H) ^ 2 = 320000 / H := by
      rw [div_pow, Real.sq_sqrt hHp.le]
      ring
    rw [← hphaseSq]
    nlinarith only [hsq, sq_nonneg (3 * ‖shortMean g x H‖ - 400 / Real.sqrt H)]
  have hi := intervalIntegrable_residual_sq f hf t c hHp hXp.le (by positivity : 0 ≤ 3 * X)
  have hig : IntervalIntegrable (fun x => ‖shortMean g x H‖ ^ 2) volume X (3 * X) := by
    simpa only [residual, mul_zero, sub_zero] using
      intervalIntegrable_residual_sq g hg 0 0 hHp hXp.le (by positivity : 0 ≤ 3 * X)
  calc
    _ ≤ ∫ x in X..3 * X, 18 * ‖shortMean g x H‖ ^ 2 + 320000 / H :=
      intervalIntegral.integral_mono_on (by linarith) hi
        ((hig.const_mul 18).add intervalIntegrable_const) hpoint
    _ = 18 * (∫ x in X..3 * X, ‖shortMean g x H‖ ^ 2) + 640000 * X / H := by
      rw [intervalIntegral.integral_add (hig.const_mul 18) intervalIntegrable_const,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    _ ≤ 18 * (5832 * X * (A + B * X / H) + 4 * X * ((H + 1) / X) ^ 2) + 640000 * X / H := by
      exact add_le_add (mul_le_mul_of_nonneg_left hmain (by norm_num)) le_rfl
    _ = _ := by ring

def CenteredAffineCore : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 10 ≤ R ∧
    ∀ (X H : ℝ), R ≤ H → H ≤ Real.sqrt X → ∀ f : ℕ → ℂ,
      f 1 = 1 → OneBounded f → Multiplicative f →
      ∃ t A B : ℝ, |t| ≤ X ∧ 0 ≤ A ∧ 0 ≤ B ∧ A + B * X / H ≤ C * errorRate X H ∧
        ∀ T : ℝ, 1 ≤ T →
          (∫ u in -T..T, ‖angularMellinPolynomial (Ioc ⌊X⌋₊ ⌊4 * X⌋₊)
            (centeredCoefficient f t (shortMean (fun n : ℕ => f n * halaszPowerPhase t n) X X))
            u‖ ^ 2) ≤ A + B * T

private theorem short_length_cost :
    ∀ᶠ H : ℝ in atTop, 1 / H ≤ (Real.log (Real.log H) / Real.log H) ^ 2 := by
  have hs := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hs, eventually_gt_atTop (0 : ℝ),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 1,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with H hs hH hlog hLp
  have hh : Real.log H ^ 2 ≤ H := by
    simpa only [id_eq, Real.norm_of_nonneg (sq_nonneg (Real.log H)),
      Real.norm_of_nonneg hH.le, one_mul] using hs
  have h₁ := one_div_le_one_div_of_le (sq_pos_of_pos hLp) hh
  rw [div_pow]
  exact h₁.trans (div_le_div_of_nonneg_right (one_le_pow₀ hlog) (sq_nonneg _))

theorem shortCore_of_centeredAffine (hcore : CenteredAffineCore) : ShortCore := by
  obtain ⟨C, R, hC, hR, hs⟩ := hcore
  obtain ⟨H₀, hH₀⟩ := eventually_atTop.mp short_length_cost
  refine ⟨104976 * C + 288 + 640000, max R H₀, by positivity, hR.trans (le_max_left _ _), ?_⟩
  intro X H hlow hhigh f hf₁ hf hfm
  have hR' := (le_max_left R H₀).trans hlow
  have hH : 1 ≤ H := (by norm_num : (1 : ℝ) ≤ 10).trans (hR.trans hR')
  have hH0 : 0 < H := by linarith
  have hXn : 0 ≤ X := by
    by_contra! hneg
    rw [Real.sqrt_eq_zero_of_nonpos hneg.le] at hhigh
    linarith
  have hHsq : H ^ 2 ≤ X := (pow_le_pow_left₀ hH0.le hhigh 2).trans_eq (Real.sq_sqrt hXn)
  have hHX : H ≤ X := by nlinarith only [hH, hHsq, mul_nonneg (sub_nonneg.mpr hH) hH0.le]
  have hX := hH.trans hHX
  have hX0 : 0 < X := hH0.trans_le hHX
  obtain ⟨t, A, B, ht, hA, hB, hbudget, he⟩ := hs X H hR' hhigh f hf₁ hf hfm
  refine ⟨t, ht, (centered_variance_of_affine_energy f hf hX hH hHX ht hA hB he).trans ?_⟩
  have hrate : 1 / H ≤ errorRate X H := by
    apply (hH₀ H ((le_max_right _ _).trans hlow)).trans
    unfold errorRate
    exact le_add_of_nonneg_right (div_nonneg zero_le_one
      (Real.rpow_nonneg (Real.log_nonneg hX) _))
  have hcost : ((H + 1) / X) ^ 2 ≤ 4 * errorRate X H := by
    have hh : 0 ≤ (H + 1) / X := by positivity
    have hh' : (H + 1) / X ≤ 2 * H / X := by
      exact div_le_div_of_nonneg_right (by linarith) hXn
    calc
      _ ≤ (2 * H / X) ^ 2 := pow_le_pow_left₀ hh hh' 2
      _ ≤ 4 / X := by
        rw [div_pow]
        apply (div_le_div_iff₀ (sq_pos_of_pos hX0) hX0).mpr
        have hm := mul_le_mul_of_nonneg_right hHsq (show 0 ≤ 4 * X by positivity)
        nlinarith only [hm]
      _ ≤ _ := by
        have hh := one_div_le_one_div_of_le hH0 hHX
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left (hh.trans hrate) (by norm_num)
  have h₁ := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 104976 * X by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hcost (show 0 ≤ 72 * X by positivity)
  have h₃ := mul_le_mul_of_nonneg_left hrate (show 0 ≤ 640000 * X by positivity)
  rw [mul_one_div] at h₃
  nlinarith only [h₁, h₂, h₃]

end

end MrtShortVariance
