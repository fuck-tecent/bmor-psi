import Mathlib
/- Adapted from GouRatiosPointwiseContinuation.ContourBase at a072e191a. -/
/- Rectangle residue computation adapted from calr3/ternary-goldbach,
Copyright 2026 Charlie Reams, Apache-2.0, as reproduced in the accepted
GrhWindowsWindow module. Infinite vertical limit argument adapted from
accepted FixedModulusZeroClassSquare. Extracted to avoid unrelated dependencies. -/
open scoped Topology Interval
open Complex Set MeasureTheory Filter
namespace GouContourBase
noncomputable section
noncomputable def rectBoundaryIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I * (∫ y : ℝ in c..d, f (b + y * I)) - I * (∫ y : ℝ in c..d, f (a + y * I))

private lemma integral_div_affine (u v : ℂ) (a b : ℝ)
    (hpath : ∀ t ∈ [[a, b]], (t : ℂ) * v + u ∈ slitPlane) :
    (∫ t : ℝ in a..b, v / ((t : ℂ) * v + u)) =
      log ((b : ℂ) * v + u) - log ((a : ℂ) * v + u) := by
  have hint : IntervalIntegrable (fun t : ℝ => v / ((t : ℂ) * v + u)) volume a b :=
    (continuousOn_const.div (by fun_prop) fun t ht => slitPlane_ne_zero (hpath t ht)).intervalIntegrable
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ => log ((s : ℂ) * v + u)) (fun t ht => ?_) hint
  have hreal : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := by
    have hf : (ofRealCLM : ℝ → ℂ) = (fun s : ℝ => (s : ℂ)) := rfl
    simpa only [hf, ofRealCLM_apply, ofReal_one] using (ofRealCLM.hasDerivAt (x := t))
  have haff : HasDerivAt (fun s : ℝ => (s : ℂ) * v + u) v t := by
    simpa only [one_mul] using (hreal.mul_const v).add_const u
  simpa only [Function.comp_def, smul_eq_mul, div_eq_mul_inv] using
    (hasDerivAt_log (hpath t ht)).scomp t haff

private lemma horizontal_inv (p : ℂ) (a b y : ℝ) (hy : y ≠ p.im) :
    (∫ x : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((b : ℂ) + y * I - p) - log ((a : ℂ) + y * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * 1 + ((y : ℂ) * I - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    simpa [add_im, sub_im, mul_im] using sub_ne_zero.mpr hy
  simpa only [mul_one, one_div, add_sub_assoc] using
    integral_div_affine ((y : ℂ) * I - p) 1 a b (fun t _ => hs t)

private lemma vertical_inv_right (p : ℂ) (x a b : ℝ) (hx : p.re < x) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log ((x : ℂ) + b * I - p) - log ((x : ℂ) + a * I - p) := by
  have hs (t : ℝ) : (t : ℂ) * I + ((x : ℂ) - p) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  simpa only [div_eq_mul_inv, ← add_sub_assoc, add_comm ((x : ℂ))] using
    integral_div_affine ((x : ℂ) - p) I a b (fun t _ => hs t)

private lemma vertical_inv_left (p : ℂ) (x a b : ℝ) (hx : x < p.re) :
    I * (∫ y : ℝ in a..b, ((x : ℂ) + y * I - p)⁻¹) =
      log (-((x : ℂ) + b * I - p)) - log (-((x : ℂ) + a * I - p)) := by
  have harg (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) = -((x : ℂ) + t * I - p) := by ring
  have hs (t : ℝ) : (t : ℂ) * (-I) + (p - (x : ℂ)) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simpa [add_re, sub_re, mul_re, neg_re, neg_im] using sub_pos.mpr hx
  rw [← intervalIntegral.integral_const_mul]
  have h := integral_div_affine (p - (x : ℂ)) (-I) a b (fun t _ => hs t)
  simp only [harg] at h
  simpa only [div_eq_mul_inv, inv_neg, neg_mul, mul_neg, neg_neg] using h

private lemma log_sub_log_neg_pos {z : ℂ} (hz : 0 < z.im) :
    log z - log (-z) = (Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

private lemma log_sub_log_neg_neg {z : ℂ} (hz : z.im < 0) :
    log z - log (-z) = -(Real.pi : ℂ) * I := by
  apply Complex.ext
  · simp [sub_re, log_re, mul_re, neg_re]
  · simp [sub_im, log_im, mul_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- The rectangle encloses p strictly, and the reciprocal has residue one there. -/
theorem rectBoundaryIntegral_inv_sub {a b c d : ℝ} {p : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d = 2 * (Real.pi : ℂ) * I := by
  have htop : 0 < ((a : ℂ) + d * I - p).im := by
    simpa [add_im, sub_im, mul_im] using sub_pos.mpr hd
  have hbot : ((a : ℂ) + c * I - p).im < 0 := by
    simpa [add_im, sub_im, mul_im] using sub_neg.mpr hc
  unfold rectBoundaryIntegral
  rw [horizontal_inv p a b c hc.ne, horizontal_inv p a b d hd.ne',
    vertical_inv_right p b c d hb, vertical_inv_left p a c d ha]
  calc
    _ = (log ((a : ℂ) + d * I - p) - log (-((a : ℂ) + d * I - p))) -
        (log ((a : ℂ) + c * I - p) - log (-((a : ℂ) + c * I - p))) := by ring
    _ = _ := by rw [log_sub_log_neg_pos htop, log_sub_log_neg_neg hbot]; ring

private lemma integral_decompose {a b : ℝ} {f g : ℂ → ℂ}
    (S : Finset ℂ) (r : ℂ → ℂ) (γ : ℝ → ℂ) (hγ : Continuous γ)
    (hg : ContinuousOn (g ∘ γ) [[a, b]]) (haway : ∀ t ∈ [[a, b]], γ t ∉ S)
    (he : ∀ t ∈ [[a, b]], f (γ t) = g (γ t) + ∑ p ∈ S, r p / (γ t - p)) :
    (∫ t : ℝ in a..b, f (γ t)) =
      (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, r p * (∫ t : ℝ in a..b, (γ t - p)⁻¹) := by
  have hterms (p : ℂ) (hp : p ∈ S) :
      ContinuousOn (fun t : ℝ => r p / (γ t - p)) [[a, b]] := by
    have hnum : ContinuousOn (fun _ : ℝ => r p) [[a, b]] := continuousOn_const
    have hdenom : ContinuousOn (fun t : ℝ => γ t - p) [[a, b]] :=
      (hγ.sub continuous_const).continuousOn
    exact hnum.div hdenom fun t ht => sub_ne_zero.mpr fun htp => haway t ht (htp.symm ▸ hp)
  have hsum : ContinuousOn (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) [[a, b]] :=
    continuousOn_finsetSum S hterms
  calc
    _ = ∫ t : ℝ in a..b, g (γ t) + ∑ p ∈ S, r p / (γ t - p) :=
      intervalIntegral.integral_congr he
    _ = (∫ t : ℝ in a..b, g (γ t)) + ∑ p ∈ S, ∫ t : ℝ in a..b, r p / (γ t - p) := by
      have hgi : IntervalIntegrable (fun t : ℝ => g (γ t)) volume a b := hg.intervalIntegrable
      have hsi : IntervalIntegrable (fun t : ℝ => ∑ p ∈ S, r p / (γ t - p)) volume a b :=
        hsum.intervalIntegrable
      rw [intervalIntegral.integral_add hgi hsi]
      congr 1
      exact intervalIntegral.integral_finsetSum (fun p hp => (hterms p hp).intervalIntegrable)
    _ = _ := by simp_rw [div_eq_mul_inv, intervalIntegral.integral_const_mul]

private lemma rect_sum_combine (S : Finset ℂ) (r bot top right left : ℂ → ℂ) :
    (∑ p ∈ S, r p * bot p) - (∑ p ∈ S, r p * top p) +
      I * (∑ p ∈ S, r p * right p) - I * (∑ p ∈ S, r p * left p) =
    ∑ p ∈ S, r p * (bot p - top p + I * right p - I * left p) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun p _ => by ring

/-- Boundary integration computes the sum of the residues at interior simple
poles if subtracting the principal parts leaves a continuous remainder that
is complex differentiable away from the poles. -/
theorem rectBoundaryIntegral_eq_sum_residues {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (f g : ℂ → ℂ) (S : Finset ℂ) (r : ℂ → ℂ)
    (hpoles : ∀ p ∈ S, a < p.re ∧ p.re < b ∧ c < p.im ∧ p.im < d)
    (hg : ContinuousOn g (Icc a b ×ℂ Icc c d))
    (hgd : ∀ z ∈ (Ioo a b ×ℂ Ioo c d) \ (S : Set ℂ), DifferentiableAt ℂ g z)
    (hfg : EqOn f (fun z => g z + ∑ p ∈ S, r p / (z - p))
      ((Icc a b ×ℂ Icc c d) \ (S : Set ℂ))) :
    rectBoundaryIntegral f a b c d = (2 * (Real.pi : ℂ) * I) * ∑ p ∈ S, r p := by
  have hgc : ContinuousOn g ([[a, b]] ×ℂ [[c, d]]) := by
    simpa only [uIcc_of_le hab, uIcc_of_le hcd] using hg
  have hgd' : ∀ z ∈ (Ioo (min a b) (max a b) ×ℂ Ioo (min c d) (max c d)) \ (S : Set ℂ),
      DifferentiableAt ℂ g z := by
    simpa only [min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd] using hgd
  have hzero : rectBoundaryIntegral g a b c d = 0 := by
    simpa only [rectBoundaryIntegral, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
        g (⟨a, c⟩ : ℂ) (⟨b, d⟩ : ℂ) (S : Set ℂ) S.finite_toSet.countable hgc hgd'
  have edge {u v : ℝ} (γ : ℝ → ℂ) (hγ : Continuous γ)
      (hmem : MapsTo γ [[u, v]] (Icc a b ×ℂ Icc c d))
      (haway : ∀ t ∈ [[u, v]], γ t ∉ S) :=
    integral_decompose S r γ hγ (hg.comp hγ.continuousOn hmem) haway
      (fun t ht => hfg ⟨hmem ht, haway t ht⟩)
  have horizontal (y : ℝ) (hy : y ∈ Icc c d) (hy' : ∀ p ∈ S, y ≠ p.im) :=
    edge (u := a) (v := b) (fun x : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re, uIcc_of_le hab] using ht
        · simpa [add_im, mul_im] using hy)
      (fun t _ hp => (hy' _ hp) (by simp [add_im, mul_im]))
  have vertical (x : ℝ) (hx : x ∈ Icc a b) (hx' : ∀ p ∈ S, x ≠ p.re) :=
    edge (u := c) (v := d) (fun y : ℝ => x + y * I) (by fun_prop)
      (fun t ht => by
        rw [mem_reProdIm]
        constructor
        · simpa [add_re, mul_re] using hx
        · simpa [add_im, mul_im, uIcc_of_le hcd] using ht)
      (fun t _ hp => (hx' _ hp) (by simp [add_re, mul_re]))
  have hdecomp :
      rectBoundaryIntegral f a b c d =
        rectBoundaryIntegral g a b c d +
          ∑ p ∈ S, r p * rectBoundaryIntegral (fun z => (z - p)⁻¹) a b c d := by
    unfold rectBoundaryIntegral
    rw [horizontal c ⟨le_rfl, hcd⟩ (fun p hp => (hpoles p hp).2.2.1.ne),
        horizontal d ⟨hcd, le_rfl⟩ (fun p hp => (hpoles p hp).2.2.2.ne'),
        vertical b ⟨hab, le_rfl⟩ (fun p hp => (hpoles p hp).2.1.ne'),
        vertical a ⟨le_rfl, hab⟩ (fun p hp => (hpoles p hp).1.ne)]
    rw [← rect_sum_combine]
    ring
  rw [hdecomp, hzero, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨ha, hb, hc, hd⟩ := hpoles p hp
  rw [rectBoundaryIntegral_inv_sub ha hb hc hd]
  ring

theorem vertical_integral_eq_of_simplePole {f g : ℂ → ℂ} {a b C A : ℝ} {p r : ℂ}
    (ha : a < p.re) (hb : p.re < b) (hC : 0 ≤ C)
    (hg : ContinuousOn g {z : ℂ | a ≤ z.re ∧ z.re ≤ b})
    (hgd : ∀ z : ℂ, a < z.re → z.re < b → z ≠ p → DifferentiableAt ℂ g z)
    (hfg : ∀ z : ℂ, a ≤ z.re → z.re ≤ b → z ≠ p → f z = g z + r / (z - p))
    (hl : Integrable (fun y : ℝ => f ((a : ℂ) + (y : ℂ) * I)))
    (hr : Integrable (fun y : ℝ => f ((b : ℂ) + (y : ℂ) * I)))
    (hdecay : ∀ x ∈ Icc a b, ∀ y : ℝ, A ≤ |y| →
      ‖f ((x : ℂ) + y * I)‖ ≤ C / (1 + y ^ 2)) :
    (∫ y : ℝ, f ((b : ℂ) + y * I)) =
      (∫ y : ℝ, f ((a : ℂ) + y * I)) + (2 * (Real.pi : ℂ)) * r := by
  classical
  have hab : a ≤ b := (ha.trans hb).le
  let T (n : ℕ) : ℝ := (n : ℝ) + (|A| + |p.im| + 1)
  let B (n : ℕ) : ℂ := ∫ x : ℝ in a..b, f ((x : ℂ) + (-T n : ℝ) * I)
  let U (n : ℕ) : ℂ := ∫ x : ℝ in a..b, f ((x : ℂ) + (T n : ℝ) * I)
  let L (n : ℕ) : ℂ := ∫ y : ℝ in -T n..T n, f ((a : ℂ) + y * I)
  let R (n : ℕ) : ℂ := ∫ y : ℝ in -T n..T n, f ((b : ℂ) + y * I)
  have hT (n : ℕ) : 1 ≤ T n := by
    dsimp [T]
    linarith only [Nat.cast_nonneg (α := ℝ) n, abs_nonneg A, abs_nonneg p.im]
  have ht : Tendsto T atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  have htn : Tendsto (fun n => -T n) atTop atBot := tendsto_neg_atTop_atBot.comp ht
  have hvertL : Tendsto L atTop (𝓝 (∫ y : ℝ, f ((a : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hl htn ht
  have hvertR : Tendsto R atTop (𝓝 (∫ y : ℝ, f ((b : ℂ) + y * I))) :=
    intervalIntegral_tendsto_integral hr htn ht
  have hrect (n : ℕ) : B n - U n + I * R n - I * L n = (2 * (Real.pi : ℂ) * I) * r := by
    have htamb : |p.im| < T n := by
      dsimp [T]
      linarith only [Nat.cast_nonneg (α := ℝ) n, abs_nonneg A]
    obtain ⟨hpi₁, hpi₂⟩ := abs_lt.mp htamb
    have hh := GouContourBase.rectBoundaryIntegral_eq_sum_residues hab
      (neg_le_self (zero_le_one.trans (hT n))) f g {p} (fun _ => r)
      (fun q hq => Finset.mem_singleton.mp hq ▸ ⟨ha, hb, hpi₁, hpi₂⟩)
      (hg.mono (fun z hz => (mem_reProdIm.mp hz).1)) ?_ ?_
    · simpa only [GouContourBase.rectBoundaryIntegral, B, U, R, L, Finset.sum_singleton] using hh
    · intro z hz
      have hzre := (mem_reProdIm.mp hz.1).1
      exact hgd z hzre.1 hzre.2 (by simpa using hz.2)
    · intro z hz
      have hzre := (mem_reProdIm.mp hz.1).1
      simpa only [Finset.sum_singleton] using hfg z hzre.1 hzre.2 (by simpa using hz.2)
  have hside (ε : ℝ) (hε : |ε| = 1) (n : ℕ) :
      ‖∫ x : ℝ in a..b, f ((x : ℂ) + (ε * T n : ℝ) * I)‖ ≤ C * (b - a) / T n := by
    have ht0 : 0 < T n := lt_of_lt_of_le zero_lt_one (hT n)
    have hn' : A ≤ |ε * T n| := by
      rw [abs_mul, hε, one_mul, abs_of_pos ht0]
      dsimp [T]
      linarith only [Nat.cast_nonneg (α := ℝ) n, abs_nonneg p.im, le_abs_self A]
    have hε2 : ε ^ 2 = 1 := by
      nlinarith only [sq_abs ε, show |ε| ^ 2 = 1 by rw [hε]; norm_num]
    have hconst : ∀ x ∈ Set.uIoc a b,
        ‖f ((x : ℂ) + (ε * T n : ℝ) * I)‖ ≤ C / (1 + (T n) ^ 2) := by
      intro x hx
      rw [Set.uIoc_of_le hab] at hx
      convert hdecay x ⟨hx.1.le, hx.2⟩ (ε * T n) hn' using 2
      rw [mul_pow, hε2, one_mul]
    have hf := intervalIntegral.norm_integral_le_of_norm_le_const hconst
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hf
    apply hf.trans
    rw [div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (mul_nonneg hC (sub_nonneg.mpr hab)) ht0
    nlinarith only [hT n, sq_nonneg (T n - 1)]
  have hbound : Tendsto (fun n : ℕ => C * (b - a) / T n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp ht).const_mul (C * (b - a))
  have hbot : Tendsto B atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
    simpa only [B, neg_one_mul] using hside (-1) (by norm_num) n
  have htop : Tendsto U atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hbound
    simpa only [U, one_mul] using hside 1 (by norm_num) n
  have hlim := ((hbot.sub htop).add (hvertR.const_mul I)).sub (hvertL.const_mul I)
  have h0 := tendsto_nhds_unique hlim
    (show Tendsto (fun n : ℕ => B n - U n + I * R n - I * L n) atTop
      (𝓝 ((2 * (Real.pi : ℂ) * I) * r)) by
        simp only [hrect]
        exact tendsto_const_nhds)
  apply mul_left_cancel₀ Complex.I_ne_zero
  simp only [sub_zero, zero_add] at h0
  rw [mul_add]
  linear_combination h0

end
end GouContourBase
