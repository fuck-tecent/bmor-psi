import Conjectures.Goldbach.Ogp01Maass.Part1Core

noncomputable section
namespace MaassReduction.Rankin
open scoped Topology ContDiff
open MeasureTheory Filter Set Complex

-- Mellin inversion and contour lemmas adapted from
-- Conjectures.Goldbach.LiLiuHypothesisSRefutation, by Leiming Fu,
-- subfish-zhou and contributors to conditional-goldbach-lean.
def line (x t : ℝ) : ℂ := (x : ℂ) + t * I

def verticalMellin (σ : ℝ) (f : ℂ → ℂ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ * ∫ t : ℝ, f (line σ t)

def mellinD (f : ℝ → ℝ) (u : ℝ) : ℝ := f u - u * deriv f u

lemma verticalMellin_eq_of_horizontal_tendsto (f : ℂ → ℂ) (a b : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun t : ℝ => f (line a t)))
    (hb : Integrable (fun t : ℝ => f (line b t)))
    (hbot : Tendsto (fun T : ℝ => ∫ x in a..b, f (line x (-T))) atTop (𝓝 0))
    (htop : Tendsto (fun T : ℝ => ∫ x in a..b, f (line x T)) atTop (𝓝 0)) :
    verticalMellin a f = verticalMellin b f := by
  have hrect (T : ℝ) :
      (∫ x in a..b, f (line x (-T))) - (∫ x in a..b, f (line x T)) +
        I * (∫ y in -T..T, f (line b y)) - I * (∫ y in -T..T, f (line a y)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      f (line a (-T)) (line b T) (by
        intro z hz
        apply (hd z ?_).differentiableWithinAt
        simpa only [line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
          mul_zero, zero_mul, sub_self, add_zero, uIcc_of_le hab, mem_preimage] using hz.1)
    simpa only [line, add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
      mul_zero, zero_mul, sub_self, add_zero, add_im, mul_im, mul_one, zero_add,
      smul_eq_mul] using h
  have hla := intervalIntegral_tendsto_integral ha tendsto_neg_atTop_atBot tendsto_id
  have hlb := intervalIntegral_tendsto_integral hb tendsto_neg_atTop_atBot tendsto_id
  have hh := ((hbot.sub htop).add (hlb.const_mul I)).sub (hla.const_mul I)
  have heq : (0 : ℂ) - 0 + I * (∫ y : ℝ, f (line b y)) -
      I * (∫ y : ℝ, f (line a y)) = 0 := by
    apply tendsto_nhds_unique hh
    simpa only [id_eq, hrect] using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℂ)) atTop (𝓝 0))
  have hi : (∫ y : ℝ, f (line b y)) = ∫ y : ℝ, f (line a y) := by
    apply (mul_left_cancel₀ I_ne_zero)
    simpa only [sub_self, zero_add, sub_eq_zero] using heq
  unfold verticalMellin
  rw [hi]

lemma horizontal_tendsto_of_uniform_decay (f : ℂ → ℂ) (a b C : ℝ) (hab : a ≤ b)
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    Tendsto (fun T : ℝ => ∫ x in a..b, f (line x T)) atTop (𝓝 0) ∧
    Tendsto (fun T : ℝ => ∫ x in a..b, f (line x (-T))) atTop (𝓝 0) := by
  have hmajor : Tendsto (fun T : ℝ => C * (1 + T)⁻¹ ^ 2 * |b - a|) atTop (𝓝 0) := by
    have hzero : Tendsto (fun T : ℝ => (1 + T)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
    simpa using ((hzero.pow 2).const_mul C).mul_const |b - a|
  constructor
  · apply squeeze_zero_norm' _ hmajor
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa only [abs_of_nonneg hT] using hbound x ⟨hx.1.le, hx.2⟩ T
  · apply squeeze_zero_norm' _ hmajor
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hab] at hx
    simpa only [abs_neg, abs_of_nonneg hT] using hbound x ⟨hx.1.le, hx.2⟩ (-T)

lemma verticalMellin_eq_of_uniform_decay (f : ℂ → ℂ) (a b C : ℝ) (hab : a ≤ b)
    (hd : ∀ z : ℂ, z.re ∈ Icc a b → DifferentiableAt ℂ f z)
    (ha : Integrable (fun t : ℝ => f (line a t)))
    (hb : Integrable (fun t : ℝ => f (line b t)))
    (hbound : ∀ x ∈ Icc a b, ∀ t : ℝ, ‖f (line x t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    verticalMellin a f = verticalMellin b f := by
  obtain ⟨htop, hbot⟩ := horizontal_tendsto_of_uniform_decay f a b C hab hbound
  exact verticalMellin_eq_of_horizontal_tendsto f a b hab hd ha hb hbot htop

lemma integrable_of_uniform_vertical_decay (f : ℂ → ℂ) (σ C : ℝ)
    (hc : Continuous (fun t : ℝ => f (line σ t)))
    (hbound : ∀ t : ℝ, ‖f (line σ t)‖ ≤ C * (1 + |t|)⁻¹ ^ 2) :
    Integrable (fun t : ℝ => f (line σ t)) := by
  have hint : Integrable (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) := by
    have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
    convert h using 1
    ext t
    rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]
  exact (hint.const_mul C).mono' hc.aestronglyMeasurable (Eventually.of_forall hbound)

lemma compact_mellin_regular (f : ℝ → ℝ) (hf : Continuous f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (s : ℂ) (hs : 0 < s.re) :
    MellinConvergent (fun y => (f y : ℂ)) s ∧
    DifferentiableAt ℂ (mellin (fun y => (f y : ℂ))) s := by
  have hc : Continuous (fun y => (f y : ℂ)) := Complex.continuous_ofReal.comp hf
  have htop : (fun y => (f y : ℂ)) =ᶠ[atTop] 0 := by
    filter_upwards [eventually_gt_atTop B] with y hy
    have hz : f y = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hsupp hn).2) hy
    simp [hz]
  have hbot : (fun y => (f y : ℂ)) =O[𝓝[>] (0 : ℝ)] (fun y : ℝ => y ^ (-(0 : ℝ))) := by
    simpa using (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).isBigO_one ℝ
  have hloc := (hc.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ioi (0 : ℝ))
  exact ⟨mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0) hloc
      (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith) hbot hs,
    mellin_differentiableAt_of_isBigO_rpow (a := s.re + 1) (b := 0) hloc
      (htop.trans_isBigO (Asymptotics.isBigO_zero _ _)) (by linarith) hbot hs⟩

lemma mellinD_support_Icc {f : ℝ → ℝ} {A B : ℝ}
    (hs : Function.support f ⊆ Icc A B) : Function.support (mellinD f) ⊆ Icc A B := by
  have ht : tsupport f ⊆ Icc A B := closure_minimal hs isClosed_Icc
  intro x hx
  by_contra hout
  have hz : f x = 0 := by by_contra hn; exact hout (hs hn)
  have hdz : deriv f x = 0 := by by_contra hn; exact hout (ht (support_deriv_subset hn))
  exact hx (by simp [mellinD, hz, hdz])

lemma compact_mellin_uniform_bound (f : ℝ → ℝ) (hf : Continuous f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (lo hi : ℝ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Icc lo hi →
      ‖mellin (fun u => (f u : ℂ)) s‖ ≤ C := by
  let L : ℝ → ℝ := fun u => ‖(u : ℂ) ^ ((lo : ℂ) - 1) * (f u : ℂ)‖
  let H : ℝ → ℝ := fun u => ‖(u : ℂ) ^ ((hi : ℂ) - 1) * (f u : ℂ)‖
  have hL : IntegrableOn L (Ioi 0) := (compact_mellin_regular f hf A B hsupp lo hlo).1.norm
  have hH : IntegrableOn H (Ioi 0) := (compact_mellin_regular f hf A B hsupp hi (hlo.trans_le hlohi)).1.norm
  let C := ∫ u in Ioi (0 : ℝ), L u + H u
  have hC : 0 ≤ C := integral_nonneg (fun u => add_nonneg (norm_nonneg _) (norm_nonneg _))
  refine ⟨C + 1, by positivity, fun s hs => ?_⟩
  apply le_trans _ (by linarith : C ≤ C + 1)
  unfold mellin
  simp only [smul_eq_mul]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (compact_mellin_regular f hf A B hsupp s (hlo.trans_le hs.1)).1.norm (hL.add hH)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  dsimp [L, H]
  simp only [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, ofReal_re, one_re]
  by_cases hu1 : u ≤ 1
  · have hp := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_ge hu hu1 (sub_le_sub_right hs.1 1)) (norm_nonneg (f u : ℂ))
    exact hp.trans (le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)))
  · have hp := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hu1) (sub_le_sub_right hs.2 1)) (norm_nonneg (f u : ℂ))
    exact hp.trans (le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg hu.le _) (norm_nonneg _)))

lemma mellinD_contDiff_finite (n : ℕ) {f : ℝ → ℝ} (hf : ContDiff ℝ (n+1) f) :
    ContDiff ℝ n (mellinD f) := by
  have hg : ContDiff ℝ n (deriv f) := hf.deriv'
  exact (hf.of_le (by exact_mod_cast (Nat.le_succ n))).sub (contDiff_id.mul hg)

lemma mellinD_iterate_regular_finite (n k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ (n+k) f)
    (A B : ℝ) (hsupp : Function.support f ⊆ Icc A B) :
    ContDiff ℝ n (mellinD^[k] f) ∧ Function.support (mellinD^[k] f) ⊆ Icc A B := by
  induction k generalizing f with
  | zero => simpa using And.intro hf hsupp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih
    · apply mellinD_contDiff_finite (n+k)
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hf
    · exact mellinD_support_Icc hsupp

lemma mellinD_transform_finite (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (s : ℂ) (hs : 0 < s.re) :
    mellin (fun u => (mellinD f u : ℂ)) s = (1 + s) * mellin (fun u => (f u : ℂ)) s := by
  let F : ℝ → ℂ := fun u => (u : ℂ) ^ (s - 1) * (f u : ℂ)
  let G : ℝ → ℂ := fun u => (u : ℂ) ^ s * ((deriv f u : ℝ) : ℂ)
  have hdf : ContDiff ℝ 0 (deriv f) := hf.deriv'
  have hdfs : Function.support (deriv f) ⊆ Icc A B :=
    support_deriv_subset.trans (closure_minimal hsupp isClosed_Icc)
  have hF : IntegrableOn F (Ioi 0) := (compact_mellin_regular f hf.continuous A B hsupp s hs).1
  have hG : IntegrableOn G (Ioi 0) := by
    have h := (compact_mellin_regular (deriv f) hdf.continuous A B hdfs (s + 1) (by simpa using hs.trans (lt_add_one s.re))).1
    simpa only [MellinConvergent, add_sub_cancel_right, smul_eq_mul, G] using h
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hFTC : (∫ u in Ioi (0 : ℝ), s * F u + G u) = 0 := by
    have hd (u : ℝ) (hu : u ∈ Ioi (0 : ℝ)) :
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ s * (f u : ℂ)) (s * F u + G u) u := by
      have hcp := hasDerivAt_ofReal_cpow_const (ne_of_gt hu) hs0
      convert hcp.mul ((hf.differentiable (by norm_num) u).hasDerivAt.ofReal_comp) using 1
      dsimp [F, G]
      ring
    have hc : ContinuousWithinAt (fun u : ℝ => (u : ℂ) ^ s * (f u : ℂ)) (Ici 0) 0 :=
      ((Complex.continuousAt_ofReal_cpow_const 0 s (Or.inl hs)).mul
        (Complex.continuous_ofReal.continuousAt.comp hf.continuous.continuousAt)).continuousWithinAt
    have htop : Tendsto (fun u : ℝ => (u : ℂ) ^ s * (f u : ℂ)) atTop (𝓝 0) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop B] with u hu
      have hz : f u = 0 := by
        by_contra hn
        exact (not_lt_of_ge (hsupp hn).2) hu
      simp [hz]
    have heq := integral_Ioi_of_hasDerivAt_of_tendsto hc hd ((hF.const_mul s).add hG) htop
    simpa only [ofReal_zero, zero_cpow hs0, zero_mul, sub_self] using heq
  rw [integral_add (hF.const_mul s) hG, integral_const_mul] at hFTC
  have heq : (∫ u in Ioi (0 : ℝ), (u : ℂ) ^ (s - 1) * (mellinD f u : ℂ)) =
      ∫ u in Ioi (0 : ℝ), F u - G u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
    have hp : (u : ℂ) ^ (s - 1) * u = (u : ℂ) ^ s := by
      calc
        _ = (u : ℂ) ^ (s - 1) * (u : ℂ) ^ (1 : ℂ) := by rw [cpow_one]
        _ = (u : ℂ) ^ ((s - 1) + 1) := (cpow_add _ _ hu0).symm
        _ = _ := by rw [sub_add_cancel]
    dsimp [F, G, mellinD]
    push_cast
    rw [mul_sub, ← mul_assoc, hp]
  unfold mellin
  simp only [smul_eq_mul]
  rw [heq, integral_sub hF hG]
  change (∫ u in Ioi (0 : ℝ), F u) - (∫ u in Ioi (0 : ℝ), G u) =
    (1 + s) * ∫ u in Ioi (0 : ℝ), F u
  linear_combination -hFTC

lemma mellinD_iterate_transform_finite (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ k f)
    (A B : ℝ) (hsupp : Function.support f ⊆ Icc A B) (s : ℂ) (hs : 0 < s.re) :
    mellin (fun u => (mellinD^[k] f u : ℂ)) s = (1+s)^k*mellin (fun u => (f u : ℂ)) s := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := mellinD_iterate_regular_finite 1 k f (by simpa only [Nat.cast_add,Nat.cast_one,add_comm] using hf) A B hsupp
    rw [Function.iterate_succ_apply',mellinD_transform_finite _ hk.1 A B hk.2 s hs,
      ih (hf.of_le (by exact_mod_cast Nat.le_succ k)),pow_succ]
    ring

lemma compact_mellin_finite_decay (k : ℕ) (f : ℝ → ℝ) (hf : ContDiff ℝ k f)
    (A B : ℝ) (hsupp : Function.support f ⊆ Icc A B)
    (lo hi : ℝ) (hlo : 0 < lo) (hlohi : lo ≤ hi) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re ∈ Icc lo hi →
      ‖mellin (fun u => (f u : ℂ)) s‖ ≤ C * (1 + |s.im|)⁻¹ ^ k := by
  obtain ⟨C₀, hC₀, hzero⟩ := compact_mellin_uniform_bound f hf.continuous A B hsupp lo hi hlo hlohi
  obtain ⟨Ck, hCk, hk⟩ := compact_mellin_uniform_bound (mellinD^[k] f)
    (mellinD_iterate_regular_finite 0 k f (by simpa using hf) A B hsupp).1.continuous A B
    (mellinD_iterate_regular_finite 0 k f (by simpa using hf) A B hsupp).2 lo hi hlo hlohi
  refine ⟨2 ^ k * (C₀ + Ck), by positivity, fun s hsl => ?_⟩
  have hnorm := hk s hsl
  rw [mellinD_iterate_transform_finite k f hf A B hsupp s (hlo.trans_le hsl.1), norm_mul, norm_pow] at hnorm
  have him : |s.im| ≤ ‖1 + s‖ := by simpa only [add_im, one_im, zero_add] using Complex.abs_im_le_norm (1 + s)
  have hpower : |s.im| ^ k * ‖mellin (fun u => (f u : ℂ)) s‖ ≤ Ck :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) him k) (norm_nonneg _)).trans hnorm
  have hden : 0 < (1 + |s.im|) ^ k := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hden]
  by_cases hsmall : |s.im| ≤ 1
  · have hpow : (1 + |s.im|) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc
      _ ≤ C₀ * (2 : ℝ) ^ k := mul_le_mul (hzero s hsl) hpow (by positivity) hC₀.le
      _ ≤ _ := by nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) ^ k by positivity) hCk.le]
  · have hlarge : 1 < |s.im| := lt_of_not_ge hsmall
    have hpow : (1 + |s.im|) ^ k ≤ (2 * |s.im|) ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    calc
      _ ≤ ‖mellin (fun u => (f u : ℂ)) s‖ * (2 * |s.im|) ^ k :=
        mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (2 : ℝ) ^ k * (|s.im| ^ k * ‖mellin (fun u => (f u : ℂ)) s‖) := by rw [mul_pow]; ring
      _ ≤ (2 : ℝ) ^ k * Ck := mul_le_mul_of_nonneg_left hpower (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

lemma compact_mellin_finite_verticalIntegrable (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (σ : ℝ) (hσ : 0 < σ) :
    VerticalIntegrable (mellin (fun u => (f u : ℂ))) σ := by
  obtain ⟨C, _, hC⟩ := compact_mellin_finite_decay 2 f hf A B hsupp σ σ hσ le_rfl
  apply integrable_of_uniform_vertical_decay _ σ C
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply (compact_mellin_regular f hf.continuous A B hsupp (line σ t)
      (by simpa [line] using hσ)).2.continuousAt.comp
    unfold line
    fun_prop
  · intro t
    simpa [line] using hC (line σ t) (by simp [line])

lemma compact_mellin_finite_inversion (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (σ : ℝ) (hσ : 0 < σ) (u : ℝ) (hu : 0 < u) :
    (f u : ℂ) = verticalMellin σ (fun s => mellin (fun y => (f y : ℂ)) s * (u : ℂ) ^ (-s)) := by
  have h := mellinInv_mellin_eq σ (fun u => (f u : ℂ)) hu
    (compact_mellin_regular f hf.continuous A B hsupp σ hσ).1
    (compact_mellin_finite_verticalIntegrable f hf A B hsupp σ hσ)
    (Complex.continuous_ofReal.continuousAt.comp hf.continuous.continuousAt)
  rw [← h]
  unfold mellinInv verticalMellin
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat, one_div, Complex.ofReal_inv]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall (fun t => mul_comm _ _)

lemma compact_mellin_finite_inversion_integrable (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (A B : ℝ)
    (hsupp : Function.support f ⊆ Icc A B) (σ : ℝ) (hσ : 0 < σ) (u : ℝ) (hu : 0 < u) :
    Integrable (fun t : ℝ => mellin (fun y => (f y : ℂ)) (line σ t) * (u : ℂ) ^ (-line σ t)) := by
  have hpow : Continuous (fun t : ℝ => (u : ℂ) ^ (-line σ t)) := by
    apply Continuous.const_cpow
    · unfold line
      fun_prop
    · exact Or.inl (Complex.ofReal_ne_zero.mpr hu.ne')
  have hb : ∀ᵐ t : ℝ, ‖(u : ℂ) ^ (-line σ t)‖ ≤ Real.rpow u (-σ) := by
    filter_upwards [] with t
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
    simp [line]
  simpa only [line, mul_comm] using
    (compact_mellin_finite_verticalIntegrable f hf A B hsupp σ hσ).bdd_mul hpow.aestronglyMeasurable hb

theorem finite_mellin_inversion_hasSum {ι : Type*} [Countable ι]
    (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) (l r : ℝ) (hsupp : Function.support f ⊆ Icc l r) (σ : ℝ) (hσ : 0 < σ) (u : ι → ℝ) (b : ι → ℂ)
    (hu : ∀ i, 0 < u i)
    (hb : Summable (fun i => ‖b i‖ * Real.rpow (u i) (-σ))) :
    HasSum (fun i => b i * (f (u i) : ℂ))
      (verticalMellin σ (fun s => ∑' i, b i * mellin (fun u => (f u:ℂ)) s * (u i : ℂ) ^ (-s))) := by
  let F : ι → ℝ → ℂ := fun i t =>
    b i * mellin (fun u => (f u:ℂ)) (line σ t) * (u i : ℂ) ^ (-line σ t)
  let B : ι → ℝ → ℝ := fun i t =>
    (‖b i‖ * Real.rpow (u i) (-σ)) * ‖mellin (fun u => (f u:ℂ)) (line σ t)‖
  have hint (i : ι) : Integrable (F i) := by
    simpa only [F, mul_assoc] using
      (compact_mellin_finite_inversion_integrable f hf l r hsupp σ hσ (u i) (hu i)).const_mul (b i)
  have heq (i : ι) (t : ℝ) : ‖F i t‖ = B i t := by
    simp only [F, B, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hu i)]
    simp only [line, neg_re, add_re, ofReal_re, mul_re, ofReal_im,
      I_re, I_im, mul_zero, zero_mul, sub_self, add_zero]
    rw [Real.rpow_eq_pow]
    ring
  have hBi : Integrable (fun t => ∑' i, B i t) := by
    simp only [B, tsum_mul_right]
    exact (compact_mellin_finite_verticalIntegrable f hf l r hsupp σ hσ).norm.const_mul _
  have h := hasSum_integral_of_dominated_convergence B
    (fun i => (hint i).aestronglyMeasurable)
    (fun i => Eventually.of_forall (fun t => (heq i t).le))
    (Eventually.of_forall (fun t => hb.mul_right _)) hBi
    (Eventually.of_forall (fun t =>
      (Summable.of_norm (by simpa only [heq] using hb.mul_right ‖mellin (fun u => (f u:ℂ)) (line σ t)‖)).hasSum))
  have hscaled := h.mul_left ((2 * (Real.pi : ℂ))⁻¹)
  convert hscaled using 1
  · ext i
    rw [compact_mellin_finite_inversion f hf l r hsupp σ hσ (u i) (hu i)]
    simp only [verticalMellin, F, mul_assoc, integral_const_mul]
    ring
  · rfl

end MaassReduction.Rankin
end

noncomputable section
namespace MaassReduction.Rankin
open scoped ContDiff Topology
open MeasureTheory Filter Finset

-- The Mellin transform uses only positive arguments. Extend smoothly across
-- zero for integration by parts. The restriction to the half-line vanishes at two.
def cut (x : ℝ) := Real.smoothTransition (x+1) * Real.smoothTransition (2-x)

lemma cut_smooth (k : ℕ) : ContDiff ℝ k cut :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma cut_pos (x : ℝ) : 0 ≤ cut x :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

lemma cut_one {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : cut x = 1 := by
  unfold cut
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 1),
    Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 - x),one_mul]

lemma cut_zero {x : ℝ} (hx : 2 ≤ x) : cut x = 0 := by
  simp [cut, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hx)]

lemma cut_support : Function.support cut ⊆ Set.Icc (-1) 2 := by
  intro x hx
  constructor
  · by_contra! h
    exact hx (by simp [cut,Real.smoothTransition.zero_of_nonpos (by linarith : x+1 ≤ 0)])
  · by_contra! h
    exact hx (cut_zero h.le)

lemma icc_sum (g : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ Icc 1 k, g n = ∑ n ∈ range k, g (n+1) := by
  rw [show Icc 1 k = Ico 1 (k+1) by ext; simp, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel,add_comm 1]

def mass : ℝ := ∫ x in (0:ℝ)..2, cut x
lemma mass_nonneg : 0 ≤ mass :=
  intervalIntegral.integral_nonneg (by norm_num) (fun x _ => cut_pos x)

lemma cut_sum {X : ℝ} (hX : 0 < X) :
    |(∑ n ∈ Icc 1 ⌊2*X⌋₊, cut (n/X)) - mass * X| ≤ 1 := by
  let k := ⌊2*X⌋₊
  let g := fun x : ℝ => cut (x/X)
  have hk : 2 ≤ ((k+1:ℕ):ℝ)/X := by
    rw [le_div_iff₀ hX,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hz : g (k+1:ℕ) = 0 := cut_zero hk
  have ha : AntitoneOn g (Set.Icc 0 (0+((k+1:ℕ):ℝ))) := by
    intro x hx y hy h
    dsimp [g, cut]
    rw [Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg hx.1 hX.le)),
      Real.smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg hy.1 hX.le)),
      one_mul,one_mul]
    exact Real.smoothTransition.monotone (sub_le_sub_left (div_le_div_of_nonneg_right h hX.le) _)
  have hi : (∫ x in (0:ℝ)..0+((k+1:ℕ):ℝ), g x) = mass * X := by
    simp only [g, zero_add, intervalIntegral.integral_comp_div cut hX.ne',zero_div,smul_eq_mul]
    rw [mul_comm, mass]
    congr 1
    have ht : (∫ x in (2:ℝ)..((k+1:ℕ):ℝ)/X, cut x) = 0 := by
      rw [intervalIntegral.integral_of_le hk]
      exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => cut_zero hx.1.le)
    have hc := (cut_smooth 0).continuous
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 2)
      (hc.intervalIntegrable 2 _),ht,add_zero]
  have hu := ha.sum_le_integral
  have hl := ha.integral_le_sum
  rw [hi,sum_range_succ] at hu
  rw [hi,sum_range_succ'] at hl
  have h0 : g 0 = 1 := by simp [g,cut_one]
  simp only [zero_add,Nat.cast_zero,hz,h0,add_zero] at hu hl
  rw [show Icc 1 k = Ico 1 (k+1) by ext; simp, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel,add_comm 1]
  change |(∑ i ∈ range k, g (i+1:ℕ)) - mass * X| ≤ 1
  rw [abs_le]
  constructor <;> linarith

def transform := mellin (fun x => (cut x : ℂ))

lemma inversion (b : ℕ → ℂ) (hs : LSeriesSummable b 2) {X : ℝ} (hX : 0 < X) :
    ∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (cut (n/X) : ℂ) =
      verticalMellin 2 (fun s => transform s * (X:ℂ)^s * LSeries b s) := by
  let u := fun n : ℕ => ((n+1:ℕ):ℝ) / X
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have hn : Summable (fun n => ‖b (n+1)‖ * Real.rpow (u n) (-2)) := by
    have h : Summable (LSeries.term b 2) := hs
    refine (((summable_nat_add_iff 1).mpr h.norm).mul_right (X^(2:ℝ))).congr fun n => ?_
    simp only [u,LSeries.norm_term_eq, Nat.succ_ne_zero, ↓reduceIte, Complex.re_ofNat,
      Real.rpow_eq_pow, Real.rpow_neg (by positivity : 0 ≤ ((n+1:ℕ):ℝ) / X),
      Real.div_rpow (by positivity : 0 ≤ ((n+1:ℕ):ℝ)) hX.le,inv_div]
    ring
  have hv := finite_mellin_inversion_hasSum cut (cut_smooth 2) (-1) 2 cut_support 2
    (by norm_num) u (fun n => b (n+1)) hu hn
  rw [icc_sum, ← tsum_eq_sum (L := SummationFilter.unconditional ℕ) (f := fun n => b (n+1) * (cut (u n) : ℂ))
    (s := range ⌊2*X⌋₊) (by
      intro n hn
      have hh : 2 ≤ u n := by
        rw [show u n = _ from rfl, le_div_iff₀ hX, Nat.cast_add,Nat.cast_one]
        exact (Nat.lt_floor_add_one (2*X)).le.trans (by gcongr; simpa using hn)
      simp [cut_zero hh]), hv.tsum_eq]
  unfold verticalMellin
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  let s := line 2 t
  have hs' : Summable (LSeries.term b s) := by
    apply Summable.of_norm
    have h : Summable (LSeries.term b 2) := hs
    exact h.norm.congr (fun n => by simp [LSeries.norm_term_eq,s,line])
  change (∑' n, b (n+1) * transform s * (u n : ℂ)^(-s)) = transform s * (X:ℂ)^s * ∑' n, LSeries.term b s n
  rw [hs'.tsum_eq_zero_add,LSeries.term_zero,zero_add,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
  dsimp only [u, transform]
  rw [Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg (by positivity) hX.le,
    Complex.ofReal_natCast,Complex.cpow_neg,Complex.cpow_neg,div_inv_eq_mul]
  ring

def decay (t : ℝ) := (1 + |t|)⁻¹ ^ 2
lemma int_decay : Integrable decay := by
  have h := integrable_one_add_norm (E := ℝ) (μ := volume) (r := 2) (by simp)
  convert h using 1
  ext t
  unfold decay
  rw [Real.norm_eq_abs, Real.rpow_neg (by positivity), Real.rpow_two, inv_pow]

-- Regularize by subtracting the zeta series with the same residue.
def Regular (b : ℕ → ℂ) (C : ℝ) (k : ℕ) : Prop :=
  ∃ F : ℂ → ℂ, (∀ s : ℂ, 1 < s.re → F s = LSeries b s) ∧
    (∀ s : ℂ, 3/4 ≤ s.re → s.re ≤ 2 → DifferentiableAt ℂ F s) ∧
    ∀ s : ℂ, 3/4 ≤ s.re → s.re ≤ 2 → ‖F s‖ ≤ C * (1 + |s.im|)^k

set_option maxHeartbeats 800000 in
lemma shift (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : ℕ → ℂ) (C : ℝ), 0 < C → LSeriesSummable b 2 →
      Regular b C k → ∀ X : ℝ, 1 ≤ X →
      ‖∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (cut (n/X) : ℂ)‖ ≤ K * C * X^(3/4:ℝ) := by
  obtain ⟨M,hM,hm⟩ := compact_mellin_finite_decay (k+2) cut (cut_smooth _) (-1) 2
    cut_support (3/4) 2 (by norm_num) (by norm_num)
  let c := (2 * (Real.pi : ℂ))⁻¹
  let T := ∫ t, decay t
  have hT : 0 ≤ T := integral_nonneg (fun t => sq_nonneg _)
  refine ⟨‖c‖ * M * T + 1,by positivity,?_⟩
  rintro b C hC hb ⟨F,hF,hd,hbnd⟩ X hX
  have hX' : 0 < X := zero_lt_one.trans_le hX
  let G := fun s : ℂ => transform s * (X:ℂ)^s * F s
  have hg (s : ℂ) (hs : s.re ∈ Set.Icc (3/4:ℝ) 2) : DifferentiableAt ℂ G s := by
    have h := (compact_mellin_regular cut (cut_smooth 0).continuous (-1) 2
      cut_support s (by linarith [hs.1])).2
    exact (h.mul (differentiableAt_id.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hX'.ne')))).mul (hd s hs.1 hs.2)
  have bound (x : ℝ) (hx : x ∈ Set.Icc (3/4:ℝ) 2) (t : ℝ) :
      ‖G (line x t)‖ ≤ M * C * X^x * decay t := by
    have ha := hm (line x t) (by simpa [line] using hx)
    have hf := hbnd (line x t) (by simpa [line] using hx.1) (by simpa [line] using hx.2)
    have ht : (line x t).im = t := by simp [line]
    rw [ht] at ha hf
    unfold G transform
    rw [norm_mul,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hX',
      show (line x t).re = x by simp [line]]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hf
      (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold decay
    rw [pow_add,inv_pow]
    have ht0 : 0 < 1 + |t| := by positivity
    field_simp
  have hi (x : ℝ) (hx : x ∈ Set.Icc (3/4:ℝ) 2) : Integrable (fun t => G (line x t)) := by
    apply integrable_of_uniform_vertical_decay G x (M*C*X^x) _ (bound x hx)
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (hg _ (by simpa [line] using hx : (line x t).re ∈ Set.Icc (3/4:ℝ) 2)).continuousAt.comp
      (by unfold line; fun_prop : ContinuousAt (line x) t)
  have hl : (3/4:ℝ) ∈ Set.Icc (3/4:ℝ) 2 := by constructor <;> norm_num
  have hr : (2:ℝ) ∈ Set.Icc (3/4:ℝ) 2 := by constructor <;> norm_num
  have he := verticalMellin_eq_of_uniform_decay G (3/4) 2 (M*C*X^(2:ℝ)) (by norm_num)
    hg (hi _ hl) (hi _ hr) (fun x hx t => (bound x hx t).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX hx.2) (by positivity)) (sq_nonneg _)))
  have hv : (∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (cut (n/X) : ℂ)) = verticalMellin 2 G := by
    rw [inversion b hb hX']
    unfold verticalMellin
    congr 1
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp only [G,hF (line 2 t) (by norm_num [line])])
  rw [hv,← he,verticalMellin,norm_mul]
  have hint := (norm_integral_le_integral_norm (fun t => G (line (3/4) t))).trans
    (integral_mono (hi _ hl).norm (int_decay.const_mul (M*C*X^(3/4:ℝ))) (bound _ hl))
  rw [integral_const_mul] at hint
  refine (mul_le_mul_of_nonneg_left hint (norm_nonneg c)).trans ?_
  change ‖c‖ * (M*C*X^(3/4:ℝ)*T) ≤ _
  nlinarith only [show 0 ≤ C * X^(3/4:ℝ) by positivity]

end MaassReduction.Rankin
end

open Finset Filter
noncomputable section
namespace MaassReduction

def hit (h : ℤ) (n p : ℕ) : ℝ := if (p:ℤ) ∣ (n:ℤ) + h then 1 else 0

def localSeries (a : ℕ → ℂ) (p : ℕ) : ℝ :=
  ∑' j : ℕ, ‖a (p^j)‖^2 / (p:ℝ)^j

def density (a : ℕ → ℂ) (p : ℕ) : ℝ := 1 / (((p:ℝ)-1) * localSeries a p)

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

private lemma local_term (H : LocalBounds a) {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ‖a (p^(j+1))‖^2 / (p:ℝ)^(j+1) ≤
      ((j:ℝ)+2)^2 * ((2:ℝ)^(-(1/2:ℝ)))^j / (p:ℝ)^(1/2:ℝ) := by
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₁ : (1:ℝ) ≤ p := by linarith
  have hp₀ : (0:ℝ) < p := by linarith
  have hb := H.bound (p^(j+1)) (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))
  rw [Nat.divisors_prime_pow hp, card_map, card_range, Nat.cast_pow] at hb
  push_cast at hb
  rw [show (j:ℝ)+1+1 = j+2 by ring, ← Real.rpow_natCast_mul hp₀.le,
    mul_comm ((↑(j+1:ℕ)):ℝ), Real.rpow_mul_natCast hp₀.le] at hb
  have hs : ((p:ℝ)^(7/64:ℝ))^2 / p ≤ (p:ℝ)^(-(1/2:ℝ)) := by
    rw [← Real.rpow_mul_natCast hp₀.le, ← Real.rpow_sub_one hp₀.ne']
    exact Real.rpow_le_rpow_of_exponent_le hp₁ (by norm_num)
  have ht := Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ) < 2) hp₂
    (by norm_num : -(1/2:ℝ) ≤ 0)
  calc
    _ ≤ (((j:ℝ)+2) * ((p:ℝ)^(7/64:ℝ))^(j+1))^2 / (p:ℝ)^(j+1) := by gcongr
    _ = ((j:ℝ)+2)^2 * (((p:ℝ)^(7/64:ℝ))^2 / p)^(j+1) := by
      rw [mul_pow, div_pow, ← pow_mul, mul_comm (j+1) 2, pow_mul, mul_div_assoc]
    _ ≤ ((j:ℝ)+2)^2 * ((p:ℝ)^(-(1/2:ℝ)))^(j+1) := by gcongr
    _ = ((j:ℝ)+2)^2 * ((p:ℝ)^(-(1/2:ℝ)))^j / (p:ℝ)^(1/2:ℝ) := by
      rw [pow_succ _ j, ← mul_assoc, Real.rpow_neg hp₀.le, ← div_eq_mul_inv]
    _ ≤ _ := by gcongr

set_option maxHeartbeats 800000 in
private lemma local_majorant (H : LocalBounds a) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : ℕ, p.Prime →
      1 ≤ localSeries a p ∧ localSeries a p ≤ 1 + K / (p:ℝ)^(1/2:ℝ) := by
  let r := (2:ℝ)^(-(1/2:ℝ))
  let b (j : ℕ) := ((j:ℝ)+2)^2 * r^j
  have hr : 0 < r := by unfold r; positivity
  have hr' : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hb : Summable b := by
    have hs := ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^2 * r^n) 2).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr')).div_const (r^2)
    refine hs.congr fun j => ?_
    unfold b
    rw [Nat.cast_add, Nat.cast_ofNat, pow_add]
    field_simp
  refine ⟨∑' j, b j, tsum_nonneg (fun j => by unfold b; positivity), ?_⟩
  intro p hp
  let t (j : ℕ) := ‖a (p^j)‖^2 / (p:ℝ)^j
  have hn (j : ℕ) : 0 ≤ t j := by unfold t; positivity
  have hd := hb.div_const ((p:ℝ)^(1/2:ℝ))
  have hs : Summable (fun j : ℕ => t (j+1)) :=
    Summable.of_nonneg_of_le (fun j => hn (j+1)) (local_term H hp) hd
  have ht : Summable t := (summable_nat_add_iff (f := t) 1).mp hs
  change 1 ≤ ∑' j, t j ∧ ∑' j, t j ≤ _
  rw [ht.tsum_eq_zero_add, show t 0 = 1 by simp [t,H.one]]
  exact ⟨le_add_of_nonneg_right (tsum_nonneg (fun j => hn (j+1))), add_le_add_right ((hs.tsum_le_tsum (local_term H hp) hd).trans_eq
      (by rw [tsum_div_const])) _⟩


structure SeriesBounds (a : ℕ → ℂ) : Prop where
  mult : ∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → a (m*n) = a m * a n
  majorant : ∃ K δ : ℝ, 0 ≤ K ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ p : ℕ, p.Prime →
    1 ≤ localSeries a p ∧ localSeries a p ≤ 1 + K / (p:ℝ)^δ

lemma series_of_local (h : LocalBounds a) : SeriesBounds a := by
  obtain ⟨K,hK,hp⟩ := local_majorant h
  exact ⟨h.mult,K,1/2,hK,by norm_num,by norm_num,hp⟩

private lemma density_estimate {x D K δ : ℝ} (hδ : δ ≤ 1) (hx : 2 ≤ x) (hD : 1 ≤ D) (hK : 0 ≤ K)
    (hu : D ≤ 1 + K / x^δ) :
    |1 / ((x-1) * D) - 1 / x| ≤ (K+2) / x^(1+δ) := by
  have hx₀ : 0 < x := by linarith
  have hd : 0 < D := by linarith
  have hx₁ : 0 < x-1 := by linarith
  have hs : x^δ ≤ x := Real.rpow_le_self_of_one_le (by linarith) hδ
  rw [Real.rpow_add hx₀, Real.rpow_one]
  apply abs_sub_le_iff.mpr
  constructor
  · have h : 1 / ((x-1) * D) ≤ 1 / (x-1) :=
      one_div_le_one_div_of_le hx₁ (le_mul_of_one_le_right hx₁.le hD)
    refine (sub_le_sub_right h _).trans ?_
    field_simp
    nlinarith only [hs,hx,mul_nonneg hK hx₁.le]
  · have h : 1 / (x * D) ≤ 1 / ((x-1) * D) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr; linarith)
    refine (sub_le_sub_left h _).trans ?_
    have hb := (le_div_iff₀ (by positivity : 0 < x^δ)).mp
      (sub_le_iff_le_add'.mpr hu)
    field_simp
    nlinarith only [hb, hD, mul_le_mul_of_nonneg_left hD hK]

-- Any positive saving in the local series suffices for the sieve.
theorem local_density (H : SeriesBounds a) :
    ∃ L δ : ℝ, 0 < L ∧ 0 < δ ∧ ∀ p : ℕ, p.Prime → 0 ≤ density a p ∧ density a p ≤ 1 ∧
      |density a p - 1 / (p:ℝ)| ≤ L / (p:ℝ)^(1+δ) := by
  obtain ⟨K,δ,hK,hδ,hδ1,h⟩ := H.majorant
  refine ⟨K+2, δ, by positivity, hδ, fun p hp => ?_⟩
  have hx : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  obtain ⟨hd,hu⟩ := h p hp
  have hb := one_le_mul_of_one_le_of_one_le (by linarith : (1:ℝ) ≤ p-1) hd
  exact ⟨one_div_nonneg.mpr (zero_le_one.trans hb), (div_le_iff₀ (zero_lt_one.trans_le hb)).mpr (by simpa using hb),
    density_estimate hδ1 hx hd hK hu⟩

def Progressions (N : ℕ) (a : ℕ → ℂ) (A D L : ℝ) : Prop :=
  ∀ᶠ X : ℝ in atTop, ∃ W : ℕ → ℝ, (∀ n : ℕ, 0 ≤ W n) ∧
    (∀ n ∈ Icc 1 ⌊X⌋₊, ‖a n‖^2 ≤ W n) ∧
    ∀ (h : ℤ) (J : Finset ℕ), (∀ p ∈ J, p.Prime ∧ ¬p ∣ N ∧ ¬(p:ℤ) ∣ h) →
    |(∑ n ∈ Icc 1 ⌊2*X⌋₊, W n * ∏ p ∈ J, hit h n p) - A*X * (∏ p ∈ J, density a p)| ≤
      L * X^(3/4:ℝ) * (∏ p ∈ J, (p:ℝ))^D

lemma simultaneous_hit {J : Finset ℕ} (hp : ∀ p ∈ J, p.Prime) (h : ℤ) (n : ℕ) :
    (∏ p ∈ J, hit h n p) =
      if -(h : ZMod (∏ p ∈ J, p)) = n then 1 else 0 := by
  let d := ∏ p ∈ J, p
  have he : -(h : ZMod d) = n ↔ (d:ℤ) ∣ (n:ℤ) + h := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_add, Int.cast_natCast]
    exact ⟨fun e => by rw [← e,neg_add_cancel], fun e => (eq_neg_of_add_eq_zero_left e).symm⟩
  by_cases hh : ∀ p ∈ J, (p:ℤ) ∣ (n:ℤ) + h
  · have hd : (d:ℤ) ∣ (n:ℤ) + h := by
      unfold d
      rw [Nat.cast_prod]
      refine Finset.prod_dvd_of_coprime ?_ hh
      intro p h₁ r h₂ hne
      exact ((Nat.coprime_primes (hp p h₁) (hp r h₂)).mpr hne).isCoprime
    rw [ite_eq_left (he.mpr hd)]
    exact prod_eq_one fun p h' => ite_eq_left (hh p h')
  · push Not at hh
    obtain ⟨p,hp,hn⟩ := hh
    have hd : ¬ (d:ℤ) ∣ (n:ℤ) + h := fun hd =>
      hn (dvd_trans (Int.natCast_dvd_natCast.mpr (dvd_prod_of_mem (fun p => p) hp)) hd)
    rw [ite_eq_right (mt he.mp hd)]
    exact prod_eq_zero hp (ite_eq_right hn)

lemma character_average {d : ℕ} [NeZero d] {b : ZMod d} (hb : IsUnit b)
    (S : Finset ℕ) (W : ℕ → ℝ) (A E : ℝ)
    (he : ∀ ψ : DirichletCharacter ℂ d,
      ‖(∑ n ∈ S, (W n:ℂ) * ψ (n : ZMod d)) -
        (if ψ = 1 then (d.totient:ℂ) * A else 0)‖ ≤ E) :
    |(∑ n ∈ S, W n * if b = (n:ZMod d) then 1 else 0) - A| ≤ E := by
  classical
  let T := fun ψ : DirichletCharacter ℂ d => ∑ n ∈ S, (W n:ℂ) * ψ (n : ZMod d)
  let M := fun ψ : DirichletCharacter ℂ d => if ψ = 1 then (d.totient:ℂ) * A else 0
  let V := ∑ n ∈ S, W n * if b = (n:ZMod d) then 1 else 0
  have hi : IsUnit b⁻¹ := isUnit_of_dvd_one ⟨b,(ZMod.inv_mul_of_unit _ hb).symm⟩
  have hm : (∑ ψ : DirichletCharacter ℂ d, ψ b⁻¹ * M ψ) = (d.totient:ℂ) * A := by
    rw [sum_eq_single_of_mem 1 (mem_univ _)]
    · simp [M,MulChar.one_apply hi]
    · intro ψ _ hψ
      simp [M,hψ]
  have ht : (∑ ψ : DirichletCharacter ℂ d, ψ b⁻¹ * T ψ) = (d.totient:ℂ) * V := by
    simp only [T,V,mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
    rw [sum_comm]
    refine sum_congr rfl fun n _ => ?_
    simp only [mul_left_comm _ (W n:ℂ), ← mul_sum,
      DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb]
    split <;> simp
  have hc : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  have hp : (0:ℝ) < d.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos d))
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(d.totient:ℂ)*V - (d.totient:ℂ)*A‖ := by
      rw [← mul_sub, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
    _ ≤ _ := by
      rw [← ht,← hm,← sum_sub_distrib]
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ E ?_).trans_eq ?_)
      · intro ψ _
        rw [← mul_sub,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (he ψ)
      · rw [nsmul_eq_mul,card_univ,hc]

-- Twisted Rankin-Selberg input. The principal residue is written with
-- totient so that the local normalization survives character averaging.
open scoped Classical in
def TwistInput : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
  Form χ f a → SeriesBounds a →
    ∃ A D L : ℝ, 0 ≤ A ∧ 0 < D ∧ 0 < L ∧
    ∀ᶠ X : ℝ in atTop, ∃ W : ℕ → ℝ, (∀ n : ℕ, 0 ≤ W n) ∧
      (∀ n ∈ Icc 1 ⌊X⌋₊, ‖a n‖^2 ≤ W n) ∧
      ∀ J : Finset ℕ, (∀ p ∈ J, p.Prime ∧ ¬p ∣ N) →
      let d := ∏ p ∈ J, p
      ∀ ψ : DirichletCharacter ℂ d,
        ‖(∑ n ∈ Icc 1 ⌊2*X⌋₊, (W n:ℂ) * ψ (n : ZMod d)) -
          (if ψ = 1 then (d.totient:ℂ) * ((A*X * (∏ p ∈ J, density a p) : ℝ) : ℂ) else 0)‖ ≤
          L * X^(3/4:ℝ) * (∏ p ∈ J, (p:ℝ))^D

namespace Rankin
open scoped Topology

def coeff {d : ℕ} (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ d) (n : ℕ) : ℂ :=
  (‖a n‖^2 : ℝ) * ψ (n : ZMod d)

lemma coeff_summable (H : MaassMode.LinearSecond a) {d : ℕ} (ψ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 1 < s.re) : LSeriesSummable (coeff a ψ) s := by
  obtain ⟨M,_,hm⟩ := H
  refine LSeriesSummable_of_sum_norm_bigO (r := 1) ?_ zero_le_one hs
  refine Asymptotics.IsBigO.of_bound M (Eventually.of_forall fun n => ?_)
  rw [Real.rpow_one,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  refine (sum_le_sum ?_).trans (hm n (by positivity) (Icc 1 n)
    (fun i hi => ⟨(mem_Icc.mp hi).1,Nat.cast_le.mpr (mem_Icc.mp hi).2⟩))
  intro i _
  rw [coeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (ψ.norm_le_one _)

def principal (a : ℕ → ℂ) (d : ℕ) := coeff a (1 : DirichletCharacter ℂ d)

lemma principal_eq (a : ℕ → ℂ) (d n : ℕ) :
    principal a d n = if n.Coprime d then ((‖a n‖^2 : ℝ):ℂ) else (0 : ℂ) := by
  unfold principal coeff
  by_cases h : n.Coprime d
  · rw [ite_eq_left h,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one]
  · rw [ite_eq_right h,MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h),mul_zero]

def factorTerm (a : ℕ → ℂ) (p : ℕ) (s : ℂ) (j : ℕ) : ℂ :=
  (‖a (p^j)‖^2 : ℝ) / ((p^j:ℕ):ℂ)^s

lemma factorTerm_bound {p : ℕ} (hp : p.Prime) (a : ℕ → ℂ) {s : ℂ} (hs : 1 ≤ s.re)
    (j : ℕ) :
    ‖factorTerm a p s j‖ ≤ ‖a (p^j)‖^2 / (p:ℝ)^j := by
  have h1 : (1:ℝ) ≤ (p^j : ℕ) := by exact_mod_cast Nat.one_le_pow j p hp.pos
  rw [factorTerm, norm_div,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _),
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans_le h1)]
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by have := hp.pos; positivity)
    (by simpa using Real.rpow_le_rpow_of_exponent_le h1 hs)

lemma factor_summable (hb : SeriesBounds a) {p : ℕ} (hp : p.Prime) :
    Summable (fun j : ℕ => ‖a (p^j)‖^2 / (p:ℝ)^j) := by
  obtain ⟨_,_,_,_,_,h⟩ := hb.majorant
  by_contra hn
  have hl := (h p hp).1
  rw [localSeries,tsum_eq_zero_of_not_summable hn] at hl
  norm_num at hl

lemma factor_limit (hb : SeriesBounds a) {p : ℕ} (hp : p.Prime) :
    Tendsto (fun u : ℝ => ∑' j, factorTerm a p u j) (𝓝[>] 1) (𝓝 (localSeries a p : ℂ)) := by
  rw [localSeries,Complex.ofReal_tsum]
  refine tendsto_tsum_of_dominated_convergence (factor_summable hb hp) ?_ ?_
  · intro j
    have h : Continuous (fun u : ℝ => factorTerm a p u j) := by
      have hn : ((p^j:ℕ):ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero _ hp.ne_zero
      exact continuous_const.div (Complex.continuous_ofReal.const_cpow (Or.inl hn))
        (fun _ => Complex.cpow_ne_zero_iff.mpr (Or.inl hn))
    simpa [factorTerm] using h.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  · filter_upwards [self_mem_nhdsWithin] with u hu
    exact factorTerm_bound hp a (s := (u:ℂ)) (le_of_lt hu)

lemma split_term (hb : SeriesBounds a) {d p : ℕ} (hp : p.Prime) (hc : p.Coprime d)
    {n : ℕ} (hn : 0 < n) (hpn : p.Coprime n) (j : ℕ) (s : ℂ) :
    LSeries.term (principal a d) s (p^j*n) =
      factorTerm a p s j * LSeries.term (principal a (p*d)) s n := by
  rw [LSeries.term_of_ne_zero (mul_pos (pow_pos hp.pos _) hn).ne',
    LSeries.term_of_ne_zero hn.ne',principal_eq,principal_eq]
  by_cases hd : n.Coprime d
  · rw [ite_eq_left ((hc.pow_left j).mul_left hd), ite_eq_left (hpn.symm.mul_right hd),hb.mult _ _ (pow_pos hp.pos _) hn (hpn.pow_left j),
      norm_mul,mul_pow,Complex.ofReal_mul,Nat.cast_mul,← Complex.ofReal_natCast,
      ← Complex.ofReal_natCast,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
    simp only [factorTerm,Complex.ofReal_natCast]
    ring
  · simp [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right,hd]

-- Reindex the nonzero terms uniquely as n = p^j m with p coprime to m.
lemma partition {p : ℕ} (hp : p.Prime) {b : ℕ → ℂ} {g : ℕ × ℕ → ℂ} {S : ℂ}
    (h : HasSum b S) (h0 : b 0 = 0)
    (valid : ∀ v : Function.support g, 0 < v.val.2 ∧ p.Coprime v.val.2)
    (heq : ∀ j n : ℕ, 0 < n → p.Coprime n → b (p^j*n) = g (j,n)) :
    HasSum g S := by
  let i (v : Function.support g) := p^v.val.1 * v.val.2
  have hi (v : Function.support g) : (i v).factorization p = v.val.1 := by
    rw [show i v = _ from rfl,Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
      (valid v).1.ne',Finsupp.add_apply,Nat.factorization_pow_self hp,
      Nat.factorization_eq_zero_of_not_dvd (hp.coprime_iff_not_dvd.mp (valid v).2),add_zero]
  refine (hasSum_iff_hasSum_of_ne_zero_bij (f := b) (g := g) i ?_ ?_ ?_).mp h
  · intro v w he
    have hj := (hi v).symm.trans ((congrArg (fun n : ℕ => n.factorization p) he).trans (hi w))
    unfold i at he
    rw [hj] at he
    exact Subtype.ext (Prod.ext hj (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos _) he))
  · intro n hn
    have hn' : n ≠ 0 := by intro e; exact hn (e.symm ▸ h0)
    let j := n.factorization p
    let m := n / p^j
    have he : p^j*m = n := Nat.ordProj_mul_ordCompl_eq_self n p
    have hm : 0 < m := Nat.pos_of_ne_zero fun e => hn' (by rw [← he,e,mul_zero])
    have hv : (j,m) ∈ Function.support g := by
      change g (j,m) ≠ 0
      rw [← heq j m hm (Nat.coprime_ordCompl hp hn'),he]
      exact hn
    exact ⟨⟨(j,m),hv⟩,he⟩
  · intro v
    exact heq _ _ (valid v).1 (valid v).2

set_option maxHeartbeats 600000 in
lemma split_series (H : MaassMode.LinearSecond a) (hb : SeriesBounds a) {d p : ℕ} (hp : p.Prime)
    (hc : p.Coprime d) {s : ℂ} (hs : 1 < s.re) :
    LSeries (principal a d) s =
      (∑' j, factorTerm a p s j) * LSeries (principal a (p*d)) s := by
  have h₁ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (factorTerm_bound hp a hs.le) (factor_summable hb hp)
  have h₂ : Summable (LSeries.term (principal a (p*d)) s) := coeff_summable H _ hs
  let g (v : ℕ × ℕ) := factorTerm a p s v.1 * LSeries.term (principal a (p*d)) s v.2
  have valid (v : Function.support g) : 0 < v.val.2 ∧ p.Coprime v.val.2 := by
    have hn : v.val.2 ≠ 0 := by
      intro he
      exact v.property (by simp [g,he])
    refine ⟨hn.bot_lt,?_⟩
    by_contra hc'
    have ht : ¬v.val.2.Coprime (p*d) :=
      fun h => hc' (Nat.coprime_mul_iff_right.mp h).1.symm
    exact v.property (by simp [g,LSeries.term_of_ne_zero hn,principal_eq,ht])
  unfold LSeries
  rw [tsum_mul_tsum_of_summable_norm h₁ h₂.norm]
  have hn : Summable (LSeries.term (principal a d) s) := coeff_summable H _ hs
  exact (partition hp hn.hasSum (LSeries.term_zero _ _) valid
    (fun j _ hm hpm => split_term hb hp hc hm hpm j s)).tsum_eq.symm

end Rankin
end MaassReduction
end

noncomputable section
namespace MaassReduction.Rankin
open Filter Finset
open scoped Topology

variable {a : ℕ → ℂ}

def residue (b : ℕ → ℂ) (r : ℂ) : Prop :=
  Tendsto (fun x : ℝ => ((x:ℂ)-1)*LSeries b x) (𝓝[>] 1) (𝓝 r)

lemma regular_residue {b : ℕ → ℂ} (hs : ∀ s : ℂ, 1 < s.re → LSeriesSummable b s)
    {r : ℂ} {C : ℝ} {k : ℕ} (h : Regular (b - r • (1 : ℕ → ℂ)) C k) :
    residue b r := by
  obtain ⟨F,hF,hd,_⟩ := h
  have hc : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝 1) := by
    simpa using Complex.continuous_ofReal.continuousWithinAt (x := 1) (s := Set.Ioi 1) |>.tendsto
  have hc' : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact fun he => (ne_of_gt hx) (by exact_mod_cast (show (x:ℂ) = 1 from he))
  have hz := riemannZeta_residue_one.comp hc'
  have ht := ((hc.sub_const 1).mul
    ((hd 1 (by norm_num) (by norm_num)).continuousAt.tendsto.comp hc)).add (hz.const_mul r)
  simp only [sub_self,zero_mul,mul_one,zero_add,Function.comp_def] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have h1 : 1 < (x:ℂ).re := hx
  rw [hF _ h1,LSeries_sub (hs _ h1) ((LSeriesSummable_one_iff.mpr h1).smul _),
    LSeries_smul,LSeries_one_eq_riemannZeta h1]
  ring

lemma principal_real {r : ℂ} (h : residue (principal a 1) r) :
    ∃ R : ℝ, 0 ≤ R ∧ r = R := by
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 1, 0 ≤ (((x:ℂ)-1)*LSeries (principal a 1) x).re ∧
      (((x:ℂ)-1)*LSeries (principal a 1) x).im = 0 := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h1 : 1 < x := hx
    have he : LSeries (principal a 1) x =
        ((∑' n : ℕ, if n = 0 then 0 else ‖a n‖^2 / (n:ℝ)^x : ℝ) : ℂ) := by
      rw [LSeries,Complex.ofReal_tsum]
      refine tsum_congr fun n => ?_
      by_cases hn : n = 0
      · simp [hn]
      · rw [LSeries.term_of_ne_zero hn,principal_eq,ite_eq_right hn,Complex.ofReal_div,
          Complex.ofReal_cpow (by positivity)]
        simp
    rw [he]
    have hn : 0 ≤ ∑' n : ℕ, if n = 0 then 0 else ‖a n‖^2 / (n:ℝ)^x :=
      tsum_nonneg fun n => by split <;> positivity
    simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.one_im,Complex.one_re,
      sub_zero,zero_mul,mul_zero,add_zero]
    exact ⟨mul_nonneg (by linarith) hn,trivial⟩
  have h' : Tendsto (fun x : ℝ => ((x:ℂ)-1)*LSeries (principal a 1) x) (𝓝[>] 1) (𝓝 r) := h
  have hr := le_of_tendsto_of_tendsto tendsto_const_nhds (Complex.continuous_re.continuousAt.tendsto.comp h')
    (hpos.mono (fun _ hx => hx.1))
  have hi : r.im = 0 := tendsto_nhds_unique_of_eventuallyEq
    (Complex.continuous_im.continuousAt.tendsto.comp h') tendsto_const_nhds (hpos.mono (fun _ hx => hx.2))
  exact ⟨r.re,hr,Complex.ext rfl hi⟩

lemma prod_coprime {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime) {p : ℕ}
    (hp : p.Prime) (hn : p ∉ J) : p.Coprime (∏ q ∈ J, q) :=
  Nat.coprime_prod_right_iff.mpr fun q hq =>
    (Nat.coprime_primes hp (hJ q hq)).mpr fun he => hn (he.symm ▸ hq)

lemma residue_strip (H : MaassMode.LinearSecond a) (hb : SeriesBounds a) {J : Finset ℕ}
    (hJ : ∀ p ∈ J, p.Prime) {r : ℂ} (h : residue (principal a (∏ p ∈ J, p)) r) :
    residue (principal a 1) ((∏ p ∈ J, (localSeries a p:ℂ)) * r) := by
  induction J using Finset.induction_on generalizing r with
  | empty => simpa using h
  | @insert p J hpn ih =>
    have hp := hJ p (mem_insert_self _ _)
    have hj : ∀ q ∈ J, Nat.Prime q := fun q hq => hJ q (mem_insert_of_mem hq)
    rw [prod_insert hpn] at h
    rw [prod_insert hpn,mul_comm (localSeries a p:ℂ),mul_assoc]
    apply ih hj
    unfold residue at *
    refine ((factor_limit hb hp).mul h).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [split_series H hb hp (prod_coprime hj hp hpn) (s := x) hx]
    ring

lemma density_prod (hb : SeriesBounds a) {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime) :
    (∏ p ∈ J, localSeries a p) * ((↑(∏ p ∈ J, p).totient:ℝ) * ∏ p ∈ J, density a p) = 1 := by
  obtain ⟨_,_,_,_,_,hl⟩ := hb.majorant
  induction J using Finset.induction_on with
  | empty => simp
  | @insert p J hpn ih =>
    have hp := hJ p (mem_insert_self _ _)
    have hj : ∀ q ∈ J, Nat.Prime q := fun q hq => hJ q (mem_insert_of_mem hq)
    have h1 : (p:ℝ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hp.ne_one)
    have h2 : localSeries a p ≠ 0 := (zero_lt_one.trans_le (hl p hp).1).ne'
    have hd : localSeries a p * ((p:ℝ)-1) * density a p = 1 := by
      unfold density
      field_simp
    rw [prod_insert hpn,prod_insert hpn,prod_insert hpn,
      Nat.totient_mul (prod_coprime hj hp hpn),Nat.totient_prime hp,
      Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one]
    convert congrArg₂ (· * ·) hd (ih hj) using 1 <;> ring

lemma principal_residue (H : MaassMode.LinearSecond a) (hb : SeriesBounds a) {R : ℝ}
    (hr : residue (principal a 1) R) {J : Finset ℕ} (hJ : ∀ p ∈ J, p.Prime)
    {r : ℂ} (h : residue (principal a (∏ p ∈ J, p)) r) :
    r = ((R * (↑(∏ p ∈ J, p).totient:ℝ) * ∏ p ∈ J, density a p : ℝ) : ℂ) := by
  have he := tendsto_nhds_unique (residue_strip H hb hJ h) hr
  rw [← Complex.ofReal_prod] at he
  rw [Complex.ofReal_mul,Complex.ofReal_mul,← he]
  have ht := congrArg Complex.ofReal (density_prod hb hJ)
  rw [Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_one] at ht
  linear_combination -r*ht

end MaassReduction.Rankin
end

noncomputable section
namespace MaassReduction.Rankin
open Filter Finset

variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

-- After subtracting the possible simple pole as a multiple of zeta, the
-- required estimate is uniform on the entire closed strip. Only a character
-- unramified away from the level may contribute to the residue.
def Continuation (N : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ (C D : ℝ) (k : ℕ), 0 < C ∧ 0 < D ∧
    ∀ d : ℕ, 0 < d → Squarefree d → d.Coprime N →
    ∀ ψ : DirichletCharacter ℂ d, ∃ r : ℂ,
      (r ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ ψ.conductor → p ∣ N) ∧
      Regular (coeff a ψ - r • (1 : ℕ → ℂ)) (C * (d:ℝ)^D) k

lemma outside_level {d : ℕ} [NeZero d] (hc : d.Coprime N)
    {ψ : DirichletCharacter ℂ d} (hψ : ψ ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p ∣ ψ.conductor ∧ ¬p ∣ N := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd
    (mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hψ)
  exact ⟨p,hp,hd,hp.coprime_iff_not_dvd.mp
    (hc.of_dvd_left (hd.trans ψ.conductor_dvd_level))⟩

lemma residue_norm_le {J : Finset ℕ} (hb : SeriesBounds a) (hJ : ∀ p ∈ J, p.Prime)
    {R : ℝ} (hR : 0 ≤ R) :
    ‖((R * (↑(∏ p ∈ J, p).totient:ℝ) * ∏ p ∈ J, density a p : ℝ) : ℂ)‖ ≤ R := by
  have hd := density_prod hb hJ
  obtain ⟨_,_,_,_,hh⟩ := local_density hb
  have hn := prod_nonneg fun p hp => (hh p (hJ p hp)).1
  obtain ⟨_,_,_,_,_,hl⟩ := hb.majorant
  have h1 : 1 ≤ ∏ p ∈ J, localSeries a p :=
    one_le_prod₀ fun p hp => (hl p (hJ p hp)).1
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity),mul_assoc]
  exact mul_le_of_le_one_right hR ((le_mul_of_one_le_left (by positivity) h1).trans_eq hd)

lemma regular_shift_bound (k : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (b : ℕ → ℂ) (r : ℂ) (C : ℝ),
    0 < C → LSeriesSummable b 2 → Regular (b - r • (1 : ℕ → ℂ)) C k →
    ∀ X : ℝ, 1 ≤ X →
    ‖(∑ n ∈ Icc 1 ⌊2*X⌋₊, b n * (cut (n/X) : ℂ)) - r * (↑(mass * X):ℂ)‖ ≤
      K * C * X^(3/4:ℝ) + ‖r‖ := by
  obtain ⟨K,hK,h⟩ := shift k
  refine ⟨K,hK,fun b r C hC hs hreg X hX => ?_⟩
  have h1 : LSeriesSummable (1 : ℕ → ℂ) 2 := LSeriesSummable_one_iff.mpr (by norm_num)
  have h2 := h _ C hC (hs.sub (h1.smul r)) hreg X hX
  simp only [Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,sub_mul,
    sum_sub_distrib,← mul_sum,← Complex.ofReal_sum] at h2
  have h3 := cut_sum (zero_lt_one.trans_le hX)
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h2 ?_)
  rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) h3

def smoothed {d : ℕ} (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ d) (X : ℝ) :=
  ∑ n ∈ Icc 1 ⌊2*X⌋₊, coeff a ψ n * (cut (n/X) : ℂ)

open scoped Classical in
def mainCoeff (a : ℕ → ℂ) (A : ℝ) (J : Finset ℕ) {d : ℕ} (ψ : DirichletCharacter ℂ d) :=
  if ψ = 1 then (d.totient:ℂ) * ((A * ∏ p ∈ J, density a p : ℝ) : ℂ) else 0

def SmoothEstimate (N : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ A D L : ℝ, 0 ≤ A ∧ 0 < D ∧ 0 < L ∧
    ∀ J : Finset ℕ, (∀ p ∈ J, p.Prime ∧ ¬p ∣ N) →
    let d := ∏ p ∈ J, p
    ∀ (ψ : DirichletCharacter ℂ d) (X : ℝ), 0 < X →
      ‖smoothed a ψ X - mainCoeff a A J ψ * X‖ ≤ L * X^(3/4:ℝ) * (d:ℝ)^D

lemma small_bound (a : ℕ → ℂ) {M : ℝ}
    (hm : ∀ X : ℝ, 0 ≤ X → ∀ s : Finset ℕ,
      (∀ n ∈ s, 1 ≤ n ∧ (n:ℝ) ≤ X) → ∑ n ∈ s, ‖a n‖^2 ≤ M * X)
    {d : ℕ} (ψ : DirichletCharacter ℂ d) {X : ℝ} (hX : 0 < X) :
    ‖smoothed a ψ X‖ ≤ M * (2*X) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans (hm (2*X) (by positivity)
    (Icc 1 ⌊2*X⌋₊) (fun n hn => ⟨(mem_Icc.mp hn).1,(Nat.cast_le.mpr
      (mem_Icc.mp hn).2).trans (Nat.floor_le (by positivity))⟩)))
  intro n _
  have hc : cut (n/X) ≤ 1 := (mul_le_of_le_one_left
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (cut_pos _),coeff,norm_mul,
    Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
  exact (mul_le_of_le_one_right (by positivity) hc).trans
    (mul_le_of_le_one_right (sq_nonneg _) (ψ.norm_le_one _))

set_option maxHeartbeats 1000000 in
theorem smooth_of_continuation (H : MaassMode.LinearSecond a) (hb : SeriesBounds a)
    (analytic : Continuation N a) : SmoothEstimate N a := by
  classical
  obtain ⟨C,D,k,hC,hD,hcont⟩ := analytic
  obtain ⟨r₀,_,hr₀⟩ := hcont 1 one_pos squarefree_one (Nat.coprime_one_left _) 1
  have h₀ : residue (principal a 1) r₀ :=
    regular_residue (fun _ hs => coeff_summable H _ hs) hr₀
  obtain ⟨R,hR,rfl⟩ := principal_real h₀
  obtain ⟨K,hK,hk⟩ := regular_shift_bound k
  obtain ⟨M,hM,hm⟩ := H
  let L := max (K*C+R) (2*M+R*mass)
  have hl : K*C+R ≤ L := le_max_left _ _
  refine ⟨R * mass,D,L,mul_nonneg hR mass_nonneg,hD,lt_of_lt_of_le (by positivity) hl,?_⟩
  intro J hJ d ψ X hX'
  have hp : ∀ p ∈ J, p.Prime := fun p h => (hJ p h).1
  have hd : 0 < d := prod_pos (fun p h => (hp p h).pos)
  let : NeZero d := ⟨hd.ne'⟩
  have hsq : Squarefree d := by
    have ht := Nat.squarefree_prod_primeFactors d
    rw [show d.primeFactors = J from Nat.primeFactors_prod hp] at ht
    exact ht
  have hc : d.Coprime N := Nat.Coprime.symm (Nat.coprime_prod_right_iff.mpr
    fun p h => ((hp p h).coprime_iff_not_dvd.mpr (hJ p h).2).symm)
  obtain ⟨r,hpole,hreg⟩ := hcont d hd hsq hc ψ
  have hr := regular_residue (fun _ hs => coeff_summable ⟨M,hM,hm⟩ ψ hs) hreg
  have main : mainCoeff a (R * mass) J ψ * X =
      r * (↑(mass * X):ℂ) ∧ ‖r‖ ≤ R := by
    unfold mainCoeff
    by_cases hψ : ψ = 1
    · subst ψ
      have he := principal_residue ⟨M,hM,hm⟩ hb h₀ hp hr
      rw [ite_eq_left rfl,he]
      refine ⟨?_,residue_norm_le hb hp hR⟩
      unfold d
      push_cast
      ring
    · obtain ⟨p,hprime,hpψ,hpN⟩ := outside_level hc hψ
      have he : r = 0 := by_contra fun hne => hpN (hpole hne p hprime hpψ)
      simp [hψ,he,hR]
  rw [main.1]
  have hd1 := Real.one_le_rpow (show (1:ℝ) ≤ d by exact_mod_cast hd) hD.le
  by_cases hX : 1 ≤ X
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hl (by positivity)) (by positivity))
    have hx1 := Real.one_le_rpow hX (by norm_num : (0:ℝ) ≤ 3/4)
    refine (hk (coeff a ψ) r _ (by positivity : 0 < C*(d:ℝ)^D)
      (coeff_summable ⟨M,hM,hm⟩ ψ (by norm_num)) hreg X hX).trans ?_
    change K * (C*(d:ℝ)^D) * X^(3/4:ℝ) + ‖r‖ ≤ (K*C+R)*X^(3/4:ℝ)*(d:ℝ)^D
    have hu := main.2.trans (le_mul_of_one_le_right hR (one_le_mul_of_one_le_of_one_le hx1 hd1))
    linarith only [hu]
  · have hx : X ≤ X^(3/4:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hX' (le_of_not_ge hX) (by norm_num : (3/4:ℝ) ≤ 1)
    have hm0 := mass_nonneg
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ M * (2*X) + R * (mass*X) := add_le_add (small_bound a hm ψ hX')
        (mul_le_mul_of_nonneg_right main.2 (by positivity))
      _ = (2*M+R*mass) * X * 1 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

end MaassReduction.Rankin
end

noncomputable section
namespace MaassReduction.Rankin
open Filter Finset

variable {N d p : ℕ} {a : ℕ → ℂ}

def restrictToUnits (m : ℕ) (a : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Coprime m then a n else 0

lemma restricted_bounds (m : ℕ) (hb : LocalBounds a) : LocalBounds (restrictToUnits m a) where
  one := by simp [restrictToUnits,hb.one]
  mult := by
    intro n l hn hl hc
    by_cases hm : n.Coprime m
    · by_cases hm' : l.Coprime m
      · unfold restrictToUnits
        rw [ite_eq_left (hm.mul_left hm'),ite_eq_left hm,ite_eq_left hm',hb.mult _ _ hn hl hc]
      · simp [restrictToUnits,Nat.coprime_mul_iff_left,hm']
    · simp [restrictToUnits,Nat.coprime_mul_iff_left,hm]
  bound := by
    intro n hn
    unfold restrictToUnits
    split
    · exact hb.bound _ hn
    · rw [norm_zero]
      positivity

lemma restricted_second (m : ℕ) (H : MaassMode.LinearSecond a) :
    MaassMode.LinearSecond (restrictToUnits m a) := by
  obtain ⟨K,hK,h⟩ := H
  refine ⟨K,hK,fun X hX s hs => (sum_le_sum ?_).trans (h X hX s hs)⟩
  intro n _
  unfold restrictToUnits
  split
  · exact le_rfl
  · simp

lemma restricted_density {q : ℕ} (h : q.Coprime p) :
    density (restrictToUnits p a) q = density a q := by
  have he (j : ℕ) : restrictToUnits p a (q^j) = a (q^j) := ite_eq_left (h.pow_left j)
  simp only [density,localSeries,he]

def smoothTerm (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ d) (X : ℝ) (n : ℕ) :=
  if n = 0 then (0:ℂ) else coeff a ψ n * (cut (n/X):ℂ)

lemma smooth_sum (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ d) {X : ℝ} (hX : 0 < X) :
    HasSum (smoothTerm a ψ X) (smoothed a ψ X) := by
  have he : smoothed a ψ X = ∑ n ∈ Icc 1 ⌊2*X⌋₊, smoothTerm a ψ X n := by
    exact sum_congr rfl fun n hn =>
      (ite_eq_right (show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1)).symm
  rw [he]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases hn' : n = 0
  · simp [smoothTerm,hn']
  have ht : ⌊2*X⌋₊ < n := lt_of_not_ge fun h => hn (mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn',h⟩)
  have h : 2 ≤ (n:ℝ)/X := (le_div_iff₀ hX).mpr (Nat.lt_of_floor_lt ht).le
  simp [smoothTerm,cut_zero h]

set_option maxHeartbeats 800000 in
lemma smooth_split (hb : LocalBounds a) (hp : p.Prime) (ψ : DirichletCharacter ℂ d)
    {X : ℝ} (hX : 0 < X) :
    HasSum (fun j : ℕ => coeff a ψ (p^j) * smoothed (restrictToUnits p a) ψ (X/(p:ℝ)^j))
      (smoothed a ψ X) := by
  let g := fun v : ℕ × ℕ => coeff a ψ (p^v.1) *
    smoothTerm (restrictToUnits p a) ψ (X/(p:ℝ)^v.1) v.2
  have hp' := hp.pos
  have hs : HasSum g (smoothed a ψ X) := by
    apply partition hp (smooth_sum a ψ hX) (by simp [smoothTerm])
    · intro v
      constructor
      · by_contra! he
        exact v.property (by simp [g,smoothTerm,Nat.eq_zero_of_le_zero he])
      · by_contra h
        have ht : ¬v.val.2.Coprime p := fun hh => h hh.symm
        exact v.property (by simp [g,smoothTerm,coeff,restrictToUnits,ht])
    · intro j n hn hc
      have ht : (↑(p^j*n:ℕ):ℝ) / X = n / (X/(p:ℝ)^j) := by
        rw [Nat.cast_mul,Nat.cast_pow,div_div_eq_mul_div,mul_comm]
      simp only [g,smoothTerm,ite_eq_right hn.ne',
        ite_eq_right (mul_pos (pow_pos hp.pos j) hn).ne',ht,coeff,restrictToUnits,
        ite_eq_left hc.symm,hb.mult _ _ (pow_pos hp.pos _) hn (hc.pow_left j),
        norm_mul,mul_pow,Complex.ofReal_mul]
      rw [Nat.cast_mul,map_mul]
      ring
  refine hs.prod_fiberwise ?_
  intro j
  exact (smooth_sum (restrictToUnits p a) ψ
    (show 0 < X/(p:ℝ)^j by positivity)).mul_left (coeff a ψ (p^j))

-- Restoring the actual level factors costs the convergent local series
-- at three quarters. The exponent left after squaring is 17/32.
def errorTerm (a : ℕ → ℂ) (p j : ℕ) := ‖a (p^j)‖^2 / ((p:ℝ)^j)^(3/4:ℝ)

lemma error_summable (hb : LocalBounds a) (hp : p.Prime) :
    Summable (errorTerm a p) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : 0 < (p:ℝ) := by linarith
  let r := (p:ℝ)^(-(17/32:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : ‖r‖ < 1 := by
    rw [Real.norm_of_nonneg hr.le]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
  have hs : Summable (fun j : ℕ => ((j:ℝ)+1)^2 * r^j) := by
    have h := ((summable_nat_add_iff (f := fun n : ℕ => (n:ℝ)^2 * r^n) 1).mpr
      (summable_pow_mul_geometric_of_norm_lt_one 2 hr1)).div_const r
    refine h.congr fun j => ?_
    rw [Nat.cast_add,Nat.cast_one,pow_succ r]
    field_simp
  refine Summable.of_nonneg_of_le (fun j => by unfold errorTerm; positivity) ?_ hs
  intro j
  have h := hb.bound (p^j) (pow_pos hp.pos _)
  rw [Nat.divisors_prime_pow hp,card_map,card_range,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
  calc
    _ ≤ (((j:ℝ)+1) * ((p:ℝ)^j)^(7/64:ℝ))^2 / ((p:ℝ)^j)^(3/4:ℝ) := by
      unfold errorTerm
      gcongr
    _ = _ := by
      rw [mul_pow, mul_div_assoc,← Real.rpow_mul_natCast (by positivity : 0 ≤ (p:ℝ)^j),
        ← Real.rpow_sub (by positivity : 0 < (p:ℝ)^j),
        ← Real.rpow_natCast_mul hp0.le,mul_comm (j:ℝ),Real.rpow_mul_natCast hp0.le]
      norm_num [r]

end MaassReduction.Rankin
end

noncomputable section
namespace MaassReduction.Rankin
open Filter Finset

variable {N d p : ℕ} {a : ℕ → ℂ}

lemma main_split (hb : LocalBounds a) (hp : p.Prime) (hc : p.Coprime d)
    {J : Finset ℕ} (hj : ∀ q ∈ J, q.Coprime p) (ψ : DirichletCharacter ℂ d) (A X : ℝ) :
    HasSum (fun j : ℕ => coeff a ψ (p^j) *
      (mainCoeff (restrictToUnits p a) A J ψ * ((X/(p:ℝ)^j:ℝ):ℂ)))
      (mainCoeff a (A * localSeries a p) J ψ * X) := by
  by_cases hψ : ψ = 1
  · subst ψ
    have he : (∏ q ∈ J, density (restrictToUnits p a) q) = ∏ q ∈ J, density a q :=
      prod_congr rfl (fun q hq => restricted_density (hj q hq))
    have hs : HasSum (fun j : ℕ => ((‖a (p^j)‖^2 / (p:ℝ)^j : ℝ):ℂ))
        (localSeries a p : ℂ) :=
      Complex.ofRealCLM.hasSum (factor_summable (series_of_local hb) hp).hasSum
    let c := (d.totient:ℂ) * ((A * ∏ q ∈ J, density a q : ℝ):ℂ) * X
    convert hs.mul_left c using 1
    · ext j
      have ht : IsUnit ((p^j:ℕ) : ZMod d) := (ZMod.isUnit_iff_coprime _ _).mpr (hc.pow_left j)
      simp only [coeff, MulChar.one_apply ht,mainCoeff,he,c]
      push_cast
      ring
    · simp only [mainCoeff,c]
      push_cast
      ring
  · simpa only [mainCoeff,ite_eq_right hψ,zero_mul,mul_zero] using
      (hasSum_zero (β := ℕ) (α := ℂ))

lemma restore_one (hb : LocalBounds a) (hp : p.Prime) (hN : p ∣ N)
    (h : SmoothEstimate N (restrictToUnits p a)) : SmoothEstimate N a := by
  obtain ⟨A,D,L,hA,hD,hL,h⟩ := h
  let B := ∑' j, errorTerm a p j
  have hB : 0 ≤ B := tsum_nonneg (fun j => by unfold errorTerm; positivity)
  have ht : 0 ≤ localSeries a p := tsum_nonneg (fun j => by positivity)
  refine ⟨A * localSeries a p,D,(B+1)*L,by positivity,hD,by positivity,?_⟩
  intro J hJ d ψ X hX
  have hj (q : ℕ) (hq : q ∈ J) : q.Coprime p :=
    (Nat.coprime_primes (hJ q hq).1 hp).mpr fun he => (hJ q hq).2 (he.symm ▸ hN)
  have hc : p.Coprime d := Nat.coprime_prod_right_iff.mpr (fun q hq => (hj q hq).symm)
  have hh := (smooth_split hb hp ψ hX).sub (main_split hb hp hc hj ψ A X)
  let C := L * X^(3/4:ℝ) * (d:ℝ)^D
  have hm : HasSum (fun j => errorTerm a p j * C) (B * C) :=
    (error_summable hb hp).hasSum.mul_right C
  have hu : B*C ≤ (B+1)*L*X^(3/4:ℝ)*(d:ℝ)^D := by
    rw [mul_assoc (B+1),mul_assoc (B+1)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by unfold C; positivity)
  refine (hh.norm_le_of_bounded hm ?_).trans hu
  intro j
  have hp' := hp.pos
  rw [← mul_sub,norm_mul]
  have he : ‖coeff a ψ (p^j)‖ ≤ ‖a (p^j)‖^2 := by
    rw [coeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact mul_le_of_le_one_right (sq_nonneg _) (ψ.norm_le_one _)
  refine (mul_le_mul he (h J hJ ψ (X/(p:ℝ)^j) (by positivity)) (norm_nonneg _) (sq_nonneg _)).trans_eq ?_
  unfold errorTerm C d
  rw [Real.div_rpow hX.le (by positivity)]
  ring

lemma restore_all (hb : LocalBounds a) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ N)
    (h : SmoothEstimate N (restrictToUnits (∏ p ∈ S, p) a)) : SmoothEstimate N a := by
  induction S using Finset.induction_on with
  | empty =>
    simpa [show restrictToUnits 1 a = a by ext; simp [restrictToUnits]] using h
  | @insert p S hp ih =>
    obtain ⟨hprime,hd⟩ := hS p (mem_insert_self _ _)
    have ht : ∀ q ∈ S, q.Prime ∧ q ∣ N := fun q hq => hS q (mem_insert_of_mem hq)
    apply ih ht
    apply restore_one (restricted_bounds _ hb) hprime hd
    rw [prod_insert hp] at h
    have he (m : ℕ) : restrictToUnits (p*m) a = restrictToUnits p (restrictToUnits m a) := by
      funext n
      simp only [restrictToUnits,Nat.coprime_mul_iff_right]
      by_cases hnp : n.Coprime p
      · rw [ite_eq_left hnp]
        split
        · rename_i hh; rw [ite_eq_left hh.2]
        · rename_i hh; rw [ite_eq_right (fun hm => hh ⟨hnp,hm⟩)]
      · rw [ite_eq_right hnp,ite_eq_right (fun h => hnp h.1)]
    rwa [he] at h

theorem smooth_of_incomplete {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ}
    (H : Form χ f a) (hb : LocalBounds a)
    (ha : Continuation N (restrictToUnits (∏ p ∈ N.primeFactors, p) a)) : SmoothEstimate N a := by
  have hs := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  have hu := smooth_of_continuation (restricted_second _ hs) (series_of_local (restricted_bounds _ hb)) ha
  exact restore_all hb N.primeFactors
    (fun p hp => ⟨(Nat.mem_primeFactors.mp hp).1,(Nat.mem_primeFactors.mp hp).2.1⟩) hu

def Analytic : Prop :=
  ∀ {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ},
    Form χ f a → Continuation N a

theorem twist_of_continuation (analytic : Analytic) : TwistInput := by
  classical
  intro N χ f a H hb
  have hs := MaassMode.second H.level H.nonzero H.smooth.continuousOn H.modular H.eigen
  obtain ⟨A,D,L,hA,hD,hL,h⟩ := smooth_of_continuation hs hb (analytic H)
  refine ⟨A,D,L,hA,hD,hL,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ)] with X hX
  let W (n : ℕ) := ‖a n‖^2 * cut (n/X)
  refine ⟨W,fun n => mul_nonneg (sq_nonneg _) (cut_pos _),?_,?_⟩
  · intro n hn
    have hu : (n:ℝ) ≤ X := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans (Nat.floor_le hX.le)
    exact le_of_eq (by simp [W,cut_one (by positivity : 0 ≤ (n:ℝ)/X) ((div_le_one hX).mpr hu)])
  intro J hJ d ψ
  have he (n : ℕ) : (W n:ℂ) * ψ (n:ZMod d) = coeff a ψ n * (cut (n/X) : ℂ) := by
    unfold W
    rw [coeff,Complex.ofReal_mul,mul_right_comm]
  simp_rw [he]
  rw [← Nat.cast_prod]
  refine le_trans (le_of_eq (congrArg (fun Z : ℂ => ‖smoothed a ψ X - Z‖)
    (show _ = mainCoeff a A J ψ * X from ?_))) (h J hJ ψ X hX)
  by_cases hψ : ψ = 1
  · simp only [mainCoeff,ite_eq_left hψ]
    push_cast
    ring
  · simp [mainCoeff,hψ]

end MaassReduction.Rankin
end

noncomputable section
namespace MaassReduction
open Finset Filter
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {f : ℂ → ℂ} {a : ℕ → ℂ}

-- Smooth majorant supported on [0,2]. The modulus is squarefree and
-- coprime to the level, excluding poles from nontrivial self twists.
theorem smoothed_progressions (twist : TwistInput) (H : Form χ f a) (hb : SeriesBounds a) :
    ∃ A D L : ℝ, 0 ≤ A ∧ 0 < D ∧ 0 < L ∧ Progressions N a A D L := by
  obtain ⟨A,D,L,hA,hD,hL,h⟩ := twist H hb
  refine ⟨A,D,L,hA,hD,hL,?_⟩
  unfold Progressions
  filter_upwards [h] with X hx
  obtain ⟨W,hW,hm,he⟩ := hx
  refine ⟨W,hW,hm,?_⟩
  intro t J hJ
  let d := ∏ p ∈ J, p
  have hp : ∀ p ∈ J, p.Prime := fun p h => (hJ p h).1
  have : NeZero d := ⟨(prod_pos (fun p h => (hp p h).pos)).ne'⟩
  have hu : IsUnit (t.natAbs : ZMod d) := by
    rw [ZMod.isUnit_iff_coprime]
    exact Nat.coprime_prod_right_iff.mpr (fun p h =>
      ((hp p h).coprime_iff_not_dvd.mpr (fun h' => (hJ p h).2.2 (Int.natCast_dvd.mpr h'))).symm)
  have hu' : IsUnit (-(t:ZMod d)) := by
    rw [← Int.cast_natCast,Int.natCast_natAbs] at hu
    rcases le_total 0 t with ht|ht
    · rw [abs_of_nonneg ht] at hu
      exact hu.neg
    · rwa [abs_of_nonpos ht,Int.cast_neg] at hu
  simp_rw [simultaneous_hit hp]
  refine character_average hu' _ _ _ _ (fun ψ => ?_)
  have hh := he J (fun p h => ⟨hp p h,(hJ p h).2.1⟩) ψ
  by_cases hψ : ψ = 1
  · simpa only [ite_eq_left hψ] using hh
  · simpa only [ite_eq_right hψ] using hh

theorem rankin (twist : TwistInput) (H : Form χ f a) (hb : SeriesBounds a) :
    ∃ (A D L δ : ℝ) (ρ : ℕ → ℝ), 0 ≤ A ∧ 0 < D ∧ 0 < L ∧ 0 < δ ∧
    (∀ p : ℕ, p.Prime → ¬p ∣ N → 0 ≤ ρ p ∧ ρ p ≤ 1 ∧ |ρ p - 1 / (p:ℝ)| ≤ L / (p:ℝ)^(1+δ)) ∧
    ∀ᶠ X : ℝ in Filter.atTop, ∃ W : ℕ → ℝ, (∀ n : ℕ, 0 ≤ W n) ∧
    (∀ n ∈ Icc 1 ⌊X⌋₊, ‖a n‖^2 ≤ W n) ∧
    ∀ (h : ℤ) (J : Finset ℕ), (∀ p ∈ J, p.Prime ∧ ¬p ∣ N ∧ ¬(p:ℤ) ∣ h) →
    |(∑ n ∈ Icc 1 ⌊2*X⌋₊, W n * ∏ p ∈ J, hit h n p) - A*X * (∏ p ∈ J, ρ p)| ≤
      L * X^(3/4:ℝ) * (∏ p ∈ J, (p:ℝ))^D := by
  obtain ⟨A,D,L,hA,hD,hL,hw⟩ := smoothed_progressions twist H hb
  obtain ⟨K,δ,_,hδ,hk⟩ := local_density hb
  refine ⟨A,D,max L K,δ,density a,hA,hD,hL.trans_le (le_max_left _ _),hδ,?_,?_⟩
  · intro p hp _
    obtain ⟨h1,h2,h3⟩ := hk p hp
    exact ⟨h1,h2,h3.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  · unfold Progressions at hw
    filter_upwards [hw, eventually_ge_atTop (0:ℝ)] with X hw hX
    obtain ⟨W,hw,hm,hj⟩ := hw
    refine ⟨W,hw,hm,fun h J hJ => (hj h J hJ).trans ?_⟩
    have hp : 0 ≤ ∏ p ∈ J, (p:ℝ) := prod_nonneg fun _ _ => by positivity
    gcongr
    exact le_max_left _ _

end MaassReduction
end
