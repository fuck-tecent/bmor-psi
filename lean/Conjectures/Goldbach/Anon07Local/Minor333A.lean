import Conjectures.Goldbach.Anon07Local.Base333

-- Adapted from OurGoldbachProofs/anon-manuscript aeb26a667, Apache-2.0.
-- ThreeRegimePhaseDistance, PhaseScaleBounds, ElliottScale. Use exponent 15/32.

noncomputable section
open AllScalesEPSElliott Filter Real Finset
namespace Sq333.MinorPhase

theorem phase_scale_cutoffs :
    ∀ᶠ u : ℝ in atTop,
      epsScale ((7/8)*u) ≤ epsScale u / 2 ∧
      u < epsScale ((1/8)*u) ∧
      (log (2 * (epsScale u)^2)) ^ (1/125 : ℝ) < epsScale ((1/8)*u) ∧
      exp (-(1/4)*u) ≤ u ^ (-(15/16) : ℝ) := by
  have h₁ := (tendsto_exp_mul_div_rpow_atTop 1 (1/8) (by norm_num)).eventually_ge_atTop 3
  have h₂ := (tendsto_exp_mul_div_rpow_atTop (15/16) (1/4) (by norm_num)).eventually_ge_atTop 1
  filter_upwards [h₁, h₂, eventually_ge_atTop (16 : ℝ)] with u h₁ h₂ hu
  have hpos : 0 < u := by linarith
  have h18 : 3*u ≤ exp ((1/8)*u) := by
    simpa [rpow_one, le_div_iff₀ hpos] using h₁
  have hmid : 1 ≤ exp ((7/8)*u) := one_le_exp (by positivity)
  have he : 2 * exp ((7/8)*u) ≤ exp u := by
    calc
      _ ≤ exp ((1/8)*u) * exp ((7/8)*u) :=
        mul_le_mul_of_nonneg_right (by linarith) (exp_nonneg _)
      _ = exp u := by rw [← exp_add]; congr 1; ring
  have hlog : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have hu1 := Real.add_one_le_exp u
  have hlogX : log (2 * (epsScale u)^2) = log 2 + 2 * exp u := by
    rw [epsScale, log_mul (by norm_num) (by positivity), log_pow, log_exp]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num : (0:ℝ)<2), epsScale, ← Real.exp_log (by norm_num : (0:ℝ)<2),
      ← exp_add, epsScale, exp_le_exp]
    linarith
  · exact lt_trans (by linarith : u < exp ((1/8)*u))
      (by unfold epsScale; linarith [add_one_le_exp (exp ((1/8)*u))])
  · have hbase : 1 ≤ log 2 + 2*exp u := by linarith [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]
    rw [hlogX]
    apply lt_of_le_of_lt (Real.rpow_le_self_of_one_le hbase (by norm_num))
    have h3 : 3 ≤ exp (2:ℝ) := by linarith [add_one_le_exp (2:ℝ)]
    calc
      _ ≤ exp u * exp 2 := by nlinarith only [hlog, hu1, hu, mul_le_mul_of_nonneg_left h3 (exp_nonneg u)]
      _ = exp (u+2) := (exp_add ..).symm
      _ < _ := exp_lt_exp.mpr (by linarith)
  · rw [neg_mul, exp_neg, rpow_neg hpos.le]
    apply inv_anti₀ (Real.rpow_pos_of_pos hpos _)
    exact (one_le_div (Real.rpow_pos_of_pos hpos _)).mp h₂
private theorem one_le_conductor_window {X : ℝ} (hX : 3 ≤ X) :
    1 ≤ (log (2 * X ^ 2)) ^ (1/125 : ℝ) := by
  apply one_le_rpow _ (by norm_num)
  exact (le_log_iff_exp_le (by positivity)).mpr
    (exp_one_lt_three.le.trans (by nlinarith only [hX,sq_nonneg (X-2)]))

private theorem compare_bands {u : ℝ} (hu : 0 ≤ u)
    (hx : epsScale ((7/8)*u) ≤ epsScale u / 2) :
    logPrimeBand (3/4) (7/8) u ⊆ vkBand (epsScale u) ∧
    vkBand (epsScale u) ⊆ pntBand (epsScale u) := by
  constructor
  · intro p hp
    obtain ⟨hp, hlow, hhi⟩ := mem_logPrimeBand.mp hp
    exact mem_filter.mpr ⟨mem_primesTo.mpr ⟨hp, hhi.trans hx⟩, by
      rw [exp_rpow_at_scale]; exact hlow.le⟩
  · intro p hp
    obtain ⟨hp, hlow⟩ := mem_filter.mp hp
    apply mem_filter.mpr ⟨hp, ?_⟩
    rw [exp_rpow_at_scale] at hlow ⊢
    have hpos : 0 < u := by
      by_contra! hn
      have : u = 0 := le_antisymm hn hu
      rw [this] at hx
      simp [epsScale] at hx
      linarith [exp_pos (1:ℝ)]
    apply lt_of_lt_of_le _ hlow
    exact exp_lt_exp.mpr (exp_lt_exp.mpr (by linarith))

theorem phase_distance_at_scale (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ u : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ) (q : ℕ)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
    w ≤ u → u ^ (-(15/32) : ℝ) ≤ |α| → |α| ≤ 1/2 →
    (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
    0 < q → (q : ℝ) ≤ (log (2*(epsScale u)^2))^(1/125 : ℝ) → |t| ≤ (epsScale u)^2 →
    (1/16) * α^2 * u ≤ squaredDistance f (twistedChar χ t) (epsScale u / 2) := by
  obtain ⟨B, _, hv⟩ := hV.estimate
  obtain ⟨D, _, hd⟩ := hP.estimate
  have hx : Tendsto epsScale atTop atTop := tendsto_exp_atTop.comp tendsto_exp_atTop
  filter_upwards [hx.eventually hv, hx.eventually hd, phase_scale_cutoffs,
    primeMass_logPrimeBand hM (a:=3/4) (b:=7/8) (by norm_num) (by norm_num),
    primeMass_logPrimeBand hM (a:=1/8) (b:=1/4) (by norm_num) (by norm_num),
    eventually_ge_atTop (32:ℝ), eventually_ge_atTop (16*(B+2)), eventually_ge_atTop (16*(D+2))]
    with u hV hP hc hmass hsMass hu huB huD w α f q χ t hw ha ha' hf hfp hq hq' ht
  let : NeZero q := ⟨hq.ne'⟩
  have hu0 : 0 < u := by linarith
  obtain ⟨hlim, hw', hqmax, herr⟩ := hc
  obtain ⟨hbig, hmid⟩ := compare_bands hu0.le hlim
  have hqsmall := lt_of_le_of_lt hq' hqmax
  have hPdata (p : ℕ) (hp : p ∈ pntBand (epsScale u)) :
      p ∈ primesTo (epsScale u/2) ∧ w < p ∧ q < p := by
    obtain ⟨hpr, hcut⟩ := mem_filter.mp hp
    rw [exp_rpow_at_scale] at hcut
    have hsmall := (epsScale_mono (show (1/8)*u ≤ (1/2)*u by linarith)).trans_lt hcut
    exact ⟨hpr, hw.trans_lt (hw'.trans hsmall), by exact_mod_cast hqsmall.trans hsmall⟩
  have hnorm : ‖additiveChar α 1‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hsquare : α^2 ≤ 1 := by
    obtain ⟨hl, hr⟩ := abs_le.mp ha'
    nlinarith only [mul_nonneg (by linarith : 0 ≤ α+1) (by linarith : 0 ≤ 1-α)]
  have hsmallR : (1/16)*α^2*u ≤ u/16 := by nlinarith only [mul_le_mul_of_nonneg_right hsquare hu0.le]
  by_cases hfirst : χ ≠ 1 ∨ 2*log (log (epsScale u)) ≤ |t|
  · have h := hV q hq hq' χ t ht hfirst
    have hdist := distance_ge_mass_sub_norm f (twistedChar χ t)
      (X := epsScale u/2) (s := vkBand (epsScale u))
      (fun _ hp => (hPdata _ (hmid hp)).1) hf (norm_twistedChar_le _ t) hnorm
      (fun p hp => hfp _ (mem_primesTo.mp (hPdata _ (hmid hp)).1).1 (hPdata p (hmid hp)).2.1)
    linarith only [hsmallR, hmass, primeMass_mono hbig, h, hdist, huB]
  push Not at hfirst
  obtain ⟨rfl, ht'⟩ := hfirst
  by_cases hsecond : (log (epsScale u)) ^ (-(1/2) : ℝ) ≤ |t|
  · have h := hP t hsecond ht'
    have heq : (∑ p ∈ pntBand (epsScale u), twistedChar (1 : DirichletCharacter ℂ q) t p / (p:ℂ)) =
        ∑ p ∈ pntBand (epsScale u), archPhase t p / (p:ℂ) := by
      apply sum_congr rfl
      intro p hp
      rw [principal_twist_above hq (mem_primesTo.mp (hPdata p hp).1).1 (hPdata p hp).2.2]
    have hdist := distance_ge_mass_sub_norm f (twistedChar (1 : DirichletCharacter ℂ q) t)
      (X := epsScale u/2) (s := pntBand (epsScale u))
      (fun p hp => (hPdata p hp).1) hf (norm_twistedChar_le _ t) hnorm
      (fun p hp => hfp p (mem_primesTo.mp (hPdata p hp).1).1 (hPdata p hp).2.1)
    rw [heq] at hdist
    linarith only [hsmallR, hmass, primeMass_mono (Subset.trans hbig hmid), h, hdist, huD]
  · have htiny : |t| ≤ exp (-(1/2)*u) := by
      simpa [epsScale, ← exp_mul, mul_comm] using (le_of_not_ge hsecond)
    have hab : u^(-(15/16) : ℝ) ≤ α^2 := by
      have hh := pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) ha 2
      rwa [← Real.rpow_mul_natCast hu0.le, ← abs_pow, abs_of_nonneg (sq_nonneg α),
        show (-(15/32):ℝ) * (2:ℕ) = -(15/16) by norm_num] at hh
    have hsubset : logPrimeBand (1/8) (1/4) u ⊆ primesTo (epsScale u/2) := by
      intro p hp
      obtain ⟨hpp, _, hhi⟩ := mem_logPrimeBand.mp hp
      exact mem_primesTo.mpr ⟨hpp, hhi.trans ((epsScale_mono (by linarith)).trans hlim)⟩
    have hdist := distance_ge_small_mass f hq hsubset hf ha' (t:=t) (by
      intro p hp
      obtain ⟨hpp, hlo, hhi⟩ := mem_logPrimeBand.mp hp
      refine ⟨by exact_mod_cast hqsmall.trans hlo, hfp p hpp (hw.trans_lt (hw'.trans hlo)), ?_⟩
      have hlog : log p ≤ exp ((1/4)*u) := by
        simpa [epsScale] using Real.log_le_log (by exact_mod_cast hpp.pos) hhi
      rw [abs_mul, abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hpp.one_le))]
      apply (mul_le_mul htiny hlog (log_nonneg (by exact_mod_cast hpp.one_le)) (exp_nonneg _)).trans
      rw [← exp_add, show -(1/2)*u+(1/4)*u=-(1/4)*u by ring]
      exact herr.trans hab)
    have hsm : u/16 ≤ primeMass (logPrimeBand (1/8) (1/4) u) := by linarith only [hu, hsMass]
    nlinarith only [hdist, mul_le_mul_of_nonneg_left hsm (sq_nonneg α),
      mul_nonneg (sq_nonneg α) hu0.le]

theorem three_regime_phase_distance (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ) (q : ℕ)
      (χ : DirichletCharacter ℂ q) (t : ℝ),
    w ≤ log (log X) → (log (log X)) ^ (-(15/32) : ℝ) ≤ |α| → |α| ≤ 1/2 →
    (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
    0 < q → (q : ℝ) ≤ (log (2*X^2))^(1/125 : ℝ) → |t| ≤ X^2 →
    max (α^2 * log (log X)) ((log (log X))^(1/16:ℝ)) / 16 ≤
      squaredDistance f (twistedChar χ t) (X/2) := by
  have htend := tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [htend.eventually (phase_distance_at_scale hM hV hP),
    eventually_gt_atTop (1:ℝ), htend.eventually_gt_atTop (0:ℝ)] with X h hX hu w α f q χ t hw ha ha' hf hfp hq hq' ht
  let u := log (log X)
  change 0 < u at hu
  have hscale : epsScale u = X := by
    rw [epsScale, exp_log (log_pos hX), exp_log (lt_trans zero_lt_one hX)]
  have hqscale : (q:ℝ) ≤ (log (2*(epsScale u)^2))^(1/125 : ℝ) := by rwa [hscale]
  have htscale : |t| ≤ (epsScale u)^2 := by rwa [hscale]
  specialize h w α f q χ t hw ha ha' hf hfp hq hqscale htscale
  change (1/16)*α^2*u ≤ squaredDistance _ _ (epsScale u/2) at h
  rw [hscale] at h
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hu.le _) ha 2
  change (u^(-(15/32):ℝ))^2 ≤ |α|^2 at hpow
  rw [← Real.rpow_mul_natCast hu.le, ← abs_pow, abs_of_nonneg (sq_nonneg α),
      show (-(15/32):ℝ) * (2:ℕ) = -(15/16) by norm_num] at hpow
  have hid : u^(-(15/16):ℝ) * u = u^(1/16:ℝ) := by
    rw [← Real.rpow_add_one hu.ne']; norm_num
  have hs := mul_le_mul_of_nonneg_right hpow hu.le
  rw [hid] at hs
  change max (α^2 * u) (u^(1/16:ℝ)) / 16 ≤ _
  rw [max_eq_left hs]
  linarith only [h]
theorem elliott_high_frequency_distance (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (f : ℕ → ℂ),
      w ≤ log (log X) → (log (log X))^(-(15/32) : ℝ) ≤ |α| → |α| ≤ 1/2 →
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      max (α^2 * log (log X)) ((log (log X))^(1/16:ℝ)) / 16 ≤ elliottMStar f X := by
  filter_upwards [three_regime_phase_distance hM hV hP, eventually_ge_atTop (3:ℝ)] with X h hX
  intro w α f hw hα hα' hf hp
  apply le_csInf
  · exact ⟨_,1,by decide,by simpa using one_le_conductor_window hX,1,0,by simpa only [abs_zero] using sq_nonneg X,rfl⟩
  · rintro v ⟨q,hq,hq',χ,t,ht,rfl⟩
    exact h w α f q χ t hw hα hα' hf hp hq hq' ht

end Sq333.MinorPhase
end
