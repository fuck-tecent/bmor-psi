import Conjectures.Goldbach.Ogp00ElliottAll.Part00
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.Ogp00ElliottAll.Part04
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.GCD.BigOperators

-- Adapted and regrouped from OurGoldbachProofs/anon-manuscript, project 00, aeb26a667.
-- Apache-2.0. Local abbreviations expanded and dependencies renamed.

-- AllScalesEPSElliott.HighFrequency.PhaseDistanceBands
namespace AllScalesEPSElliott

open Finset Real
noncomputable section

theorem norm_archPhase (t : ℝ) (p : ℕ) : ‖archPhase t p‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem norm_twistedChar_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) (p : ℕ) :
    ‖twistedChar χ t p‖ ≤ 1 := by
  simpa [twistedChar, norm_mul, norm_archPhase] using χ.norm_le_one (p : ZMod q)

private theorem restrict_distance (f g : ℕ → ℂ) {X : ℝ} {s : Finset ℕ}
    (hs : s ⊆ primesTo X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hg : ∀ p, ‖g p‖ ≤ 1) :
    (∑ p ∈ s, (1 - (f p * star (g p)).re) / p) ≤ squaredDistance f g X := by
  apply sum_le_sum_of_subset_of_nonneg hs
  intro p hp _
  have hp' := Nat.prime_of_mem_primesLE hp
  have h := (Complex.re_le_norm (f p * star (g p))).trans <| (norm_mul_le ..).trans
    (mul_le_mul (hf p hp') (by simpa using hg p) (norm_nonneg _) zero_le_one)
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem distance_ge_mass_sub_norm (f g : ℕ → ℂ) {X : ℝ} {s : Finset ℕ}
    (hs : s ⊆ primesTo X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hg : ∀ p, ‖g p‖ ≤ 1) {c : ℂ} (hc : ‖c‖ = 1) (hconst : ∀ p ∈ s, f p = c) :
    primeMass s - ‖∑ p ∈ s, g p / (p : ℂ)‖ ≤ squaredDistance f g X := by
  apply le_trans _ (restrict_distance f g hs hf hg)
  have hterm (p : ℕ) (hp : p ∈ s) :
      (1 - (f p * star (g p)).re) / p =
        (p : ℝ)⁻¹ - (c * star (g p / (p : ℂ))).re := by
    rw [hconst p hp, sub_div, one_div]
    congr 1
    rw [Complex.star_def, map_div₀, Complex.conj_natCast, mul_div_assoc', Complex.div_natCast_re]
  rw [sum_congr rfl hterm, sum_sub_distrib, primeMass]
  apply sub_le_sub_left
  rw [← Complex.re_sum, ← mul_sum]
  have h := Complex.re_le_norm (c * ∑ p ∈ s, star (g p / (p : ℂ)))
  rw [← star_sum] at h ⊢
  rwa [norm_mul, norm_star, hc, one_mul] at h

theorem principal_twist_above {q p : ℕ} (hq : 0 < q) (hp : p.Prime) (hpq : q < p) (t : ℝ) :
    twistedChar (1 : DirichletCharacter ℂ q) t p = archPhase t p := by
  have hcop := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq hpq)
  rw [twistedChar, MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).mpr hcop), one_mul]

theorem small_twist_loss {α t : ℝ} {p : ℕ} (hα : |α| ≤ 1/2)
    (herr : |t * log p| ≤ α^2) :
    7 * α^2 ≤ 1 - (additiveChar α 1 * star (archPhase t p)).re := by
  have hangle : |2 * π * α| ≤ π := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * π)]
    nlinarith only [mul_le_mul_of_nonneg_left hα (show 0 ≤ 2*π by positivity)]
  have hcos := Real.cos_le_one_sub_mul_cos_sq hangle
  have hid : 2 / π^2 * (2*π*α)^2 = 8*α^2 := by field_simp; ring
  rw [hid] at hcos
  have hdiff := Real.abs_cos_sub_cos_le (2*π*α - t*log p) (2*π*α)
  rw [sub_sub_cancel_left, abs_neg] at hdiff
  have heq : additiveChar α 1 * star (archPhase t p) =
      Complex.exp (((2*π*α - t*log p : ℝ) : ℂ) * Complex.I) := by
    simp only [additiveChar, archPhase, Int.cast_one, mul_one, Complex.star_def,
      ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add,
      Complex.ofReal_sub]
    congr 1
    ring
  rw [heq, Complex.exp_ofReal_mul_I_re]
  linarith only [hcos, (le_abs_self _).trans hdiff, herr]

theorem distance_ge_small_mass (f : ℕ → ℂ) {X α t : ℝ} {s : Finset ℕ} {q : ℕ}
    (hq : 0 < q) (hs : s ⊆ primesTo X) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hα : |α| ≤ 1/2) (hband : ∀ p ∈ s, q < p ∧ f p = additiveChar α 1 ∧
      |t * log p| ≤ α^2) :
    7 * α^2 * primeMass s ≤ squaredDistance f (twistedChar (1 : DirichletCharacter ℂ q) t) X := by
  let : NeZero q := ⟨hq.ne'⟩
  apply le_trans _ (restrict_distance _ _ hs hf (norm_twistedChar_le _ _))
  rw [primeMass, mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨hpq, hphase, herr⟩ := hband p hp
  rw [hphase, principal_twist_above hq (Nat.prime_of_mem_primesLE (hs hp)) hpq t, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (small_twist_loss hα herr) (Nat.cast_nonneg _)

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.HighFrequency.PhaseScaleBounds
namespace AllScalesEPSElliott

open Real Filter
noncomputable section

theorem exp_rpow_at_scale (u a : ℝ) :
    exp ((log (epsScale u)) ^ a) = epsScale (a*u) := by
  simp [epsScale, ← exp_mul, mul_comm]

theorem phase_scale_cutoffs :
    ∀ᶠ u : ℝ in atTop,
      epsScale ((7/8)*u) ≤ epsScale u / 2 ∧
      u < epsScale ((1/8)*u) ∧
      (log (2 * (epsScale u)^2)) ^ (1/125 : ℝ) < epsScale ((1/8)*u) ∧
      exp (-(1/4)*u) ≤ u ^ (-(1/2) : ℝ) := by
  have h₁ := (tendsto_exp_mul_div_rpow_atTop 1 (1/8) (by norm_num)).eventually_ge_atTop 3
  have h₂ := (tendsto_exp_mul_div_rpow_atTop (1/2) (1/4) (by norm_num)).eventually_ge_atTop 1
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

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.HighFrequency.ThreeRegimePhaseDistance
namespace AllScalesEPSElliott

open Filter Real Finset
noncomputable section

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
    w ≤ u → u ^ (-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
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
    have hab : u^(-(1/2) : ℝ) ≤ α^2 := by
      have hh := pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) ha 2
      rwa [← Real.rpow_mul_natCast hu0.le, ← abs_pow, abs_of_nonneg (sq_nonneg α),
        show (-(1/4):ℝ) * (2:ℕ) = -(1/2) by norm_num] at hh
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
    w ≤ log (log X) → (log (log X)) ^ (-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
    (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
    0 < q → (q : ℝ) ≤ (log (2*X^2))^(1/125 : ℝ) → |t| ≤ X^2 →
    max (α^2 * log (log X)) (√(log (log X))) / 16 ≤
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
  change (u^(-(1/4):ℝ))^2 ≤ |α|^2 at hpow
  rw [← Real.rpow_mul_natCast hu.le, ← abs_pow, abs_of_nonneg (sq_nonneg α),
      show (-(1/4):ℝ) * (2:ℕ) = -(1/2) by norm_num] at hpow
  have hid : u^(-(1/2):ℝ) * u = √u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hu.ne']; norm_num
  have hs := mul_le_mul_of_nonneg_right hpow hu.le
  rw [hid] at hs
  change max (α^2 * u) (√u) / 16 ≤ _
  rw [max_eq_left hs]
  linarith only [h]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.Assembly.DyadicToPrefix
namespace AllScalesEPSElliott

open Finset Real
noncomputable section

def dyadicPoint (X : ℝ) (k : ℕ) : ℝ := X / 2^k

private theorem twice_point (X : ℝ) (k : ℕ) : 2 * dyadicPoint X (k+1) = dyadicPoint X k := by
  unfold dyadicPoint
  rw [pow_succ]
  field_simp

theorem dyadic_stopping_point {X : ℝ} (hX : 1 ≤ X) :
    ∃ K : ℕ, √X / 2 ≤ dyadicPoint X K ∧ dyadicPoint X K ≤ √X := by
  obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (Real.one_le_sqrt.mpr hX) (by norm_num : (1:ℝ) < 2)
  have hp : 0 < (2:ℝ)^(n+1) := by positivity
  have hs : (√X)^2 = X := Real.sq_sqrt (by linarith)
  refine ⟨n+1, ?_, ?_⟩
  · rw [dyadicPoint, le_div_iff₀ hp, pow_succ]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg X)]
  · rw [dyadicPoint, div_le_iff₀ hp]
    nlinarith only [hs, mul_le_mul_of_nonneg_left hn'.le (Real.sqrt_nonneg X)]

theorem dyadic_telescope (F : ℝ → ℝ) (X : ℝ) (K : ℕ) :
    F X - F (dyadicPoint X K) =
      ∑ k ∈ range K, (F (2*dyadicPoint X (k+1)) - F (dyadicPoint X (k+1))) := by
  induction K with
  | zero => simp [dyadicPoint]
  | succ k ih =>
    rw [sum_range_succ, ← ih, twice_point]
    ring

theorem dyadic_to_prefix {X M E : ℝ} (hX : 1 ≤ X) (hE : 0 ≤ E) (F : ℝ → ℝ)
    (hprefix : ∀ y, 0 ≤ y → |F y| ≤ y)
    (hblock : ∀ x ∈ Set.Icc (√X/2) (X/2), |F (2*x)-F x-x*M| ≤ x*E) :
    |F X - X*M| ≤ X*E + √X*(1+|M|) := by
  obtain ⟨K, hK, hK'⟩ := dyadic_stopping_point hX
  have hX0 : 0 ≤ X := by linarith
  have hmono : Antitone (dyadicPoint X) := fun a b hab =>
    div_le_div_of_nonneg_left hX0 (by positivity) (pow_le_pow_right₀ (by norm_num) hab)
  let G (x : ℝ) := F x - x*M
  have hlocal (k : ℕ) (hk : k ∈ range K) :
      |G (2*dyadicPoint X (k+1)) - G (dyadicPoint X (k+1))| ≤ dyadicPoint X (k+1)*E := by
    have htop : dyadicPoint X 1 = X/2 := by simp [dyadicPoint]
    have hx := hblock (dyadicPoint X (k+1))
      ⟨hK.trans (hmono (Nat.succ_le_of_lt (mem_range.mp hk))),
       (hmono (show 1 ≤ k+1 by omega)).trans_eq htop⟩
    convert! hx using 2
    dsimp [G]
    ring
  have hlen := dyadic_telescope id X K
  simp only [id_eq, two_mul, add_sub_cancel_right] at hlen
  have hsum := abs_sum_le_sum_abs
    (fun k => G (2*dyadicPoint X (k+1)) - G (dyadicPoint X (k+1))) (range K)
  rw [← dyadic_telescope] at hsum
  have hmain := hsum.trans (sum_le_sum hlocal)
  rw [← sum_mul, ← hlen] at hmain
  have hend : 0 ≤ dyadicPoint X K := div_nonneg hX0 (by positivity)
  have hres : |G (dyadicPoint X K)| ≤ dyadicPoint X K * (1+|M|) := by
    apply (abs_sub ..).trans
    rw [abs_mul, abs_of_nonneg hend]
    linarith only [hprefix _ hend, mul_add (dyadicPoint X K) 1 |M|, mul_one (dyadicPoint X K)]
  have htotal := abs_add_le (G X-G (dyadicPoint X K)) (G (dyadicPoint X K))
  rw [sub_add_cancel] at htotal
  apply htotal.trans ((add_le_add hmain hres).trans _)
  exact add_le_add (mul_le_mul_of_nonneg_right (sub_le_self _ hend) hE)
    (mul_le_mul_of_nonneg_right hK' (by positivity))

theorem dyadic_loglog_variation {X x : ℝ} (hX : 16 ≤ X)
    (hx : x ∈ Set.Icc (√X/2) (X/2)) :
    log (log X) - log 4 ≤ log (log x) ∧ log (log x) ≤ log (log X) := by
  have h16 := log_le_log (by norm_num : (0:ℝ)<16) hX
  have hlog16 : log 16 = 4*log 2 := by
    simp only [show (16:ℝ)=2^(4:ℕ) by norm_num, log_pow, Nat.cast_ofNat]
  have hl : 0 < log X := log_pos (by linarith)
  have hxs := log_le_log (by positivity : 0 < √X/2) hx.1
  rw [log_div (by positivity) (by norm_num), log_sqrt (by linarith)] at hxs
  have hlow : log X / 4 ≤ log x := by linarith only [hxs,hlog16,h16]
  rw [← log_div hl.ne' (by norm_num)]
  exact ⟨log_le_log (by positivity) hlow,
    log_le_log (by linarith) (log_le_log (by linarith [hx.1, show 0 < √X from sqrt_pos.mpr (by linarith)]) (by linarith [hx.2]))⟩

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.HighFrequency.DyadicDistance
namespace AllScalesEPSElliott

open Filter Finset Real
noncomputable section

private theorem distance_change_cutoff {a b : ℝ} (hab : a ≤ b) (f g : ℕ → ℂ)
    (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1) (hg : ∀ p, ‖g p‖ ≤ 1) :
    squaredDistance f g b - squaredDistance f g a ≤ 2*(primeMass (primesTo b)-primeMass (primesTo a)) := by
  have hs : primesTo a ⊆ primesTo b := fun p hp => mem_primesTo.mpr
    ⟨(mem_primesTo.mp hp).1, (mem_primesTo.mp hp).2.trans hab⟩
  have h₁ := sum_sdiff hs (f:=fun p : ℕ => (1-(f p * star (g p)).re)/(p:ℝ))
  have h₂ := sum_sdiff hs (f:=fun p : ℕ => (p:ℝ)⁻¹)
  change _ + squaredDistance f g a = squaredDistance f g b at h₁
  change _ + primeMass (primesTo a) = primeMass (primesTo b) at h₂
  rw [← h₁, ← h₂, add_sub_cancel_right, add_sub_cancel_right, mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' := (mem_primesTo.mp (mem_sdiff.mp hp).1).1
  have hh := (norm_mul_le (f p) (star (g p))).trans (mul_le_mul (hf p hp') (by simpa using hg p)
    (norm_nonneg _) zero_le_one)
  have hneg := (Complex.abs_re_le_norm (f p * star (g p))).trans hh
  rw [← div_eq_mul_inv]
  exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp hneg).1]) (Nat.cast_nonneg _)

theorem dyadic_distance_loss (hM : MertensInput) :
    ∀ᶠ X : ℝ in atTop, ∀ (f g : ℕ → ℂ),
      (∀ p, p.Prime → ‖f p‖ ≤ 1) → (∀ p, ‖g p‖ ≤ 1) →
      squaredDistance f g (X/2) - squaredDistance f g (√X/2) ≤ 2*(log 4 + 2) := by
  obtain ⟨M,B,_,hB⟩ := hM.estimate
  have h (a : ℝ → ℝ) (ha : Tendsto a atTop atTop) :
      ∀ᶠ X : ℝ in atTop, |primeMass (primesTo (a X))-log (log (a X))-M| ≤ 1 := by
    filter_upwards [ha.eventually hB, (tendsto_log_atTop.comp ha).eventually_ge_atTop (max B 1)] with X h₁ h₂
    exact h₁.trans ((div_le_one (by change max B 1 ≤ log (a X) at h₂; linarith [le_max_right B 1])).mpr
      ((le_max_left B 1).trans h₂))
  filter_upwards [h (·/2) (tendsto_id.atTop_div_const (by norm_num)),
    h (fun X => √X/2) (tendsto_sqrt_atTop.atTop_div_const (by norm_num)),
    eventually_ge_atTop (16:ℝ)] with X hhi hlo hX f g hf hg
  have hs : √X/2 ≤ X/2 := by
    have hh := Real.sq_sqrt (show 0 ≤ X by linarith)
    nlinarith only [hX, hh, sq_nonneg (√X-1)]
  have hvar := dyadic_loglog_variation hX ⟨le_rfl, hs⟩
  have hlog := (dyadic_loglog_variation hX ⟨hs, le_rfl⟩).2
  linarith only [distance_change_cutoff hs f g hf hg, hvar.1, hlog, (abs_le.mp hhi).2,
    (abs_le.mp hlo).1]

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.HighFrequency.UniformShortSums
namespace AllScalesEPSElliott
open Filter Real Finset
noncomputable section

theorem squaredDistance_mono_of_bounded (f g : ℕ → ℂ) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (hg : ∀ p, ‖g p‖ ≤ 1) : Monotone (squaredDistance f g) := by
  intro X Y hxy
  have hsub : primesTo X ⊆ primesTo Y := fun _ hp =>
    let ⟨hpp, hpx⟩ := mem_primesTo.mp hp
    mem_primesTo.mpr ⟨hpp, hpx.trans hxy⟩
  apply sum_le_sum_of_subset_of_nonneg hsub
  intro p hp _
  have h := (Complex.re_le_norm (f p * star (g p))).trans <| (norm_mul_le ..).trans
    (mul_le_mul (hf p (mem_primesTo.mp hp).1) (by simpa using hg p) (norm_nonneg _) zero_le_one)
  exact div_nonneg (by linarith) (Nat.cast_nonneg _)

theorem mrt_distance_of_phase_bound {X Y Q b : ℝ} {f : ℕ → ℂ} (hxy : X/2 ≤ Y)
    (hY : 0 ≤ Y) (hQ : 1 ≤ Q) (hf : ∀ p, p.Prime → ‖f p‖ ≤ 1)
    (h : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Q → ∀ (χ : DirichletCharacter ℂ q) (t : ℝ), |t| ≤ Y →
      b ≤ squaredDistance f (twistedChar χ t) (X/2)) :
    b ≤ mrtDistance f Y Q := by
  apply le_csInf
  · exact ⟨_, 1, Nat.zero_lt_one, by simpa using hQ, 1, 0, by simpa using hY, rfl⟩
  · rintro v ⟨q,hq,hqQ,χ,t,ht,rfl⟩
    let : NeZero q := ⟨hq.ne'⟩
    exact (h q hq hqQ χ t ht).trans (squaredDistance_mono_of_bounded _ _ hf (norm_twistedChar_le χ t) hxy)

theorem high_frequency_short_sums (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) (hMRT : MRTShortExponentialInput) :
    ∃ B > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (w α Y H : ℝ) (f : ℕ → ℂ),
      w ≤ log (log X) → (log (log X)) ^ (-(1/4) : ℝ) ≤ |α| → |α| ≤ 1/2 →
      √X/2 ≤ Y → Y ≤ X^2 → 10 ≤ H → H ≤ Y →
      f 1 = 1 → (∀ n, 0 < n → ‖f n‖ ≤ 1) →
      (∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → f (a*b) = f a * f b) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ∀ θ : ℝ, (∫ x in (0 : ℝ)..Y, ‖shortSum f θ H x‖) ≤ B * H * Y *
        (exp (-√(log (log X)) / 640) + log (log H) / log H + 1 / (log Y) ^ (1/700 : ℝ)) := by
  obtain ⟨B,hB,hest⟩ := hMRT.estimate
  refine ⟨B,hB,?_⟩
  filter_upwards [three_regime_phase_distance hM hV hP, dyadic_distance_loss hM,
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)).eventually_ge_atTop (64*(log 4+2)),
    eventually_ge_atTop (20:ℝ)]
    with X hX hloss hsqrt hlarge w α Y H f hw ha ha' hxy hY hH hHY hf1 hf hmul hfp θ
  have hYpos : 0 < Y := by linarith
  have hfprime (p : ℕ) (hp : p.Prime) := hf p hp.pos
  have hlogH : 1 ≤ log H := by
    rw [← Real.exp_le_exp, exp_log (by linarith)]
    exact (le_of_lt Real.exp_one_lt_three).trans (by linarith)
  have hmin : 1 ≤ mrtQ Y H := le_min
    (one_le_rpow (hlogH.trans (log_le_log (by linarith) hHY)) (by norm_num))
    (one_le_pow₀ hlogH)
  have hmax : mrtQ Y H ≤ (log (2*X^2))^(1/125:ℝ) :=
    (min_le_left ..).trans (rpow_le_rpow (log_nonneg (by linarith))
      (log_le_log hYpos (by nlinarith only [hY, sq_nonneg X])) (by norm_num))
  change 64*(log 4+2) ≤ √(log (log X)) at hsqrt
  have hD := mrt_distance_of_phase_bound hxy hYpos.le hmin hfprime (b:=√(log (log X))/32)
    (fun q hq hq' χ t ht => by
      let : NeZero q := ⟨hq.ne'⟩
      have h := hX w α f q χ t hw ha ha' hfprime hfp hq (hq'.trans hmax) (ht.trans hY)
      have h' := hloss f (twistedChar χ t) hfprime (norm_twistedChar_le χ t)
      linarith only [h,h',hsqrt, le_max_right (α^2*log (log X)) (√(log (log X)))])
  apply (hest Y H hH hHY f hf1 hf hmul θ).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_left
  apply add_le_add_left
  exact exp_le_exp.mpr (by linarith only [hD])

end
end AllScalesEPSElliott

-- AllScalesEPSElliott.HighFrequency.RoughMRT
namespace AllScalesEPSElliott.HighFrequency

open Filter Real Finset MeasureTheory
open scoped ComplexConjugate

noncomputable section

def graphScale (κ X : ℝ) : ℝ := exp (κ*sqrt (log (log X)))

private theorem scale_tends {κ : ℝ} (hκ : 0 < κ) : Tendsto (graphScale κ) atTop atTop :=
  tendsto_exp_atTop.comp ((tendsto_sqrt_atTop.comp
    (tendsto_log_atTop.comp tendsto_log_atTop)).const_mul_atTop hκ)

private theorem short_length_error :
    ∀ᶠ L : ℝ in atTop, ∀ D : ℝ, exp (L^(199/200:ℝ))/2 ≤ D →
      10 ≤ D ∧ log (log D) / log D ≤ 2 * L^(-(31:ℝ)/100) := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (show (0:ℝ)<199/200 by norm_num)).eventually_ge_atTop 20,
    (tendsto_rpow_atTop (show (0:ℝ)<3/8 by norm_num)).eventually_ge_atTop 2]
    with L hL hA hR D hD
  change (20:ℝ) ≤ L^(199/200:ℝ) at hA
  change (2:ℝ) ≤ L^(3/8:ℝ) at hR
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hd : 10 ≤ D := by linarith only [hD,hA,add_one_le_exp (L^(199/200:ℝ))]
  have hDp : 0<D := by linarith
  have hlog := log_le_log (by positivity) hD
  rw [log_div (exp_pos _).ne' (by norm_num), log_exp] at hlog
  have he : L^(62/100:ℝ)*L^(3/8:ℝ) = L^(199/200:ℝ) := by rw [← rpow_add hLp]; norm_num
  have hmid : L^(62/100:ℝ) ≤ log D := by
    have hp := mul_le_mul_of_nonneg_left hR (rpow_nonneg hLp.le (62/100:ℝ))
    rw [he] at hp
    linarith only [hA,hlog,hp,log_two_lt_d9]
  have hlogpos : 0 < log D := (rpow_pos_of_pos hLp _).trans_le hmid
  have hroot : L^(31/100:ℝ) ≤ sqrt (log D) := by
    rw [le_sqrt (rpow_nonneg hLp.le _) hlogpos.le, ← rpow_natCast _ 2, ← rpow_mul hLp.le]
    rw [show (31/100:ℝ)*((2:ℕ):ℝ) = 62/100 by norm_num]
    exact hmid
  have hlo : log (log D) ≤ 2*sqrt (log D) := by
    linarith only [log_sqrt hlogpos.le,log_le_self (sqrt_nonneg (log D))]
  refine ⟨hd,?_⟩
  calc
    _ ≤ 2*sqrt (log D)/log D := div_le_div_of_nonneg_right hlo hlogpos.le
    _ = 2 / sqrt (log D) := by
      rw [← sq_sqrt hlogpos.le]; simp [sqrt_nonneg]; field_simp
    _ ≤ _ := by
      rw [neg_div, rpow_neg hLp.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (rpow_pos_of_pos hLp _) hroot) (by norm_num)

private theorem ambient_log_scale {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/640) :
    ∀ᶠ X : ℝ in atTop, ∀ Y : ℝ, sqrt X/2 ≤ Y →
      exp (4*graphScale κ X) ≤ Y ∧ 1/(log Y)^(1/700:ℝ) ≤ (graphScale κ X)^(-(31:ℝ)/100) ∧
      exp (-sqrt (log (log X))/640) ≤ (graphScale κ X)^(-(31:ℝ)/100) := by
  let u (X : ℝ) := sqrt (log (log X))
  have hu : Tendsto u atTop atTop := tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
  filter_upwards [eventually_ge_atTop (2:ℝ), (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (0:ℝ),
    hu.eventually_ge_atTop 10, (scale_tends hκ).eventually_ge_atTop 2]
    with X hx hlog hu₀ hscale Y hY
  change 0 ≤ log (log X) at hlog
  let L := graphScale κ X
  have hL : 2 ≤ L := hscale
  have hXp : 0<X := by linarith
  have hYp : 0<Y := lt_of_lt_of_le (by positivity) hY
  have hU : u X ^ 2 = log (log X) := sq_sqrt hlog
  have hU' : log X = exp (u X^2) := by
    rw [hU, exp_log (log_pos (by linarith only [hx]))]
  have hly := log_le_log (by positivity) hY
  rw [log_div (sqrt_pos.mpr hXp).ne' (by norm_num),log_sqrt hXp.le] at hly
  have hbig : 700*(κ * u X) + 2 ≤ u X^2 := by
    have hk := mul_le_mul_of_nonneg_right hκ' (show 0 ≤ u X from sqrt_nonneg _)
    nlinarith only [hu₀,hk,sq_nonneg (u X-2)]
  have h3 : 4 ≤ exp (2:ℝ) := by
    rw [show (2:ℝ)=1+1 by norm_num, exp_add]
    nlinarith only [add_one_le_exp (1:ℝ),sq_nonneg (exp 1 - 2)]
  have h4 : L^700 ≤ log Y := by
    have he := exp_le_exp.mpr hbig
    rw [exp_add, ← hU', show exp (700 * (κ*u X)) = L^700 by simpa only [Nat.cast_ofNat, L, graphScale, u] using exp_nat_mul (κ*u X) 700] at he
    change L^700*exp 2 ≤ log X at he
    have hp : 1 ≤ L^700 := one_le_pow₀ (by linarith) 
    generalize L^700 = a at hp he ⊢
    linarith only [hly,he,mul_le_mul_of_nonneg_left h3 (show 0≤a by linarith only [hp]),hp,log_two_lt_d9]
  have h700 : 4*L ≤ L^700 := by
    calc
      _ ≤ L^2*L := mul_le_mul_of_nonneg_right (by nlinarith only [hL,sq_nonneg (L-2)]) (by linarith)
      _ = L^3 := (pow_succ L 2).symm
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  have h1 : L ≤ (log Y)^(1/700:ℝ) := by
    have hpow := rpow_le_rpow (pow_nonneg (show 0≤L by linarith) 700) h4 (show (0:ℝ) ≤ 1/700 by norm_num)
    rwa [← rpow_natCast L 700, ← rpow_mul (by linarith : 0 ≤ L), show ((700:ℕ):ℝ)*(1/700) = 1 by norm_num,
      rpow_one] at hpow
  refine ⟨(exp_le_exp.mpr (h700.trans h4)).trans_eq (exp_log hYp), ?_, ?_⟩
  · calc
      _ ≤ L⁻¹ := by rw [one_div]; exact inv_anti₀ (by linarith) h1
      _ ≤ _ := by rw [← rpow_neg_one L]; exact rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  · change exp (-(u X)/640) ≤ (exp (κ*u X))^(-(31:ℝ)/100)
    rw [← exp_mul, exp_le_exp]
    have hk := mul_le_mul_of_nonneg_right hκ' (show 0 ≤ u X from sqrt_nonneg _)
    linarith only [hk, sqrt_nonneg (log (log X))]

theorem mrt_rough_shift_correlation (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) (hMRT : MRTShortExponentialInput)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/640) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ),
      let L := graphScale κ X
      w ≤ log (log X) → (log (log X))^(-(1/4):ℝ) ≤ |α| → |α| ≤ 1/2 →
      sqrt X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      f 1 = 1 → (∀ a b : ℕ, 0<a → 0<b → a.Coprime b → f (a*b) = f a*f b) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
         (if (v:ZMod l) = b then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ K*L^(-(21:ℝ)/20) := by
  obtain ⟨B,hB,hm⟩ := high_frequency_short_sums hM hV hP hMRT
  obtain ⟨C,hC,hs⟩ := rough_shift_saving hM
  refine ⟨3+3*(4*B)*C, by positivity, ?_⟩
  filter_upwards [hm, (scale_tends hκ).eventually hs, (scale_tends hκ).eventually short_length_error,
    ambient_log_scale hκ hκ', (scale_tends hκ).eventually_ge_atTop 1]
    with X hm hs hlen hscale hL
  intro w α Y D s l _ b a f g L hw ha ha' hY₀ hY₁ hD₀ hD₁ hZ hr haw hf hg hf1 hmul hfp
  obtain ⟨hbig,herr₁,herr₂⟩ := hscale Y hY₀
  obtain ⟨h10,herr₀⟩ := hlen D hD₀
  have hDY : (D:ℝ) ≤ Y := hD₁.trans ((exp_le_exp.mpr (by change 1 ≤ L at hL; linarith only [hL])).trans hbig)
  have hmrt := hm w α Y D f hw ha ha' hY₀ hY₁ h10 hDY hf1 (fun n _ => hf n) hmul hfp
  have hshort (θ : ℝ) : (∫ x in (0:ℝ)..Y, ‖shortSum f θ D x‖) ≤ (4*B)*Y*D*L^(-(31:ℝ)/100) := by
    apply (hmrt θ).trans
    have herr : exp (-sqrt (log (log X))/640) + log (log D)/log D + 1/(log Y)^(1/700:ℝ)
        ≤ 4*L^(-(31:ℝ)/100) := by linarith only [herr₀,herr₁,herr₂]
    linarith only [mul_le_mul_of_nonneg_left herr (show (0:ℝ) ≤ B*D*Y by positivity)]
  have h := hs Y D s l b a f g (4*B) (by positivity) hD₀ hD₁ hbig hZ hr haw hf hg hshort
  exact h.trans_eq (by congr 2; norm_num)

private theorem divisibilityProduct (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∏ p ∈ P, (if p ∣ n then (1:ℂ) else 0)) =
      if (∏ p ∈ P,p) ∣ n then 1 else 0 := by
  classical
  induction P using Finset.induction with
  | empty => simp
  | @insert p s hs ih =>
    have hpp := hp p (mem_insert_self p s)
    have hsp q (hq : q ∈ s) := hp q (mem_insert_of_mem hq)
    have hcop : p.Coprime (∏ q ∈ s, q) := Nat.coprime_prod_right_iff.mpr fun q hq =>
      (Nat.coprime_primes hpp (hsp q hq)).mpr (fun h => hs (h ▸ hq))
    have he : p * (∏ q ∈ s,q) ∣ n ↔ p ∣ n ∧ (∏ q ∈ s,q) ∣ n :=
      ⟨fun h => ⟨(dvd_mul_right ..).trans h, (dvd_mul_left ..).trans h⟩,
        fun h => hcop.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    rw [prod_insert hs,prod_insert hs,ih hsp]
    by_cases h1 : p ∣ n <;> by_cases h2 : (∏ q ∈ s,q) ∣ n <;> simp [he,h1,h2]

theorem centered_divisibility_expansion (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (n : ℕ) :
    ∏ p ∈ P, ((if p ∣ n then (1:ℂ) else 0)-(p:ℂ)⁻¹) =
      ∑ t ∈ P.powerset, (-1:ℂ)^t.card *
        (if (∏ p ∈ P \ t, p) ∣ n then 1 else 0) * (((∏ p ∈ t,p : ℕ) : ℂ))⁻¹ := by
  rw [prod_sub]
  apply sum_congr rfl
  intro t _
  rw [divisibilityProduct _ (fun p hh => hp p (mem_sdiff.mp hh).1), prod_inv_distrib, Nat.cast_prod]

private theorem sum_multiples (N r : ℕ) (hr : 0<r) (F : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if r ∣ n then F n else 0) = ∑ v ∈ Icc 1 (N/r), F (r*v) := by
  rw [← sum_filter]
  have hm : (Icc 1 (N/r)).image (fun v => r*v) = (Icc 1 N).filter (fun n => r ∣ n) := by
    ext n
    simp only [mem_image, mem_filter, mem_Icc]
    constructor
    · rintro ⟨v,⟨hv,hn⟩,rfl⟩
      exact ⟨⟨Nat.mul_pos hr hv, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hr).mp hn⟩,
        dvd_mul_right ..⟩
    · rintro ⟨⟨h1,hN⟩,⟨v,rfl⟩⟩
      have hv : 0 < v := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h1)
      exact ⟨v,⟨hv,
        (Nat.le_div_iff_mul_le hr).mpr (by simpa [Nat.mul_comm] using hN)⟩,rfl⟩
  rw [← hm, sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hr he)]

theorem centering_dilation {l : ℕ} [NeZero l] (r z N : ℕ) (b : ZMod l)
    (hr : 0 < r) (hc : r.Coprime l) (f g : ℕ → ℂ) :
    ∑ n ∈ Icc 1 N, (if r ∣ n ∧ (n:ZMod l) = (r:ZMod l)*(b*z) then
      f n * conj (g (n + r*z)) else 0) =
    ∑ v ∈ Icc 1 (N/r), if (v:ZMod l) = b*z then f (r*v) * conj (g (r*(v+z))) else 0 := by
  let F (n : ℕ) := if (n:ZMod l) = (r:ZMod l)*(b*z) then f n*conj (g (n+r*z)) else 0
  have he (n : ℕ) : (if r ∣ n ∧ (n:ZMod l) = (r:ZMod l)*(b*z) then
      f n * conj (g (n + r*z)) else 0) = (if r ∣ n then F n else 0) := by
    by_cases h : r ∣ n <;> simp [h,F]
  simp_rw [he]
  rw [sum_multiples N r hr F]
  apply sum_congr rfl
  intro v _
  have hunit := (ZMod.isUnit_iff_coprime r l).mpr hc
  simp only [F, Nat.cast_mul, hunit.mul_right_inj, Nat.mul_add]

theorem moving_progression_bound {l : ℕ} [NeZero l] (b : ZMod l)
    (Y : ℕ) (s : Finset ℕ) (a f g : ℕ → ℂ) (E : ℝ)
    (hb : ∀ t ⊆ s, ∀ c : ZMod l, ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ t, a z *
      (if (v:ZMod l)=c then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ E) :
    ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, a z *
      (if (v:ZMod l)=b*z then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ (l:ℝ)*E := by
  classical
  let term (z : ℕ) (c : ZMod l) :=
    ∑ v ∈ Icc 1 Y, a z*(if (v:ZMod l)=c then f v else 0)*conj (g (v+z))
  rw [sum_comm, div_eq_mul_inv, sum_mul]
  apply split_shift_residues s (fun z => term z (b*z)*(Y:ℂ)⁻¹) E
  intro k
  let t := s.filter (fun z : ℕ => (z:ZMod l)=k)
  have he (z : ℕ) (hz : z ∈ t) : term z (b*z) = term z (b*k) := by rw [(mem_filter.mp hz).2]
  rw [← sum_mul]
  change ‖(∑ z ∈ t, term z (b*z))*(Y:ℂ)⁻¹‖ ≤ _
  rw [sum_congr rfl he]
  have ht := hb t (filter_subset ..) (b*k)
  rwa [sum_comm, div_eq_mul_inv] at ht

theorem mrt_rough_shift_moving_correlation (hM : MertensInput) (hV : ColemanVKPrimeSumInput)
    (hP : ClassicalPNTPrimeSumInput) (hMRT : MRTShortExponentialInput)
    {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1/640) :
    ∃ K > (0:ℝ), ∀ᶠ X : ℝ in atTop, ∀ (w α : ℝ) (Y D : ℕ) (s : Finset ℕ) (l : ℕ)
      [NeZero l] (b : ZMod l) (a f g : ℕ → ℂ),
      let L := graphScale κ X
      w ≤ log (log X) → (log (log X))^(-(1/4):ℝ) ≤ |α| → |α| ≤ 1/2 →
      sqrt X/2 ≤ (Y:ℝ) → (Y:ℝ) ≤ X^2 →
      exp (L^(199/200:ℝ))/2 ≤ (D:ℝ) → (D:ℝ) ≤ exp (2*L) → s ⊆ Ico D (2*D) →
      (∀ z ∈ s, ∀ p ∈ primesTo (exp (L^(99/100:ℝ))), ¬p ∣ z) →
      (∀ z ∈ s, ‖a z‖ ≤ 1) → (∀ n, ‖f n‖ ≤ 1) → (∀ n, ‖g n‖ ≤ 1) →
      f 1 = 1 → (∀ a b : ℕ, 0<a → 0<b → a.Coprime b → f (a*b) = f a*f b) →
      (∀ p : ℕ, p.Prime → w < p → f p = additiveChar α 1) →
      ‖(∑ v ∈ Icc 1 Y, ∑ z ∈ s, (a z/z) *
         (if (v:ZMod l) = b*z then f v else 0) * conj (g (v+z)))/(Y:ℂ)‖ ≤ (l:ℝ)*(K*L^(-(21:ℝ)/20)) := by
  obtain ⟨K,hK,hs⟩ := mrt_rough_shift_correlation hM hV hP hMRT hκ hκ'
  refine ⟨K,hK,?_⟩
  filter_upwards [hs] with X h
  intro w α Y D s l _ b a f g L hw hα hα' hY hY' hD hD' hz hrough ha hf hg hf1 hm hfp
  apply moving_progression_bound
  intro t ht c
  exact h w α Y D t l c a f g hw hα hα' hY hY' hD hD' (ht.trans hz)
    (fun z hzt => hrough z (ht hzt)) (fun z hzt => ha z (ht hzt)) hf hg hf1 hm hfp

theorem raw_centered_prefix {l : ℕ} [NeZero l] (q N : ℕ) (P : Finset ℕ) (b : ZMod l)
    (hq : 0 < q) (hp : ∀ p ∈ P, p.Prime) (hc : q.Coprime (∏ p ∈ P,p))
    (hl : (q*(∏ p ∈ P,p)).Coprime l) (f g : ℕ → ℂ) :
    let d := ∏ p ∈ P,p
    (∑ n ∈ Icc 1 N, (∏ p ∈ P, ((if p ∣ n then (1:ℂ) else 0)-(p:ℂ)⁻¹)) *
      (if q ∣ n ∧ (n:ZMod l)=b*((q*d:ℕ):ZMod l)
        then f n*conj (g (n+q*d)) else 0)) =
    ∑ t ∈ P.powerset, let z := ∏ p ∈ t,p
      let r := q*(∏ p ∈ P \ t,p)
      ((-1:ℂ)^t.card*(z:ℂ)⁻¹) * ∑ v ∈ Icc 1 (N/r),
        if (v:ZMod l) = b*z then f (r*v)*conj (g (r*(v+z))) else 0 := by
  dsimp only
  simp_rw [centered_divisibility_expansion P hp, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  let z := ∏ p ∈ t,p
  let d' := ∏ p ∈ P \ t,p
  let r := q*d'
  have hprod : d'*z = ∏ p ∈ P,p := prod_sdiff (mem_powerset.mp ht)
  have hq' : q.Coprime d' := hc.of_dvd_right (hprod ▸ dvd_mul_right ..)
  have hr' : r.Coprime l := hl.of_dvd_left (by
    change q*d' ∣ q*∏ p ∈ P,p
    rw [← hprod,mul_assoc q d' z |>.symm]
    exact dvd_mul_right ..)
  have hpos : 0 < r := Nat.mul_pos hq (Finset.prod_pos fun p hh => (hp p (mem_sdiff.mp hh).1).pos)
  have heq : q*(∏ p ∈ P,p) = r*z := by rw [← hprod]; exact (Nat.mul_assoc q d' z).symm
  have hcast : b*((q*(∏ p ∈ P,p):ℕ):ZMod l) = (r:ZMod l)*(b*z) := by rw [heq,Nat.cast_mul]; ring
  have hdiv (n) : r∣n ↔ q∣n ∧ d'∣n :=
    ⟨fun h => ⟨(dvd_mul_right ..).trans h,(dvd_mul_left ..).trans h⟩,
      fun h => hq'.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
  rw [← centering_dilation r z N b hpos hr' f g, mul_sum]
  apply sum_congr rfl
  intro n _
  change (-1:ℂ)^t.card*(if d'∣n then 1 else 0)*(z:ℂ)⁻¹* _ = _
  rw [hcast,heq]
  by_cases hq : q ∣ n <;> by_cases hd : d' ∣ n <;>
    by_cases hv : (n:ZMod l)=(r:ZMod l)*(b*z) <;> simp [hdiv,hq,hd,hv]
  exact Or.inl (by simp [z])

end

end AllScalesEPSElliott.HighFrequency
