import Conjectures.Goldbach.GranvilleUniformLogarithmicallyShortenedSmoothIntervalCount.MatchDefs
import Conjectures.Goldbach.GranvilleMovingSmoothIndicator
import Conjectures.Goldbach.GranvilleDiscreteVarianceBound
import Conjectures.Erdos.EpsMrtL2ShortVariance

/-!
Zero frequency for the moving short averages. We apply the public
EpsMrtL2ShortVariance estimate through GranvilleDiscreteVarianceBound,
with the multiplicative indicator from GranvilleMovingSmoothIndicator.
These modules and the present argument use the repository's Apache 2.0 license.
-/

noncomputable section

namespace Slim
open Filter Finset Topology

private def fixedLoss (B H : ℝ) : ℝ :=
  B * (Real.log (Real.log H) / Real.log H)^2

private def totalLoss (B H Y : ℝ) : ℝ :=
  B * ((Real.log (Real.log H) / Real.log H)^2 + 1 / (Real.log Y)^(1/50:ℝ))

private def varianceCost (H Y b : ℝ) : ℝ :=
  8 * Real.sqrt b + 2 * b + 4 * (H + 5) / Y + 2 * (1/Y)^2 + 2/Y

private lemma fixedLoss_limit (B : ℝ) :
    Tendsto (fun H : ℕ => 8 * Real.sqrt (fixedLoss B H) + 2 * fixedLoss B H)
      atTop (𝓝 0) := by
  have h : Tendsto (fun H : ℕ => Real.log (Real.log H) / Real.log H)
      atTop (𝓝 0) := by
    exact Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb : Tendsto (fun H : ℕ => fixedLoss B H) atTop (𝓝 0) := by
    simpa [fixedLoss] using (h.pow 2).const_mul B
  simpa using (hb.sqrt.const_mul 8).add (hb.const_mul 2)

private lemma varianceCost_limit (B H : ℝ) :
    Tendsto (fun Y => varianceCost H Y (totalLoss B H Y)) atTop
      (𝓝 (8 * Real.sqrt (fixedLoss B H) + 2 * fixedLoss B H)) := by
  have h : Tendsto (fun Y : ℝ => 1 / Real.log Y ^ (1/50:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by norm_num)).comp Real.tendsto_log_atTop)
  have hb : Tendsto (fun Y => totalLoss B H Y) atTop (𝓝 (fixedLoss B H)) := by
    simpa only [totalLoss, fixedLoss, add_zero] using
      (h.const_add ((Real.log (Real.log H) / Real.log H)^2)).const_mul B
  have hc : ∀ c : ℝ, Tendsto (fun Y : ℝ => c / Y) atTop (𝓝 0) :=
    fun _ => tendsto_const_nhds.div_atTop tendsto_id
  simpa only [varianceCost, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero] using
    ((((hb.sqrt.const_mul 8).add (hb.const_mul 2)).add (hc (4*(H+5)))).add
      (((hc 1).pow 2).const_mul 2)).add (hc 2)

/-- Fix the integer window first. The lower cutoff for the moving interval
then depends on this choice, uniformly in the underlying function. -/
private lemma selectWindow (B ε : ℝ) (hε : 0 < ε) :
    ∃ H : ℕ, 10 ≤ H ∧ ∃ Z : ℝ, 1 ≤ Z ∧ ∀ Y : ℝ, Z ≤ Y →
      (H:ℝ) ≤ Y ∧ varianceCost H Y (totalLoss B H Y) ≤ ε := by
  obtain ⟨H, hH, hH'⟩ :=
    ((eventually_ge_atTop 10).and ((fixedLoss_limit B).eventually_lt_const hε)).exists
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp ((eventually_ge_atTop (H:ℝ)).and
    ((varianceCost_limit B H).eventually_lt_const hH'))
  refine ⟨H, hH, max 1 Z, le_max_left _ _, ?_⟩
  intro Y hY
  have h := hZ Y ((le_max_right _ _).trans hY)
  exact ⟨h.1,h.2.le⟩

private lemma smooth_flag {N θ : ℝ} (hN : 3 ≤ N) (hθ : 0 < θ) :
    let F : ℕ → ℝ := fun n => if matchFlag N θ n = true then (1:ℝ) else 0
    F 1 = 1 ∧ (∀ n, 0 ≤ F n ∧ F n ≤ 1) ∧ ∀ m n, F (m*n) = F m * F n := by
  have h := (Conjectures.Goldbach.GranvilleMovingSmoothIndicator (θ/2) (by positivity)).1
    N (by linarith only [hN])
  simpa [matchFlag, two_mul] using h.2.2

private lemma clip_bounds (Y : ℝ) (hY : 1 ≤ Y) (F : ℕ → ℝ)
    (hf : ∀ n, 0 ≤ F n ∧ F n ≤ 1) :
    let D := (1 / Y) * ∑ n ∈ matchI Y, F n
    0 ≤ D ∧ D ≤ 2 ∧ 0 ≤ D - min 1 D ∧ D - min 1 D ≤ 1 / Y := by
  intro D
  have hpos := zero_lt_one.trans_le hY
  have hc : ((matchI Y).card : ℝ) ≤ Y + 1 := by
    have hm : ⌈Y⌉₊ ≤ ⌊2*Y⌋₊ + 1 := Nat.ceil_le.mpr (by
      push_cast
      linarith only [hY, Nat.lt_floor_add_one (2*Y)])
    rw [matchI, Nat.card_Icc, Nat.cast_sub hm, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.le_ceil Y, Nat.floor_le (by positivity : 0 ≤ 2*Y)]
  have hs : ∑ n ∈ matchI Y, F n ≤ Y + 1 := by
    refine le_trans ?_ hc
    simpa only [nsmul_eq_mul, mul_one] using
      sum_le_card_nsmul (matchI Y) F 1 (fun n _ => (hf n).2)
  have hd : D ≤ 1 + 1/Y := by
    calc D ≤ (1/Y) * (Y+1) := mul_le_mul_of_nonneg_left hs (by positivity)
      _ = 1 + 1/Y := by field_simp
  refine ⟨mul_nonneg (by positivity) (sum_nonneg (fun n _ => (hf n).1)), ?_,
    sub_nonneg.mpr (min_le_right _ _), ?_⟩
  · linarith only [hd, (div_le_one hpos).mpr hY]
  · rcases min_choice 1 D with h | h
    · linarith only [h, hd]
    · rw [h, sub_self]
      positivity

private lemma clip_cost {H Y D b : ℝ} (hH : 0 ≤ H) (hY : 1 ≤ Y)
    (hD : D ≤ 2) (hd : 0 ≤ D - min 1 D) (hd' : D - min 1 D ≤ 1 / Y) :
    4 * D * Real.sqrt b + 2 * b + 2 * D * (H + 5) / Y +
      2 * (D - min 1 D) ^ 2 + 2 / Y ≤ varianceCost H Y b := by
  have hpos := zero_lt_one.trans_le hY
  have hs : 4*D*Real.sqrt b ≤ 8*Real.sqrt b :=
    mul_le_mul_of_nonneg_right (by linarith only [hD]) (Real.sqrt_nonneg _)
  have ht : 2*D*(H+5)/Y ≤ 4*(H+5)/Y :=
    div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [hD]) (by positivity)) hpos.le
  unfold varianceCost
  linarith only [hs, ht, pow_le_pow_left₀ hd hd' 2]

/-- The short interval length depends only on the prescribed density tolerance.
The estimate is uniform in the cutoff of the smooth-number indicator. -/
theorem match_zero (d₀ : ℝ) (hd : 0 < d₀) (_hd' : d₀ ≤ 1) :
    ∃ H : ℕ, 5 ≤ H ∧ ∃ Z : ℝ, 1 ≤ Z ∧ ∀ N θ Y : ℝ, 3 ≤ N → 0 < θ → Z ≤ Y →
      (∑ n ∈ matchI Y, (matchAvg (matchFlag N θ) H n - matchD (matchFlag N θ) Y)^2)
        ≤ d₀^3 * Y / 1000 := by
  obtain ⟨B,hB,hM⟩ := Conjectures.Erdos.EpsMrtL2ShortVariance
  obtain ⟨H,hH,Z,hZ,hcost⟩ := selectWindow B (d₀^3 / 1000) (by positivity)
  refine ⟨H, by omega, Z, hZ, ?_⟩
  intro N θ Y hN hθ hYZ
  obtain ⟨hHY,hy⟩ := hcost Y hYZ
  have hY := hZ.trans hYZ
  have hpos := zero_lt_one.trans_le hY
  let F := fun n => if matchFlag N θ n = true then (1:ℝ) else 0
  let D := (1/Y) * ∑ n ∈ matchI Y, F n
  let b := totalLoss B H Y
  obtain ⟨h1,hf,hm⟩ := smooth_flag hN hθ
  obtain ⟨hD0,hD,hc,hc'⟩ := clip_bounds Y hY F hf
  have hb : 0 ≤ b := by
    have h0 := Real.log_nonneg hY
    unfold b totalLoss
    positivity
  have hfr : ∀ n : ℕ, 0 < n → ‖(F n:ℂ)‖ ≤ 1 := by
    intro n _
    rw [Complex.norm_real, Real.norm_of_nonneg (hf n).1]
    exact (hf n).2
  have hfm : ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n →
      (F (m*n):ℂ) = (F m:ℂ) * (F n:ℂ) :=
    fun m n _ _ _ => by rw [← Complex.ofReal_mul]; exact congrArg Complex.ofReal (hm m n)
  have hfo : (F 1:ℂ) = 1 := (congrArg Complex.ofReal h1).trans Complex.ofReal_one
  obtain ⟨t,_,hw⟩ := hM Y H (by exact_mod_cast hH) hHY (fun n => (F n:ℂ)) hfo hfr hfm
  have hvar := Conjectures.Goldbach.GranvilleDiscreteVarianceBound Y b t (min 1 D) H F
    (le_min zero_le_one hD0) (min_le_left _ _) hH hHY hb hf
    (by
      refine hw.trans_eq ?_
      unfold b totalLoss
      ring)
  have small := hvar.trans ((clip_cost (Nat.cast_nonneg H) hY hD hc hc').trans hy)
  rw [one_div_mul_eq_div, div_le_iff₀ hpos, div_mul_eq_mul_div] at small
  simpa only [matchD, matchI, matchAvg, D, F, one_div_mul_eq_div] using small

end Slim
