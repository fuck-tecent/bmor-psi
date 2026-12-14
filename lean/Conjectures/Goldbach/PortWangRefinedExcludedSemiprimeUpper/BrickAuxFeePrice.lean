import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHigh

/- BrickAuxFeePrice -/
section

/-! The two price bounds adapt Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum and
WeakChenLi2026S2SieveLower.LossPrice (Apache-2.0). The new level is harmless:
the reverse sieve uses the exponent of the smallest stopped prime, at most z. -/

open Finset Filter Dyadic2k.RI WangSieve
open scoped Classical
open Wang2.Cut (price_pow_log price_log_le remain_density)
open private BB.Fee.rest_bounds BB.Fee.price_rate from Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.FeePriceSum
noncomputable section
namespace EXBrick.High
open EXBrick.Cut

theorem lost_price_wide :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      0.01 ≤ t → 0 ≤ Δ → Δ ≤ 0.6*t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1, remain_density,
    Wang2.Reverse.reverse_bound (by norm_num : (0:ℝ) < 1/10^8)]
    with N hN hden hrev k η test F hη hstop hF t Δ ht hΔ hd
  have hf : F ⊆ WangSieve.band η z N := mem_powerset.mp (mem_filter.mp hstop).1
  have hz : z ≤ 1 := by norm_num [z]
  let P := WangSieve.band η z N
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let D := ⌊(N:ℝ)^θ⌋₊
  let d := (D - 1) / M
  let y := ∑ p ∈ F, Real.log p / Real.log N
  let s := (θ - y + 1/10^8) / t
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  let b := (3.563 * Real.log (s-1) + 0.007) / s
  have hN' : 1 < (N:ℝ) := by exact_mod_cast hN
  have hn : 0 < (N:ℝ) := by linarith
  have hm : m ∈ P := hf (F.min'_mem hF)
  have hm' := (band_gt hm).1.pos
  have ht' : 0 < t := by linarith
  have htz : t ≤ z := price_log_le hN' hm
  have hP : 0 ≤ rosserDensityProduct P :=
    rosserDensityProduct_nonneg P (fun p hp => (band_gt hp).2)
  have hw : 0 ≤ w := prod_nonneg (fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1)
  have hz' : 0 < z := ht'.trans_le htz
  have hdz : 0 ≤ densityLimit z := by unfold densityLimit; positivity
  have hM : 0 < M := prod_pos (fun p hp => (band_gt (hf hp)).1.pos)
  have hy' : (N:ℝ)^y = M := by
    unfold y M
    rw [Real.rpow_sum_of_pos hn, Nat.cast_prod]
    exact prod_congr rfl (fun p hp => price_pow_log hN' (band_gt (hf hp)).1.pos)
  have hm'pow : (N:ℝ)^t = m := price_pow_log hN' hm'
  have hdiff : Δ = θ - y - 2*t := rfl
  obtain ⟨hsq,hdL⟩ := BB.Fee.rest_bounds hN' hM hy' hm'pow (show y + 2*t ≤ θ by linarith)
  have hdpos : 0 < d := lt_of_lt_of_le (show 0 < (1:ℕ)^2 by decide)
    (hsq 1 (by have := (band_gt hm).2; omega))
  have hv : s*t = θ - y + 1/10^8 := div_mul_cancel₀ _ ht'.ne'
  obtain ⟨h₂,h₃,hb,hprice⟩ := BB.Fee.price_rate ht hΔ hd
    (show s*t = 2*t + Δ + 1/10^8 by linarith)
  have hU (p) (hp : p ∈ U) : Nat.Prime p ∧ 2 < p ∧ p^2 ≤ d := by
    obtain ⟨hp,hu⟩ := mem_filter.mp hp
    exact ⟨(band_gt hp).1,(band_gt hp).2,hsq p (hu m (F.min'_mem hF))⟩
  have hfull (p) (hp : p ∈ WangSieve.band η t N) (hlt : (p:ℝ) < (N:ℝ)^t) : p ∈ U := by
    rw [hm'pow] at hlt
    obtain ⟨hp,ho,hp',hlo,hup⟩ := band_mem.mp hp
    have hpP : p ∈ P := band_mem.mpr ⟨hp,ho,hp',hlo,hup.trans
      (Real.rpow_le_rpow_of_exponent_le hN'.le htz)⟩
    rw [show U = P.filter (· < m) from remain_eq P hF]
    exact mem_filter.mpr ⟨hpP,by exact_mod_cast hlt⟩
  have hbound : (d:ℝ) ≤ (N:ℝ)^(s*t-1/10^8) := by
    rw [show s*t-1/10^8 = θ - y by linarith]
    exact hdL
  have htotal := hrev (η:=η) (a:=t) (s:=s) (P:=U) (d:=d)
    (by linarith only [hη]) ht' (htz.trans (by norm_num [z])) h₂ h₃ hU hfull hdpos hbound
  change w * oddTotientMass (d+1) (rosserArithmeticWeight U (d+1) false) * densityLimit z ≤
    rosserDensityProduct P * (w * _)
  calc
    _ ≤ w * (rosserDensityProduct U * b) * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hdz
    _ = w * (rosserDensityProduct U * densityLimit z) * b := by ring
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) * b :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hden hz hf hF ht) hw) hb
    _ = rosserDensityProduct P * (w * (1.125/t * b)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprice hw) hP

/-- Admissibility gives the residual square condition for every stopped set.
This estimate does not require an upper bound on the remaining gap. -/
theorem lost_price_coarse :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      0.01 ≤ t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) * (1.125/t)) := by
  filter_upwards [remain_density] with L hden k η test F hstop hF t ht
  let P := ps η L
  let U := remain P F
  let M := ∏ p ∈ F, p
  let m := F.min' hF
  let d := (level L - 1) / M
  let w := ∏ p ∈ F, 1 / ((p:ℝ)-1)
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ P := mem_powerset.mp hsub
  have hM : 0 < M := prod_pos fun p hp => (band_gt (hf hp)).1.pos
  have hm : m ∈ F := F.min'_mem hF
  have hu : F.filter (m ≤ ·) = F := filter_true_of_mem fun p h => min'_le _ _ h
  have hsq : m^2 ≤ d := by
    have h := hleg.legal m hm (by rw [hu]; exact Nat.not_even_iff_odd.mpr hleg.odd)
    rw [hu] at h
    change M * m^2 < level L at h
    rw [show d = (level L - 1) / M from rfl, Nat.le_div_iff_mul_le hM, mul_comm]
    omega
  have hd : 0 < d := lt_of_lt_of_le (pow_pos (band_gt (hf hm)).1.pos _) hsq
  have hU (p) (hp : p ∈ U) := band_gt (mem_filter.mp hp).1
  have hq (p) (hp : p ∈ U) : p^2 ≤ d :=
    (Nat.pow_le_pow_left ((mem_filter.mp hp).2 m hm).le _).trans hsq
  have htotal := Wang2.Reverse.lower_le_V hU hd hq
  have hw : 0 ≤ w := prod_nonneg fun p hp => (phiWeight_bounds (band_gt (hf hp)).2).1
  have hz : 0 ≤ densityLimit z := by unfold densityLimit z; positivity
  have hden' : rosserDensityProduct U * densityLimit z ≤ rosserDensityProduct P * (1.125/t) :=
    hden (by norm_num [z] : z ≤ 1) hf hF ht
  change w * Wang2.Reverse.mass false d U * densityLimit z ≤
    rosserDensityProduct P * (w * (1.125/t))
  calc
    _ ≤ w * rosserDensityProduct U * densityLimit z :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw) hz
    _ = w * (rosserDensityProduct U * densityLimit z) := mul_assoc _ _ _
    _ ≤ w * (rosserDensityProduct P * (1.125/t)) := mul_le_mul_of_nonneg_left hden' hw
    _ = _ := mul_left_comm _ _ _

theorem stop_gap_nonneg {L k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ}
    (hL : 1 < L) (hstop : F ∈ stops k L η test) (hF : F.Nonempty) :
    0 ≤ θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*(Real.log (F.min' hF) / Real.log L) := by
  have hL' : 1 < (L:ℝ) := by exact_mod_cast hL
  have hp := zero_lt_one.trans hL'
  obtain ⟨hsub,hleg⟩ := mem_filter.mp hstop
  have hf : F ⊆ ps η L := mem_powerset.mp hsub
  let m := F.min' hF
  have hm : m ∈ F := F.min'_mem hF
  have hu : F.filter (m ≤ ·) = F := filter_true_of_mem fun p h => min'_le _ _ h
  have h := hleg.legal m hm (by rw [hu]; exact Nat.not_even_iff_odd.mpr hleg.odd)
  rw [hu] at h
  let y := ∑ p ∈ F, Real.log p / Real.log L
  let t := Real.log m / Real.log L
  have hy : (L:ℝ)^y = ((∏ p ∈ F, p : ℕ):ℝ) := by
    unfold y
    rw [Real.rpow_sum_of_pos hp, Nat.cast_prod]
    exact prod_congr rfl fun p h => price_pow_log hL' (band_gt (hf h)).1.pos
  have ht : (L:ℝ)^t = m := price_pow_log hL' (band_gt (hf hm)).1.pos
  have hlt : (L:ℝ)^(y+t*(2:ℕ)) ≤ (L:ℝ)^θ := by
    rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le, ht, hy]
    refine le_trans ?_ (Nat.floor_le (by positivity))
    exact_mod_cast (show (∏ p ∈ F, p) * m^2 ≤ level L from h.le)
  have hs : y+t*(2:ℕ) ≤ θ := le_of_not_gt fun hl =>
    hlt.not_gt (Real.rpow_lt_rpow_of_exponent_lt hL' hl)
  push_cast at hs
  change 0 ≤ θ - y - 2*t
  linarith

/-- The linear rate is valid throughout, since it dominates the coarse
estimate as soon as the remaining gap exceeds 0.6 times the last exponent. -/
theorem lost_price :
    ∀ᶠ L : ℕ in atTop, ∀ {k : ℕ} {η : ℝ} {test : Multiset ℝ → Prop} {F : Finset ℕ},
      η ≤ 1/10^10 → F ∈ stops k L η test → ∀ hF : F.Nonempty,
      let t := Real.log (F.min' hF) / Real.log L
      let Δ := θ - (∑ p ∈ F, Real.log p / Real.log L) - 2*t
      0.01 ≤ t →
      Cut.lost (ps η L) (level L) F * densityLimit z ≤
        rosserDensityProduct (ps η L) * ((∏ q ∈ F, 1 / ((q:ℝ)-1)) *
          ((4.009*(Δ/t)+0.008)/(2*t))) := by
  filter_upwards [eventually_gt_atTop 1,lost_price_wide,lost_price_coarse] with
    L hL hwide hcoarse k η test F hη hstop hF t Δ ht
  rcases le_total Δ (0.6*t) with hd | hd
  · exact hwide hη hstop hF ht (stop_gap_nonneg hL hstop hF) hd
  have ht' : 0 < t := by linarith
  have hf : F ⊆ ps η L := mem_powerset.mp (mem_filter.mp hstop).1
  refine le_trans (hcoarse hstop hF ht) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p h =>
      (phiWeight_bounds (band_gt (hf h)).2).1))
    (rosserDensityProduct_nonneg _ fun p h => (band_gt h).2))
  rw [show (1.125:ℝ)/t = 2.25/(2*t) by ring]
  exact div_le_div_of_nonneg_right
    (by linarith only [(le_div_iff₀ ht').mpr hd]) (by positivity)

end EXBrick.High
end

end
