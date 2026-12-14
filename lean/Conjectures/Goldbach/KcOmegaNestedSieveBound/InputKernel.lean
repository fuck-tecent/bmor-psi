import Conjectures.Goldbach.KcOmegaNestedSieveBound.CoefficientIntegrals
import Conjectures.Goldbach.KcOmegaNestedSieveBound.BandMertens

namespace KcNestedSieve

open Finset Filter Set intervalIntegral CaiBuchstabSwitching CaiChenMertens
open scoped BigOperators Interval Classical Topology

noncomputable section

def lowDepth (X : ℝ) (p : ℕ) : ℝ := Real.log (sieveLevel X / (p : ℝ)) / Real.log (zLower X)
def lowShape (y : ℝ) : ℝ := (13 / 8) * Real.log (y / lowPower - 1) / (y / lowPower)

lemma upper_depth_eq {X : ℝ} (hX : 1 < X) :
    Real.log (sieveLevel X) / Real.log (zLower X) = 13 / 4 := by
  have hXp : 0 < X := by linarith
  have hL := Real.log_pos hX
  unfold sieveLevel
  rw [zLower_eq hXp.le, Real.log_rpow hXp, Real.log_rpow hXp]
  unfold theta
  field_simp
  <;> ring

lemma lowDepth_eq {X : ℝ} (hX : 1 < X) {p : ℕ} (hp : 0 < p) :
    lowDepth X p = (theta - Real.log (p : ℝ) / Real.log X) / lowPower := by
  have hXp : 0 < X := by linarith
  have hL := Real.log_pos hX
  unfold lowDepth sieveLevel lowPower
  rw [zLower_eq hXp.le, Real.log_div (Real.rpow_pos_of_pos hXp _).ne'
    (Nat.cast_pos.mpr hp).ne', Real.log_rpow hXp, Real.log_rpow hXp]
  unfold theta
  field_simp
  <;> ring

lemma lowDepth_mem {X : ℝ} (hX : 1 < X) {p : ℕ} (hp : p ∈ band X) :
    lowDepth X p ∈ Set.Icc (91 / 44 : ℝ) (9 / 4) := by
  obtain ⟨hpr, hl, hu⟩ := mem_band_prime hp
  have hXp : 0 < X := by linarith
  have hpp : 0 < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hL := Real.log_pos hX
  have h1 := Real.log_le_log (Real.rpow_pos_of_pos hXp (theta * (4 / 13)))
    (by simpa only [zLower_eq hXp.le] using hl)
  have h2 := Real.log_le_log hpp (by simpa only [zUpper_eq hXp.le] using hu.le)
  rw [Real.log_rpow hXp] at h1 h2
  have ha := (le_div_iff₀ hL).mpr (by simpa only [lowPower, mul_comm] using h1 :
    lowPower * Real.log X ≤ Real.log (p : ℝ))
  have hb := (div_le_iff₀ hL).mpr (by simpa only [highPower, mul_comm] using h2 :
    Real.log (p : ℝ) ≤ highPower * Real.log X)
  rw [lowDepth_eq hX hpr.pos]
  constructor
  · apply (le_div_iff₀ lowPower_pos).mpr
    norm_num [lowPower, highPower, theta] at hb ⊢
    linarith only [hb]
  · apply (div_le_iff₀ lowPower_pos).mpr
    norm_num [lowPower, theta] at ha ⊢
    linarith only [ha]

lemma upper_F_certificate :
    buchstabF cBuchstab (13 / 4) ≤ (cBuchstab / (13 / 4)) * (1 + 39521 / 2949120) := by
  rw [buchstabF_eq_on_3_5 cBuchstab (by norm_num) (by norm_num)]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) ?_
  · have h := integral_comp_add_right (fun t : ℝ => Real.log (t - 1) / t)
      (a := 0) (b := 1 / 4) (2 : ℝ)
    norm_num at h ⊢
    rw [← h]
    simpa only [show ∀ u : ℝ, u + 2 - 1 = 1 + u from fun u => by ring, add_comm (2 : ℝ)]
      using upper_integral_rational
  · unfold cBuchstab
    positivity

lemma lowShape_integral :
    iterLogIntegral lowShape [(lowPower, highPower)] theta =
      ∫ u : ℝ in (3 / 44 : ℝ)..(1 / 4 : ℝ), lowerKernel u := by
  let c := -lowPower⁻¹
  let d : ℝ := 5 / 4
  have hc : c ≠ 0 := by unfold c; exact neg_ne_zero.mpr (inv_ne_zero lowPower_pos.ne')
  have hlo : c * lowPower + d = 1 / 4 := by norm_num [c, d, lowPower, theta]
  have hhi : c * highPower + d = 3 / 44 := by norm_num [c, d, lowPower, highPower, theta]
  have hsub := integral_comp_mul_add lowerKernel (a := lowPower) (b := highPower) hc d
  rw [hlo, hhi, smul_eq_mul, integral_symm (a := (3 / 44 : ℝ)) (b := 1 / 4)] at hsub
  have hab : lowPower ≤ highPower := by norm_num [lowPower, highPower, theta]
  calc
    _ = ∫ t : ℝ in lowPower..highPower, lowPower⁻¹ * lowerKernel (c * t + d) := by
      simp only [iterLogIntegral]
      refine integral_congr fun t ht => ?_
      rw [uIcc_of_le hab] at ht
      have ht₀ : 0 < t := lowPower_pos.trans_le ht.1
      have hθt : 0 < theta - t := by
        have := ht.2
        norm_num [highPower, theta] at this ⊢
        linarith
      have harg : (theta - t) / lowPower - 1 = 1 + (c * t + d) := by
        unfold c d
        norm_num [lowPower, theta]
        ring
      have hden₁ : 2 + (c * t + d) = (theta - t) / lowPower := by linarith only [harg]
      have hden₂ : 5 / 4 - (c * t + d) = t / lowPower := by unfold c d; ring
      unfold lowShape lowerKernel
      rw [harg, hden₁, hden₂]
      field_simp
      <;> ring
    _ = _ := by
      rw [integral_const_mul, hsub]
      unfold c
      field_simp [lowPower_pos.ne']
      <;> ring

theorem lower_F_average {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop,
      (cBuchstab / (13 / 4)) * (11377 / 624624 - ε) ≤
      (∑ p ∈ band (X : ℝ), (1 / ((p : ℝ) - 1)) * buchstabf cBuchstab (lowDepth X p)) / 2 := by
  have hcont : ContinuousOn lowShape (Set.Icc (theta - highPower) (theta - lowPower)) := by
    have hpos (y : ℝ) (hy : y ∈ Set.Icc (theta - highPower) (theta - lowPower)) :
        1 < y / lowPower := by
      apply (lt_div_iff₀ lowPower_pos).mpr
      have := hy.1
      norm_num [lowPower, highPower, theta] at this ⊢
      linarith
    have hC : ContinuousOn (fun y : ℝ => y / lowPower) (Set.Icc (theta - highPower) (theta - lowPower)) :=
      continuousOn_id.div_const _
    unfold lowShape
    refine (continuousOn_const.mul (Real.continuousOn_log.comp (hC.sub continuousOn_const) ?_)).div
      hC (fun y hy => (zero_lt_one.trans (hpos y hy)).ne')
    exact fun y hy => (sub_pos.mpr (hpos y hy)).ne'
  obtain ⟨X₀, hX₀⟩ := prime_reciprocal_box_integral_weighted [(lowPower, highPower)] theta theta
    (Φ := lowShape) (by simp [lowPower, highPower, theta]; norm_num) (by simpa using hcont)
    0 ε hε
  filter_upwards [eventually_ge_atTop X₀, eventually_ge_atTop (2 : ℕ)] with X hX hX₂
  have hXp : (1 : ℝ) < (X : ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hEst := (abs_le.mp (hX₀ X 1 ∅ theta ⟨le_rfl, le_rfl⟩ hX le_rfl
    (by simpa using hX₂.trans' (show 1 ≤ 2 by norm_num)) (by simp)).1).1
  have hI := lower_integral_rational
  rw [lowShape_integral] at hEst
  have hproto : (11377 / 624624 : ℝ) - ε ≤ primeIterSumFull X lowShape [(lowPower, highPower)] theta := by
    linarith
  have hcc : 0 ≤ cBuchstab / (13 / 4 : ℝ) := by unfold cBuchstab; positivity
  refine (mul_le_mul_of_nonneg_left hproto hcc).trans_eq ?_
  simp only [primeIterSumFull, mul_sum, sum_div]
  rw [← band_eq_primeBin]
  refine sum_congr rfl fun p hp => ?_
  have hs := lowDepth_mem hXp hp
  rw [buchstabf_eq_on_2_4 _ (by linarith [hs.1]) (by linarith [hs.2])]
  rw [lowDepth_eq hXp (mem_band_prime hp).1.pos]
  unfold lowShape
  ring

end
end KcNestedSieve
